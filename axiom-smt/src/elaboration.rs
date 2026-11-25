use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;

use crate::check_control::{CheckControl, StopReason};
use crate::definition::{Definition, DefinitionId, FunctionSymbol, TemplateOperator};
use crate::reader::{
    Node, NodeKind, SExpr, SExprKind, Shape, SourceSpan, Syntax, TokenKind, TokenRef,
};
use crate::session::{Session, SessionError, TermBatch};
use crate::term::{Arity, Declaration, Operator, Sort, Term};
use quantified::QuantifiedScope;
mod bv_quantified;
#[allow(dead_code, reason = "Bit-vector preparation is dormant.")]
pub(crate) mod bv_syntax;
#[allow(dead_code, reason = "Datatype preparation is dormant.")]
pub(crate) mod dt_syntax;
mod quantified;
#[allow(
    dead_code,
    reason = "Arithmetic preparation is dormant: no command or session path calls it yet."
)]
pub(crate) mod real_syntax;
#[allow(
    dead_code,
    reason = "String syntax preparation exposes forms beyond ground QF_UF elaboration."
)]
pub(crate) mod string_syntax;

#[cfg(all(test, feature = "proofs"))]
pub(crate) const MAX_TERM_DEPTH: usize = 256;
pub(crate) const MAX_EXPANSION_DEPTH: usize = 256;
pub(crate) const MAX_EXPANDED_NODES: usize = 131_072;
const COMPARISON_CHUNK_BYTES: usize = 1024;

/// A native term and its owned SMT-LIB lowering record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElaboratedTerm {
    pub original: SExpr,
    pub term: Term,
    pub steps: Vec<LoweringStep>,
    pub declarations: Vec<ResolvedDeclaration>,
    pub bindings: Vec<LetBinding>,
    pub substitutions: Vec<Substitution>,
    pub expansions: Vec<DefinitionExpansion>,
    seal: Arc<ElaborationSeal>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ElaborationSeal {
    owner: u64,
    generation: u64,
    original: SExpr,
    term: Term,
    steps: Vec<LoweringStep>,
    declarations: Vec<ResolvedDeclaration>,
    bindings: Vec<LetBinding>,
    substitutions: Vec<Substitution>,
    expansions: Vec<DefinitionExpansion>,
}

impl ElaboratedTerm {
    #[cfg(feature = "proofs")]
    pub(crate) fn authentic_for_snapshot(&self, owner: u64, generation: u64) -> bool {
        self.authentic_for_snapshot_inner(owner, generation, None)
            .expect("uncontrolled source comparison cannot stop")
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn authentic_for_snapshot_controlled(
        &self,
        owner: u64,
        generation: u64,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        self.authentic_for_snapshot_inner(owner, generation, Some(control))
    }

    #[cfg(feature = "proofs")]
    fn authentic_for_snapshot_inner(
        &self,
        owner: u64,
        generation: u64,
        control: Option<&CheckControl>,
    ) -> Result<bool, StopReason> {
        Ok(self.seal.generation < generation
            && self.sealed_fields_for_owner_inner(owner, control)?)
    }

    fn sealed_fields_for_owner_inner(
        &self,
        owner: u64,
        control: Option<&CheckControl>,
    ) -> Result<bool, StopReason> {
        let seal = &self.seal;
        if seal.owner != owner || !equal_elaboration_fields(self.fields(), seal.fields(), control)?
        {
            return Ok(false);
        }
        for (current, original) in self.expansions.iter().zip(&seal.expansions) {
            poll_comparison(control)?;
            if !Arc::ptr_eq(&current.definition, &original.definition) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn authentic_for(&self, session: &Session) -> bool {
        self.seal.generation == session.query_generation()
            && self
                .sealed_fields_for_owner_inner(session.identity(), None)
                .expect("uncontrolled source comparison cannot stop")
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn same_record_controlled(
        &self,
        other: &Self,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        if !equal_elaboration_fields(self.fields(), other.fields(), Some(control))?
            || self.seal.owner != other.seal.owner
            || self.seal.generation != other.seal.generation
        {
            return Ok(false);
        }
        equal_elaboration_fields(self.seal.fields(), other.seal.fields(), Some(control))
    }

    fn fields(&self) -> ElaborationFields<'_> {
        ElaborationFields {
            original: &self.original,
            term: self.term,
            steps: &self.steps,
            declarations: &self.declarations,
            bindings: &self.bindings,
            substitutions: &self.substitutions,
            expansions: &self.expansions,
        }
    }

    pub(crate) fn assumption_symbol(&self) -> Option<(&str, bool)> {
        fn symbol(form: &SExpr) -> Option<&str> {
            let SExprKind::Atom(token) = &form.kind else {
                return None;
            };
            matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            )
            .then_some(token.text.as_str())
        }

        if let Some(name) = symbol(&self.original) {
            return Some((name, false));
        }
        let SExprKind::List(items) = &self.original.kind else {
            return None;
        };
        if items.len() == 2 && symbol(&items[0]) == Some("not") {
            symbol(&items[1]).map(|name| (name, true))
        } else {
            None
        }
    }

    pub(crate) fn support_terms(&self) -> impl Iterator<Item = Term> + '_ {
        std::iter::once(self.term)
            .chain(self.steps.iter().map(|step| step.term))
            .chain(self.bindings.iter().map(|binding| binding.value))
            .chain(
                self.substitutions
                    .iter()
                    .map(|substitution| substitution.term),
            )
            .chain(self.expansions.iter().flat_map(|expansion| {
                expansion
                    .arguments
                    .iter()
                    .copied()
                    .chain(expansion.node_terms.iter().copied())
                    .chain(
                        expansion
                            .substitutions
                            .iter()
                            .map(|substitution| substitution.term),
                    )
                    .chain(std::iter::once(expansion.result))
            }))
    }
}

impl ElaborationSeal {
    fn fields(&self) -> ElaborationFields<'_> {
        ElaborationFields {
            original: &self.original,
            term: self.term,
            steps: &self.steps,
            declarations: &self.declarations,
            bindings: &self.bindings,
            substitutions: &self.substitutions,
            expansions: &self.expansions,
        }
    }
}

struct ElaborationFields<'a> {
    original: &'a SExpr,
    term: Term,
    steps: &'a [LoweringStep],
    declarations: &'a [ResolvedDeclaration],
    bindings: &'a [LetBinding],
    substitutions: &'a [Substitution],
    expansions: &'a [DefinitionExpansion],
}

fn poll_comparison(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

fn equal_slice<T>(
    left: &[T],
    right: &[T],
    control: Option<&CheckControl>,
    mut equal: impl FnMut(&T, &T, Option<&CheckControl>) -> Result<bool, StopReason>,
) -> Result<bool, StopReason> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        poll_comparison(control)?;
        if !equal(left, right, control)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn equal_text(left: &str, right: &str, control: Option<&CheckControl>) -> Result<bool, StopReason> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left
        .as_bytes()
        .chunks(COMPARISON_CHUNK_BYTES)
        .zip(right.as_bytes().chunks(COMPARISON_CHUNK_BYTES))
    {
        poll_comparison(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(feature = "proofs")]
pub(crate) fn equal_text_controlled(
    left: &str,
    right: &str,
    control: &CheckControl,
) -> Result<bool, StopReason> {
    equal_text(left, right, Some(control))
}

fn equal_span(
    left: &SourceSpan,
    right: &SourceSpan,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    Ok(left.start == right.start
        && left.end == right.end
        && (Arc::ptr_eq(&left.source, &right.source)
            || equal_text(&left.source, &right.source, control)?))
}

fn equal_form(
    left: &SExpr,
    right: &SExpr,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        poll_comparison(control)?;
        if !equal_span(&left.span, &right.span, control)? {
            return Ok(false);
        }
        match (&left.kind, &right.kind) {
            (SExprKind::Atom(left), SExprKind::Atom(right)) => {
                if left.kind != right.kind
                    || !equal_span(&left.span, &right.span, control)?
                    || !equal_text(&left.text, &right.text, control)?
                {
                    return Ok(false);
                }
            }
            (SExprKind::List(left), SExprKind::List(right)) => {
                if left.len() != right.len() {
                    return Ok(false);
                }
                for (left, right) in left.iter().zip(right).rev() {
                    poll_comparison(control)?;
                    pending.push((left, right));
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn equal_definition(
    left: &Definition,
    right: &Definition,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    if left.id != right.id
        || left.result != right.result
        || left.template.root != right.template.root
        || !equal_text(&left.name, &right.name, control)?
        || !equal_span(&left.name_source, &right.name_source, control)?
        || !equal_form(&left.original, &right.original, control)?
    {
        return Ok(false);
    }
    if !equal_slice(
        &left.parameters,
        &right.parameters,
        control,
        |left, right, control| {
            Ok(left.sort == right.sort
                && equal_text(&left.name, &right.name, control)?
                && equal_span(&left.source, &right.source, control)?)
        },
    )? {
        return Ok(false);
    }
    if !equal_slice(
        &left.template.nodes,
        &right.template.nodes,
        control,
        |left, right, control| {
            Ok(left.sort == right.sort
                && left.operator == right.operator
                && equal_span(&left.source, &right.source, control)?
                && equal_slice(
                    &left.arguments,
                    &right.arguments,
                    control,
                    |left, right, _| Ok(left == right),
                )?)
        },
    )? {
        return Ok(false);
    }
    equal_slice(
        &left.template.bindings,
        &right.template.bindings,
        control,
        |left, right, control| {
            Ok(left.value == right.value
                && equal_text(&left.name, &right.name, control)?
                && equal_span(&left.name_source, &right.name_source, control)?
                && equal_span(&left.value_source, &right.value_source, control)?
                && equal_span(&left.scope_source, &right.scope_source, control)?)
        },
    )
}

#[cfg(feature = "proofs")]
pub(crate) fn same_definition_controlled(
    left: &Definition,
    right: &Definition,
    control: &CheckControl,
) -> Result<bool, StopReason> {
    equal_definition(left, right, Some(control))
}

fn equal_expansion(
    left: &DefinitionExpansion,
    right: &DefinitionExpansion,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    if left.id != right.id
        || left.parent != right.parent
        || left.result != right.result
        || !equal_span(&left.call_source, &right.call_source, control)?
        || !(Arc::ptr_eq(&left.definition, &right.definition)
            || equal_definition(&left.definition, &right.definition, control)?)
    {
        return Ok(false);
    }
    if !equal_slice(
        &left.argument_sources,
        &right.argument_sources,
        control,
        equal_span,
    )? || !equal_slice(
        &left.arguments,
        &right.arguments,
        control,
        |left, right, _| Ok(left == right),
    )? || !equal_slice(
        &left.node_terms,
        &right.node_terms,
        control,
        |left, right, _| Ok(left == right),
    )? {
        return Ok(false);
    }
    equal_slice(
        &left.substitutions,
        &right.substitutions,
        control,
        |left, right, control| {
            Ok(left.parameter == right.parameter
                && left.term == right.term
                && equal_span(&left.formal_source, &right.formal_source, control)?
                && equal_span(&left.use_source, &right.use_source, control)?
                && equal_span(&left.actual_source, &right.actual_source, control)?)
        },
    )
}

fn equal_elaboration_fields(
    left: ElaborationFields<'_>,
    right: ElaborationFields<'_>,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    if left.term != right.term || !equal_form(left.original, right.original, control)? {
        return Ok(false);
    }
    if !equal_slice(left.steps, right.steps, control, |left, right, control| {
        Ok(left.term == right.term && equal_span(&left.source, &right.source, control)?)
    })? || !equal_slice(
        left.declarations,
        right.declarations,
        control,
        |left, right, control| {
            Ok(left.declaration == right.declaration
                && equal_span(&left.source, &right.source, control)?)
        },
    )? || !equal_slice(
        left.bindings,
        right.bindings,
        control,
        |left, right, control| {
            Ok(left.id == right.id
                && left.value == right.value
                && equal_text(&left.name, &right.name, control)?
                && equal_span(&left.name_source, &right.name_source, control)?
                && equal_span(&left.value_source, &right.value_source, control)?
                && equal_span(&left.scope_source, &right.scope_source, control)?)
        },
    )? {
        return Ok(false);
    }
    if !equal_slice(
        left.substitutions,
        right.substitutions,
        control,
        |left, right, control| {
            Ok(left.binding == right.binding
                && left.term == right.term
                && equal_span(&left.source, &right.source, control)?)
        },
    )? {
        return Ok(false);
    }
    equal_slice(left.expansions, right.expansions, control, equal_expansion)
}

/// One source definition instantiated by a ground call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionExpansion {
    pub id: usize,
    pub parent: Option<usize>,
    pub call_source: SourceSpan,
    pub definition: Arc<Definition>,
    pub argument_sources: Vec<SourceSpan>,
    pub arguments: Vec<Term>,
    pub node_terms: Vec<Term>,
    pub substitutions: Vec<DefinitionSubstitution>,
    pub result: Term,
}

/// One formal occurrence replaced by a ground argument in an expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionSubstitution {
    pub parameter: usize,
    pub formal_source: SourceSpan,
    pub use_source: SourceSpan,
    pub actual_source: SourceSpan,
    pub term: Term,
}

/// One native term produced by a source subterm or its syntactic expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoweringStep {
    pub source: SourceSpan,
    pub term: Term,
}

/// A source symbol resolved to a session declaration identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedDeclaration {
    pub source: SourceSpan,
    pub declaration: Declaration,
}

/// An identity local to one elaborated term's binding record.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BindingId(pub usize);

/// A `let` binder and the outer-environment term assigned to it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LetBinding {
    pub id: BindingId,
    pub name: String,
    pub name_source: SourceSpan,
    pub value_source: SourceSpan,
    pub value: Term,
    pub scope_source: SourceSpan,
}

/// A bound-name occurrence and the binder whose value replaced it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Substitution {
    pub source: SourceSpan,
    pub binding: BindingId,
    pub term: Term,
}

/// A rejected term category outside the supported ground QF_UF forms.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedTerm {
    Let,
    Definition,
    Annotation,
    IndexedIdentifier,
    QualifiedIdentifier,
    Quantifier,
    Binder,
    Literal,
    Keyword,
    ReservedWord,
}

/// A located elaboration failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElaborateError {
    pub span: SourceSpan,
    pub kind: ElaborateErrorKind,
}

/// The reason a source term could not be lowered.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ElaborateErrorKind {
    BitVector(String),
    EmptyApplication,
    NonSymbolHead,
    Unsupported(UnsupportedTerm),
    UnknownSymbol(String),
    Arity { expected: Arity, actual: usize },
    MalformedLet,
    MalformedNamedAssertion,
    MalformedQuantifier,
    MalformedAnnotation,
    DuplicateBinder(String),
    CoreSymbolBinder(String),
    BoundSymbolApplication(String),
    Session(SessionError),
    DepthExceeded { limit: usize },
    SortMismatch { expected: Sort, actual: Sort },
    ExpansionDepthExceeded { limit: usize },
    ExpansionNodeLimitExceeded { limit: usize },
    ResourceLimit(crate::session::UnknownReason),
}

/// Lowering state; the textual records are collected only when `retain` is set.
struct Lowering {
    retain: bool,
    arrays: bool,
    steps: Vec<LoweringStep>,
    declarations: Vec<ResolvedDeclaration>,
    bindings: Vec<LetBinding>,
    substitutions: Vec<Substitution>,
    expansions: Vec<DefinitionExpansion>,
    next_binding: usize,
    expanded_nodes: usize,
    next_expansion: usize,
}

/// The source that a constructed term is recorded against.
trait Origin: Copy {
    fn span(self) -> SourceSpan;
}

impl Origin for Node<'_> {
    fn span(self) -> SourceSpan {
        Node::span(self)
    }
}

impl Origin for &SourceSpan {
    fn span(self) -> SourceSpan {
        self.clone()
    }
}

/// A term is the session context's index of it until a record or result needs its handle.
struct ExpansionCall<'a> {
    definition: Arc<Definition>,
    source: SourceSpan,
    arguments: &'a [u32],
    /// Empty unless records are retained.
    argument_sources: Vec<SourceSpan>,
    parent: Option<usize>,
    depth: usize,
}

struct ExpansionFrame {
    definition: Arc<Definition>,
    source: SourceSpan,
    arguments: Vec<u32>,
    argument_sources: Vec<SourceSpan>,
    parent: Option<usize>,
    depth: usize,
    id: usize,
    next_node: usize,
    node_terms: Vec<u32>,
    substitutions: Vec<DefinitionSubstitution>,
}

#[derive(Clone, Copy)]
struct LocalBinding {
    id: BindingId,
    term: u32,
    /// The number of quantified variables in scope where `term` was made.
    depth: u32,
}

/// A name with its session symbol tag, which is hashed once per occurrence.
#[derive(Clone, Copy)]
struct TaggedName<'a> {
    tag: u32,
    name: &'a str,
}

impl PartialEq for TaggedName<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.tag == other.tag && self.name == other.name
    }
}

impl Eq for TaggedName<'_> {}

impl Hash for TaggedName<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u32(self.tag);
    }
}

/// Spreads a tag, already a keyed hash of its name, over every hash bit.
#[derive(Default)]
struct TagHasher(u64);

impl Hasher for TagHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u32(u32::from(byte) ^ (self.0 as u32));
        }
    }

    fn write_u32(&mut self, tag: u32) {
        self.0 = u64::from(tag).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

/// `let` binders in scope, borrowed from the form being lowered.
#[derive(Default)]
struct Environment<'a> {
    innermost: HashMap<TaggedName<'a>, usize, BuildHasherDefault<TagHasher>>,
    /// Each binding's name, value, and the index of the binding its name shadows.
    bindings: Vec<(TaggedName<'a>, LocalBinding, Option<usize>)>,
}

impl<'a> Environment<'a> {
    #[inline]
    fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }

    #[inline]
    fn get(&self, name: &str, tag: u32) -> Option<LocalBinding> {
        if self.bindings.is_empty() {
            return None;
        }
        self.innermost
            .get(&TaggedName { tag, name })
            .map(|&index| self.bindings[index].1)
    }

    fn push(&mut self, name: TaggedName<'a>, binding: LocalBinding) {
        let shadowed = self.innermost.insert(name, self.bindings.len());
        self.bindings.push((name, binding, shadowed));
    }

    /// Removes the most recently pushed binding.
    fn pop(&mut self) {
        let (name, _, shadowed) = self.bindings.pop().expect("active binder");
        match shadowed {
            Some(index) => {
                self.innermost.insert(name, index);
            }
            None => {
                self.innermost.remove(&name);
            }
        }
    }
}

/// Packs one to eight bytes into a word; words of equal-length strings are equal only
/// when the strings are.
const fn packed(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    if len < 4 {
        bytes[0] as u64
            | (bytes[len / 2] as u64) << (8 * (len / 2))
            | (bytes[len - 1] as u64) << (8 * (len - 1))
    } else {
        let first = bytes[0] as u64
            | (bytes[1] as u64) << 8
            | (bytes[2] as u64) << 16
            | (bytes[3] as u64) << 24;
        let last = bytes[len - 4] as u64
            | (bytes[len - 3] as u64) << 8
            | (bytes[len - 2] as u64) << 16
            | (bytes[len - 1] as u64) << 24;
        first | last << (8 * (len - 4))
    }
}

/// Defines [`Core`] and its name table once.
macro_rules! core_symbols {
    ($($core:ident => $name:literal),* $(,)?) => {
        /// A Core symbol; no binder or declaration can take one of these names.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        enum Core {
            $($core),*
        }

        impl Core {
            const ALL: &'static [Self] = &[$(Self::$core),*];

            const fn name(self) -> &'static str {
                match self {
                    $(Self::$core => $name),*
                }
            }
        }
    };
}

core_symbols! {
    True => "true",
    False => "false",
    Not => "not",
    Ite => "ite",
    And => "and",
    Or => "or",
    Implies => "=>",
    Xor => "xor",
    Equal => "=",
    Distinct => "distinct",
}

/// The core symbol, if any, whose name has `n` bytes and starts with byte `b`, at
/// `CORE_BY_SHAPE[b][n]`; no two core names share both.
static CORE_BY_SHAPE: [[Option<Core>; 9]; 256] = Core::by_shape();

/// Each core symbol's [`packed`] name, by declaration order.
static CORE_PACKED: [u64; Core::ALL.len()] = Core::packed_names();

impl Core {
    const fn by_shape() -> [[Option<Self>; 9]; 256] {
        let mut table = [[None; 9]; 256];
        let mut index = 0;
        while index < Self::ALL.len() {
            let name = Self::ALL[index].name().as_bytes();
            assert!(table[name[0] as usize][name.len()].is_none());
            table[name[0] as usize][name.len()] = Some(Self::ALL[index]);
            index += 1;
        }
        table
    }

    const fn packed_names() -> [u64; Self::ALL.len()] {
        let mut names = [0; Self::ALL.len()];
        let mut index = 0;
        while index < Self::ALL.len() {
            assert!(Self::ALL[index] as usize == index);
            names[index] = packed(Self::ALL[index].name().as_bytes());
            index += 1;
        }
        names
    }

    /// Recognizes exactly the names that [`core_arity`](crate::definition::core_arity) accepts.
    #[inline(always)]
    fn parse(text: &str) -> Option<Self> {
        let bytes = text.as_bytes();
        let core = (*CORE_BY_SHAPE[usize::from(*bytes.first()?)].get(bytes.len())?)?;
        (packed(bytes) == CORE_PACKED[core as usize]).then_some(core)
    }

    /// Equals [`core_arity`](crate::definition::core_arity) of this symbol's name.
    fn arity(self) -> Arity {
        match self {
            Self::True | Self::False => Arity::Exact(0),
            Self::Not => Arity::Exact(1),
            Self::Ite => Arity::Exact(3),
            Self::And | Self::Or | Self::Implies | Self::Xor | Self::Equal | Self::Distinct => {
                Arity::AtLeast(2)
            }
        }
    }

    fn operator(self) -> Operator {
        match self {
            Self::True => Operator::BoolConst(true),
            Self::False => Operator::BoolConst(false),
            Self::Not => Operator::Not,
            Self::Ite => Operator::Ite,
            Self::And => Operator::And,
            Self::Or => Operator::Or,
            Self::Implies => Operator::Implies,
            Self::Xor => Operator::Xor,
            Self::Equal => Operator::Equal,
            Self::Distinct => Operator::Distinct,
        }
    }
}

impl Lowering {
    fn new(retain: bool) -> Self {
        Self {
            retain,
            arrays: false,
            steps: Vec::new(),
            declarations: Vec::new(),
            bindings: Vec::new(),
            substitutions: Vec::new(),
            expansions: Vec::new(),
            next_binding: 0,
            expanded_nodes: 0,
            next_expansion: 0,
        }
    }

    #[inline]
    fn record(&mut self, batch: &TermBatch<'_>, origin: impl Origin, term: u32) {
        if self.retain {
            self.record_step(batch, origin, term);
        }
    }

    /// Retains the `let` binding `id` of `name` to `term`, the value at
    /// `value`, in scope over `scope`. A debug build keeps it apart from
    /// [`lower`], whose frame every elaboration holds, so its temporaries stay
    /// off that frame; an optimized build inlines it there.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn retain_binding(
        &mut self,
        batch: &TermBatch<'_>,
        id: BindingId,
        name: TokenRef<'_>,
        value: Node<'_>,
        term: u32,
        scope: Node<'_>,
    ) {
        self.bindings.push(LetBinding {
            id,
            name: name.text().to_owned(),
            name_source: name.span(),
            value_source: value.span(),
            value: batch.term_at(term),
            scope_source: scope.span(),
        });
    }

    /// Records `form`, a use of `binding`, as `term`, and its substitution
    /// when retained; returns `term`. Inlined into each use in an optimized
    /// build; a debug build keeps one frame for it.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn bind(
        &mut self,
        batch: &TermBatch<'_>,
        form: Node<'_>,
        binding: BindingId,
        term: u32,
    ) -> u32 {
        self.record(batch, form, term);
        if self.retain {
            self.substitutions.push(Substitution {
                source: form.span(),
                binding,
                term: batch.term_at(term),
            });
        }
        term
    }

    #[inline(never)]
    fn record_step(&mut self, batch: &TermBatch<'_>, origin: impl Origin, term: u32) {
        self.steps.push(LoweringStep {
            source: origin.span(),
            term: batch.term_at(term),
        });
    }

    #[inline]
    fn construct(
        &mut self,
        batch: &mut TermBatch<'_>,
        origin: impl Origin,
        operator: Operator,
        arguments: &[u32],
    ) -> Result<u32, ElaborateError> {
        let term = batch
            .construct_indices(operator, arguments)
            .map_err(|error| session_error(origin, error))?;
        self.record(batch, origin, term);
        Ok(term)
    }

    /// Applies the function `name`d by `head` to `arguments`, lowered from the operands that
    /// follow `head` in `form`; an atom is its own head.
    fn symbol(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'_>,
        head: TokenRef<'_>,
        name: &str,
        tag: Option<u32>,
        arguments: &[u32],
    ) -> Result<u32, ElaborateError> {
        if batch.bit_vector_logic()
            && matches!(
                head.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            )
        {
            if let Some(operator) = crate::term::BitVectorOperator::parse(name) {
                let term = batch
                    .bit_vector_apply(operator, arguments)
                    .map_err(|error| session_error(form, error))?;
                self.record(batch, form, term);
                return Ok(term);
            }
        }
        let symbol = if self.arrays && matches!(name, "select" | "store") {
            arguments.first().and_then(|&argument| {
                batch
                    .array_operator(name, batch.sort_at(argument))
                    .map(FunctionSymbol::Declaration)
            })
        } else {
            batch.tagged_function_symbol(name, tag)
        };
        match symbol {
            Some(FunctionSymbol::Declaration(declaration)) => {
                let existing = if arguments.is_empty() {
                    batch.existing_constant(declaration)
                } else {
                    None
                };
                let term = if let Some(term) = existing {
                    self.record(batch, form, term);
                    term
                } else {
                    let expected = batch
                        .declaration_arguments(declaration)
                        .map_err(|error| session_error(head.node(), error))?;
                    check_arguments(batch, form, head, expected.iter().copied(), arguments)?;
                    self.construct(batch, form, Operator::Apply(declaration), arguments)?
                };
                if self.retain {
                    self.declarations.push(ResolvedDeclaration {
                        source: head.span(),
                        declaration,
                    });
                }
                Ok(term)
            }
            Some(FunctionSymbol::Definition(id)) => self.call(batch, form, head, id, arguments),
            None => Err(unknown_symbol(head)),
        }
    }

    /// Expands the definition `id` named by `head`, as [`Self::symbol`] applies it.
    #[inline(never)]
    fn call(
        &mut self,
        batch: &mut TermBatch<'_>,
        form: Node<'_>,
        head: TokenRef<'_>,
        id: DefinitionId,
        arguments: &[u32],
    ) -> Result<u32, ElaborateError> {
        let definition = batch
            .definition(id)
            .map_err(|error| session_error(head.node(), error))?;
        check_arguments(
            batch,
            form,
            head,
            definition.parameters.iter().map(|parameter| parameter.sort),
            arguments,
        )?;
        let argument_sources = if self.retain {
            operands(head, arguments.len()).map(Node::span).collect()
        } else {
            Vec::new()
        };
        self.expand(
            batch,
            ExpansionCall {
                definition,
                source: form.span(),
                arguments,
                argument_sources,
                parent: None,
                depth: 0,
            },
        )
    }

    fn begin_expansion(
        &mut self,
        call: ExpansionCall<'_>,
    ) -> Result<ExpansionFrame, ElaborateError> {
        if call.depth >= MAX_EXPANSION_DEPTH {
            return Err(ElaborateError {
                span: call.source,
                kind: ElaborateErrorKind::ExpansionDepthExceeded {
                    limit: MAX_EXPANSION_DEPTH,
                },
            });
        }
        let id = self.next_expansion;
        self.next_expansion += 1;
        Ok(ExpansionFrame {
            node_terms: Vec::with_capacity(call.definition.template.nodes.len()),
            definition: call.definition,
            source: call.source,
            arguments: call.arguments.to_vec(),
            argument_sources: call.argument_sources,
            parent: call.parent,
            depth: call.depth,
            id,
            next_node: 0,
            substitutions: Vec::new(),
        })
    }

    fn expand(
        &mut self,
        batch: &mut TermBatch<'_>,
        call: ExpansionCall<'_>,
    ) -> Result<u32, ElaborateError> {
        let mut frames = vec![self.begin_expansion(call)?];
        let mut completed = None;
        let mut shifts = HashMap::new();
        loop {
            if let Some(term) = completed.take() {
                let Some(frame) = frames.last_mut() else {
                    return Ok(term);
                };
                let node = &frame.definition.template.nodes[frame.next_node];
                self.record(batch, &node.source, term);
                frame.node_terms.push(term);
                frame.next_node += 1;
                continue;
            }

            let frame = frames.last_mut().expect("active expansion frame");
            let template = &frame.definition.template;
            if frame.next_node == template.nodes.len() {
                let frame = frames.pop().expect("completed expansion frame");
                let result = frame.node_terms[frame.definition.template.root];
                self.record(batch, &frame.source, result);
                if self.retain {
                    let handles = |terms: &[u32]| -> Vec<Term> {
                        terms.iter().map(|&term| batch.term_at(term)).collect()
                    };
                    self.expansions.push(DefinitionExpansion {
                        id: frame.id,
                        parent: frame.parent,
                        call_source: frame.source,
                        arguments: handles(&frame.arguments),
                        node_terms: handles(&frame.node_terms),
                        definition: frame.definition,
                        argument_sources: frame.argument_sources,
                        substitutions: frame.substitutions,
                        result: batch.term_at(result),
                    });
                }
                completed = Some(result);
                continue;
            }

            let node = &template.nodes[frame.next_node];
            if self.expanded_nodes >= MAX_EXPANDED_NODES {
                return Err(ElaborateError {
                    span: frame.source.clone(),
                    kind: ElaborateErrorKind::ExpansionNodeLimitExceeded {
                        limit: MAX_EXPANDED_NODES,
                    },
                });
            }
            self.expanded_nodes += 1;
            let inputs = node
                .arguments
                .iter()
                .map(|&index| frame.node_terms[index])
                .collect::<Vec<_>>();
            let origin = &node.source;
            let term = match node.operator {
                TemplateOperator::Parameter(index) => {
                    let actual = frame.arguments[index];
                    if self.retain {
                        frame.substitutions.push(DefinitionSubstitution {
                            parameter: index,
                            formal_source: frame.definition.parameters[index].source.clone(),
                            use_source: node.source.clone(),
                            actual_source: frame.argument_sources[index].clone(),
                            term: batch.term_at(actual),
                        });
                    }
                    actual
                }
                TemplateOperator::Binding(_) | TemplateOperator::Alias => inputs[0],
                TemplateOperator::Quantified(operator) => {
                    self.quantified(batch, origin, operator, &inputs)?
                }
                TemplateOperator::Shift(depth) => {
                    self.shifted(batch, origin, inputs[0], depth, &mut shifts)?
                }
                TemplateOperator::Core(operator) => self.core(batch, origin, operator, &inputs)?,
                TemplateOperator::Declaration(declaration) => {
                    let term =
                        self.construct(batch, origin, Operator::Apply(declaration), &inputs)?;
                    if self.retain {
                        self.declarations.push(ResolvedDeclaration {
                            source: node.source.clone(),
                            declaration,
                        });
                    }
                    term
                }
                TemplateOperator::Definition(nested_id) => {
                    let nested = batch
                        .definition(nested_id)
                        .map_err(|error| ElaborateError {
                            span: node.source.clone(),
                            kind: ElaborateErrorKind::Session(error),
                        })?;
                    let argument_sources = if self.retain {
                        node.arguments
                            .iter()
                            .map(|&index| template.nodes[index].source.clone())
                            .collect()
                    } else {
                        Vec::new()
                    };
                    let child = self.begin_expansion(ExpansionCall {
                        definition: nested,
                        source: node.source.clone(),
                        arguments: &inputs,
                        argument_sources,
                        parent: Some(frame.id),
                        depth: frame.depth + 1,
                    })?;
                    frames.push(child);
                    continue;
                }
            };
            self.record(batch, origin, term);
            frame.node_terms.push(term);
            frame.next_node += 1;
        }
    }

    fn core(
        &mut self,
        batch: &mut TermBatch<'_>,
        origin: impl Origin,
        operator: Operator,
        arguments: &[u32],
    ) -> Result<u32, ElaborateError> {
        match operator {
            Operator::And | Operator::Or | Operator::Xor => {
                let mut result = arguments[0];
                for &next in &arguments[1..] {
                    result = self.construct(batch, origin, operator, &[result, next])?;
                }
                Ok(result)
            }
            Operator::Implies => {
                let mut result = *arguments.last().expect("validated implication arity");
                for &previous in arguments[..arguments.len() - 1].iter().rev() {
                    result = self.construct(batch, origin, operator, &[previous, result])?;
                }
                Ok(result)
            }
            Operator::Equal if arguments.len() == 2 => {
                self.construct(batch, origin, Operator::Equal, arguments)
            }
            Operator::Equal => {
                let mut pairs = Vec::with_capacity(arguments.len() - 1);
                for window in arguments.windows(2) {
                    pairs.push(self.construct(batch, origin, Operator::Equal, window)?);
                }
                let mut result = pairs[0];
                for &next in &pairs[1..] {
                    result = self.construct(batch, origin, Operator::And, &[result, next])?;
                }
                Ok(result)
            }
            _ => self.construct(batch, origin, operator, arguments),
        }
    }
}

#[cold]
fn session_error(origin: impl Origin, error: SessionError) -> ElaborateError {
    ElaborateError {
        span: origin.span(),
        kind: ElaborateErrorKind::Session(error),
    }
}

#[cold]
fn unknown_symbol(head: TokenRef<'_>) -> ElaborateError {
    ElaborateError {
        span: head.span(),
        kind: ElaborateErrorKind::UnknownSymbol(head.text().to_owned()),
    }
}

/// The first `count` operands after `head`.
fn operands(head: TokenRef<'_>, count: usize) -> impl Iterator<Item = Node<'_>> {
    std::iter::successors(Some(head.node().following()), |operand| {
        Some(operand.following())
    })
    .take(count)
}

/// Checks `arguments`, lowered from the operands after `head` in `form`, against `expected`.
fn check_arguments(
    batch: &TermBatch<'_>,
    form: Node<'_>,
    head: TokenRef<'_>,
    expected: impl ExactSizeIterator<Item = Sort>,
    arguments: &[u32],
) -> Result<(), ElaborateError> {
    if expected.len() != arguments.len() {
        return Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::Arity {
                expected: Arity::Exact(expected.len()),
                actual: arguments.len(),
            },
        });
    }
    for (position, (expected, &argument)) in expected.zip(arguments).enumerate() {
        let actual = batch.sort_at(argument);
        if expected != actual {
            return Err(sort_mismatch(head, position, expected, actual));
        }
    }
    Ok(())
}

#[cold]
fn sort_mismatch(
    head: TokenRef<'_>,
    position: usize,
    expected: Sort,
    actual: Sort,
) -> ElaborateError {
    let operand = operands(head, position + 1)
        .last()
        .expect("an operand per argument");
    ElaborateError {
        span: operand.span(),
        kind: ElaborateErrorKind::SortMismatch { expected, actual },
    }
}

/// Lowers ground Core/QF_UF terms and simultaneous `let` bindings.
pub fn elaborate(session: &mut Session, original: SExpr) -> Result<ElaboratedTerm, ElaborateError> {
    let syntax = Syntax::from_tree(&original);
    elaborate_root(session, original, syntax.root(), false, false)
}

/// Lowers an assertion, retaining its optional root `:named` annotation.
pub fn elaborate_assertion(
    session: &mut Session,
    original: SExpr,
) -> Result<(ElaboratedTerm, Option<String>), ElaborateError> {
    let syntax = Syntax::from_tree(&original);
    let name = assertion_name(syntax.root())?;
    let annotated = name.is_some();
    if session.config().logic.is_bit_vector() && !bv_quantified::contains(session, syntax.root()) {
        let root = if annotated {
            annotated_body(syntax.root())
        } else {
            syntax.root()
        };
        return bv_syntax::public::elaborate(session, original, root, true)
            .map(|term| (term, name));
    }
    elaborate_root(session, original, syntax.root(), annotated, false).map(|term| (term, name))
}

/// Like [`elaborate`], for a borrowed form.
pub(crate) fn elaborate_node(
    session: &mut Session,
    original: Node<'_>,
) -> Result<ElaboratedTerm, ElaborateError> {
    elaborate_root(session, original.to_sexpr(), original, false, false)
}

/// Like [`elaborate_assertion`], for a borrowed form.
pub(crate) fn elaborate_assertion_node(
    session: &mut Session,
    original: Node<'_>,
) -> Result<(ElaboratedTerm, Option<String>), ElaborateError> {
    let name = assertion_name(original)?;
    let annotated = name.is_some();
    if session.config().logic.is_bit_vector() && !bv_quantified::contains(session, original) {
        let root = if annotated {
            annotated_body(original)
        } else {
            original
        };
        return bv_syntax::public::elaborate(session, original.to_sexpr(), root, true)
            .map(|term| (term, name));
    }
    elaborate_root(session, original.to_sexpr(), original, annotated, false)
        .map(|term| (term, name))
}

/// Lowers an assertion to its term and optional root `:named` annotation without a record.
pub(crate) fn elaborate_assertion_term(
    session: &mut Session,
    original: Node<'_>,
) -> Result<(Term, Option<String>), ElaborateError> {
    let name = assertion_name(original)?;
    let body = if name.is_some() {
        annotated_body(original)
    } else {
        original
    };
    if session.config().logic.is_bit_vector() && !bv_quantified::contains(session, body) {
        let term = bv_syntax::public::elaborate_term(session, body, true)?;
        return Ok((term, name));
    }
    let mut lowering = Lowering::new(false);
    lowering.arrays =
        session.config().logic == crate::query::Logic::QfAx || session.config().logic.has_arrays();
    let mut environment = Environment::default();
    let mut scratch = session.take_lower_scratch();
    let term = session.with_term_batch(|batch| {
        lower(batch, body, &mut lowering, &mut environment, &mut scratch)
            .map(|term| batch.term_at(term))
    });
    session.restore_lower_scratch(scratch);
    Ok((term?, name))
}

pub(crate) fn assertion_name(original: Node<'_>) -> Result<Option<String>, ElaborateError> {
    let NodeKind::List(items) = original.kind() else {
        return Ok(None);
    };
    if !matches!(items.first().map(Node::kind), Some(NodeKind::Atom(token)) if token.kind() == TokenKind::Reserved && token.text() == "!")
    {
        return Ok(None);
    }
    if items.len() != 4 {
        return Err(ElaborateError {
            span: original.span(),
            kind: ElaborateErrorKind::MalformedNamedAssertion,
        });
    }
    let NodeKind::Atom(keyword) = items.get(2).kind() else {
        return Err(ElaborateError {
            span: items.get(2).span(),
            kind: ElaborateErrorKind::MalformedNamedAssertion,
        });
    };
    let NodeKind::Atom(symbol) = items.get(3).kind() else {
        return Err(ElaborateError {
            span: items.get(3).span(),
            kind: ElaborateErrorKind::MalformedNamedAssertion,
        });
    };
    if keyword.kind() != TokenKind::Keyword
        || keyword.text() != ":named"
        || !matches!(
            symbol.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        )
    {
        return Err(ElaborateError {
            span: items.get(2).span(),
            kind: ElaborateErrorKind::MalformedNamedAssertion,
        });
    }
    Ok(Some(symbol.text().to_owned()))
}

fn annotated_body(original: Node<'_>) -> Node<'_> {
    let NodeKind::List(items) = original.kind() else {
        unreachable!("validated root annotation")
    };
    items.get(1)
}

/// Lowers `root`, a borrowed copy of `original`.
fn elaborate_root(
    session: &mut Session,
    original: SExpr,
    root: Node<'_>,
    annotated: bool,
    arrays: bool,
) -> Result<ElaboratedTerm, ElaborateError> {
    if session.config().logic.is_bit_vector() && !bv_quantified::contains(session, root) {
        let body = if annotated {
            annotated_body(root)
        } else {
            root
        };
        return bv_syntax::public::elaborate(session, original, body, false);
    }
    let mut lowering = Lowering::new(true);
    lowering.arrays = arrays
        || session.config().logic == crate::query::Logic::QfAx
        || session.config().logic.has_arrays();
    let body = if annotated {
        annotated_body(root)
    } else {
        root
    };
    let mut environment = Environment::default();
    let mut scratch = session.take_lower_scratch();
    let result = session.with_term_batch(|batch| {
        lower(batch, body, &mut lowering, &mut environment, &mut scratch)
            .map(|term| batch.term_at(term))
    });
    session.restore_lower_scratch(scratch);
    match result {
        Ok(term) => {
            let seal = Arc::new(ElaborationSeal {
                owner: session.identity(),
                generation: session.query_generation(),
                original: original.clone(),
                term,
                steps: lowering.steps.clone(),
                declarations: lowering.declarations.clone(),
                bindings: lowering.bindings.clone(),
                substitutions: lowering.substitutions.clone(),
                expansions: lowering.expansions.clone(),
            });
            Ok(ElaboratedTerm {
                original,
                term,
                steps: lowering.steps,
                declarations: lowering.declarations,
                bindings: lowering.bindings,
                substitutions: lowering.substitutions,
                expansions: lowering.expansions,
                seal,
            })
        }
        Err(error) => {
            discard_form(original);
            Err(error)
        }
    }
}

#[cfg(test)]
pub(crate) fn elaborate_array_root(
    session: &mut Session,
    original: SExpr,
    root: Node<'_>,
) -> Result<ElaboratedTerm, ElaborateError> {
    elaborate_root(session, original, root, false, true)
}

/// Buffers that [`lower`] reuses from one call to the next.
#[derive(Default)]
pub(crate) struct LowerScratch {
    frames: Vec<Frame>,
    results: Vec<u32>,
}

#[cfg(test)]
impl LowerScratch {
    pub(crate) fn retained_capacity(&self) -> usize {
        self.frames.capacity() + self.results.capacity()
    }
}

/// A list whose children are being lowered; forms are node indices of one [`Syntax`].
enum Frame {
    /// An application whose `count` operands are lowered in order; `next` is the operand
    /// after the one being lowered and `left` counts the operands from it on.
    Apply {
        form: usize,
        core: Option<Core>,
        bv: Option<crate::term::BitVectorOperator>,
        tag: Option<u32>,
        count: usize,
        next: usize,
        left: usize,
    },
    /// A `let` whose `pair` binding's value is being lowered; `left` counts the bindings
    /// after it, of `count`.
    LetValue {
        form: usize,
        pair: usize,
        left: usize,
        count: usize,
        body: usize,
    },
    LetBody {
        form: usize,
        count: usize,
    },
    /// A quantifier of `count` variables whose body is being lowered.
    Quantifier {
        form: usize,
        forall: bool,
        count: usize,
    },
    /// A quantifier body's annotation whose body, then trigger terms, are
    /// lowered in order: the operands from `start`, the next one `next`, the
    /// group sizes from `sizes`.
    Annotated {
        form: usize,
        start: usize,
        sizes: usize,
        next: usize,
    },
}

#[inline]
fn lower_atom(
    batch: &mut TermBatch<'_>,
    form: Node<'_>,
    token: TokenKind,
    text: &str,
    lowering: &mut Lowering,
    environment: &Environment<'_>,
    quantified: &mut Option<Box<QuantifiedScope>>,
) -> Result<u32, ElaborateError> {
    if !matches!(token, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
        return Err(unsupported(form.syntax().token(form.index())));
    }
    match Core::parse(text).filter(|_| {
        environment.is_empty() || environment.get(text, batch.symbol_tag(text)).is_none()
    }) {
        Some(core @ (Core::True | Core::False)) => {
            lowering.construct(batch, form, core.operator(), &[])
        }
        Some(core) => Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::Arity {
                expected: core.arity(),
                actual: 0,
            },
        }),
        None => {
            let mut tag = None;
            if !environment.is_empty() {
                let known = batch.symbol_tag(text);
                if let Some(binding) = environment.get(text, known) {
                    if quantified
                        .as_deref()
                        .is_some_and(|scope| binding.depth != scope.depth)
                    {
                        return lowering.bind_shifted(batch, form, binding, quantified);
                    }
                    return Ok(lowering.bind(batch, form, binding.id, binding.term));
                }
                tag = Some(known);
            }
            let head = form.syntax().token(form.index());
            lowering.symbol(batch, form, head, text, tag, &[])
        }
    }
}

// The refusals of `lower`, built apart: every elaboration holds `lower`'s
// frame, and a debug build would give each built error its own slots there.

/// A list headed by the list `head`: the `qualified` head it spells, or no
/// symbol at all.
#[cold]
#[inline(never)]
fn non_symbol_head(head: Node<'_>, qualified: Option<UnsupportedTerm>) -> ElaborateError {
    ElaborateError {
        span: head.span(),
        kind: if let Some(kind) = qualified {
            ElaborateErrorKind::Unsupported(kind)
        } else {
            ElaborateErrorKind::NonSymbolHead
        },
    }
}

/// An application of the bound name `text` at `head`.
#[cold]
#[inline(never)]
fn bound_symbol_application(head: Node<'_>, text: &str) -> ElaborateError {
    ElaborateError {
        span: head.span(),
        kind: ElaborateErrorKind::BoundSymbolApplication(text.to_owned()),
    }
}

/// An application `form` of `core`, or of a declaration, with no operands.
#[cold]
#[inline(never)]
fn no_operands(form: Node<'_>, core: Option<Core>) -> ElaborateError {
    ElaborateError {
        span: form.span(),
        kind: ElaborateErrorKind::Arity {
            expected: core.map_or(Arity::AtLeast(1), Core::arity),
            actual: 0,
        },
    }
}

/// Lowers `form` in one pre-order pass over its syntax, returning the term's context index.
fn lower<'a>(
    batch: &mut TermBatch<'_>,
    form: Node<'a>,
    lowering: &mut Lowering,
    environment: &mut Environment<'a>,
    scratch: &mut LowerScratch,
) -> Result<u32, ElaborateError> {
    let syntax = form.syntax();
    let LowerScratch { frames, results } = scratch;
    frames.clear();
    results.clear();
    let mut let_values = Vec::new();
    let mut binders = HashSet::default();
    // Made by the pass's first quantifier: a pass without one never allocates it.
    let mut quantified: Option<Box<QuantifiedScope>> = None;
    let mut index = form.index();
    'lower: loop {
        let literal = bv_quantified::literal(batch, syntax.node(index))?;
        let mut term = if let Some(literal) = literal {
            lowering.record(batch, syntax.node(index), literal);
            literal
        } else {
            match syntax.shape(index) {
                Shape::Atom(token, text) => lower_atom(
                    batch,
                    syntax.node(index),
                    token,
                    text,
                    lowering,
                    environment,
                    &mut quantified,
                )?,
                Shape::List(count) => {
                    if count == 0 {
                        return Err(ElaborateError {
                            span: syntax.node(index).span(),
                            kind: ElaborateErrorKind::EmptyApplication,
                        });
                    }
                    let head = index + 1;
                    if batch.bit_vector_logic() && matches!(syntax.shape(head), Shape::List(_)) {
                        let operator = bv_syntax::indexed(syntax.node(head)).map_err(|error| {
                            bv_syntax::public::prepared_failure(
                                syntax.node(head),
                                bv_syntax::Failure::Invalid(error),
                            )
                        })?;
                        if count == 1 {
                            return Err(no_operands(syntax.node(index), None));
                        }
                        let first = syntax.next(head);
                        frames.push(Frame::Apply {
                            form: index,
                            core: None,
                            bv: Some(operator),
                            tag: None,
                            count: count - 1,
                            next: syntax.next(first),
                            left: count - 2,
                        });
                        index = first;
                        continue 'lower;
                    }
                    let Shape::Atom(token, text) = syntax.shape(head) else {
                        let head = syntax.node(head);
                        return Err(non_symbol_head(head, qualified_head(head)));
                    };
                    if token == TokenKind::Reserved && text == "let" {
                        let (pair, count, body) =
                            validate_let(batch, syntax.node(index), &mut binders)?;
                        frames.push(Frame::LetValue {
                            form: index,
                            pair,
                            left: count - 1,
                            count,
                            body,
                        });
                        index = pair + 2;
                        continue 'lower;
                    }
                    if token == TokenKind::Reserved && batch.quantified_logic() {
                        // Matched, not `?`: this frame is on every elaboration's
                        // stack, and a debug build gives each `?` its own slots.
                        match lowering.open_quantified(
                            batch,
                            syntax.node(index),
                            text,
                            environment,
                            &mut binders,
                            &mut quantified,
                            frames,
                        ) {
                            Ok(Some(body)) => {
                                index = body;
                                continue 'lower;
                            }
                            Ok(None) => {}
                            Err(error) => return Err(error),
                        }
                    }
                    if !matches!(token, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) {
                        return Err(unsupported(syntax.token(head)));
                    }
                    let core = Core::parse(text);
                    let mut tag = None;
                    if !environment.is_empty() {
                        let known = batch.symbol_tag(text);
                        tag = Some(known);
                        if environment.get(text, known).is_some() {
                            return Err(bound_symbol_application(syntax.node(head), text));
                        }
                    }
                    if count == 1 {
                        return Err(no_operands(syntax.node(index), core));
                    }
                    let first = head + 1;
                    frames.push(Frame::Apply {
                        form: index,
                        core,
                        bv: None,
                        tag,
                        count: count - 1,
                        next: syntax.next(first),
                        left: count - 2,
                    });
                    index = first;
                    continue 'lower;
                }
            }
        };
        loop {
            let Some(frame) = frames.last_mut() else {
                return Ok(term);
            };
            match frame {
                Frame::Apply {
                    form,
                    core,
                    bv,
                    tag,
                    count,
                    next,
                    left,
                } => {
                    results.push(term);
                    if *left > 0 {
                        index = *next;
                        *next = syntax.next(index);
                        *left -= 1;
                        continue 'lower;
                    }
                    let (form, core, bv, tag, count) = (*form, *core, *bv, *tag, *count);
                    frames.pop();
                    let first = results.len() - count;
                    term = if let Some(operator) = bv {
                        let term = batch
                            .bit_vector_apply(operator, &results[first..])
                            .map_err(|error| session_error(syntax.node(form), error))?;
                        lowering.record(batch, syntax.node(form), term);
                        term
                    } else {
                        lower_application(
                            batch,
                            syntax.node(form),
                            core,
                            tag,
                            &results[first..],
                            lowering,
                        )?
                    };
                    results.truncate(first);
                }
                Frame::LetValue {
                    form,
                    pair,
                    left,
                    count,
                    body,
                } => {
                    let name = syntax.token(*pair + 1);
                    let id = BindingId(lowering.next_binding);
                    lowering.next_binding += 1;
                    if lowering.retain {
                        lowering.retain_binding(
                            batch,
                            id,
                            name,
                            syntax.node(*pair + 2),
                            term,
                            syntax.node(*form),
                        );
                    }
                    let_values.push((
                        name.text(),
                        LocalBinding {
                            id,
                            term,
                            depth: quantified.as_ref().map_or(0, |scope| scope.depth),
                        },
                    ));
                    if *left > 0 {
                        *pair = syntax.next(*pair);
                        *left -= 1;
                        index = *pair + 2;
                        continue 'lower;
                    }
                    let (form, count, body) = (*form, *count, *body);
                    let first = let_values.len() - count;
                    for (name, value) in let_values.drain(first..) {
                        let tag = batch.symbol_tag(name);
                        environment.push(TaggedName { tag, name }, value);
                    }
                    *frame = Frame::LetBody { form, count };
                    index = body;
                    continue 'lower;
                }
                Frame::LetBody { form, count } => {
                    let (form, count) = (*form, *count);
                    frames.pop();
                    for _ in 0..count {
                        environment.pop();
                    }
                    lowering.record(batch, syntax.node(form), term);
                }
                Frame::Quantifier { .. } | Frame::Annotated { .. } => {
                    match lowering.close_quantified(
                        batch,
                        syntax,
                        &mut term,
                        results,
                        environment,
                        &mut quantified,
                        frames,
                    ) {
                        Ok(Some(next)) => {
                            index = next;
                            continue 'lower;
                        }
                        Ok(None) => {}
                        Err(error) => return Err(error),
                    }
                }
            }
        }
    }
}

/// Validates a `let` form and returns its first binding's node index, its number of
/// bindings, and its body's node index.
fn validate_let<'a>(
    batch: &mut TermBatch<'_>,
    form: Node<'a>,
    seen: &mut HashSet<TaggedName<'a>, BuildHasherDefault<TagHasher>>,
) -> Result<(usize, usize, usize), ElaborateError> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!("a let form is a list")
    };
    if items.len() != 3 {
        return Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::MalformedLet,
        });
    }
    let bindings_form = items.get(1);
    let NodeKind::List(bindings) = bindings_form.kind() else {
        return Err(ElaborateError {
            span: bindings_form.span(),
            kind: ElaborateErrorKind::MalformedLet,
        });
    };
    if bindings.is_empty() {
        return Err(ElaborateError {
            span: bindings_form.span(),
            kind: ElaborateErrorKind::MalformedLet,
        });
    }

    seen.clear();
    for binding in bindings.iter() {
        let NodeKind::List(pair) = binding.kind() else {
            return Err(ElaborateError {
                span: binding.span(),
                kind: ElaborateErrorKind::MalformedLet,
            });
        };
        if pair.len() != 2 {
            return Err(ElaborateError {
                span: binding.span(),
                kind: ElaborateErrorKind::MalformedLet,
            });
        }
        let NodeKind::Atom(name) = pair.get(0).kind() else {
            return Err(ElaborateError {
                span: pair.get(0).span(),
                kind: ElaborateErrorKind::MalformedLet,
            });
        };
        if !matches!(
            name.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Err(ElaborateError {
                span: name.span(),
                kind: ElaborateErrorKind::MalformedLet,
            });
        }
        let text = name.text();
        if !seen.insert(TaggedName {
            tag: batch.symbol_tag(text),
            name: text,
        }) {
            return Err(ElaborateError {
                span: name.span(),
                kind: ElaborateErrorKind::DuplicateBinder(name.text().to_owned()),
            });
        }
    }

    let first = bindings.first().expect("nonempty bindings");
    Ok((first.index(), bindings.len(), items.get(2).index()))
}

fn lower_application(
    batch: &mut TermBatch<'_>,
    form: Node<'_>,
    core: Option<Core>,
    tag: Option<u32>,
    arguments: &[u32],
    lowering: &mut Lowering,
) -> Result<u32, ElaborateError> {
    let Some(core) = core else {
        let head = form.syntax().token(form.index() + 1);
        return lowering.symbol(batch, form, head, head.text(), tag, arguments);
    };
    let expected = core.arity();
    if !expected.admits(arguments.len()) {
        return Err(ElaborateError {
            span: form.span(),
            kind: ElaborateErrorKind::Arity {
                expected,
                actual: arguments.len(),
            },
        });
    }
    lowering.core(batch, form, core.operator(), arguments)
}

fn qualified_head(head: Node<'_>) -> Option<UnsupportedTerm> {
    let NodeKind::List(items) = head.kind() else {
        return None;
    };
    let NodeKind::Atom(token) = items.first()?.kind() else {
        return None;
    };
    match (token.kind(), token.text()) {
        (TokenKind::Reserved, "as") => Some(UnsupportedTerm::QualifiedIdentifier),
        (TokenKind::Reserved, "_") => Some(UnsupportedTerm::IndexedIdentifier),
        _ => None,
    }
}

fn unsupported(token: TokenRef<'_>) -> ElaborateError {
    let kind = match token.kind() {
        TokenKind::Reserved => match token.text() {
            "let" => UnsupportedTerm::Let,
            "forall" | "exists" => UnsupportedTerm::Quantifier,
            "match" | "par" => UnsupportedTerm::Binder,
            "!" => UnsupportedTerm::Annotation,
            "_" => UnsupportedTerm::IndexedIdentifier,
            "as" => UnsupportedTerm::QualifiedIdentifier,
            text if text.starts_with("define-") => UnsupportedTerm::Definition,
            _ => UnsupportedTerm::ReservedWord,
        },
        TokenKind::Keyword => UnsupportedTerm::Keyword,
        TokenKind::Numeral
        | TokenKind::Decimal
        | TokenKind::Binary
        | TokenKind::Hexadecimal
        | TokenKind::String => UnsupportedTerm::Literal,
        _ => UnsupportedTerm::ReservedWord,
    };
    ElaborateError {
        span: token.span(),
        kind: ElaborateErrorKind::Unsupported(kind),
    }
}

#[cfg(all(test, feature = "proofs"))]
pub(crate) fn depth_violation(form: &SExpr, limit: usize) -> Option<SourceSpan> {
    depth_violation_inner(form, limit, None).expect("uncontrolled depth scan cannot stop")
}

#[cfg(test)]
pub(crate) fn depth_violation_controlled(
    form: &SExpr,
    limit: usize,
    control: &CheckControl,
) -> Result<Option<SourceSpan>, StopReason> {
    depth_violation_inner(form, limit, Some(control))
}

#[cfg(test)]
fn depth_violation_inner(
    form: &SExpr,
    limit: usize,
    control: Option<&CheckControl>,
) -> Result<Option<SourceSpan>, StopReason> {
    let mut pending = vec![(form, 0)];
    while let Some((node, depth)) = pending.pop() {
        if let Some(control) = control {
            control.poll()?;
        }
        if depth > limit {
            return Ok(Some(node.span.clone()));
        }
        if let SExprKind::List(children) = &node.kind {
            for child in children.iter().rev() {
                if let Some(control) = control {
                    control.poll()?;
                }
                pending.push((child, depth + 1));
            }
        }
    }
    Ok(None)
}

pub(crate) fn discard_form(form: SExpr) {
    let mut pending = vec![form];
    while let Some(mut node) = pending.pop() {
        if let SExprKind::List(children) = &mut node.kind {
            pending.append(children);
        }
    }
}

#[cfg(test)]
mod deep_source_tests {
    use super::*;
    use crate::definition::{core_arity, define_fun};
    use crate::query::{CancellationToken, CheckLimits};
    use crate::reader::{ReadOutcome, SExprReader};

    fn form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("deep.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("missing deep form");
        };
        form
    }

    #[test]
    fn deep_annotated_let_and_boolean_uf_lower_with_owned_reconstruction() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut session = Session::new();
                let boolean = session.bool_sort();
                session.declare("p", &[boolean], boolean).unwrap();
                let shallow = elaborate(&mut session, form("(p true)")).unwrap();
                let depth = 5_000;
                let source = format!(
                    "(! {}(p true){} :named deep)",
                    "(let ((x false)) ".repeat(depth),
                    ")".repeat(depth)
                );
                let (deep, name) = elaborate_assertion(&mut session, form(&source)).unwrap();
                assert_eq!(name.as_deref(), Some("deep"));
                assert_eq!(deep.term, shallow.term);
                assert_eq!(deep.bindings.len(), depth);
                assert_eq!(deep.original.span.end, source.len());
                assert_eq!(deep.steps.last().unwrap().term, shallow.term);
                assert_eq!(deep.steps.last().unwrap().source.start, 3);
                assert!(deep.authentic_for(&session));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn deep_parallel_rhs_sees_outer_binding_and_late_errors_roll_back() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut session = Session::new();
                let boolean = session.bool_sort();
                session.declare("x", &[], boolean).unwrap();
                session.declare("p", &[boolean], boolean).unwrap();
                let uninterpreted = session.declare_sort("U").unwrap();
                session.declare("a", &[], uninterpreted).unwrap();
                let depth = 5_000;
                let prefix = "(let ((x false)) ".repeat(depth);
                let suffix = ")".repeat(depth);
                let source = format!("{prefix}(let ((x true) (y x)) y){suffix}");
                let lowered = elaborate(&mut session, form(&source)).unwrap();
                let false_term = session.bool_const(false).unwrap();
                assert_eq!(lowered.term, false_term);
                assert_eq!(lowered.bindings.len(), depth + 2);
                assert_eq!(lowered.bindings.last().unwrap().value, false_term);
                let rhs = &lowered.bindings.last().unwrap().value_source;
                assert_eq!(&source[rhs.start..rhs.end], "x");

                for (body, expected) in [
                    ("missing", "missing"),
                    ("(p true true)", "(p true true)"),
                    ("(p a)", "a"),
                ] {
                    let source = format!("{prefix}{body}{suffix}");
                    let before = session.stats();
                    let generation = session.query_generation();
                    let error = elaborate(&mut session, form(&source)).unwrap_err();
                    assert_eq!(&source[error.span.start..error.span.end], expected);
                    assert_eq!(session.stats(), before);
                    assert_eq!(session.query_generation(), generation);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn core_symbols_are_exactly_the_core_names() {
        for &core in Core::ALL {
            assert_eq!(Core::parse(core.name()), Some(core));
        }
        for name in [
            "true",
            "false",
            "not",
            "ite",
            "and",
            "or",
            "=>",
            "xor",
            "=",
            "distinct",
            "",
            "t",
            "tru",
            "truee",
            "True",
            "o",
            "ors",
            "=<",
            "==",
            ">",
            "nand",
            "it",
            "an",
            "xo",
            "distinc",
            "distincts",
            "Distinct",
            "p",
            "e0",
            "?v_0",
        ] {
            assert_eq!(
                Core::parse(name).map(Core::arity),
                core_arity(name),
                "{name:?}"
            );
        }
    }

    #[test]
    fn expansion_node_budget_rejects_precharged_definition_atomically() {
        let mut session = Session::new();
        define_fun(&mut session, form("(define-fun d () Bool (and true true))")).unwrap();
        let before = session.stats();
        let mut lowering = Lowering {
            expanded_nodes: MAX_EXPANDED_NODES - 1,
            ..Lowering::new(true)
        };
        let source = form("d");
        let syntax = Syntax::from_tree(&source);
        let mut environment = Environment::default();
        let error = session
            .with_term_batch(|batch| {
                lower(
                    batch,
                    syntax.root(),
                    &mut lowering,
                    &mut environment,
                    &mut LowerScratch::default(),
                )
            })
            .unwrap_err();
        assert_eq!(
            error.kind,
            ElaborateErrorKind::ExpansionNodeLimitExceeded {
                limit: MAX_EXPANDED_NODES,
            }
        );
        assert_eq!(session.stats(), before);
    }

    #[test]
    fn controlled_deep_source_scan_honors_cancellation_on_small_stack() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let depth = 5_000;
                let source = format!("{}true{}", "(".repeat(depth), ")".repeat(depth));
                let mut reader = SExprReader::new("cancelled.smt2");
                reader.feed(source.as_bytes()).unwrap();
                reader.finish();
                let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                    panic!("missing deep form");
                };
                let cancellation = CancellationToken::new();
                cancellation.cancel();
                let control = CheckControl::new(&CheckLimits {
                    timeout: None,
                    cancellation: Some(cancellation),
                });
                assert_eq!(
                    depth_violation_controlled(&form, usize::MAX, &control),
                    Err(StopReason::Cancelled)
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
