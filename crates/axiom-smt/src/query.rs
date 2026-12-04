use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, OnceLock, RwLock,
};
use std::time::Duration;

#[cfg(feature = "proofs")]
use crate::check_control::StopReason;
use crate::check_control::{CheckControl, ProducerFailure};
use crate::definition::{Definition, DefinitionId, TemplateOperator};
#[cfg(feature = "proofs")]
use crate::elaboration::same_definition_controlled;
use crate::elaboration::ElaboratedTerm;
use crate::engine::hash::FxHashMap;
#[cfg(feature = "proofs")]
use crate::engine::hash::FxHashSet;
use crate::engine::ir::{IrArena, IrError, IrId, IrIdList, IrIdPrefix};
use crate::session::{Assertion, AssertionId};
use crate::term::{
    Context, Declaration, Operator, OperatorKey, Sort, SortDescriptor, Term, TermError,
};

/// The supported logic selected for a session.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Logic {
    #[default]
    QfUf,
    QfAx,
    QfBv,
    /// Bit-vectors with uninterpreted functions over Boolean and bit-vector sorts.
    QfUfBv,
    /// Bit-vectors with arrays over Boolean and bit-vector sorts.
    QfAbv,
    /// QF_ABV with uninterpreted sorts and functions.
    QfAufbv,
    /// Quantified uninterpreted functions.
    Uf,
    /// Quantified Boolean and bit-vector formulas.
    Bv,
    /// Quantified bit-vectors with uninterpreted functions.
    UfBv,
    /// Quantified bit-vectors with arrays.
    Abv,
    /// Quantified bit-vectors with arrays and uninterpreted functions.
    Aufbv,
}

impl Logic {
    /// Whether the session elaborates and solves through the bit-vector path. A `BV` check
    /// with no live quantifier solves as QF_BV.
    pub fn is_bit_vector(self) -> bool {
        matches!(
            self,
            Self::QfBv
                | Self::QfUfBv
                | Self::QfAbv
                | Self::QfAufbv
                | Self::Bv
                | Self::UfBv
                | Self::Abv
                | Self::Aufbv
        )
    }

    /// Whether the bit-vector logic admits uninterpreted sorts and positive-arity functions.
    pub fn has_functions(self) -> bool {
        matches!(
            self,
            Self::QfUfBv | Self::QfAufbv | Self::UfBv | Self::Aufbv
        )
    }

    /// Whether the bit-vector logic admits arrays.
    pub fn has_arrays(self) -> bool {
        matches!(self, Self::QfAbv | Self::QfAufbv | Self::Abv | Self::Aufbv)
    }

    pub(crate) fn is_quantified_bit_vector(self) -> bool {
        matches!(self, Self::Bv | Self::UfBv | Self::Abv | Self::Aufbv)
    }

    pub(crate) fn has_quantifiers(self) -> bool {
        self == Self::Uf || self.is_quantified_bit_vector()
    }
}

/// Selects whether a session requests proof production.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ProofMode {
    #[default]
    Disabled,
    Enabled,
}

/// Configuration fixed at session creation or full reset.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SessionConfig {
    pub logic: Logic,
    pub proof_mode: ProofMode,
}

/// A cooperative cancellation signal shared with a check control.
#[derive(Clone, Debug, Default)]
pub struct CancellationToken(Arc<AtomicBool>);

impl CancellationToken {
    /// Creates an unset cancellation signal.
    pub fn new() -> Self {
        Self::default()
    }

    /// Signals cancellation to a check using this token.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }

    /// Reports whether cancellation was requested.
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

/// Optional timeout and cancellation limits for a controlled check.
#[derive(Clone, Debug, Default)]
pub struct CheckLimits {
    pub timeout: Option<Duration>,
    pub cancellation: Option<CancellationToken>,
}

/// A temporary propositional assumption and its normalized atom.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Assumption {
    pub term: Term,
    pub atom: Term,
    pub negated: bool,
}

/// An owned sort description retained independently of the session.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SnapshotSort {
    pub name: Option<String>,
}

#[derive(Clone, Debug)]
struct CapturedSort {
    snapshot: SnapshotSort,
    descriptor: SortDescriptor,
}

/// An owned declaration description retained independently of the session.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SnapshotDeclaration {
    pub name: String,
    pub arguments: Vec<Sort>,
    pub result: Sort,
}

/// An owned term description retained independently of the session.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SnapshotTerm {
    pub operator: Operator,
    pub sort: Sort,
    pub arguments: Vec<Term>,
}

/// One term of a snapshot's dense table; its arguments are earlier table entries.
/// The operator and sort are the capture's context-generation values, compacted to a key
/// and an index; the term's own incarnation and index follow.
#[derive(Clone, Debug)]
pub(crate) struct CapturedTerm {
    pub(crate) operator: OperatorKey,
    pub(crate) sort: u32,
    pub(crate) term_index: u32,
    pub(crate) term_incarnation: u64,
}

/// The values of one table entry: the record's compact fields restored to context values.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CapturedTermView {
    pub(crate) term: Term,
    pub(crate) operator: Operator,
    pub(crate) sort: Sort,
}

/// A snapshot's transitive term support in post-order: every argument precedes its parents,
/// and the terms reachable from the assertions and assumptions come first.
#[derive(Debug, Default)]
pub(crate) struct TermTable {
    nodes: Vec<CapturedTerm>,
    args: Vec<u32>,
    /// Entry `id`'s arguments are `args[offsets[id]..offsets[id + 1]]`.
    offsets: Vec<u32>,
    /// Entry plus one for each captured context term index; zero when absent.
    slots: Vec<u32>,
    /// The context and generation every captured handle value belongs to.
    term_handle: (u64, u64),
    query_len: usize,
    assertions: Vec<u32>,
    assumptions: Vec<(u32, u32)>,
    owned: OnceLock<Vec<SnapshotTerm>>,
}

const OPEN_SLOT: u32 = u32::MAX;

impl TermTable {
    /// Number of captured terms, the query prefix and the source-only terms after it.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Number of leading entries reachable from the assertions and assumptions.
    pub(crate) fn query_len(&self) -> usize {
        self.query_len
    }

    #[inline]
    pub(crate) fn node(&self, id: u32) -> CapturedTermView {
        let node = &self.nodes[id as usize];
        let (context, generation) = self.term_handle;
        CapturedTermView {
            term: Term::from_identity_key((
                context,
                generation,
                node.term_incarnation,
                node.term_index,
            )),
            operator: Operator::from_key(node.operator, context, generation),
            sort: Sort::from_identity_key((context, generation, node.sort)),
        }
    }

    #[inline]
    pub(crate) fn applied_declaration(&self, id: u32) -> Option<Declaration> {
        match self.nodes[id as usize].operator {
            OperatorKey::Apply(index) => Some(Declaration::from_identity_key((
                self.term_handle.0,
                self.term_handle.1,
                index,
            ))),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn is_bit_vector(&self, id: u32) -> bool {
        matches!(self.nodes[id as usize].operator, OperatorKey::BitVector(_))
    }

    #[inline]
    pub(crate) fn args(&self, id: u32) -> &[u32] {
        let id = id as usize;
        &self.args[self.offsets[id] as usize..self.offsets[id + 1] as usize]
    }

    /// The entry of a captured term.
    pub(crate) fn find(&self, term: Term) -> Option<u32> {
        let (context, generation, incarnation, index) = term.identity_key();
        let (table_context, table_generation) = self.term_handle;
        let slot = *self.slots.get(index as usize)?;
        let id = slot.checked_sub(1)?;
        let node = self.nodes.get(id as usize)?;
        (context == table_context
            && generation == table_generation
            && node.term_incarnation == incarnation
            && node.term_index == index)
            .then_some(id)
    }

    /// The entry of each assertion's term, in assertion order.
    pub(crate) fn assertion_nodes(&self) -> &[u32] {
        &self.assertions
    }

    /// The `(term, atom)` entries of each assumption, in assumption order.
    pub(crate) fn assumption_nodes(&self) -> &[(u32, u32)] {
        &self.assumptions
    }

    fn owned(&self, id: u32) -> &SnapshotTerm {
        let owned = self.owned.get_or_init(|| {
            (0..self.nodes.len() as u32)
                .map(|id| {
                    let node = self.node(id);
                    SnapshotTerm {
                        operator: node.operator,
                        sort: node.sort,
                        arguments: self
                            .args(id)
                            .iter()
                            .map(|&argument| self.node(argument).term)
                            .collect(),
                    }
                })
                .collect()
        });
        &owned[id as usize]
    }
}

/// Builds a [`TermTable`] by one iterative post-order walk of the context.
struct TermCapture<'c> {
    context: &'c Context,
    control: Option<&'c CheckControl>,
    bool_sort: Sort,
    last_sort: Sort,
    table: TermTable,
    /// Terms to visit, or with [`OPEN_SLOT`] replaced by an argument offset, to emit.
    pending: Vec<(Term, u32)>,
    /// The operator and sort of each opened term, innermost last.
    opened: Vec<(OperatorKey, Sort)>,
    /// Context indices of opened terms' arguments.
    arguments: Vec<u32>,
    ir: Option<IrTermCapture<'c>>,
}

struct IrTermCapture<'c> {
    arena: &'c mut IrArena,
    ids: IrIdList,
    indices: IrIndices,
    arguments: Vec<IrId>,
}

enum IrIndices {
    Consecutive,
    Sparse(FxHashMap<IrId, u32>),
}

impl IrIndices {
    fn insert(&mut self, ids: &IrIdList, id: IrId, index: u32) -> Option<u32> {
        if let Self::Sparse(indices) = self {
            return indices.insert(id, index);
        }
        if ids.first().map_or(Some(0), |first| id.offset_from(first)) == Some(index) {
            return None;
        }
        let mut indices = FxHashMap::with_capacity_and_hasher(ids.len() + 1, Default::default());
        indices.extend(ids.iter().enumerate().map(|(index, id)| (id, index as u32)));
        let prior = indices.insert(id, index);
        *self = Self::Sparse(indices);
        prior
    }

    fn find(&self, ids: &IrIdList, id: IrId) -> Option<u32> {
        match self {
            Self::Consecutive => {
                let index = id.offset_from(ids.first()?)?;
                (ids.get_at(index as usize)? == id).then_some(index)
            }
            Self::Sparse(indices) => indices.get(&id).copied(),
        }
    }
}

impl<'c> TermCapture<'c> {
    fn new(
        context: &'c Context,
        support: &mut SnapshotSupport,
        control: Option<&'c CheckControl>,
        arena: Option<&'c mut IrArena>,
    ) -> Result<Self, ProducerFailure<TermError>> {
        poll_capture(control)?;
        let bool_sort = context.bool_sort();
        support.capture_sort(context, bool_sort)?;
        let count = context.storage_stats().live_terms;
        let mut slots = Vec::new();
        reserve_capture(&mut slots, count, control)?;
        slots.resize(count, 0);
        Ok(Self {
            context,
            control,
            bool_sort,
            last_sort: bool_sort,
            table: TermTable {
                nodes: Vec::new(),
                offsets: vec![0],
                slots,
                term_handle: context.identity_key(),
                ..TermTable::default()
            },
            pending: Vec::new(),
            opened: Vec::new(),
            arguments: Vec::new(),
            ir: arena.map(|arena| {
                let ids = IrIdList::with_epoch(arena.epoch());
                IrTermCapture {
                    arena,
                    ids,
                    indices: IrIndices::Consecutive,
                    arguments: Vec::new(),
                }
            }),
        })
    }

    fn reserve_roots(
        &mut self,
        roots: impl Iterator<Item = Term>,
    ) -> Result<Vec<u32>, ProducerFailure<TermError>> {
        let mut order = Vec::new();
        let mut argument_count = 0;
        let mut pending = Vec::new();
        for root in roots {
            poll_capture(self.control)?;
            self.context.term(root)?;
            pending.push((root.identity_key().3, false));
            while let Some((index, emit)) = pending.pop() {
                if emit {
                    order.push(index);
                    self.table.slots[index as usize] = order.len() as u32;
                } else if self.table.slots[index as usize] == 0 {
                    poll_capture(self.control)?;
                    self.table.slots[index as usize] = OPEN_SLOT;
                    pending.push((index, true));
                    let view = self.context.term(self.context.term_at(index))?;
                    argument_count += view.argument_indices().len();
                    pending.extend(
                        view.argument_indices()
                            .iter()
                            .rev()
                            .filter(|&&child| self.table.slots[child as usize] == 0)
                            .map(|&child| (child, false)),
                    );
                }
            }
        }
        reserve_capture(&mut self.table.nodes, order.len(), self.control)?;
        reserve_capture(&mut self.table.args, argument_count, self.control)?;
        reserve_capture(&mut self.table.offsets, order.len(), self.control)?;
        if let Some(ir) = &mut self.ir {
            ir.ids
                .reserve_exact(order.len())
                .map_err(|_| capture_memory_stop(self.control))?;
            if ir.arena.is_empty() {
                // Every captured term is interned once into the empty arena, so the
                // reservation is exact: the capture's pushes reallocate nothing.
                ir.arena
                    .reserve_capture(order.len(), argument_count)
                    .map_err(|_| capture_memory_stop(self.control))?;
            }
        }
        Ok(order)
    }

    fn emit_roots(
        &mut self,
        support: &mut SnapshotSupport,
        order: Vec<u32>,
    ) -> Result<(), ProducerFailure<TermError>> {
        for index in order {
            poll_capture(self.control)?;
            let term = self.context.term_at(index);
            let view = self.context.term(term)?;
            let argument_start = self.table.args.len();
            self.table.args.extend(
                view.argument_indices()
                    .iter()
                    .map(|&child| self.table.slots[child as usize] - 1),
            );
            self.emit(
                support,
                term,
                self.context.term_key_at(index),
                view.sort,
                argument_start,
            )?;
        }
        Ok(())
    }

    /// Captures `root` with its transitive support and returns its entry.
    fn root(
        &mut self,
        support: &mut SnapshotSupport,
        root: Term,
    ) -> Result<u32, ProducerFailure<TermError>> {
        if let Some(id) = self.table.find(root) {
            return Ok(id);
        }
        // Rejects a foreign or stale root before its index addresses the slots.
        self.context.term(root)?;
        self.pending.push((root, OPEN_SLOT));
        while let Some((term, arguments)) = self.pending.pop() {
            if arguments == OPEN_SLOT {
                self.open(term)?;
            } else {
                self.close(support, term, arguments as usize)?;
            }
        }
        Ok(self.table.find(root).expect("captured root"))
    }

    /// Captures a term of an authenticated source record, which is live in this context.
    fn source_term(
        &mut self,
        support: &mut SnapshotSupport,
        term: Term,
    ) -> Result<(), ProducerFailure<TermError>> {
        match self.table.slots.get(term.identity_key().3 as usize) {
            Some(&slot) if slot != 0 => {
                debug_assert_eq!(self.table.node(slot - 1).term, term);
                Ok(())
            }
            _ => self.root(support, term).map(drop),
        }
    }

    fn open(&mut self, term: Term) -> Result<(), ProducerFailure<TermError>> {
        let index = term.identity_key().3 as usize;
        if self.table.slots[index] != 0 {
            return Ok(());
        }
        poll_capture(self.control)?;
        let view = self.context.term(term)?;
        self.table.slots[index] = OPEN_SLOT;
        let start = self.arguments.len();
        let children = view.argument_indices();
        self.arguments.extend_from_slice(children);
        self.opened
            .push((self.context.term_key_at(index as u32), view.sort));
        self.pending.push((term, start as u32));
        for (position, &child) in children.iter().enumerate().rev() {
            if self.table.slots[child as usize] == 0 {
                self.pending.push((view.argument(position), OPEN_SLOT));
            }
        }
        Ok(())
    }

    fn close(
        &mut self,
        support: &mut SnapshotSupport,
        term: Term,
        arguments: usize,
    ) -> Result<(), ProducerFailure<TermError>> {
        let (operator, sort) = self.opened.pop().expect("opened term");
        let argument_start = self.table.args.len();
        for &child in &self.arguments[arguments..] {
            let slot = self.table.slots[child as usize];
            debug_assert!(slot != 0 && slot != OPEN_SLOT, "argument precedes parent");
            self.table.args.push(slot - 1);
        }
        self.arguments.truncate(arguments);
        self.emit(support, term, operator, sort, argument_start)
    }

    fn emit(
        &mut self,
        support: &mut SnapshotSupport,
        term: Term,
        key: OperatorKey,
        sort: Sort,
        argument_start: usize,
    ) -> Result<(), ProducerFailure<TermError>> {
        self.table.offsets.push(self.table.args.len() as u32);
        let id = self.table.nodes.len() as u32;
        self.table.nodes.push(CapturedTerm {
            operator: key,
            term_incarnation: term.identity_key().2,
            term_index: term.identity_key().3,
            sort: sort.identity_key().2,
        });
        self.table.slots[term.identity_key().3 as usize] = id + 1;
        if sort != self.bool_sort && sort != self.last_sort {
            support.capture_sort(self.context, sort)?;
            self.last_sort = sort;
        }
        let (context, generation) = self.context.identity_key();
        match key {
            OperatorKey::Apply(index) => {
                let declaration = Declaration::from_identity_key((context, generation, index));
                support.capture_declaration(self.context, declaration, self.control)?;
            }
            OperatorKey::BitVector(_) => {
                let Operator::BitVector(operation) = Operator::from_key(key, context, generation)
                else {
                    unreachable!()
                };
                support.capture_bit_vector(self.context, operation)?;
            }
            _ => {}
        }
        if let Some(ir) = &mut self.ir {
            let operator = Operator::from_key(key, context, generation);
            poll_capture(self.control)?;
            ir.arguments.clear();
            ir.arguments.extend(
                self.table.args[argument_start..]
                    .iter()
                    .map(|&child| ir.ids.get(child as usize)),
            );
            let signature = match operator {
                Operator::Apply(declaration) => {
                    let index = support
                        .declarations
                        .find(declaration)
                        .expect("captured declaration");
                    let signature = &support.declarations.entries[index as usize].1;
                    assert_eq!(signature.result, sort);
                    Some(signature)
                }
                _ => None,
            };
            let interned = ir
                .arena
                .intern_captured(term, operator, sort, &ir.arguments, signature)
                .map_err(|error| match error {
                    IrError::IdExhausted => ProducerFailure::Invalid(TermError::IdentityExhausted(
                        crate::term::IdentityKind::Term,
                    )),
                    error => panic!("authenticated term rejected by IR arena: {error:?}"),
                })?;
            if let Some(prior) = ir.indices.insert(&ir.ids, interned, id) {
                assert_eq!(
                    self.table.node(prior).term,
                    term,
                    "IR source identity collision"
                );
            }
            ir.ids.push(interned);
        }
        Ok(())
    }
}

/// Captured declarations, addressed by their context index.
#[derive(Clone, Debug, Default)]
struct DeclarationTable {
    entries: Vec<(Declaration, SnapshotDeclaration)>,
    /// Entry plus one for each captured context declaration index; zero when absent.
    slots: Vec<u32>,
}

impl DeclarationTable {
    fn find(&self, declaration: Declaration) -> Option<u32> {
        let slot = *self.slots.get(declaration.index())?;
        let id = slot.checked_sub(1)?;
        (self.entries.get(id as usize)?.0 == declaration).then_some(id)
    }
}

#[derive(Clone, Debug, Default)]
struct SnapshotSupport {
    sorts: FxHashMap<Sort, CapturedSort>,
    bit_vectors: FxHashMap<crate::term::BitVectorOperation, crate::term::BitVectorDescriptor>,
    declarations: DeclarationTable,
    terms: Arc<TermTable>,
    signature: LiveSignature,
    source_definitions: FxHashMap<DefinitionId, Arc<Definition>>,
    scope: Option<Arc<ScopeIdentity>>,
    assertion_depths: Vec<usize>,
    quantified_originals: Option<Arc<quantified::CapturedOriginals>>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LiveSignature {
    pub(crate) sorts: Vec<Sort>,
    pub(crate) arrays: Vec<crate::engine::bv_query::CapturedArray>,
    #[cfg(feature = "proofs")]
    pub(crate) sort_aliases: FxHashMap<String, Sort>,
    pub(crate) declarations: Vec<Declaration>,
    pub(crate) definitions: Vec<Arc<Definition>>,
}

#[derive(Debug)]
pub(crate) struct ScopeIdentity {
    pub(crate) owner: u64,
    pub(crate) id: u64,
    pub(crate) parent: Option<Arc<Self>>,
    pub(crate) depth: usize,
    live: std::sync::atomic::AtomicBool,
}

impl ScopeIdentity {
    pub(crate) fn new(owner: u64, id: u64, parent: Option<Arc<Self>>) -> Arc<Self> {
        Arc::new(Self {
            owner,
            id,
            depth: parent.as_ref().map_or(0, |parent| parent.depth + 1),
            parent,
            live: std::sync::atomic::AtomicBool::new(true),
        })
    }

    pub(crate) fn retire(&self) {
        self.live.store(false, std::sync::atomic::Ordering::Relaxed);
    }

    pub(crate) fn is_live(&self) -> bool {
        self.live.load(std::sync::atomic::Ordering::Relaxed)
    }

    pub(crate) fn ancestor_at(self: &Arc<Self>, depth: usize) -> Option<&Arc<Self>> {
        let mut scope = self;
        while scope.depth > depth {
            scope = scope.parent.as_ref()?;
        }
        (scope.depth == depth).then_some(scope)
    }
}

impl Drop for ScopeIdentity {
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(scope) = parent {
            parent = Arc::into_inner(scope).and_then(|mut scope| scope.parent.take());
        }
    }
}

pub(crate) struct CaptureInputs {
    pub(crate) scope: Option<Arc<ScopeIdentity>>,
    pub(crate) assertion_depths: Vec<usize>,
    pub(crate) generation: u64,
    pub(crate) assertions: Vec<Assertion>,
    pub(crate) assumptions: Vec<Assumption>,
    pub(crate) assumption_sources: Vec<Option<ElaboratedTerm>>,
    pub(crate) config: SessionConfig,
    pub(crate) limits: CheckLimits,
    pub(crate) signature: LiveSignature,
}

/// The quantified assertions of a query, each with its slot, its term and its
/// lowering record, which the ground capture of the query holds without.
pub(crate) type QuantifiedAssertions = Vec<(usize, Term, Option<Arc<ElaboratedTerm>>)>;

impl SnapshotSupport {
    #[cold]
    fn capture_bit_vector(
        &mut self,
        context: &Context,
        operation: crate::term::BitVectorOperation,
    ) -> Result<(), TermError> {
        self.bit_vectors
            .entry(operation)
            .or_insert(context.bit_vector_descriptor(operation)?);
        Ok(())
    }

    fn capture_sort(&mut self, context: &Context, sort: Sort) -> Result<(), TermError> {
        if let std::collections::hash_map::Entry::Vacant(entry) = self.sorts.entry(sort) {
            let descriptor = context.sort_descriptor(sort)?.clone();
            entry.insert(CapturedSort {
                snapshot: SnapshotSort {
                    name: descriptor.name().map(str::to_owned),
                },
                descriptor,
            });
        }
        Ok(())
    }

    /// Captures a live declaration of `context`, whose index addresses the declaration slots.
    #[inline]
    fn capture_declaration(
        &mut self,
        context: &Context,
        declaration: Declaration,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TermError>> {
        let index = declaration.index();
        if self
            .declarations
            .slots
            .get(index)
            .is_some_and(|&slot| slot != 0)
        {
            return Ok(());
        }
        self.capture_new_declaration(context, declaration, index, control)
    }

    fn capture_new_declaration(
        &mut self,
        context: &Context,
        declaration: Declaration,
        index: usize,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<TermError>> {
        poll_capture(control)?;
        let view = context.declaration(declaration)?;
        self.capture_sort(context, view.result)?;
        for &sort in view.arguments {
            poll_capture(control)?;
            self.capture_sort(context, sort)?;
        }
        let table = &mut self.declarations;
        table.entries.push((
            declaration,
            SnapshotDeclaration {
                name: view.name.to_owned(),
                arguments: view.arguments.to_vec(),
                result: view.result,
            },
        ));
        table.slots[index] = table.entries.len() as u32;
        Ok(())
    }
}

fn capture_memory_stop(control: Option<&CheckControl>) -> ProducerFailure<TermError> {
    match control {
        Some(control) => ProducerFailure::Stopped(
            control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .expect_err("allocation failure stops the check"),
        ),
        None => ProducerFailure::Invalid(TermError::IdentityExhausted(
            crate::term::IdentityKind::Term,
        )),
    }
}

fn reserve_capture<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<TermError>> {
    poll_capture(control)?;
    values
        .try_reserve_exact(additional)
        .map_err(|_| capture_memory_stop(control))
}

fn poll_capture(control: Option<&CheckControl>) -> Result<(), ProducerFailure<TermError>> {
    if let Some(control) = control {
        control.poll().map_err(ProducerFailure::Stopped)?;
    }
    Ok(())
}

#[cfg(feature = "proofs")]
const COMPARISON_CHUNK_BYTES: usize = 1024;

#[cfg(feature = "proofs")]
fn same_text(left: &str, right: &str, control: &CheckControl) -> Result<bool, StopReason> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left
        .as_bytes()
        .chunks(COMPARISON_CHUNK_BYTES)
        .zip(right.as_bytes().chunks(COMPARISON_CHUNK_BYTES))
    {
        control.poll()?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(feature = "proofs")]
fn same_optional_text(
    left: Option<&str>,
    right: Option<&str>,
    control: &CheckControl,
) -> Result<bool, StopReason> {
    match (left, right) {
        (Some(left), Some(right)) => same_text(left, right, control),
        (None, None) => Ok(true),
        _ => Ok(false),
    }
}

/// Immutable captured input for one check, with owned transitive term support.
#[derive(Clone, Debug)]
pub struct QuerySnapshot {
    session: u64,
    generation: u64,
    mutation_epoch: u64,
    assertion_high_water: u64,
    bool_sort: Sort,
    assertions: Vec<Assertion>,
    assertion_sources: FxHashMap<AssertionId, usize>,
    assumptions: Box<[Assumption]>,
    assumption_sources: Vec<Option<ElaboratedTerm>>,
    config: SessionConfig,
    limits: CheckLimits,
    support: Arc<SnapshotSupport>,
    ir: Option<Arc<IrCapture>>,
    instance_operations:
        Arc<FxHashMap<crate::term::BitVectorOperation, crate::term::BitVectorDescriptor>>,
}

struct IrCapture {
    arena: Arc<RwLock<IrArena>>,
    ids: IrIdList,
    indices: IrIndices,
    assertions: Vec<(AssertionId, IrId)>,
    assumptions: Vec<(IrId, IrId)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IrInputOrigin {
    Assertion {
        id: AssertionId,
        term: Term,
        root: IrId,
    },
    Assumption {
        ordinal: usize,
        term: Term,
        root: IrId,
        atom: IrId,
        negated: bool,
    },
}

impl std::fmt::Debug for IrCapture {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("IrCapture")
            .field("terms", &self.ids.len())
            .field("assertions", &self.assertions.len())
            .field("assumptions", &self.assumptions.len())
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct QueryCaptureIdentity {
    session: u64,
    generation: u64,
    mutation_epoch: u64,
    proof_mode: ProofMode,
    support: Arc<SnapshotSupport>,
}

impl QueryCaptureIdentity {
    pub(crate) fn same_capture(&self, snapshot: &QuerySnapshot) -> bool {
        self.session == snapshot.session
            && self.generation == snapshot.generation
            && self.mutation_epoch == snapshot.mutation_epoch
            && Arc::ptr_eq(&self.support, &snapshot.support)
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn proof_mode(&self) -> ProofMode {
        self.proof_mode
    }

    pub(crate) fn same_identity(&self, other: &Self) -> bool {
        self.session == other.session
            && self.generation == other.generation
            && self.mutation_epoch == other.mutation_epoch
            && self.proof_mode == other.proof_mode
            && Arc::ptr_eq(&self.support, &other.support)
    }
    pub(crate) fn session(&self) -> u64 {
        self.session
    }
}

impl QuerySnapshot {
    pub(crate) fn scope(&self) -> &Arc<ScopeIdentity> {
        self.support.scope.as_ref().expect("captured scope lineage")
    }

    // Inlined into the engine's callers, as with no quantified caller.
    #[inline(always)]
    pub(crate) fn assertion_scope(&self, id: AssertionId) -> Option<&Arc<ScopeIdentity>> {
        let index = *self.assertion_sources.get(&id)?;
        self.scope().ancestor_at(
            self.support
                .assertion_depths
                .get(index)
                .copied()
                .unwrap_or(0),
        )
    }

    pub(crate) fn capture_identity(&self) -> QueryCaptureIdentity {
        QueryCaptureIdentity {
            session: self.session,
            generation: self.generation,
            mutation_epoch: self.mutation_epoch,
            proof_mode: self.config.proof_mode,
            support: Arc::clone(&self.support),
        }
    }
    #[cfg(test)]
    pub(crate) fn capture(context: &Context, inputs: CaptureInputs) -> Result<Self, TermError> {
        Self::capture_uncontrolled(context, inputs, None)
    }

    pub(crate) fn capture_with_ir(
        context: &Context,
        inputs: CaptureInputs,
        arena: Arc<RwLock<IrArena>>,
    ) -> Result<Self, TermError> {
        Self::capture_uncontrolled(context, inputs, Some(arena))
    }

    fn capture_uncontrolled(
        context: &Context,
        inputs: CaptureInputs,
        arena: Option<Arc<RwLock<IrArena>>>,
    ) -> Result<Self, TermError> {
        match Self::capture_inner(context, inputs, None, arena) {
            Ok(snapshot) => Ok(snapshot),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled capture cannot stop"),
        }
    }

    pub(crate) fn capture_controlled(
        context: &Context,
        inputs: CaptureInputs,
        control: &CheckControl,
        arena: Arc<RwLock<IrArena>>,
    ) -> Result<Self, ProducerFailure<TermError>> {
        Self::capture_inner(context, inputs, Some(control), Some(arena))
    }

    fn capture_inner(
        context: &Context,
        inputs: CaptureInputs,
        control: Option<&CheckControl>,
        arena: Option<Arc<RwLock<IrArena>>>,
    ) -> Result<Self, ProducerFailure<TermError>> {
        let CaptureInputs {
            scope,
            assertion_depths,
            generation,
            assertions,
            assumptions,
            assumption_sources,
            config,
            limits,
            signature,
        } = inputs;
        let assertion_high_water = assertions
            .iter()
            .map(|assertion| assertion.id.index() + 1)
            .max()
            .unwrap_or(0);
        let mut support = SnapshotSupport::default();
        let count = context.storage_stats().live_declarations;
        reserve_capture(&mut support.declarations.slots, count, control)?;
        support.declarations.slots.resize(count, 0);
        let arena = if config.logic.is_bit_vector() {
            None
        } else {
            arena
        };
        let mut arena_guard = arena
            .as_ref()
            .map(|arena| arena.write().expect("IR arena lock poisoned"));
        let mut terms =
            TermCapture::new(context, &mut support, control, arena_guard.as_deref_mut())?;
        let order = terms.reserve_roots(
            assertions.iter().map(|assertion| assertion.term).chain(
                assumptions
                    .iter()
                    .flat_map(|assumption| [assumption.term, assumption.atom]),
            ),
        )?;
        terms.emit_roots(&mut support, order)?;
        let mut sources = Vec::new();
        for assertion in &assertions {
            poll_capture(control)?;
            let node = terms.root(&mut support, assertion.term)?;
            terms.table.assertions.push(node);
            if let Some(source) = assertion.source() {
                sources.push(source);
            }
        }
        for assumption in &assumptions {
            poll_capture(control)?;
            let term = terms.root(&mut support, assumption.term)?;
            let atom = terms.root(&mut support, assumption.atom)?;
            terms.table.assumptions.push((term, atom));
        }
        terms.table.query_len = terms.table.nodes.len();
        for source in assumption_sources.iter().flatten() {
            poll_capture(control)?;
            sources.push(source);
        }
        for source in &sources {
            poll_capture(control)?;
            source
                .support_terms()
                .try_for_each(|term| terms.source_term(&mut support, term))?;
            for resolved in &source.declarations {
                support.capture_declaration(context, resolved.declaration, control)?;
            }
            for expansion in &source.expansions {
                poll_capture(control)?;
                let definition = &expansion.definition;
                if support.source_definitions.contains_key(&definition.id) {
                    continue;
                }
                support.capture_sort(context, definition.result)?;
                for parameter in &definition.parameters {
                    poll_capture(control)?;
                    support.capture_sort(context, parameter.sort)?;
                }
                for node in &definition.template.nodes {
                    poll_capture(control)?;
                    support.capture_sort(context, node.sort)?;
                    if let TemplateOperator::Declaration(declaration) = node.operator {
                        support.capture_declaration(context, declaration, control)?;
                    }
                }
                support
                    .source_definitions
                    .insert(definition.id, Arc::clone(definition));
            }
        }
        let TermCapture { mut table, ir, .. } = terms;
        table.nodes = table.nodes.into_boxed_slice().into_vec();
        let ir = ir.map(|mut ir| {
            ir.ids.shrink();
            let assertions = assertions
                .iter()
                .zip(table.assertion_nodes())
                .map(|(assertion, &index)| (assertion.id, ir.ids.get(index as usize)))
                .collect();
            let assumptions = table
                .assumption_nodes()
                .iter()
                .map(|&(term, atom)| (ir.ids.get(term as usize), ir.ids.get(atom as usize)))
                .collect();
            (ir.ids, ir.indices, assertions, assumptions)
        });
        drop(arena_guard);
        let ir = ir.map(|(ids, indices, assertions, assumptions)| {
            Arc::new(IrCapture {
                arena: arena.expect("IR capture arena"),
                ids,
                indices,
                assertions,
                assumptions,
            })
        });
        support.terms = Arc::new(table);
        poll_capture(control)?;
        for &sort in &signature.sorts {
            poll_capture(control)?;
            support.capture_sort(context, sort)?;
        }
        for &declaration in &signature.declarations {
            poll_capture(control)?;
            support.capture_declaration(context, declaration, control)?;
        }
        for definition in &signature.definitions {
            poll_capture(control)?;
            if config.logic.is_bit_vector() {
                for node in &definition.template.nodes {
                    poll_capture(control)?;
                    support.capture_sort(context, node.sort)?;
                    if let TemplateOperator::Core(Operator::BitVector(operation)) = node.operator {
                        support
                            .bit_vectors
                            .entry(operation)
                            .or_insert(context.bit_vector_descriptor(operation)?);
                    }
                }
            }
            support.capture_sort(context, definition.result)?;
            for parameter in &definition.parameters {
                poll_capture(control)?;
                support.capture_sort(context, parameter.sort)?;
            }
        }
        for captured in &signature.arrays {
            poll_capture(control)?;
            support.capture_sort(context, captured.roles.index)?;
            support.capture_sort(context, captured.roles.element)?;
        }
        poll_capture(control)?;
        support.signature = signature;
        support.scope =
            Some(scope.unwrap_or_else(|| ScopeIdentity::new(context.identity(), 0, None)));
        support.assertion_depths = assertion_depths;
        let mut assertion_sources = FxHashMap::default();
        for (index, assertion) in assertions.iter().enumerate() {
            poll_capture(control)?;
            assertion_sources.insert(assertion.id, index);
        }
        poll_capture(control)?;
        Ok(Self {
            session: context.identity(),
            generation,
            mutation_epoch: 0,
            assertion_high_water,
            bool_sort: context.bool_sort(),
            assertions,
            assertion_sources,
            assumptions: assumptions.into_boxed_slice(),
            assumption_sources,
            config,
            limits,
            support: Arc::new(support),
            ir,
            instance_operations: Arc::new(FxHashMap::default()),
        })
    }

    /// Gives the captured assertions back the terms and lowering records of
    /// `quantified`, which the ground capture held without.
    #[cold]
    #[inline(never)]
    pub(crate) fn restore_quantified_assertions(&mut self, quantified: &QuantifiedAssertions) {
        for (slot, term, source) in quantified {
            self.assertions[*slot].term = *term;
            self.assertions[*slot].source.clone_from(source);
        }
    }

    pub(crate) fn ir_id(&self, term: Term) -> Option<IrId> {
        let capture = self.ir.as_ref()?;
        let index = self.support.terms.find(term)?;
        capture.ids.get_at(index as usize)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ir_term(&self, id: IrId) -> Option<Term> {
        let capture = self.ir.as_ref()?;
        let index = capture.indices.find(&capture.ids, id)?;
        Some(self.term_table().node(index).term)
    }

    pub(crate) fn ir_query_ids(&self) -> Option<IrIdPrefix<'_>> {
        Some(self.ir.as_ref()?.ids.prefix(self.term_table().query_len()))
    }

    pub(crate) fn ir_query_index(&self, id: IrId) -> Option<u32> {
        let capture = self.ir.as_ref()?;
        capture
            .indices
            .find(&capture.ids, id)
            .filter(|&index| (index as usize) < self.term_table().query_len())
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn ir_assertions(&self) -> Option<&[(AssertionId, IrId)]> {
        Some(&self.ir.as_ref()?.assertions)
    }

    pub(crate) fn ir_assumptions(&self) -> Option<&[(IrId, IrId)]> {
        Some(&self.ir.as_ref()?.assumptions)
    }

    pub(crate) fn ir_input_origins(&self) -> Option<impl Iterator<Item = IrInputOrigin> + '_> {
        let capture = self.ir.as_ref()?;
        let assertions =
            self.assertions
                .iter()
                .zip(&capture.assertions)
                .map(|(assertion, &(id, root))| {
                    debug_assert_eq!(assertion.id, id);
                    IrInputOrigin::Assertion {
                        id,
                        term: assertion.term,
                        root,
                    }
                });
        let assumptions = self
            .assumptions
            .iter()
            .zip(&capture.assumptions)
            .enumerate()
            .map(
                |(ordinal, (assumption, &(root, atom)))| IrInputOrigin::Assumption {
                    ordinal,
                    term: assumption.term,
                    root,
                    atom,
                    negated: assumption.negated,
                },
            );
        Some(assertions.chain(assumptions))
    }

    pub(crate) fn ir_arena(&self) -> Option<&Arc<RwLock<IrArena>>> {
        Some(&self.ir.as_ref()?.arena)
    }

    pub(crate) fn owner(&self) -> u64 {
        self.session
    }

    pub(crate) fn bool_sort(&self) -> Sort {
        self.bool_sort
    }

    /// Returns the captured mutation epoch.
    pub fn mutation_epoch(&self) -> u64 {
        self.mutation_epoch
    }

    pub(crate) fn with_mutation_epoch(mut self, epoch: u64) -> Self {
        self.mutation_epoch = epoch;
        self
    }

    pub(crate) fn with_assertion_high_water(mut self, high_water: u64) -> Self {
        self.assertion_high_water = high_water;
        self
    }

    pub(crate) fn assertion_high_water(&self) -> u64 {
        self.assertion_high_water
    }

    pub(crate) fn contains_assertion(&self, id: AssertionId) -> bool {
        self.assertion_sources.contains_key(&id)
    }

    pub(crate) fn same_capture(&self, other: &Self) -> bool {
        self.session == other.session
            && self.generation == other.generation
            && self.mutation_epoch == other.mutation_epoch
            && Arc::ptr_eq(&self.support, &other.support)
    }

    #[cfg(all(test, feature = "proofs"))]
    pub(crate) fn replace_assertion_term_for_test(&mut self, term: Term) {
        self.assertions[0].term = term;
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn same_live_signature(&self, other: &Self) -> bool {
        self.session == other.session
            && self.support.signature.sorts == other.support.signature.sorts
            && self.support.signature.declarations == other.support.signature.declarations
            && self
                .support
                .signature
                .definitions
                .iter()
                .map(|definition| definition.id)
                .eq(other
                    .support
                    .signature
                    .definitions
                    .iter()
                    .map(|definition| definition.id))
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn compatible_retained_environment(
        &self,
        next: &Self,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        control.poll()?;
        if self.session != next.session
            || self.generation >= next.generation
            || self.mutation_epoch != next.mutation_epoch
            || self.config != next.config
            || self.bool_sort != next.bool_sort
            || self.support.signature.sorts.len() != next.support.signature.sorts.len()
            || self.support.signature.declarations.len()
                != next.support.signature.declarations.len()
            || self.support.signature.definitions.len() != next.support.signature.definitions.len()
            || self.assertions.len() != next.assertions.len()
        {
            return Ok(false);
        }
        for (&old, &new) in self
            .support
            .signature
            .sorts
            .iter()
            .zip(&next.support.signature.sorts)
        {
            control.poll()?;
            if old != new || !self.same_sort_support(next, old, control)? {
                return Ok(false);
            }
        }
        for (&old, &new) in self
            .support
            .signature
            .declarations
            .iter()
            .zip(&next.support.signature.declarations)
        {
            control.poll()?;
            if old != new || !self.same_declaration_support(next, old, control)? {
                return Ok(false);
            }
        }
        for (old, new) in self.live_definitions().zip(next.live_definitions()) {
            control.poll()?;
            if !same_definition_controlled(old, new, control)? {
                return Ok(false);
            }
        }
        for (old, new) in self.assertions.iter().zip(&next.assertions) {
            control.poll()?;
            if old.id != new.id
                || old.term != new.term
                || !same_optional_text(
                    old.original_name.as_deref(),
                    new.original_name.as_deref(),
                    control,
                )?
            {
                return Ok(false);
            }
            match (old.source(), new.source()) {
                (Some(old_source), Some(new_source)) => {
                    if !old_source.same_record_controlled(new_source, control)?
                        || !old_source.authentic_for_snapshot_controlled(
                            self.session,
                            self.generation,
                            control,
                        )?
                        || !new_source.authentic_for_snapshot_controlled(
                            next.session,
                            next.generation,
                            control,
                        )?
                    {
                        return Ok(false);
                    }
                    for expansion in &old_source.expansions {
                        control.poll()?;
                        let id = expansion.definition.id;
                        let (Some(old_definition), Some(new_definition)) =
                            (self.source_definition(id), next.source_definition(id))
                        else {
                            return Ok(false);
                        };
                        if !same_definition_controlled(old_definition, new_definition, control)? {
                            return Ok(false);
                        }
                    }
                }
                (None, None) => {}
                _ => return Ok(false),
            }
        }
        let mut remaining = Vec::with_capacity(self.assumptions.len());
        for index in 0..self.assumptions.len() {
            control.poll()?;
            remaining.push(index);
        }
        for assumption in &next.assumptions {
            control.poll()?;
            let mut matched = None;
            for (position, &old) in remaining.iter().enumerate() {
                control.poll()?;
                if self.assumptions[old] == *assumption {
                    matched = Some(position);
                    break;
                }
            }
            let Some(position) = matched else {
                return Ok(false);
            };
            remaining.remove(position);
        }
        Ok(true)
    }

    #[cfg(feature = "proofs")]
    fn same_sort_support(
        &self,
        next: &Self,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        control.poll()?;
        let (Some(old), Some(new)) = (self.support.sorts.get(&sort), next.support.sorts.get(&sort))
        else {
            return Ok(false);
        };
        if !same_optional_text(
            old.snapshot.name.as_deref(),
            new.snapshot.name.as_deref(),
            control,
        )? {
            return Ok(false);
        }
        match (&old.descriptor, &new.descriptor) {
            (SortDescriptor::Boolean, SortDescriptor::Boolean) => Ok(true),
            (SortDescriptor::Uninterpreted(old), SortDescriptor::Uninterpreted(new)) => {
                same_text(old, new, control)
            }
            _ => Ok(false),
        }
    }

    #[cfg(feature = "proofs")]
    fn same_declaration_support(
        &self,
        next: &Self,
        declaration: Declaration,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        control.poll()?;
        let (Some(old), Some(new)) = (self.declaration(declaration), next.declaration(declaration))
        else {
            return Ok(false);
        };
        if old.result != new.result
            || old.arguments.len() != new.arguments.len()
            || !same_text(&old.name, &new.name, control)?
            || !self.same_sort_support(next, old.result, control)?
        {
            return Ok(false);
        }
        for (&old, &new) in old.arguments.iter().zip(&new.arguments) {
            control.poll()?;
            if old != new || !self.same_sort_support(next, old, control)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn same_retained_term_support(
        &self,
        next: &Self,
        root: Term,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        let mut pending = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(term) = pending.pop() {
            control.poll()?;
            if !seen.insert(term) {
                continue;
            }
            let (Some(old), Some(new)) = (self.term(term), next.term(term)) else {
                return Ok(false);
            };
            if old.operator != new.operator
                || old.sort != new.sort
                || old.arguments.len() != new.arguments.len()
                || !self.same_sort_support(next, old.sort, control)?
            {
                return Ok(false);
            }
            for (&old, &new) in old.arguments.iter().zip(&new.arguments) {
                control.poll()?;
                if old != new {
                    return Ok(false);
                }
            }
            if let Operator::Apply(declaration) = old.operator {
                if !self.same_declaration_support(next, declaration, control)? {
                    return Ok(false);
                }
            }
            for &argument in &old.arguments {
                control.poll()?;
                pending.push(argument);
            }
        }
        Ok(true)
    }

    /// Returns the generation of the checked session state.
    pub fn generation(&self) -> u64 {
        self.generation
    }

    /// Returns original assertions in submission order.
    pub fn assertions(&self) -> &[Assertion] {
        &self.assertions
    }

    /// Returns a textual assertion's owned lowering record by identity.
    pub fn assertion_source(&self, id: AssertionId) -> Option<&ElaboratedTerm> {
        self.assertion_sources
            .get(&id)
            .and_then(|&index| self.assertions[index].source())
    }

    /// Returns temporary assumptions in caller order, including repeats.
    pub fn assumptions(&self) -> &[Assumption] {
        &self.assumptions
    }

    /// Returns a textual assumption's owned lowering record by input ordinal.
    pub fn assumption_source(&self, ordinal: usize) -> Option<&ElaboratedTerm> {
        self.assumption_sources.get(ordinal)?.as_ref()
    }

    /// Returns the session configuration captured for this check.
    pub fn config(&self) -> SessionConfig {
        self.config
    }

    pub(crate) fn has_bit_vector_operations(&self) -> bool {
        !self.support.bit_vectors.is_empty() || !self.instance_operations.is_empty()
    }

    /// Returns timeout and cancellation configuration captured for this check.
    pub fn limits(&self) -> &CheckLimits {
        &self.limits
    }

    /// The width of `sort` when it is a captured bit-vector sort; `None` otherwise.
    pub fn bit_vector_width(&self, sort: Sort) -> Option<u32> {
        match &self.support.sorts.get(&sort)?.descriptor {
            SortDescriptor::BitVector(width) => Some(width.get()),
            _ => None,
        }
    }

    /// Returns exact metadata captured for a bit-vector operation.
    pub fn bit_vector_descriptor(
        &self,
        operation: crate::term::BitVectorOperation,
    ) -> Option<&crate::term::BitVectorDescriptor> {
        self.support
            .bit_vectors
            .get(&operation)
            .or_else(|| self.instance_operations.get(&operation))
    }

    /// Returns a captured sort.
    pub fn sort(&self, sort: Sort) -> Option<&SnapshotSort> {
        self.support
            .sorts
            .get(&sort)
            .map(|captured| &captured.snapshot)
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn sort_alias(&self, name: &str) -> Option<Sort> {
        self.support.signature.sort_aliases.get(name).copied()
    }

    pub(crate) fn sort_descriptor(&self, sort: Sort) -> Option<&SortDescriptor> {
        self.support
            .sorts
            .get(&sort)
            .map(|captured| &captured.descriptor)
    }

    /// Returns a captured declaration, including one retired by a later reset.
    pub fn declaration(&self, declaration: Declaration) -> Option<&SnapshotDeclaration> {
        self.declaration_entry(declaration)
            .map(|(_, captured)| captured)
    }

    /// A captured declaration with its dense index among this snapshot's declarations.
    pub(crate) fn declaration_entry(
        &self,
        declaration: Declaration,
    ) -> Option<(u32, &SnapshotDeclaration)> {
        let declarations = &self.support.declarations;
        let id = declarations.find(declaration)?;
        Some((id, &declarations.entries[id as usize].1))
    }

    /// Iterates live user sorts in scope and declaration order.
    pub fn live_sorts(&self) -> impl ExactSizeIterator<Item = (Sort, &SnapshotSort)> {
        self.support.signature.sorts.iter().copied().map(|sort| {
            (
                sort,
                &self
                    .support
                    .sorts
                    .get(&sort)
                    .expect("captured live sort")
                    .snapshot,
            )
        })
    }

    /// Iterates live user declarations in scope and declaration order.
    pub fn live_declarations(
        &self,
    ) -> impl ExactSizeIterator<Item = (Declaration, &SnapshotDeclaration)> {
        self.support
            .signature
            .declarations
            .iter()
            .copied()
            .map(|declaration| {
                (
                    declaration,
                    self.declaration(declaration)
                        .expect("captured live declaration"),
                )
            })
    }

    /// Iterates live user definitions in scope and definition order.
    pub fn live_definitions(&self) -> impl ExactSizeIterator<Item = &Definition> {
        self.support.signature.definitions.iter().map(Arc::as_ref)
    }

    /// Returns a captured live definition by identity.
    pub fn definition(&self, id: DefinitionId) -> Option<&Definition> {
        self.live_definitions()
            .find(|definition| definition.id == id)
    }

    /// Returns a definition used by retained source, including after scope retirement.
    pub fn source_definition(&self, id: DefinitionId) -> Option<&Definition> {
        self.support.source_definitions.get(&id).map(Arc::as_ref)
    }

    /// Returns a captured term, including one retired by a later reset.
    pub fn term(&self, term: Term) -> Option<&SnapshotTerm> {
        let id = self.support.terms.find(term)?;
        Some(self.support.terms.owned(id))
    }

    /// Tests captured identity without constructing the owned term cache.
    pub(crate) fn contains_term(&self, term: Term) -> bool {
        self.term_table().find(term).is_some()
    }

    /// The captured terms in post-order, led by those the assertions and assumptions reach.
    pub(crate) fn term_table(&self) -> &Arc<TermTable> {
        &self.support.terms
    }

    pub(crate) fn captured_arrays(&self) -> &[crate::engine::bv_query::CapturedArray] {
        &self.support.signature.arrays
    }
}

#[cfg(test)]
mod ir_indices_tests {
    use super::*;
    use crate::check_control::StopReason;

    fn capture_inputs(root: Term) -> CaptureInputs {
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumptions: vec![Assumption {
                term: root,
                atom: root,
                negated: false,
            }],
            assumption_sources: vec![None],
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature: LiveSignature::default(),
        }
    }

    #[test]
    fn ir_capture_preserves_descriptors_and_child_mapping() {
        use crate::engine::ir::IrKind;

        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let p = context.declare("p", &[], boolean).unwrap();
        let q = context.declare("q", &[], boolean).unwrap();
        let x = context.declare("x", &[], sort).unwrap();
        let f = context.declare("f", &[sort], sort).unwrap();
        let p = context.apply(p, &[]).unwrap();
        let q = context.apply(q, &[]).unwrap();
        let x = context.apply(x, &[]).unwrap();
        let fx = context.apply(f, &[x]).unwrap();
        let truth = context.bool_const(true).unwrap();
        let falsity = context.bool_const(false).unwrap();
        let choice = context.ite(p, fx, x).unwrap();
        let roots = [
            truth,
            falsity,
            context.not(p).unwrap(),
            context.and(&[p, q]).unwrap(),
            context.or(&[p, q]).unwrap(),
            context.implies(p, q).unwrap(),
            context.xor(p, q).unwrap(),
            context.equal(p, q).unwrap(),
            context.distinct(&[p, q]).unwrap(),
            context.ite(p, q, truth).unwrap(),
            context.equal(choice, x).unwrap(),
            context.distinct(&[x, fx]).unwrap(),
        ];
        let root = context.and(&roots).unwrap();
        let arena = Arc::new(RwLock::new(IrArena::try_new(boolean).unwrap()));
        let first =
            QuerySnapshot::capture_with_ir(&context, capture_inputs(root), Arc::clone(&arena))
                .unwrap();
        let second =
            QuerySnapshot::capture_with_ir(&context, capture_inputs(root), Arc::clone(&arena))
                .unwrap();
        assert_eq!(first.ir_query_ids(), second.ir_query_ids());
        let arena = arena.read().unwrap();
        for id in 0..first.term_table().query_len() as u32 {
            let term = first.term_table().node(id).term;
            let source = context.term(term).unwrap();
            let captured = arena.view(first.ir_id(term).unwrap()).unwrap();
            assert_eq!(captured.kind, IrKind::Ground(source.operator));
            assert_eq!(captured.sort, source.sort);
            assert_eq!(
                captured
                    .arguments()
                    .map(|child| first.ir_term(child).unwrap())
                    .collect::<Vec<_>>(),
                source.arguments().collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn ir_capture_reserves_arena_storage_exactly() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let xdecl = context.declare("x", &[], boolean).unwrap();
        let x = context.apply(xdecl, &[]).unwrap();
        let leaves = (0..64)
            .map(|i| {
                let f = context
                    .declare(format!("f{i}"), &[boolean], boolean)
                    .unwrap();
                context.apply(f, &[x]).unwrap()
            })
            .collect::<Vec<_>>();
        let root = context.and(&leaves).unwrap();
        let arena = Arc::new(RwLock::new(IrArena::try_new(boolean).unwrap()));
        let snapshot =
            QuerySnapshot::capture_with_ir(&context, capture_inputs(root), Arc::clone(&arena))
                .unwrap();
        let table = snapshot.term_table();
        let nodes = table.query_len();
        let arguments = (0..nodes as u32)
            .map(|id| {
                context
                    .term(table.node(id).term)
                    .unwrap()
                    .argument_indices()
                    .len()
            })
            .sum::<usize>();
        assert!(!nodes.is_power_of_two());
        let arena = arena.read().unwrap();
        assert_eq!(arena.len(), nodes);
        assert_eq!(arena.nodes_capacity(), nodes);
        assert_eq!(arena.arguments_capacity(), arguments);
    }

    #[test]
    fn deep_scope_lineage_drops_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(|| {
                let mut scope = ScopeIdentity::new(1, 0, None);
                for id in 1..20_000 {
                    scope = ScopeIdentity::new(1, id, Some(scope));
                }
                assert_eq!(scope.depth, 19_999);
                drop(scope);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn retained_capture_capacity_tracks_captured_terms_not_live_context() {
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let mut tail = truth;
        for _ in 0..50_000 {
            tail = context.not(tail).unwrap();
        }
        assert_eq!(context.storage_stats().live_terms, 50_001);
        let arena = Arc::new(RwLock::new(IrArena::try_new(context.bool_sort()).unwrap()));
        let snapshot =
            QuerySnapshot::capture_with_ir(&context, capture_inputs(truth), Arc::clone(&arena))
                .unwrap();
        assert_eq!(snapshot.support.terms.nodes.len(), 1);
        assert_eq!(snapshot.support.terms.nodes.capacity(), 1);
        assert_eq!(snapshot.ir.as_ref().unwrap().ids.capacity(), 1);

        let late_leaf = context.bool_const(false).unwrap();
        let late_snapshot =
            QuerySnapshot::capture_with_ir(&context, capture_inputs(late_leaf), arena).unwrap();
        assert_eq!(late_snapshot.support.terms.nodes.len(), 1);
        assert_eq!(late_snapshot.support.terms.nodes.capacity(), 1);
        assert_eq!(late_snapshot.ir.as_ref().unwrap().ids.capacity(), 1);
        assert!(snapshot.term(truth).is_some());
        assert!(snapshot.term(tail).is_none());
    }

    #[test]
    fn full_capture_reserves_once_without_node_or_id_growth() {
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let mut tail = truth;
        for _ in 0..1_000 {
            tail = context.not(tail).unwrap();
        }
        let falsity = context.bool_const(false).unwrap();
        let right = context.not(falsity).unwrap();
        let tail = context.and(&[tail, right, truth, tail]).unwrap();
        let count = context.storage_stats().live_terms;
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let mut support = SnapshotSupport::default();
        let mut capture = TermCapture::new(&context, &mut support, None, Some(&mut arena)).unwrap();
        assert_eq!(capture.table.nodes.capacity(), 0);
        assert_eq!(capture.ir.as_ref().unwrap().ids.capacity(), 0);
        let order = capture.reserve_roots([tail, tail].into_iter()).unwrap();
        let node_buffer = capture.table.nodes.as_ptr();
        let id_buffer = capture.ir.as_ref().unwrap().ids.as_ptr();
        assert_eq!(capture.table.nodes.capacity(), count);
        assert_eq!(capture.ir.as_ref().unwrap().ids.capacity(), count);
        capture.emit_roots(&mut support, order).unwrap();
        assert_eq!(capture.table.find(tail), Some(count as u32 - 1));
        assert_eq!(capture.table.nodes.len(), count);
        assert_eq!(capture.table.nodes.capacity(), count);
        assert_eq!(capture.table.nodes.as_ptr(), node_buffer);
        for id in 0..count as u32 {
            assert!(capture.table.args(id).iter().all(|&child| child < id));
        }
        let ir = capture.ir.as_ref().unwrap();
        assert_eq!(ir.ids.len(), count);
        assert_eq!(ir.ids.capacity(), count);
        assert_eq!(ir.ids.as_ptr(), id_buffer);
        drop(capture);
        let snapshot = QuerySnapshot::capture_with_ir(
            &context,
            capture_inputs(tail),
            Arc::new(RwLock::new(arena)),
        )
        .unwrap();
        assert_eq!(snapshot.support.terms.nodes.capacity(), count);
        assert_eq!(snapshot.ir.as_ref().unwrap().ids.capacity(), count);
    }

    #[test]
    fn stopped_capture_releases_reservation_and_can_retry() {
        use std::cell::Cell;
        use std::rc::Rc;

        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let mut tail = truth;
        for _ in 0..1_000 {
            tail = context.not(tail).unwrap();
        }
        let arena = Arc::new(RwLock::new(IrArena::try_new(context.bool_sort()).unwrap()));
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert!(matches!(
            QuerySnapshot::capture_controlled(
                &context,
                capture_inputs(tail),
                &cancelled,
                Arc::clone(&arena),
            ),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert_eq!(Arc::strong_count(&arena), 1);
        assert_eq!(arena.read().unwrap().len(), 0);

        let calls = Rc::new(Cell::new(0));
        let stop_after = context.storage_stats().live_terms * 2 + 20;
        let interrupted = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= stop_after {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            QuerySnapshot::capture_controlled(
                &context,
                capture_inputs(tail),
                &interrupted,
                Arc::clone(&arena),
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(Arc::strong_count(&arena), 1);
        let partial_len = arena.read().unwrap().len();
        assert!(partial_len > 0 && partial_len < context.storage_stats().live_terms);
        let retry = QuerySnapshot::capture_with_ir(&context, capture_inputs(truth), arena).unwrap();
        assert_eq!(retry.support.terms.nodes.capacity(), 1);
        let ids = &retry.ir.as_ref().unwrap().ids;
        assert_eq!(ids.capacity(), 1);
        assert_eq!(retry.ir_term(ids.get(0)), Some(truth));
    }

    #[test]
    fn reverse_ir_indices_preserve_sparse_order_and_foreign_epochs() {
        let context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let truth = arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let falsity = arena
            .intern_ground(Operator::BoolConst(false), boolean, &[])
            .unwrap();
        let not_truth = arena
            .intern_ground(Operator::Not, boolean, &[truth])
            .unwrap();
        let not_falsity = arena
            .intern_ground(Operator::Not, boolean, &[falsity])
            .unwrap();
        let alien = IrArena::try_new(boolean)
            .unwrap()
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        for sequence in [
            vec![truth, falsity, not_truth, not_falsity],
            vec![not_truth, not_falsity],
            vec![truth, not_truth],
            vec![not_truth, truth, not_falsity],
        ] {
            let mut indices = IrIndices::Consecutive;
            let mut ids = IrIdList::with_epoch(arena.epoch());
            assert_eq!(indices.find(&ids, truth), None);
            for (index, &id) in sequence.iter().enumerate() {
                assert_eq!(indices.insert(&ids, id, index as u32), None);
                ids.push(id);
            }
            for (index, &id) in sequence.iter().enumerate() {
                assert_eq!(indices.find(&ids, id), Some(index as u32));
            }
            for id in [truth, falsity, not_truth, not_falsity] {
                if !sequence.contains(&id) {
                    assert_eq!(indices.find(&ids, id), None);
                }
            }
            assert_eq!(indices.find(&ids, alien), None);
        }
    }

    #[test]
    fn reverse_ir_indices_report_duplicate_admission() {
        let context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let id = arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let mut ids = IrIdList::with_epoch(arena.epoch());
        let mut indices = IrIndices::Consecutive;
        assert_eq!(indices.insert(&ids, id, 0), None);
        ids.push(id);
        assert_eq!(indices.insert(&ids, id, 1), Some(0));
        ids.push(id);
        assert_eq!(indices.find(&ids, id), Some(1));
    }

    #[test]
    fn find_requires_the_captured_context_generation_and_incarnation() {
        let mut session = crate::session::Session::new();
        let term = session.bool_const(true).unwrap();
        session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let table = snapshot.term_table();
        let id = table.find(term).expect("the asserted term is captured");
        let (context, generation, incarnation, index) = term.identity_key();
        assert_eq!(
            table.find(Term::from_identity_key((
                context,
                generation,
                incarnation,
                index
            ))),
            Some(id)
        );
        for other in [
            (context + 1, generation, incarnation, index),
            (context, generation + 1, incarnation, index),
            (context, generation, incarnation + 1, index),
        ] {
            assert_eq!(table.find(Term::from_identity_key(other)), None);
        }
    }
    #[test]
    fn captured_term_presence_does_not_materialize_owned_terms() {
        let mut context = Context::new();
        let leaf = context.bool_const(true).unwrap();
        let root = context.not(leaf).unwrap();
        let absent = context.bool_const(false).unwrap();
        let snapshot = QuerySnapshot::capture(&context, capture_inputs(root)).unwrap();
        let mut foreign = Context::new();
        let foreign = foreign.bool_const(true).unwrap();
        let allocations = crate::engine::sat::tests::measured_allocations(|| {
            assert!(snapshot.contains_term(root));
            assert!(snapshot.contains_term(leaf));
            assert!(!snapshot.contains_term(absent));
            assert!(!snapshot.contains_term(foreign));
        });
        assert_eq!(allocations, 0);
    }

    #[test]
    fn capture_allocation_failure_stops_and_can_retry() {
        use crate::check_control::ResourceKind;
        use crate::check_control::StopReason;

        let mut context = Context::new();
        let boolean = context.bool_sort();
        let leaves = (0..128)
            .map(|i| {
                let declaration = context.declare(format!("p{i}"), &[], boolean).unwrap();
                context.apply(declaration, &[]).unwrap()
            })
            .collect::<Vec<_>>();
        let root = context.and(&leaves).unwrap();
        let arena = Arc::new(RwLock::new(IrArena::try_new(boolean).unwrap()));
        let inputs = capture_inputs(root);
        let control = CheckControl::new(&CheckLimits::default());
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            QuerySnapshot::capture_controlled(&context, inputs, &control, Arc::clone(&arena))
        });
        assert!(matches!(
            result,
            Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Memory
            )))
        ));
        assert!(matches!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        ));
        let inputs = capture_inputs(root);
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            QuerySnapshot::capture_with_ir(&context, inputs, Arc::clone(&arena))
        });
        assert!(matches!(
            result,
            Err(TermError::IdentityExhausted(
                crate::term::IdentityKind::Term
            ))
        ));
        let fresh = CheckControl::new(&CheckLimits::default());
        assert!(
            QuerySnapshot::capture_controlled(&context, capture_inputs(root), &fresh, arena)
                .is_ok()
        );
    }

    #[test]
    #[should_panic(expected = "engine query has an IR arena")]
    fn only_a_bit_vector_capture_parks_no_check_remains() {
        let mut context = Context::new();
        let root = context.bool_const(true).unwrap();
        let snapshot = QuerySnapshot::capture(&context, capture_inputs(root)).unwrap();
        assert!(snapshot.ir_arena().is_none());
        crate::engine::sat::Solver::new(crate::engine::theory::NoTheory)
            .park_check_remains(&snapshot);
    }
}

#[cfg(all(test, feature = "proofs"))]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;

    use super::*;
    use crate::definition::define_fun;
    use crate::elaboration::elaborate;
    use crate::reader::{ReadOutcome, SExpr, SExprReader};
    use crate::session::Session;

    fn form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("retained-support.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected source form");
        };
        form
    }

    #[test]
    fn source_only_capture_growth_is_trimmed_before_retention() {
        let mut session = Session::new();
        let source = elaborate(&mut session, form("(let ((unused false)) true)")).unwrap();
        session.assert_elaborated(source, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let terms = &snapshot.support.terms;
        assert_eq!(terms.query_len(), 1);
        assert_eq!(terms.nodes.len(), 2);
        assert_eq!(terms.nodes.capacity(), 2);
        let ids = &snapshot.ir.as_ref().unwrap().ids;
        assert_eq!(ids.len(), 2);
        assert_eq!(ids.capacity(), 2);
        assert_eq!(snapshot.ir_query_index(ids.get(1)), None);
    }

    #[test]
    fn retained_support_checks_term_declaration_and_definition_meaning() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let declaration = session.declare("p", &[], boolean).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let extra_declaration = session.declare("extra", &[], boolean).unwrap();
        let extra = session.apply(extra_declaration, &[]).unwrap();
        session.assert(p, None).unwrap();
        define_fun(
            &mut session,
            form("(define-fun identity ((x Bool)) Bool x)"),
        )
        .unwrap();
        let old = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());

        let extended = session
            .prepare_query(&[extra], CheckLimits::default())
            .unwrap();
        assert!(old.term(extra).is_none());
        assert!(extended.term(extra).is_some());
        assert!(old
            .same_retained_term_support(&extended, p, &control)
            .unwrap());

        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(old
            .compatible_retained_environment(&next, &control)
            .unwrap());
        assert!(old.same_retained_term_support(&next, p, &control).unwrap());
        let calls = Rc::new(Cell::new(0));
        let counting = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        assert!(old
            .compatible_retained_environment(&next, &counting)
            .unwrap());
        let stop_at = calls.get() / 2;
        assert!(stop_at > 1);
        let stopped_calls = Rc::new(Cell::new(0));
        let stopped = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&stopped_calls);
                move || {
                    let count = calls.get() + 1;
                    calls.set(count);
                    if count >= stop_at {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            old.compatible_retained_environment(&next, &stopped),
            Err(StopReason::TimedOut)
        );
        assert!(stopped_calls.get() >= stop_at);

        let mut changed_term = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let terms =
            Arc::get_mut(&mut Arc::get_mut(&mut changed_term.support).unwrap().terms).unwrap();
        let id = terms.find(p).unwrap();
        terms.nodes[id as usize].operator = Operator::BoolConst(true).key();
        assert!(!old
            .same_retained_term_support(&changed_term, p, &control)
            .unwrap());

        let mut changed_declaration = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let declarations = &mut Arc::get_mut(&mut changed_declaration.support)
            .unwrap()
            .declarations;
        let id = declarations.find(declaration).unwrap();
        declarations.entries[id as usize].1.name.push('x');
        assert!(!old
            .same_retained_term_support(&changed_declaration, p, &control)
            .unwrap());

        let mut changed_sort = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::get_mut(&mut changed_sort.support)
            .unwrap()
            .sorts
            .get_mut(&boolean)
            .unwrap()
            .descriptor = SortDescriptor::Uninterpreted(String::from("Bool"));
        assert!(!old
            .same_retained_term_support(&changed_sort, p, &control)
            .unwrap());

        let mut changed_definition = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::make_mut(
            &mut Arc::get_mut(&mut changed_definition.support)
                .unwrap()
                .signature
                .definitions[0],
        )
        .name
        .push('x');
        assert!(!old
            .compatible_retained_environment(&changed_definition, &control)
            .unwrap());
    }

    #[test]
    fn retained_environment_rejects_changed_original_source_and_definition_support() {
        let mut session = Session::new();
        let definition = define_fun(
            &mut session,
            form("(define-fun identity ((x Bool)) Bool x)"),
        )
        .unwrap();
        let source = elaborate(&mut session, form("(identity true)")).unwrap();
        session.assert_elaborated(source, None).unwrap();
        let old = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());

        let mut changed_source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::make_mut(changed_source.assertions[0].source.as_mut().unwrap()).original =
            form("true");
        assert!(!old
            .compatible_retained_environment(&changed_source, &control)
            .unwrap());

        let mut changed_definition = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::make_mut(
            Arc::get_mut(&mut changed_definition.support)
                .unwrap()
                .source_definitions
                .get_mut(&definition)
                .unwrap(),
        )
        .name
        .push('x');
        assert!(!old
            .compatible_retained_environment(&changed_definition, &control)
            .unwrap());
    }
}

#[allow(
    dead_code,
    reason = "The readers of captured originals, the quantified solve and checker, are built with the checker."
)]
pub(crate) mod quantified;
