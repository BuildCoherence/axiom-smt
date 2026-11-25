use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::engine::hash::FxHasher;

mod bit_vector;
pub(crate) mod floating_point;
pub use crate::elaboration::bv_syntax::Operator as BitVectorOperator;
pub use bit_vector::{BitVectorDescriptor, BitVectorOperation};

static NEXT_CONTEXT: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Handle {
    context: u64,
    generation: u64,
    index: u32,
}

/// A sort owned by one context generation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Sort(Handle);

/// A declaration owned by one context generation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Declaration(Handle);

/// A ground term owned by one context generation and incarnation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Term(Handle, u64);

impl Term {
    pub(crate) fn identity_key(self) -> (u64, u64, u64, u32) {
        (self.0.context, self.0.generation, self.1, self.0.index)
    }

    /// The term with the exact identity parts; no context owns it.
    pub(crate) fn from_identity_key(
        (context, generation, incarnation, index): (u64, u64, u64, u32),
    ) -> Self {
        Self(
            Handle {
                context,
                generation,
                index,
            },
            incarnation,
        )
    }
}

impl Sort {
    /// The context, the generation and the index within them.
    pub(crate) fn identity_key(self) -> (u64, u64, u32) {
        (self.0.context, self.0.generation, self.0.index)
    }

    /// The sort whose `identity_key` is `key`.
    pub(crate) fn from_identity_key((context, generation, index): (u64, u64, u32)) -> Self {
        Self(Handle {
            context,
            generation,
            index,
        })
    }
}

impl Declaration {
    /// Distinguishes declarations of one context generation only.
    pub(crate) fn index(self) -> usize {
        self.0.index as usize
    }

    /// The context, the generation and the index within them.
    pub(crate) fn identity_key(self) -> (u64, u64, u32) {
        (self.0.context, self.0.generation, self.0.index)
    }

    /// The declaration whose `identity_key` is `key`.
    pub(crate) fn from_identity_key((context, generation, index): (u64, u64, u32)) -> Self {
        Self(Handle {
            context,
            generation,
            index,
        })
    }
}

/// An identity reserved for a future binder.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Binder(Handle);

/// The kind of identity whose capacity was exhausted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IdentityKind {
    Context,
    Generation,
    Sort,
    Declaration,
    Term,
    Binder,
    RetiredCount,
}

/// The arity required by an operator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Arity {
    Exact(usize),
    AtLeast(usize),
}

impl Arity {
    /// Reports whether `count` arguments satisfy this arity.
    pub(crate) fn admits(self, count: usize) -> bool {
        match self {
            Self::Exact(expected) => count == expected,
            Self::AtLeast(minimum) => count >= minimum,
        }
    }

    fn check(self, count: usize) -> Result<(), TermError> {
        if self.admits(count) {
            Ok(())
        } else {
            Err(TermError::Arity {
                expected: self,
                actual: count,
            })
        }
    }
}

/// An error returned without changing the context's terms or declarations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TermError {
    ForeignContext,
    StaleHandle,
    UnknownHandle(IdentityKind),
    IdentityExhausted(IdentityKind),
    Arity { expected: Arity, actual: usize },
    SortMismatch { expected: Sort, actual: Sort },
    InvalidBitVector,
}

/// A runtime-selected operator for ground term construction.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Operator {
    BoolConst(bool),
    Apply(Declaration),
    Equal,
    Distinct,
    Not,
    And,
    Or,
    Implies,
    Xor,
    Ite,
    BitVector(BitVectorOperation),
}

impl Operator {
    /// The interned key: `Apply` carries the declaration's context index.
    #[cfg(all(test, feature = "proofs"))]
    pub(crate) fn key(self) -> OperatorKey {
        match self {
            Operator::BoolConst(value) => OperatorKey::BoolConst(value),
            Operator::Apply(declaration) => OperatorKey::Apply(declaration.index() as u32),
            Operator::BitVector(operation) => bit_vector::operation_key(operation),
            Operator::Equal => OperatorKey::Equal,
            Operator::Distinct => OperatorKey::Distinct,
            Operator::Not => OperatorKey::Not,
            Operator::And => OperatorKey::And,
            Operator::Or => OperatorKey::Or,
            Operator::Implies => OperatorKey::Implies,
            Operator::Xor => OperatorKey::Xor,
            Operator::Ite => OperatorKey::Ite,
        }
    }

    /// The operator of a captured key under the given context generation.
    pub(crate) fn from_key(key: OperatorKey, context: u64, generation: u64) -> Self {
        match key {
            OperatorKey::BoolConst(value) => Operator::BoolConst(value),
            OperatorKey::Apply(index) => {
                Operator::Apply(Declaration::from_identity_key((context, generation, index)))
            }
            OperatorKey::BitVector(index) => Operator::BitVector(BitVectorOperation(Handle {
                context,
                generation,
                index,
            })),
            OperatorKey::Equal => Operator::Equal,
            OperatorKey::Distinct => Operator::Distinct,
            OperatorKey::Not => Operator::Not,
            OperatorKey::And => Operator::And,
            OperatorKey::Or => Operator::Or,
            OperatorKey::Implies => Operator::Implies,
            OperatorKey::Xor => Operator::Xor,
            OperatorKey::Ite => Operator::Ite,
        }
    }
}

/// The interned form of an operator: `Apply` carries the declaration's context index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OperatorKey {
    BoolConst(bool),
    Apply(u32),
    Equal,
    Distinct,
    Not,
    And,
    Or,
    Implies,
    Xor,
    Ite,
    BitVector(u32),
}

impl Hash for OperatorKey {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Apply(index) => index.hash(state),
            Self::BoolConst(value) => value.hash(state),
            Self::BitVector(index) => bit_vector::hash_operation_index(*index, state),
            _ => {}
        }
    }
}

struct TermNode {
    operator: OperatorKey,
    /// Start of this node's argument indices in `Context::arguments`; they end where the
    /// next node's begin.
    arguments: u32,
    sort: u32,
    incarnation: u64,
}

/// Reads `arguments` one element at a time: callers often store them that way just before,
/// and the store buffer cannot forward several stores to one wider load.
fn key_tag(operator: OperatorKey, arguments: &[u32]) -> u32 {
    let mut hasher = FxHasher::default();
    operator.hash(&mut hasher);
    hasher.write_usize(arguments.len());
    for &argument in arguments {
        hasher.write_u32(argument);
    }
    (hasher.finish() >> 32) as u32
}

/// Compares one element at a time, for the reason [`key_tag`] gives.
#[inline]
fn same_arguments(stored: &[u32], arguments: &[u32]) -> bool {
    stored.len() == arguments.len()
        && stored
            .iter()
            .zip(arguments)
            .all(|(stored, argument)| stored == argument)
}

/// The slot where [`InternTable::search`] found no match.
pub(crate) struct Vacancy(usize);

/// Open-addressing set of indices keyed by what their owner stores, so each key is stored
/// once; linear probing over caller-computed tags with backward-shift deletion, at most three
/// quarters full.
#[derive(Default)]
pub(crate) struct InternTable {
    /// `(index + 1, tag)`; zero marks an empty slot.
    slots: Vec<(u32, u32)>,
    len: usize,
}

impl InternTable {
    const MIN_SLOTS: usize = 16;

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    fn home(&self, tag: u32) -> usize {
        let bits = self.slots.len().trailing_zeros().min(32);
        (tag >> (32 - bits)) as usize
    }

    pub(crate) fn find(&self, tag: u32, matches: impl Fn(u32) -> bool) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = self.home(tag);
        loop {
            let (entry, entry_tag) = self.slots[slot];
            if entry == 0 {
                return None;
            }
            if entry_tag == tag && matches(entry - 1) {
                return Some(entry - 1);
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Grows, if needed, so that one more index fits.
    pub(crate) fn reserve_one(&mut self) {
        self.reserve(1);
    }

    /// Grows, if needed, so that `additional` more indices fit.
    pub(crate) fn reserve(&mut self, additional: usize) {
        let required = self
            .len
            .checked_add(additional)
            .expect("intern table length preflighted");
        while required * 4 > self.slots.len() * 3 {
            self.grow();
        }
    }

    pub(crate) fn try_reserve(&mut self, additional: usize) -> Option<()> {
        let required = self.len.checked_add(additional)?.checked_mul(4)?;
        while required > self.slots.len().checked_mul(3)? {
            self.try_grow()?;
        }
        Some(())
    }

    /// Finds the index under `tag` that `matches`, or else where to place it; the table is
    /// not empty.
    #[inline]
    pub(crate) fn search(&self, tag: u32, matches: impl Fn(u32) -> bool) -> Result<u32, Vacancy> {
        let mask = self.slots.len() - 1;
        let mut slot = self.home(tag);
        loop {
            let (entry, entry_tag) = self.slots[slot];
            if entry == 0 {
                return Err(Vacancy(slot));
            }
            if entry_tag == tag && matches(entry - 1) {
                return Ok(entry - 1);
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Places the absent `index`, below `u32::MAX`, where [`Self::search`] found no match since
    /// the table last changed.
    pub(crate) fn insert_at(&mut self, vacancy: Vacancy, tag: u32, index: u32) {
        self.slots[vacancy.0] = (index + 1, tag);
        self.len += 1;
    }

    /// `index` is below `u32::MAX` and absent.
    pub(crate) fn insert(&mut self, tag: u32, index: u32) {
        if (self.len + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        self.place(tag, index + 1);
        self.len += 1;
    }

    fn place(&mut self, tag: u32, entry: u32) {
        let mask = self.slots.len() - 1;
        let mut slot = self.home(tag);
        while self.slots[slot].0 != 0 {
            slot = (slot + 1) & mask;
        }
        self.slots[slot] = (entry, tag);
    }

    fn grow(&mut self) {
        self.try_grow().expect("intern table allocation");
    }

    fn try_grow(&mut self) -> Option<()> {
        let size = self.slots.len().checked_mul(2)?.max(Self::MIN_SLOTS);
        // Written rather than allocated zeroed: probing reads a slot before writing it, and
        // reading a fresh zeroed page before writing it faults that page twice.
        let mut slots = Vec::new();
        slots.try_reserve_exact(size).ok()?;
        slots.resize(size, (0, 0));
        let old = std::mem::replace(&mut self.slots, slots);
        for (entry, tag) in old {
            if entry != 0 {
                self.place(tag, entry);
            }
        }
        Some(())
    }

    /// `index` is present under `tag`.
    pub(crate) fn remove(&mut self, tag: u32, index: u32) {
        let mask = self.slots.len() - 1;
        let mut hole = self.home(tag);
        while self.slots[hole].0 != index + 1 {
            hole = (hole + 1) & mask;
        }
        let mut next = (hole + 1) & mask;
        loop {
            let (entry, entry_tag) = self.slots[next];
            if entry == 0 {
                break;
            }
            let home = self.home(entry_tag);
            if next.wrapping_sub(home) & mask >= next.wrapping_sub(hole) & mask {
                self.slots[hole] = (entry, entry_tag);
                hole = next;
            }
            next = (next + 1) & mask;
        }
        self.slots[hole] = (0, 0);
        self.len -= 1;
    }

    /// Moves the present `old` index under `tag` to the absent `new` index.
    pub(crate) fn replace(&mut self, tag: u32, old: u32, new: u32) {
        let mask = self.slots.len() - 1;
        let mut slot = self.home(tag);
        while self.slots[slot].0 != old + 1 {
            slot = (slot + 1) & mask;
        }
        self.slots[slot].0 = new + 1;
    }

    pub(crate) fn clear(&mut self) {
        self.slots.fill((0, 0));
        self.len = 0;
    }
}

/// A declaration whose name and argument sorts are ranges of the context's shared arenas.
struct DeclarationNode {
    name: usize,
    name_len: u32,
    arguments: u32,
    arity: u32,
    result: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SortDescriptor {
    Boolean,
    String,
    RegLan,
    Uninterpreted(String),
    BitVector(std::num::NonZeroU32),
    #[allow(
        dead_code,
        reason = "Real sorts are registered only by dormant internal constructors."
    )]
    Real,
}

impl SortDescriptor {
    pub(crate) fn name(&self) -> Option<&str> {
        match self {
            Self::Boolean | Self::String | Self::RegLan => None,
            Self::BitVector(_) => None,
            Self::Real => None,
            Self::Uninterpreted(name) => Some(name),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct StringRegLanSortPlan {
    string: Sort,
    reglan: Sort,
    install: bool,
}

impl StringRegLanSortPlan {
    pub(crate) fn sorts(self) -> (Sort, Sort) {
        (self.string, self.reglan)
    }
}

#[derive(Clone, Copy)]
struct Limits {
    sorts: u32,
    declarations: u32,
    terms: u32,
    binders: u32,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            sorts: u32::MAX,
            declarations: u32::MAX,
            terms: u32::MAX,
            binders: u32::MAX,
        }
    }
}

/// Counts live nodes and nodes retired by context resets.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StorageStats {
    pub live_sorts: usize,
    pub live_declarations: usize,
    pub live_terms: usize,
    pub live_binders: usize,
    pub retired_sorts: u64,
    pub retired_declarations: u64,
    pub retired_terms: u64,
    pub retired_binders: u64,
}

/// Owns immutable ground terms and their sort and declaration identities.
pub struct Context {
    id: u64,
    generation: u64,
    limits: Limits,
    sorts: Vec<SortDescriptor>,
    string_reglan_sorts: Option<(Sort, Sort)>,
    bit_vectors: bit_vector::Store,
    declarations: Vec<DeclarationNode>,
    /// Every declaration's name, appended in declaration order.
    declaration_names: String,
    /// Every declaration's argument sorts, appended in declaration order.
    declaration_arguments: Vec<Sort>,
    terms: Vec<TermNode>,
    /// Argument indices of every term, appended in term order.
    arguments: Vec<u32>,
    next_term_incarnation: u64,
    binders: Vec<()>,
    interned: InternTable,
    /// Each nullary declaration's term index plus one, or zero; an entry is a hint checked
    /// against the term it names.
    constants: Vec<u32>,
    scratch: Vec<u32>,
    retired: StorageStats,
    /// The reserved declarations that spell quantified syntax, made when the
    /// first is asked for.
    quantified: Option<Box<quantified::QuantifiedDeclarations>>,
}

/// A borrowed declaration description.
pub struct DeclarationView<'a> {
    pub name: &'a str,
    pub arguments: &'a [Sort],
    pub result: Sort,
}

/// A borrowed, typed view of a ground term.
pub struct TermView<'a> {
    pub operator: Operator,
    pub sort: Sort,
    arguments: &'a [u32],
    terms: &'a [TermNode],
    context: u64,
    generation: u64,
}

impl<'a> TermView<'a> {
    /// Returns children in operator order.
    pub fn arguments(&self) -> impl ExactSizeIterator<Item = Term> + '_ {
        self.arguments
            .iter()
            .copied()
            .map(|index| self.child(index))
    }

    /// Children's context indices in operator order, as [`Term::identity_key`] reports them.
    pub(crate) fn argument_indices(&self) -> &'a [u32] {
        self.arguments
    }

    /// The child at `position` in operator order.
    pub(crate) fn argument(&self, position: usize) -> Term {
        self.child(self.arguments[position])
    }

    fn child(&self, index: u32) -> Term {
        Term(
            Handle {
                context: self.context,
                generation: self.generation,
                index,
            },
            self.terms[index as usize].incarnation,
        )
    }
}

impl Context {
    #[cfg(test)]
    pub(crate) fn set_term_limit(&mut self, limit: u32) -> u32 {
        std::mem::replace(&mut self.limits.terms, limit)
    }

    pub(crate) fn identity(&self) -> u64 {
        self.id
    }

    /// The context and the generation of the context's live handles.
    pub(crate) fn identity_key(&self) -> (u64, u64) {
        (self.id, self.generation)
    }

    pub(crate) fn terms(&self) -> impl Iterator<Item = Term> + '_ {
        self.terms
            .iter()
            .enumerate()
            .map(|(index, node)| Term(self.handle(index as u32), node.incarnation))
    }

    /// Creates a context with a checked unique identity.
    pub fn try_new() -> Result<Self, TermError> {
        let id = NEXT_CONTEXT
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .map_err(|_| TermError::IdentityExhausted(IdentityKind::Context))?;
        Ok(Self::with_id_and_limits(id, Limits::default()))
    }

    /// Creates a context, panicking only if process-wide context IDs are exhausted.
    pub fn new() -> Self {
        Self::try_new().expect("context IDs exhausted")
    }

    fn with_id_and_limits(id: u64, limits: Limits) -> Self {
        Self {
            id,
            generation: 0,
            limits,
            sorts: vec![SortDescriptor::Boolean],
            string_reglan_sorts: None,
            bit_vectors: bit_vector::Store::default(),
            declarations: Vec::new(),
            declaration_names: String::new(),
            declaration_arguments: Vec::new(),
            terms: Vec::new(),
            arguments: Vec::new(),
            next_term_incarnation: 0,
            binders: Vec::new(),
            interned: InternTable::default(),
            constants: Vec::new(),
            scratch: Vec::new(),
            retired: StorageStats::default(),
            quantified: None,
        }
    }

    #[inline]
    fn handle(&self, index: u32) -> Handle {
        Handle {
            context: self.id,
            generation: self.generation,
            index,
        }
    }

    #[inline]
    fn check(&self, handle: Handle, len: usize, kind: IdentityKind) -> Result<u32, TermError> {
        if handle.context != self.id {
            return Err(TermError::ForeignContext);
        }
        if handle.generation != self.generation {
            return Err(TermError::StaleHandle);
        }
        if (handle.index as usize) >= len {
            return Err(TermError::UnknownHandle(kind));
        }
        Ok(handle.index)
    }

    #[inline]
    fn check_term(&self, term: Term) -> Result<u32, TermError> {
        let index = self.check(term.0, self.terms.len(), IdentityKind::Term)?;
        if self.terms[index as usize].incarnation != term.1 {
            return Err(TermError::StaleHandle);
        }
        Ok(index)
    }

    fn next_id(len: usize, limit: u32, kind: IdentityKind) -> Result<u32, TermError> {
        let id = u32::try_from(len).map_err(|_| TermError::IdentityExhausted(kind))?;
        if id >= limit {
            return Err(TermError::IdentityExhausted(kind));
        }
        Ok(id)
    }

    /// Returns the built-in Boolean sort.
    pub fn bool_sort(&self) -> Sort {
        Sort(self.handle(0))
    }

    pub(crate) fn plan_string_reglan_sorts(&self) -> Result<StringRegLanSortPlan, TermError> {
        if let Some((string, reglan)) = self.string_reglan_sorts {
            return Ok(StringRegLanSortPlan {
                string,
                reglan,
                install: false,
            });
        }
        let string = Self::next_id(self.sorts.len(), self.limits.sorts, IdentityKind::Sort)?;
        let next = self
            .sorts
            .len()
            .checked_add(1)
            .ok_or(TermError::IdentityExhausted(IdentityKind::Sort))?;
        let reglan = Self::next_id(next, self.limits.sorts, IdentityKind::Sort)?;
        Ok(StringRegLanSortPlan {
            string: Sort(self.handle(string)),
            reglan: Sort(self.handle(reglan)),
            install: true,
        })
    }

    pub(crate) fn reserve_string_reglan_sorts(
        &mut self,
        plan: StringRegLanSortPlan,
    ) -> Result<(), TermError> {
        if plan.install {
            let expected = self.plan_string_reglan_sorts()?;
            assert_eq!(
                plan, expected,
                "sort plan changed without a context mutation"
            );
            self.sorts
                .try_reserve(2)
                .map_err(|_| TermError::IdentityExhausted(IdentityKind::Sort))?;
        }
        Ok(())
    }

    pub(crate) fn commit_string_reglan_sorts(
        &mut self,
        plan: StringRegLanSortPlan,
    ) -> (Sort, Sort) {
        if plan.install {
            assert_eq!(
                self.plan_string_reglan_sorts(),
                Ok(plan),
                "sort plan changed without a context mutation"
            );
            self.sorts.push(SortDescriptor::String);
            self.sorts.push(SortDescriptor::RegLan);
            self.string_reglan_sorts = Some(plan.sorts());
        } else {
            assert_eq!(self.string_reglan_sorts, Some(plan.sorts()));
        }
        plan.sorts()
    }

    #[cfg(test)]
    pub(crate) fn string_reglan_sorts(&mut self) -> Result<(Sort, Sort), TermError> {
        let plan = self.plan_string_reglan_sorts()?;
        self.reserve_string_reglan_sorts(plan)?;
        Ok(self.commit_string_reglan_sorts(plan))
    }

    /// Creates a fresh uninterpreted sort, regardless of its display name.
    pub fn fresh_sort(&mut self, name: impl Into<String>) -> Result<Sort, TermError> {
        let index = Self::next_id(self.sorts.len(), self.limits.sorts, IdentityKind::Sort)?;
        self.sorts.push(SortDescriptor::Uninterpreted(name.into()));
        Ok(Sort(self.handle(index)))
    }

    pub(crate) fn sort_descriptor(&self, sort: Sort) -> Result<&SortDescriptor, TermError> {
        let index = self.check(sort.0, self.sorts.len(), IdentityKind::Sort)?;
        Ok(&self.sorts[index as usize])
    }

    /// Returns the display name of an uninterpreted sort.
    pub fn sort_name(&self, sort: Sort) -> Result<Option<&str>, TermError> {
        Ok(self.sort_descriptor(sort)?.name())
    }

    /// Reserves a fresh binder identity without constructing a quantified term.
    pub fn fresh_binder(&mut self) -> Result<Binder, TermError> {
        let index = Self::next_id(
            self.binders.len(),
            self.limits.binders,
            IdentityKind::Binder,
        )?;
        self.binders.push(());
        Ok(Binder(self.handle(index)))
    }

    /// Checks a binder identity against this context.
    pub fn validate_binder(&self, binder: Binder) -> Result<(), TermError> {
        self.check(binder.0, self.binders.len(), IdentityKind::Binder)?;
        Ok(())
    }

    /// Creates a fresh declaration, regardless of its display name.
    // Always inlined: the session's declaration path is its hot caller, and
    // the reserved quantified declarations are its other.
    #[inline(always)]
    pub fn declare(
        &mut self,
        name: impl AsRef<str>,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<Declaration, TermError> {
        for &sort in arguments {
            self.check(sort.0, self.sorts.len(), IdentityKind::Sort)?;
        }
        let result = self.check(result.0, self.sorts.len(), IdentityKind::Sort)?;
        let index = Self::next_id(
            self.declarations.len(),
            self.limits.declarations,
            IdentityKind::Declaration,
        )?;
        let name = name.as_ref();
        let exhausted = |_| TermError::IdentityExhausted(IdentityKind::Declaration);
        let node = DeclarationNode {
            name: self.declaration_names.len(),
            name_len: u32::try_from(name.len()).map_err(exhausted)?,
            arguments: u32::try_from(self.declaration_arguments.len()).map_err(exhausted)?,
            arity: u32::try_from(arguments.len()).map_err(exhausted)?,
            result,
        };
        self.declaration_names.push_str(name);
        self.declaration_arguments.extend_from_slice(arguments);
        self.declarations.push(node);
        Ok(Declaration(self.handle(index)))
    }

    fn declaration_arguments(&self, node: &DeclarationNode) -> &[Sort] {
        let start = node.arguments as usize;
        &self.declaration_arguments[start..start + node.arity as usize]
    }

    /// Fails exactly when [`Self::declaration`] would.
    #[inline]
    pub(crate) fn check_declaration(&self, declaration: Declaration) -> Result<(), TermError> {
        self.check(
            declaration.0,
            self.declarations.len(),
            IdentityKind::Declaration,
        )
        .map(|_| ())
    }

    /// The declaration at `index` of this context generation; the index is below the number of
    /// declarations.
    #[inline]
    pub(crate) fn declaration_at(&self, index: u32) -> Declaration {
        Declaration(self.handle(index))
    }

    /// Fails exactly when [`Self::declaration`] would.
    #[inline]
    pub(crate) fn declaration_name(&self, declaration: Declaration) -> Result<&str, TermError> {
        let index = self.check(
            declaration.0,
            self.declarations.len(),
            IdentityKind::Declaration,
        )?;
        let node = &self.declarations[index as usize];
        Ok(&self.declaration_names[node.name..node.name + node.name_len as usize])
    }

    /// Fails exactly when [`Self::declaration`] would.
    #[inline]
    pub(crate) fn declaration_arguments_of(
        &self,
        declaration: Declaration,
    ) -> Result<&[Sort], TermError> {
        let index = self.check(
            declaration.0,
            self.declarations.len(),
            IdentityKind::Declaration,
        )?;
        Ok(self.declaration_arguments(&self.declarations[index as usize]))
    }

    /// Returns a declaration's display name and signature.
    #[inline]
    pub fn declaration(&self, declaration: Declaration) -> Result<DeclarationView<'_>, TermError> {
        let index = self.check(
            declaration.0,
            self.declarations.len(),
            IdentityKind::Declaration,
        )?;
        let node = &self.declarations[index as usize];
        Ok(DeclarationView {
            name: &self.declaration_names[node.name..node.name + node.name_len as usize],
            arguments: self.declaration_arguments(node),
            result: Sort(self.handle(node.result)),
        })
    }

    /// Constructs or retrieves a well-sorted ground term.
    #[inline]
    pub fn construct(&mut self, operator: Operator, arguments: &[Term]) -> Result<Term, TermError> {
        let (key, arity) = self.operator_key(operator)?;
        arity.check(arguments.len())?;
        let index = self.with_argument_ids(arguments, |context, ids| context.intern(key, ids))?;
        Ok(self.term_handle(index))
    }

    /// Constructs or retrieves a term whose arguments are indices of this context's terms.
    #[inline]
    pub(crate) fn construct_indices(
        &mut self,
        operator: Operator,
        arguments: &[u32],
    ) -> Result<u32, TermError> {
        let (key, arity) = self.operator_key(operator)?;
        arity.check(arguments.len())?;
        self.intern(key, arguments)
    }

    /// Returns the handle of the term at `index`.
    #[inline]
    pub(crate) fn term_at(&self, index: u32) -> Term {
        self.term_handle(index)
    }

    #[inline]
    pub(crate) fn term_key_at(&self, index: u32) -> OperatorKey {
        self.terms[index as usize].operator
    }

    /// Returns the sort of the term at `index`.
    #[inline]
    pub(crate) fn sort_at(&self, index: u32) -> Sort {
        Sort(self.handle(self.terms[index as usize].sort))
    }

    /// Like [`Self::construct`], but reports an invalid argument handle before an arity mismatch.
    #[inline]
    pub(crate) fn construct_handles_first(
        &mut self,
        operator: Operator,
        arguments: &[Term],
    ) -> Result<Term, TermError> {
        let (key, arity) = self.operator_key(operator)?;
        let index = self.with_argument_ids(arguments, |context, ids| {
            arity.check(ids.len())?;
            context.intern(key, ids)
        })?;
        Ok(self.term_handle(index))
    }

    #[inline]
    fn term_handle(&self, index: u32) -> Term {
        Term(self.handle(index), self.terms[index as usize].incarnation)
    }

    #[inline]
    fn operator_key(&self, operator: Operator) -> Result<(OperatorKey, Arity), TermError> {
        Ok(match operator {
            Operator::BoolConst(value) => (OperatorKey::BoolConst(value), Arity::Exact(0)),
            Operator::Apply(declaration) => {
                let index = self.check(
                    declaration.0,
                    self.declarations.len(),
                    IdentityKind::Declaration,
                )?;
                (
                    OperatorKey::Apply(index),
                    Arity::Exact(self.declarations[index as usize].arity as usize),
                )
            }
            Operator::BitVector(operation) => {
                let index = self.check(
                    operation.0,
                    self.bit_vectors.entries.len(),
                    IdentityKind::Term,
                )?;
                (
                    OperatorKey::BitVector(index),
                    Arity::Exact(self.bit_vectors.entries[index as usize].arguments.len()),
                )
            }
            Operator::Equal => (OperatorKey::Equal, Arity::Exact(2)),
            Operator::Distinct => (OperatorKey::Distinct, Arity::AtLeast(2)),
            Operator::Not => (OperatorKey::Not, Arity::Exact(1)),
            Operator::And => (OperatorKey::And, Arity::AtLeast(2)),
            Operator::Or => (OperatorKey::Or, Arity::AtLeast(2)),
            Operator::Implies => (OperatorKey::Implies, Arity::Exact(2)),
            Operator::Xor => (OperatorKey::Xor, Arity::Exact(2)),
            Operator::Ite => (OperatorKey::Ite, Arity::Exact(3)),
        })
    }

    /// Checks every argument handle in order, then runs `build` on their indices.
    #[inline]
    fn with_argument_ids<T>(
        &mut self,
        arguments: &[Term],
        build: impl FnOnce(&mut Self, &[u32]) -> Result<T, TermError>,
    ) -> Result<T, TermError> {
        let mut ids = std::mem::take(&mut self.scratch);
        ids.clear();
        let result = ids
            .try_reserve(arguments.len())
            .map_err(|_| TermError::IdentityExhausted(IdentityKind::Term))
            .and_then(|()| {
                arguments.iter().try_for_each(|&argument| {
                    ids.push(self.check_term(argument)?);
                    Ok(())
                })
            })
            .and_then(|()| build(self, &ids));
        self.scratch = ids;
        result
    }

    fn intern(&mut self, key: OperatorKey, ids: &[u32]) -> Result<u32, TermError> {
        let constant = match key {
            OperatorKey::Apply(declaration) if ids.is_empty() => Some(declaration as usize),
            _ => None,
        };
        if let Some(index) = constant.and_then(|declaration| self.cached_constant(declaration)) {
            return Ok(index);
        }
        let tag = key_tag(key, ids);
        self.interned
            .try_reserve(1)
            .ok_or(TermError::IdentityExhausted(IdentityKind::Term))?;
        let found = if let OperatorKey::Apply(declaration) = key {
            self.interned.search(tag, |index| {
                matches!(self.terms[index as usize].operator, OperatorKey::Apply(actual) if actual == declaration)
                    && same_arguments(self.node_arguments(index as usize), ids)
            })
        } else {
            self.interned.search(tag, |index| {
                self.terms[index as usize].operator == key
                    && same_arguments(self.node_arguments(index as usize), ids)
            })
        };
        let index = match found {
            Ok(index) => index,
            Err(vacancy) => {
                // Only a well-sorted key was ever added, so a found one needs no check.
                let result_sort = self.result_sort(key, ids)?;
                let index = Self::next_id(self.terms.len(), self.limits.terms, IdentityKind::Term)?;
                let arguments = u32::try_from(self.arguments.len())
                    .map_err(|_| TermError::IdentityExhausted(IdentityKind::Term))?;
                let next_incarnation = self
                    .next_term_incarnation
                    .checked_add(1)
                    .ok_or(TermError::IdentityExhausted(IdentityKind::Term))?;
                self.terms
                    .try_reserve(1)
                    .map_err(|_| TermError::IdentityExhausted(IdentityKind::Term))?;
                self.arguments
                    .try_reserve(ids.len())
                    .map_err(|_| TermError::IdentityExhausted(IdentityKind::Term))?;
                if let Some(declaration) = constant {
                    let additional = (declaration + 1).saturating_sub(self.constants.len());
                    self.constants
                        .try_reserve(additional)
                        .map_err(|_| TermError::IdentityExhausted(IdentityKind::Term))?;
                }
                self.terms.push(TermNode {
                    operator: key,
                    arguments,
                    sort: result_sort,
                    incarnation: self.next_term_incarnation,
                });
                for &id in ids {
                    self.arguments.push(id);
                }
                self.interned.insert_at(vacancy, tag, index);
                self.next_term_incarnation = next_incarnation;
                index
            }
        };
        if let Some(declaration) = constant {
            if self.constants.len() <= declaration {
                self.constants.resize(declaration + 1, 0);
            }
            self.constants[declaration] = index + 1;
        }
        Ok(index)
    }

    /// The existing term applying nullary `declaration`, if any; fails exactly when
    /// [`Self::declaration`] would.
    #[inline]
    pub(crate) fn existing_constant(
        &self,
        declaration: Declaration,
    ) -> Result<Option<u32>, TermError> {
        let index = self.check(
            declaration.0,
            self.declarations.len(),
            IdentityKind::Declaration,
        )?;
        Ok(self.cached_constant(index as usize))
    }

    fn cached_constant(&self, declaration: usize) -> Option<u32> {
        let index = self.constants.get(declaration)?.checked_sub(1)?;
        let node = self.terms.get(index as usize)?;
        (node.operator == OperatorKey::Apply(declaration as u32)).then_some(index)
    }

    fn result_sort(&self, key: OperatorKey, ids: &[u32]) -> Result<u32, TermError> {
        let sort = |position: usize| self.terms[ids[position] as usize].sort;
        Ok(match key {
            OperatorKey::BoolConst(_) => 0,
            OperatorKey::Apply(declaration) => {
                let node = &self.declarations[declaration as usize];
                for (position, &expected) in self.declaration_arguments(node).iter().enumerate() {
                    let actual = sort(position);
                    if actual != expected.0.index {
                        return Err(TermError::SortMismatch {
                            expected,
                            actual: Sort(self.handle(actual)),
                        });
                    }
                }
                node.result
            }
            OperatorKey::BitVector(index) => {
                let descriptor = &self.bit_vectors.entries[index as usize];
                for (position, &expected) in descriptor.arguments.iter().enumerate() {
                    let actual = Sort(self.handle(sort(position)));
                    if actual != expected {
                        return Err(TermError::SortMismatch { expected, actual });
                    }
                }
                descriptor.result.0.index
            }
            OperatorKey::Equal | OperatorKey::Distinct => {
                for position in 1..ids.len() {
                    if sort(0) != sort(position) {
                        return Err(TermError::SortMismatch {
                            expected: Sort(self.handle(sort(0))),
                            actual: Sort(self.handle(sort(position))),
                        });
                    }
                }
                0
            }
            OperatorKey::Not
            | OperatorKey::And
            | OperatorKey::Or
            | OperatorKey::Implies
            | OperatorKey::Xor => {
                for position in 0..ids.len() {
                    if sort(position) != 0 {
                        return Err(TermError::SortMismatch {
                            expected: self.bool_sort(),
                            actual: Sort(self.handle(sort(position))),
                        });
                    }
                }
                0
            }
            OperatorKey::Ite => {
                if sort(0) != 0 {
                    return Err(TermError::SortMismatch {
                        expected: self.bool_sort(),
                        actual: Sort(self.handle(sort(0))),
                    });
                }
                if sort(1) != sort(2) {
                    return Err(TermError::SortMismatch {
                        expected: Sort(self.handle(sort(1))),
                        actual: Sort(self.handle(sort(2))),
                    });
                }
                sort(1)
            }
        })
    }

    fn node_arguments(&self, index: usize) -> &[u32] {
        let end = self
            .terms
            .get(index + 1)
            .map_or(self.arguments.len(), |next| next.arguments as usize);
        &self.arguments[self.terms[index].arguments as usize..end]
    }

    /// Constructs a Boolean literal.
    pub fn bool_const(&mut self, value: bool) -> Result<Term, TermError> {
        self.construct(Operator::BoolConst(value), &[])
    }

    /// Constructs an application, including a nullary symbol.
    pub fn apply(
        &mut self,
        declaration: Declaration,
        arguments: &[Term],
    ) -> Result<Term, TermError> {
        self.construct(Operator::Apply(declaration), arguments)
    }

    /// Constructs a binary equality.
    pub fn equal(&mut self, left: Term, right: Term) -> Result<Term, TermError> {
        self.construct(Operator::Equal, &[left, right])
    }

    /// Constructs pairwise distinctness over at least two same-sort terms.
    pub fn distinct(&mut self, arguments: &[Term]) -> Result<Term, TermError> {
        self.construct(Operator::Distinct, arguments)
    }

    /// Constructs Boolean negation.
    pub fn not(&mut self, argument: Term) -> Result<Term, TermError> {
        self.construct(Operator::Not, &[argument])
    }

    /// Constructs a conjunction of at least two Boolean terms.
    pub fn and(&mut self, arguments: &[Term]) -> Result<Term, TermError> {
        self.construct(Operator::And, arguments)
    }

    /// Constructs a disjunction of at least two Boolean terms.
    pub fn or(&mut self, arguments: &[Term]) -> Result<Term, TermError> {
        self.construct(Operator::Or, arguments)
    }

    /// Constructs binary implication.
    pub fn implies(&mut self, antecedent: Term, consequent: Term) -> Result<Term, TermError> {
        self.construct(Operator::Implies, &[antecedent, consequent])
    }

    /// Constructs binary exclusive disjunction.
    pub fn xor(&mut self, left: Term, right: Term) -> Result<Term, TermError> {
        self.construct(Operator::Xor, &[left, right])
    }

    /// Constructs a conditional term with same-sort branches.
    pub fn ite(
        &mut self,
        condition: Term,
        then_term: Term,
        else_term: Term,
    ) -> Result<Term, TermError> {
        self.construct(Operator::Ite, &[condition, then_term, else_term])
    }

    /// Returns the sort of a term.
    #[inline]
    pub fn term_sort(&self, term: Term) -> Result<Sort, TermError> {
        let index = self.check_term(term)?;
        Ok(Sort(self.handle(self.terms[index as usize].sort)))
    }

    /// Returns a typed view whose children retain their original order.
    pub fn term(&self, term: Term) -> Result<TermView<'_>, TermError> {
        let index = self.check_term(term)?;
        let node = &self.terms[index as usize];
        let operator = match node.operator {
            OperatorKey::BoolConst(value) => Operator::BoolConst(value),
            OperatorKey::Apply(index) => Operator::Apply(Declaration(self.handle(index))),
            OperatorKey::BitVector(index) => {
                Operator::BitVector(BitVectorOperation(self.handle(index)))
            }
            OperatorKey::Equal => Operator::Equal,
            OperatorKey::Distinct => Operator::Distinct,
            OperatorKey::Not => Operator::Not,
            OperatorKey::And => Operator::And,
            OperatorKey::Or => Operator::Or,
            OperatorKey::Implies => Operator::Implies,
            OperatorKey::Xor => Operator::Xor,
            OperatorKey::Ite => Operator::Ite,
        };
        Ok(TermView {
            operator,
            sort: Sort(self.handle(node.sort)),
            arguments: self.node_arguments(index as usize),
            terms: &self.terms,
            context: self.id,
            generation: self.generation,
        })
    }

    /// Returns live and retired node counts.
    pub fn storage_stats(&self) -> StorageStats {
        StorageStats {
            live_sorts: self.sorts.len(),
            live_declarations: self.declarations.len(),
            live_terms: self.terms.len(),
            live_binders: self.binders.len(),
            ..self.retired
        }
    }

    pub(crate) fn discard_term_tail(&mut self, keep: usize) -> Result<(), TermError> {
        if keep > self.terms.len() {
            return Err(TermError::UnknownHandle(IdentityKind::Term));
        }
        while self.terms.len() > keep {
            let node = self.terms.pop().expect("validated term count");
            let start = node.arguments as usize;
            let tag = key_tag(node.operator, &self.arguments[start..]);
            self.interned.remove(tag, self.terms.len() as u32);
            self.arguments.truncate(start);
        }
        Ok(())
    }

    /// Retires all nodes and advances the checked handle generation.
    pub fn reset(&mut self) -> Result<(), TermError> {
        let next_generation = self
            .generation
            .checked_add(1)
            .ok_or(TermError::IdentityExhausted(IdentityKind::Generation))?;
        let retired_sorts = self
            .retired
            .retired_sorts
            .checked_add(self.sorts.len() as u64)
            .ok_or(TermError::IdentityExhausted(IdentityKind::RetiredCount))?;
        let retired_declarations = self
            .retired
            .retired_declarations
            .checked_add(self.declarations.len() as u64)
            .ok_or(TermError::IdentityExhausted(IdentityKind::RetiredCount))?;
        let retired_terms = self
            .retired
            .retired_terms
            .checked_add(self.terms.len() as u64)
            .ok_or(TermError::IdentityExhausted(IdentityKind::RetiredCount))?;
        let retired_binders = self
            .retired
            .retired_binders
            .checked_add(self.binders.len() as u64)
            .ok_or(TermError::IdentityExhausted(IdentityKind::RetiredCount))?;
        self.generation = next_generation;
        self.retired.retired_sorts = retired_sorts;
        self.retired.retired_declarations = retired_declarations;
        self.retired.retired_terms = retired_terms;
        self.retired.retired_binders = retired_binders;
        self.sorts.clear();
        self.sorts.push(SortDescriptor::Boolean);
        self.string_reglan_sorts = None;
        self.bit_vectors = bit_vector::Store::default();
        self.declarations.clear();
        self.declaration_names.clear();
        self.declaration_arguments.clear();
        self.terms.clear();
        self.arguments.clear();
        self.binders.clear();
        self.interned.clear();
        self.constants.clear();
        self.quantified = None;
        Ok(())
    }
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BitVectorSortPlan {
    sort: Sort,
    width: std::num::NonZeroU32,
    install: bool,
}

impl Context {
    pub(crate) fn plan_bit_vector_sort(
        &self,
        width: std::num::NonZeroU32,
    ) -> Result<BitVectorSortPlan, TermError> {
        if let Some(index) = self
            .sorts
            .iter()
            .position(|sort| *sort == SortDescriptor::BitVector(width))
        {
            return Ok(BitVectorSortPlan {
                sort: Sort(self.handle(index as u32)),
                width,
                install: false,
            });
        }
        let index = Self::next_id(self.sorts.len(), self.limits.sorts, IdentityKind::Sort)?;
        Ok(BitVectorSortPlan {
            sort: Sort(self.handle(index)),
            width,
            install: true,
        })
    }

    pub(crate) fn reserve_bit_vector_sort(
        &mut self,
        plan: BitVectorSortPlan,
    ) -> Result<(), TermError> {
        assert_eq!(
            self.plan_bit_vector_sort(plan.width),
            Ok(plan),
            "sort plan changed without a context mutation"
        );
        if plan.install {
            self.sorts
                .try_reserve(1)
                .map_err(|_| TermError::IdentityExhausted(IdentityKind::Sort))?;
        }
        Ok(())
    }

    pub(crate) fn commit_bit_vector_sort(&mut self, plan: BitVectorSortPlan) -> Sort {
        assert_eq!(
            self.plan_bit_vector_sort(plan.width),
            Ok(plan),
            "sort plan changed without a context mutation"
        );
        if plan.install {
            self.sorts.push(SortDescriptor::BitVector(plan.width));
        }
        plan.sort
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    dead_code,
    reason = "Real sorts are registered only by dormant internal constructors."
)]
pub(crate) struct RealSortPlan {
    sort: Sort,
    install: bool,
}

#[allow(
    dead_code,
    reason = "Real sorts are registered only by dormant internal constructors."
)]
impl Context {
    pub(crate) fn plan_real_sort(&self) -> Result<RealSortPlan, TermError> {
        if let Some(index) = self
            .sorts
            .iter()
            .position(|sort| *sort == SortDescriptor::Real)
        {
            return Ok(RealSortPlan {
                sort: Sort(self.handle(index as u32)),
                install: false,
            });
        }
        let index = Self::next_id(self.sorts.len(), self.limits.sorts, IdentityKind::Sort)?;
        Ok(RealSortPlan {
            sort: Sort(self.handle(index)),
            install: true,
        })
    }

    pub(crate) fn reserve_real_sort(&mut self, plan: RealSortPlan) -> Result<(), TermError> {
        assert_eq!(
            self.plan_real_sort(),
            Ok(plan),
            "sort plan changed without a context mutation"
        );
        if plan.install {
            self.sorts
                .try_reserve(1)
                .map_err(|_| TermError::IdentityExhausted(IdentityKind::Sort))?;
        }
        Ok(())
    }

    pub(crate) fn commit_real_sort(&mut self, plan: RealSortPlan) -> Sort {
        assert_eq!(
            self.plan_real_sort(),
            Ok(plan),
            "sort plan changed without a context mutation"
        );
        if plan.install {
            self.sorts.push(SortDescriptor::Real);
        }
        plan.sort
    }
}

#[cfg(test)]
mod bit_vector_tests {
    use super::*;
    use crate::engine::ir::{BvError, IrArena};
    use std::num::NonZeroU32;

    #[test]
    fn lazy_bit_vector_sort_plan_reserves_without_commit() {
        let mut context = Context::new();
        let width = NonZeroU32::new(3).unwrap();
        let plan = context.plan_bit_vector_sort(width).unwrap();
        let before = context.storage_stats();
        let capacity = context.sorts.capacity();
        context.reserve_bit_vector_sort(plan).unwrap();
        assert_eq!(context.storage_stats(), before);
        assert!(context.sorts.capacity() > capacity);
        let sort = context.commit_bit_vector_sort(plan);
        assert_eq!(
            context.sort_descriptor(sort),
            Ok(&SortDescriptor::BitVector(width))
        );
        let existing = context.plan_bit_vector_sort(width).unwrap();
        while context.sorts.len() < context.sorts.capacity() {
            context.fresh_sort("fill").unwrap();
        }
        let before = context.storage_stats();
        let capacity = context.sorts.capacity();
        context.reserve_bit_vector_sort(existing).unwrap();
        assert_eq!(context.sorts.capacity(), capacity);
        assert_eq!(context.commit_bit_vector_sort(existing), sort);
        assert_eq!(context.storage_stats(), before);
    }

    #[test]
    fn bit_vector_sort_capacity_refuses_before_registration() {
        let mut context = Context::new();
        context.limits.sorts = 2;
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, 1).unwrap();
        let before = context.storage_stats();
        assert_eq!(
            arena.intern_bv_sort(&mut context, 2),
            Err(BvError::Term(TermError::IdentityExhausted(
                IdentityKind::Sort
            )))
        );
        assert_eq!(context.storage_stats(), before);
        assert_eq!(arena.intern_bv_sort(&mut context, 1), Ok(sort));
        assert_eq!(context.storage_stats(), before);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn allocation_term_storage_preserves_admission() {
        use super::*;
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let arguments = vec![truth.identity_key().3; 4096];
        let before = context.storage_stats();
        let incarnation = context.next_term_incarnation;
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            context.intern(OperatorKey::And, &arguments)
        });
        assert_eq!(
            result,
            Err(TermError::IdentityExhausted(IdentityKind::Term))
        );
        assert_eq!(context.storage_stats(), before);
        assert_eq!(context.next_term_incarnation, incarnation);
        let id = context.intern(OperatorKey::And, &arguments).unwrap();
        assert_eq!(context.intern(OperatorKey::And, &arguments), Ok(id));
        assert_eq!(context.bool_const(true), Ok(truth));
    }
    use super::*;
    use crate::query::{Assumption, CheckLimits, QuerySnapshot, SessionConfig};
    use crate::session::Session;

    #[test]
    fn checked_sort_descriptors_preserve_context_and_generation() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let named = first.fresh_sort("S").unwrap();
        assert_eq!(first.sort_descriptor(boolean), Ok(&SortDescriptor::Boolean));
        assert_eq!(
            first.sort_descriptor(named),
            Ok(&SortDescriptor::Uninterpreted(String::from("S")))
        );
        assert_eq!(
            second.sort_descriptor(named),
            Err(TermError::ForeignContext)
        );
        let before = second.storage_stats();
        assert_eq!(
            second.declare("bad", &[], named),
            Err(TermError::ForeignContext)
        );
        assert_eq!(second.storage_stats(), before);
        first.reset().unwrap();
        assert_ne!(first.bool_sort(), boolean);
        assert_eq!(first.sort_descriptor(named), Err(TermError::StaleHandle));
        assert_eq!(
            first.sort_descriptor(first.bool_sort()),
            Ok(&SortDescriptor::Boolean)
        );
    }

    #[test]
    fn internal_string_and_reglan_sorts_are_lazy_exact_and_generation_scoped() {
        let mut context = Context::new();
        let initial = context.storage_stats();
        let boolean = context.bool_sort();
        let named_string = context.fresh_sort("String").unwrap();
        let named_reglan = context.fresh_sort("RegLan").unwrap();
        let before_builtins = context.storage_stats();
        let (string, reglan) = context.string_reglan_sorts().unwrap();

        assert_eq!(initial.live_sorts, 1);
        assert_eq!(before_builtins.live_sorts, 3);
        assert_eq!(context.storage_stats().live_sorts, 5);
        assert_ne!(string, reglan);
        assert_ne!(string, boolean);
        assert_ne!(reglan, boolean);
        assert_ne!(string, named_string);
        assert_ne!(reglan, named_reglan);
        assert_eq!(context.sort_descriptor(string), Ok(&SortDescriptor::String));
        assert_eq!(context.sort_descriptor(reglan), Ok(&SortDescriptor::RegLan));
        assert_eq!(context.string_reglan_sorts(), Ok((string, reglan)));

        context.reset().unwrap();
        assert_eq!(context.sort_descriptor(string), Err(TermError::StaleHandle));
        assert_eq!(context.storage_stats().live_sorts, 1);
        let (next_string, next_reglan) = context.string_reglan_sorts().unwrap();
        assert_ne!(next_string, string);
        assert_ne!(next_reglan, reglan);
        assert_eq!(
            context.sort_descriptor(next_string),
            Ok(&SortDescriptor::String)
        );
        assert_eq!(
            context.sort_descriptor(next_reglan),
            Ok(&SortDescriptor::RegLan)
        );
    }

    #[test]
    fn query_captures_own_sort_descriptors_after_pop_redeclaration_and_reset() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let named = session.declare_sort("S").unwrap();
        session.push(1).unwrap();
        let scoped = session.declare_sort("T").unwrap();
        let constant = session.declare("c", &[], scoped).unwrap();
        let term = session.apply(constant, &[]).unwrap();
        let equality = session.construct(Operator::Equal, &[term, term]).unwrap();
        session.assert(equality, None).unwrap();
        let captured = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            captured.sort_descriptor(boolean),
            Some(&SortDescriptor::Boolean)
        );
        assert_eq!(
            captured.sort_descriptor(named),
            Some(&SortDescriptor::Uninterpreted(String::from("S")))
        );
        assert_eq!(
            captured.sort_descriptor(scoped),
            Some(&SortDescriptor::Uninterpreted(String::from("T")))
        );
        assert_eq!(session.term_sort(term).unwrap(), scoped);
        session.pop(1).unwrap();
        let replacement = session.declare_sort("T").unwrap();
        assert_ne!(replacement, scoped);
        assert_eq!(
            session.sort_name(scoped).err(),
            Some(crate::session::SessionError::RetiredSort)
        );
        assert_eq!(
            session.declare("bad", &[scoped], boolean),
            Err(crate::session::SessionError::RetiredSort)
        );
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(next.sort(scoped).is_none());
        assert_eq!(
            next.sort_descriptor(replacement),
            Some(&SortDescriptor::Uninterpreted(String::from("T")))
        );
        session.reset().unwrap();
        assert_ne!(session.bool_sort(), boolean);
        assert_eq!(
            session.sort_name(replacement).err(),
            Some(crate::session::SessionError::Term(TermError::StaleHandle))
        );
        drop(session);
        assert_eq!(captured.term(term).unwrap().sort, scoped);
        assert_eq!(captured.sort(scoped).unwrap().name.as_deref(), Some("T"));
        assert_eq!(captured.sort(boolean).unwrap().name, None);
    }

    #[test]
    fn intern_table_finds_live_entries_after_removals_across_wraparound() {
        let mut table = InternTable::default();
        let tag = |index: u32| if index.is_multiple_of(2) { u32::MAX } else { 0 };
        for index in 0..12 {
            table.insert(tag(index), index);
        }
        for index in [0, 3, 4, 9] {
            table.remove(tag(index), index);
        }
        table.replace(tag(5), 5, 500);
        for index in 12..200 {
            table.insert(tag(index), index);
        }
        for index in 0..200 {
            let live = ![0, 3, 4, 5, 9].contains(&index);
            assert_eq!(
                table.find(tag(index), |entry| entry == index).is_some(),
                live
            );
        }
        assert_eq!(table.find(tag(5), |entry| entry == 500), Some(500));
    }

    #[test]
    fn structural_interning_keeps_distinct_declarations_and_order() {
        let mut context = Context::new();
        let first_sort = context.fresh_sort("S").unwrap();
        let second_sort = context.fresh_sort("S").unwrap();
        assert_ne!(first_sort, second_sort);
        let first = context.declare("x", &[], first_sort).unwrap();
        let second = context.declare("x", &[], first_sort).unwrap();
        let other_sort = context.declare("x", &[], second_sort).unwrap();
        let x = context.apply(first, &[]).unwrap();
        let y = context.apply(second, &[]).unwrap();
        assert_eq!(x, context.apply(first, &[]).unwrap());
        assert_ne!(x, y);
        assert_ne!(x, context.apply(other_sort, &[]).unwrap());
        assert_eq!(context.declaration(first).unwrap().name, "x");

        let xy = context.equal(x, y).unwrap();
        let yx = context.equal(y, x).unwrap();
        assert_eq!(xy, context.equal(x, y).unwrap());
        assert_ne!(xy, yx);
        let nested = context.equal(xy, yx).unwrap();
        assert_eq!(context.term_sort(nested).unwrap(), context.bool_sort());
        assert_eq!(
            context
                .term(nested)
                .unwrap()
                .arguments()
                .collect::<Vec<_>>(),
            vec![xy, yx]
        );
    }

    #[test]
    fn boolean_uf_and_typed_traversal() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let predicate = context.declare("p", &[boolean], boolean).unwrap();
        let constant = context.declare("c", &[], boolean).unwrap();
        let c = context.apply(constant, &[]).unwrap();
        let p = context.apply(predicate, &[c]).unwrap();
        let truth = context.bool_const(true).unwrap();
        let negated = context.not(p).unwrap();
        let both = context.and(&[truth, negated]).unwrap();
        assert_eq!(context.term_sort(p).unwrap(), boolean);
        assert_eq!(
            context.term(p).unwrap().operator,
            Operator::Apply(predicate)
        );
        assert_eq!(
            context.term(p).unwrap().arguments().collect::<Vec<_>>(),
            vec![c]
        );
        assert_eq!(context.term(c).unwrap().arguments().count(), 0);
        assert_eq!(
            context.term(both).unwrap().arguments().collect::<Vec<_>>(),
            vec![truth, negated]
        );

        let first_negation = context.not(truth).unwrap();
        let double_negation = context.not(first_negation).unwrap();
        assert_ne!(truth, double_negation);
        assert_eq!(context.bool_const(true).unwrap(), truth);
    }

    #[test]
    fn invalid_construction_does_not_publish_nodes_or_declarations() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let uninterpreted = context.fresh_sort("S").unwrap();
        let c_decl = context.declare("c", &[], uninterpreted).unwrap();
        let c = context.apply(c_decl, &[]).unwrap();
        let truth = context.bool_const(true).unwrap();
        let f = context
            .declare("f", &[boolean, uninterpreted], boolean)
            .unwrap();
        let baseline = context.storage_stats();

        assert_eq!(
            context.construct(Operator::Equal, &[c]).unwrap_err(),
            TermError::Arity {
                expected: Arity::Exact(2),
                actual: 1
            }
        );
        assert_eq!(
            context.construct(Operator::Equal, &[c, c, c]).unwrap_err(),
            TermError::Arity {
                expected: Arity::Exact(2),
                actual: 3
            }
        );
        for operator in [Operator::And, Operator::Or] {
            for arguments in [&[][..], &[truth][..]] {
                assert!(matches!(
                    context.construct(operator, arguments),
                    Err(TermError::Arity {
                        expected: Arity::AtLeast(2),
                        ..
                    })
                ));
            }
        }
        assert!(matches!(
            context.equal(truth, c),
            Err(TermError::SortMismatch { .. })
        ));
        assert!(matches!(
            context.not(c),
            Err(TermError::SortMismatch { .. })
        ));
        assert!(matches!(
            context.apply(f, &[truth, truth]),
            Err(TermError::SortMismatch { .. })
        ));
        let unknown_sort = Sort(Handle {
            index: u32::MAX,
            ..boolean.0
        });
        assert!(matches!(
            context.declare("bad", &[boolean], unknown_sort),
            Err(TermError::UnknownHandle(IdentityKind::Sort))
        ));
        assert_eq!(context.storage_stats(), baseline);
    }

    #[test]
    fn foreign_and_stale_handles_are_rejected_even_with_matching_indexes() {
        let mut first = Context::new();
        let mut second = Context::new();
        let first_sort = first.fresh_sort("S").unwrap();
        let second_sort = second.fresh_sort("S").unwrap();
        assert_eq!(first_sort.0.index, second_sort.0.index);
        let first_term = first.bool_const(true).unwrap();
        let second_term = second.bool_const(true).unwrap();
        let first_boolean = first.bool_sort();
        let second_boolean = second.bool_sort();
        let first_declaration = first.declare("p", &[], first_boolean).unwrap();
        let second_declaration = second.declare("p", &[], second_boolean).unwrap();
        assert_eq!(first_term.0.index, second_term.0.index);
        assert_eq!(first_declaration.0.index, second_declaration.0.index);
        let baseline = second.storage_stats();
        assert_eq!(second.sort_name(first_sort), Err(TermError::ForeignContext));
        assert_eq!(
            second.construct(Operator::Not, &[first_term]),
            Err(TermError::ForeignContext)
        );
        assert_eq!(
            second.apply(first_declaration, &[]),
            Err(TermError::ForeignContext)
        );
        assert_eq!(
            second.declare("bad", &[], first_sort),
            Err(TermError::ForeignContext)
        );
        assert_eq!(second.storage_stats(), baseline);

        let stale_sort = second.bool_sort();
        let stale_term = second_term;
        second.reset().unwrap();
        assert_eq!(second.sort_name(stale_sort), Err(TermError::StaleHandle));
        assert_eq!(second.term(stale_term).err(), Some(TermError::StaleHandle));
        assert_eq!(
            second.apply(second_declaration, &[]),
            Err(TermError::StaleHandle)
        );
        assert_eq!(second.bool_const(true).unwrap().0.index, stale_term.0.index);
        assert_ne!(second.bool_const(true).unwrap(), stale_term);
        assert_eq!(second.storage_stats().retired_terms, 1);
    }

    #[test]
    fn bounded_exhaustion_preserves_state_and_intern_hits() {
        let mut pair = Context::new();
        pair.limits.sorts = 2;
        let pair_baseline = pair.storage_stats();
        assert_eq!(
            pair.plan_string_reglan_sorts(),
            Err(TermError::IdentityExhausted(IdentityKind::Sort))
        );
        assert_eq!(pair.storage_stats(), pair_baseline);

        let mut context = Context::new();
        context.limits = Limits {
            sorts: 2,
            declarations: 1,
            terms: 2,
            binders: 1,
        };
        let sort = context.fresh_sort("S").unwrap();
        let declaration = context.declare("c", &[], sort).unwrap();
        let binder = context.fresh_binder().unwrap();
        let truth = context.bool_const(true).unwrap();
        let c = context.apply(declaration, &[]).unwrap();
        let baseline = context.storage_stats();

        assert_eq!(
            context.fresh_sort("T"),
            Err(TermError::IdentityExhausted(IdentityKind::Sort))
        );
        assert_eq!(
            context.declare("d", &[], sort),
            Err(TermError::IdentityExhausted(IdentityKind::Declaration))
        );
        assert_eq!(
            context.fresh_binder(),
            Err(TermError::IdentityExhausted(IdentityKind::Binder))
        );
        assert_eq!(
            context.not(truth),
            Err(TermError::IdentityExhausted(IdentityKind::Term))
        );
        assert_eq!(context.storage_stats(), baseline);
        assert_eq!(context.bool_const(true).unwrap(), truth);
        assert_eq!(context.apply(declaration, &[]).unwrap(), c);
        assert_eq!(context.term_sort(c).unwrap(), sort);
        assert!(context.validate_binder(binder).is_ok());

        context.generation = u64::MAX;
        let state = context.storage_stats();
        assert_eq!(
            context.reset(),
            Err(TermError::IdentityExhausted(IdentityKind::Generation))
        );
        assert_eq!(context.storage_stats(), state);
    }

    #[test]
    fn discarded_term_handle_cannot_alias_reused_slot() {
        let mut context = Context::new();
        let sort = context.fresh_sort("S").unwrap();
        let declaration = context.declare("c", &[], sort).unwrap();
        let stable = context.apply(declaration, &[]).unwrap();
        let truth = context.bool_const(true).unwrap();
        let keep = context.storage_stats().live_terms;
        let discarded = context.not(truth).unwrap();
        context.discard_term_tail(keep).unwrap();

        assert_eq!(
            context.term(discarded).err(),
            Some(TermError::UnknownHandle(IdentityKind::Term))
        );
        let replacement = context.bool_const(false).unwrap();
        assert_eq!(discarded.0.index, replacement.0.index);
        assert_ne!(discarded, replacement);
        assert_eq!(context.term(discarded).err(), Some(TermError::StaleHandle));
        assert_eq!(context.term_sort(discarded), Err(TermError::StaleHandle));
        assert_eq!(context.not(discarded), Err(TermError::StaleHandle));
        assert_eq!(context.apply(declaration, &[]).unwrap(), stable);
        assert_eq!(context.bool_const(true).unwrap(), truth);
        assert_eq!(context.sort_name(sort), Ok(Some("S")));
        assert_eq!(context.declaration(declaration).unwrap().name, "c");
    }

    #[test]
    fn repeated_discard_reuse_preserves_live_interning_and_child_identities() {
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let keep = context.storage_stats().live_terms;
        let mut discarded = Vec::new();

        for _ in 0..32 {
            let fresh = context.bool_const(false).unwrap();
            let parent = context.and(&[truth, fresh]).unwrap();
            for &old in &discarded {
                assert_eq!(context.term(old).err(), Some(TermError::StaleHandle));
            }
            assert_eq!(
                context
                    .term(parent)
                    .unwrap()
                    .arguments()
                    .collect::<Vec<_>>(),
                vec![truth, fresh]
            );
            let snapshot = QuerySnapshot::capture(
                &context,
                crate::query::CaptureInputs {
                    scope: None,
                    assertion_depths: Vec::new(),
                    generation: 0,
                    assertions: Vec::new(),
                    assumptions: vec![Assumption {
                        term: parent,
                        atom: parent,
                        negated: false,
                    }],
                    assumption_sources: vec![None],
                    config: SessionConfig::default(),
                    limits: CheckLimits::default(),
                    signature: crate::query::LiveSignature::default(),
                },
            )
            .unwrap();
            assert_eq!(snapshot.term(parent).unwrap().arguments, vec![truth, fresh]);
            assert!(snapshot.term(fresh).is_some());
            context.discard_term_tail(keep).unwrap();
            discarded.extend([fresh, parent]);
            assert_eq!(context.bool_const(true).unwrap(), truth);
            for &old in &discarded {
                assert!(context.term(old).is_err());
            }
        }

        let replacement = context.not(truth).unwrap();
        assert_eq!(replacement.0.index, keep as u32);
        for old in discarded {
            let expected = if old.0.index == replacement.0.index {
                TermError::StaleHandle
            } else {
                TermError::UnknownHandle(IdentityKind::Term)
            };
            assert_eq!(context.term(old).err(), Some(expected));
            assert!(context.not(old).is_err());
        }
        assert_eq!(context.bool_const(true).unwrap(), truth);
    }

    #[test]
    fn tail_discard_and_incarnation_exhaustion_are_checked() {
        let mut context = Context::new();
        let truth = context.bool_const(true).unwrap();
        let baseline = context.storage_stats();
        assert_eq!(
            context.discard_term_tail(baseline.live_terms + 1),
            Err(TermError::UnknownHandle(IdentityKind::Term))
        );
        assert_eq!(context.storage_stats(), baseline);

        context.next_term_incarnation = u64::MAX;
        assert_eq!(context.bool_const(true), Ok(truth));
        assert_eq!(
            context.bool_const(false),
            Err(TermError::IdentityExhausted(IdentityKind::Term))
        );
        assert_eq!(context.storage_stats(), baseline);
        context.reset().unwrap();
        assert_eq!(
            context.bool_const(true),
            Err(TermError::IdentityExhausted(IdentityKind::Term))
        );
    }
}

#[allow(
    dead_code,
    reason = "Quantified originals have no public construction surface."
)]
pub(crate) mod quantified;

pub use quantified::QuantifiedOperator;
