use std::hash::{Hash, Hasher};
use std::num::NonZeroU32;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::query::SnapshotDeclaration;
use crate::term::{Arity, Declaration, InternTable, Operator, Sort, Term};

use super::hash::{FxHashMap, FxHashSet, FxHasher};

#[allow(
    dead_code,
    reason = "String syntax identities expose forms beyond the ground QF_UF engine."
)]
mod string;

use string::StringStore;
pub(crate) use string::{
    parse_regex_index, IrSyntaxId, PreparedStringId, StringRegLanKind, StringSyntaxBatch,
    StringSyntaxCommit, StringSyntaxFragment, StringSyntaxFragmentKind, StringSyntaxSnapshot,
    SyntaxContext, MAX_STRING_CODE_POINT,
};

#[allow(
    dead_code,
    reason = "Internal bit-vector constructors support typed production-path fixtures."
)]
mod bv;
pub(crate) use bv::BvError;
use bv::BvStore;
pub(crate) use bv::{BvComparison, BvKind, BvOverflow, BvProblem, StableBvIds};
#[allow(
    dead_code,
    reason = "Real syntax is dormant until internal compilation consumes it."
)]
mod real;
pub(crate) use real::RealError;
use real::RealStore;
pub(crate) use real::{RealComparison, RealKind, RealProblem, RealSourceNode};

static NEXT_EPOCH: AtomicU64 = AtomicU64::new(1);

/// An epoch no arena or renumbering has taken.
fn next_epoch() -> Result<u64, IrError> {
    NEXT_EPOCH
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
            next.checked_add(1)
        })
        .map_err(|_| IrError::EpochExhausted)
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct IrId {
    epoch: u64,
    index: u32,
}

impl IrId {
    pub(crate) fn offset_from(self, first: Self) -> Option<u32> {
        if self.epoch != first.epoch {
            return None;
        }
        self.index.checked_sub(first.index)
    }
}

/// Identities of one arena, held as node indices.
pub(crate) struct IrIdList {
    epoch: u64,
    indices: Vec<u32>,
}

impl IrIdList {
    #[cfg(test)]
    pub(crate) fn new(ids: &[IrId]) -> Option<Self> {
        let epoch = ids.first().map_or(0, |first| first.epoch);
        let mut foreign = 0;
        let indices = ids
            .iter()
            .map(|id| {
                foreign |= id.epoch ^ epoch;
                id.index
            })
            .collect();
        (foreign == 0).then_some(Self { epoch, indices })
    }

    /// An empty list of the arena with `epoch`; every push must carry it.
    pub(crate) fn with_epoch(epoch: u64) -> Self {
        Self {
            epoch,
            indices: Vec::new(),
        }
    }

    pub(crate) fn reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.indices.try_reserve_exact(additional)
    }

    pub(crate) fn push(&mut self, id: IrId) {
        assert!(
            id.epoch == self.epoch,
            "captured query terms share one IR arena"
        );
        self.indices.push(id.index);
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.indices.len()
    }

    #[inline]
    pub(crate) fn first(&self) -> Option<IrId> {
        self.indices.first().map(|&index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    /// The id at `at`, or `None` past the end.
    #[inline]
    pub(crate) fn get_at(&self, at: usize) -> Option<IrId> {
        self.indices.get(at).map(|&index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    #[inline]
    pub(crate) fn get(&self, at: usize) -> IrId {
        IrId {
            epoch: self.epoch,
            index: self.indices[at],
        }
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = IrId> + '_ {
        self.indices.iter().map(|&index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    /// The first `len` ids, sharing the list's epoch.
    #[inline]
    pub(crate) fn prefix(&self, len: usize) -> IrIdPrefix<'_> {
        IrIdPrefix {
            epoch: self.epoch,
            indices: &self.indices[..len],
        }
    }

    /// Releases the capacity beyond the stored ids.
    pub(crate) fn shrink(&mut self) {
        let indices = std::mem::take(&mut self.indices);
        self.indices = indices.into_boxed_slice().into_vec();
    }

    #[cfg(test)]
    pub(crate) fn capacity(&self) -> usize {
        self.indices.capacity()
    }

    #[cfg(test)]
    pub(crate) fn as_ptr(&self) -> *const u32 {
        self.indices.as_ptr()
    }

    #[cfg(test)]
    pub(crate) fn bytes(&self) -> usize {
        std::mem::size_of_val(&self.indices[..])
    }
}

/// The query prefix of an [`IrIdList`]: one arena, in table order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct IrIdPrefix<'a> {
    epoch: u64,
    indices: &'a [u32],
}

impl<'a> IrIdPrefix<'a> {
    /// The id at `at`, or `None` past the end.
    #[inline]
    pub(crate) fn get_at(&self, at: usize) -> Option<IrId> {
        self.indices.get(at).map(|&index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    #[inline]
    pub(crate) fn get(&self, at: usize) -> IrId {
        IrId {
            epoch: self.epoch,
            index: self.indices[at],
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.indices.len()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = IrId> + '_ {
        self.indices.iter().map(|&index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    /// An owned list of the prefix, one `u32` per id.
    pub(crate) fn to_owned(self) -> IrIdList {
        IrIdList {
            epoch: self.epoch,
            indices: self.indices.to_vec(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct AtomId {
    epoch: u64,
    index: u32,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum AtomKind {
    Boolean(IrId),
    Equality(IrId, IrId),
}

/// An `AtomKind` of one arena by node index, in the kind's own operand order.
#[derive(Clone, Copy)]
pub(crate) enum LocalAtomKind {
    Boolean(u32),
    Equality(u32, u32),
}

impl AtomId {
    pub(crate) fn same_arena(self, other: Self) -> bool {
        self.epoch == other.epoch
    }

    /// The atom's position in its arena, which numbers its atoms from zero without gaps.
    pub(crate) fn index(self) -> u32 {
        self.index
    }

    /// The atom at `index` of this atom's arena.
    pub(crate) fn sibling(self, index: u32) -> Self {
        Self {
            epoch: self.epoch,
            index,
        }
    }

    /// `None` when a node of `kind` is of another arena than this atom.
    pub(crate) fn local_kind(self, kind: AtomKind) -> Option<LocalAtomKind> {
        match kind {
            AtomKind::Boolean(term) => {
                (term.epoch == self.epoch).then_some(LocalAtomKind::Boolean(term.index))
            }
            AtomKind::Equality(left, right) => (left.epoch == self.epoch
                && right.epoch == self.epoch)
                .then_some(LocalAtomKind::Equality(left.index, right.index)),
        }
    }

    /// The kind whose `local_kind` for this atom is `local`.
    pub(crate) fn kind(self, local: LocalAtomKind) -> AtomKind {
        let node = |index| IrId {
            epoch: self.epoch,
            index,
        };
        match local {
            LocalAtomKind::Boolean(term) => AtomKind::Boolean(node(term)),
            LocalAtomKind::Equality(left, right) => AtomKind::Equality(node(left), node(right)),
        }
    }
}

/// An `AtomKind` of one arena by node index; a Boolean atom has `BOOLEAN` for `second`.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct AtomKey {
    first: u32,
    second: u32,
}

impl AtomKey {
    /// No node has this index: `push_node` refuses it.
    const BOOLEAN: u32 = u32::MAX;
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum IrKind {
    Ground(Operator),
    StringRegLan(StringRegLanKind),
    Bound(u32),
    Forall,
    Exists,
    BitVector(BvKind),
    Real(RealKind),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(
    dead_code,
    reason = "Retained for a planned consumer; currently unused code is intentional."
)]
pub(crate) enum Quantifier {
    Forall,
    Exists,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IrError {
    EpochExhausted,
    IdExhausted,
    ForeignEpoch,
    UnknownId,
    EmptyBinder,
    UnboundVariable(u32),
    ApplicationRequiresSignature,
    DeclarationSignatureMismatch,
    StringSortRegistrationMismatch,
    InvalidStringSyntax,
    InvalidCodePoint(u32),
    Arity { expected: Arity, actual: usize },
    SortMismatch { expected: Sort, actual: Sort },
}

#[derive(Clone, Debug)]
pub(crate) struct BinderScope {
    epoch: u64,
    sorts: Vec<Sort>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct SourceKey {
    owner: NonZeroU32,
    index: u32,
    incarnation: u64,
}

/// A sort or a declaration as its source owner in one arena and its index in that owner.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Owned {
    owner: NonZeroU32,
    index: u32,
}

/// An `IrKind` whose declaration is an `Owned`. Capture builds one per node, so the tag is
/// one byte.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
#[repr(u8)]
enum NodeKind {
    BoolConst(bool),
    Apply(Owned),
    BitVectorDescriptor(Owned),
    Equal,
    Distinct,
    Not,
    And,
    Or,
    Implies,
    Xor,
    Ite,
    StringRegLan(StringRegLanKind),
    Bound(u32),
    Forall,
    Exists,
    BitVector(BvKind),
    Real(RealKind),
}

struct IrNode {
    kind: NodeKind,
    sort: Owned,
    source: Option<SourceKey>,
    arguments: u32,
    binders: u32,
}

pub(crate) struct IrView<'a> {
    pub(crate) kind: IrKind,
    pub(crate) sort: Sort,
    arguments: &'a [u32],
    binders: &'a [Sort],
    epoch: u64,
}

impl IrView<'_> {
    pub(crate) fn arguments(&self) -> impl ExactSizeIterator<Item = IrId> + '_ {
        self.arguments.iter().copied().map(|index| IrId {
            epoch: self.epoch,
            index,
        })
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn binders(&self) -> &[Sort] {
        self.binders
    }
}

pub(crate) struct IrArena {
    epoch: u64,
    boolean: Sort,
    nodes: Vec<IrNode>,
    arguments: Vec<u32>,
    binders: Vec<Sort>,
    /// Covers `nodes[..interned.len()]`; `index_pending` adds the rest before any lookup.
    interned: InternTable,
    source_owners: FxHashMap<(u64, u64), NonZeroU32>,
    /// The context and generation of each source owner, by owner.
    owner_keys: Vec<(u64, u64)>,
    last_source_owner: Option<((u64, u64), NonZeroU32)>,
    /// One bit for each source index of `last_source_owner` that a node carries.
    claimed: Vec<u64>,
    /// The same bits for every other source owner, by owner.
    parked: Vec<Vec<u64>>,
    /// Covers the applications among the nodes that `interned` covers.
    signatures: FxHashMap<Declaration, (Box<[Sort]>, Sort)>,
    atoms: Vec<AtomKey>,
    /// The index in `atoms` of each of its keys.
    atom_ids: FxHashMap<AtomKey, u32>,
    strings: StringStore,
    /// The previous check's small engine remains, freed at the next check or arena drop.
    remains: Option<crate::check_control::ParkedRemains>,
    bit_vectors: Option<Box<BvStore>>,
    reals: RealStore,
}

impl IrArena {
    pub(crate) fn try_new(boolean: Sort) -> Result<Self, IrError> {
        let epoch = next_epoch()?;
        Ok(Self {
            epoch,
            boolean,
            nodes: Vec::new(),
            arguments: Vec::new(),
            binders: Vec::new(),
            interned: InternTable::default(),
            source_owners: FxHashMap::default(),
            owner_keys: Vec::new(),
            last_source_owner: None,
            claimed: Vec::new(),
            parked: Vec::new(),
            signatures: FxHashMap::default(),
            atoms: Vec::new(),
            atom_ids: FxHashMap::default(),
            strings: StringStore::default(),
            remains: None,
            bit_vectors: None,
            reals: RealStore::default(),
        })
    }

    /// The arena's epoch, carried by every id it returns.
    #[inline]
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }

    /// No node has been interned yet; a capture into such an arena interns every
    /// captured term exactly once, so the capture's counts are the arena's final counts.
    pub(crate) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Pre-reserves the node and argument storage of a capture that interns exactly
    /// `nodes` nodes with `arguments` total arguments; capture interns no binders, so
    /// the binders vector stays empty. The capture's pushes then reallocate nothing.
    pub(crate) fn reserve_capture(
        &mut self,
        nodes: usize,
        arguments: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.nodes.try_reserve_exact(nodes)?;
        self.arguments.try_reserve_exact(arguments)
    }

    /// Parks one check's small remains, freeing any previous remains the slot still holds.
    /// Session checks reclaim the slot at check start, so the production park replaces
    /// nothing; engine-level multi-check use of one snapshot may park over live remains,
    /// and the replace frees them.
    pub(crate) fn park_check_remains<T: std::any::Any + Send + Sync + 'static>(
        &mut self,
        remains: T,
    ) {
        self.remains = Some(crate::check_control::ParkedRemains::new(remains));
    }

    /// Frees the parked check remains, if any.
    pub(crate) fn reclaim_check_remains(&mut self) {
        self.remains = None;
    }

    #[cfg(test)]
    pub(crate) fn check_remains_parked(&self) -> bool {
        self.remains.is_some()
    }

    #[cfg(test)]
    pub(crate) fn parked_remains_for_test(&self) -> Option<&dyn std::any::Any> {
        self.remains
            .as_ref()
            .map(crate::check_control::ParkedRemains::as_any)
    }

    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[cfg(test)]
    pub(crate) fn atom_len(&self) -> usize {
        self.atoms.len()
    }

    #[cfg(test)]
    pub(crate) fn nodes_capacity(&self) -> usize {
        self.nodes.capacity()
    }

    #[cfg(test)]
    pub(crate) fn arguments_capacity(&self) -> usize {
        self.arguments.capacity()
    }

    #[cfg(test)]
    pub(crate) fn node_bytes(&self) -> usize {
        std::mem::size_of::<IrNode>()
    }

    /// Bytes of one entry of the atom table and of the atom list.
    #[cfg(test)]
    pub(crate) fn atom_entry_bytes(&self) -> (usize, usize) {
        fn entry<K, V>(_: &FxHashMap<K, V>) -> usize {
            std::mem::size_of::<(K, V)>()
        }
        fn element<T>(_: &[T]) -> usize {
            std::mem::size_of::<T>()
        }
        (entry(&self.atom_ids), element(&self.atoms))
    }

    #[cfg(test)]
    pub(crate) fn indexed_len(&self) -> usize {
        self.interned.len()
    }

    #[cfg(test)]
    pub(crate) fn signature_len(&self) -> usize {
        self.signatures.len()
    }

    pub(crate) fn atom_id(&self, kind: AtomKind) -> Option<AtomId> {
        let (first, second) = match kind {
            AtomKind::Boolean(term) => (term, None),
            AtomKind::Equality(left, right) => (left, Some(right)),
        };
        let local =
            |id: IrId| (id.epoch == self.epoch && id.index != AtomKey::BOOLEAN).then_some(id.index);
        let key = AtomKey {
            first: local(first)?,
            second: match second {
                Some(right) => local(right)?,
                None => AtomKey::BOOLEAN,
            },
        };
        let &index = self.atom_ids.get(&key)?;
        Some(AtomId {
            epoch: self.epoch,
            index,
        })
    }

    pub(crate) fn atom(&self, id: AtomId) -> Result<AtomKind, IrError> {
        if id.epoch != self.epoch {
            return Err(IrError::ForeignEpoch);
        }
        let key = self
            .atoms
            .get(id.index as usize)
            .ok_or(IrError::UnknownId)?;
        let node = |index| IrId {
            epoch: self.epoch,
            index,
        };
        Ok(if key.second == AtomKey::BOOLEAN {
            AtomKind::Boolean(node(key.first))
        } else {
            AtomKind::Equality(node(key.first), node(key.second))
        })
    }

    pub(crate) fn intern_boolean_atom(&mut self, term: IrId) -> Result<AtomId, IrError> {
        self.check_sort(term, self.boolean)?;
        self.intern_atom(AtomKey {
            first: term.index,
            second: AtomKey::BOOLEAN,
        })
    }

    #[inline(always)]
    pub(crate) fn intern_equality_atom(
        &mut self,
        left: IrId,
        right: IrId,
    ) -> Result<AtomId, IrError> {
        let (left, right) = (self.check(left)?, self.check(right)?);
        let (expected, actual) = (
            self.nodes[left as usize].sort,
            self.nodes[right as usize].sort,
        );
        if expected != actual {
            return Err(IrError::SortMismatch {
                expected: self.sort(expected),
                actual: self.sort(actual),
            });
        }
        self.intern_atom(AtomKey {
            first: left.min(right),
            second: left.max(right),
        })
    }

    fn intern_atom(&mut self, key: AtomKey) -> Result<AtomId, IrError> {
        let index = match self.atom_ids.get(&key) {
            Some(&index) => index,
            None => {
                let index = u32::try_from(self.atoms.len()).map_err(|_| IrError::IdExhausted)?;
                if index == u32::MAX {
                    return Err(IrError::IdExhausted);
                }
                self.atoms.push(key);
                self.atom_ids.insert(key, index);
                index
            }
        };
        Ok(AtomId {
            epoch: self.epoch,
            index,
        })
    }

    #[cfg(test)]
    pub(crate) fn id(&self, index: u32) -> Result<IrId, IrError> {
        if (index as usize) >= self.nodes.len() {
            return Err(IrError::UnknownId);
        }
        Ok(IrId {
            epoch: self.epoch,
            index,
        })
    }

    pub(crate) fn view(&self, id: IrId) -> Result<IrView<'_>, IrError> {
        let index = self.check(id)? as usize;
        let node = &self.nodes[index];
        Ok(IrView {
            kind: self.kind(node.kind),
            sort: self.sort(node.sort),
            arguments: self.node_arguments(index),
            binders: self.node_binders(index),
            epoch: self.epoch,
        })
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn root_scope(&self) -> BinderScope {
        BinderScope {
            epoch: self.epoch,
            sorts: Vec::new(),
        }
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn enter_binders(
        &self,
        outer: &BinderScope,
        sorts: &[Sort],
    ) -> Result<BinderScope, IrError> {
        self.check_scope(outer)?;
        if sorts.is_empty() {
            return Err(IrError::EmptyBinder);
        }
        let length = outer
            .sorts
            .len()
            .checked_add(sorts.len())
            .ok_or(IrError::IdExhausted)?;
        let mut extended = Vec::new();
        extended
            .try_reserve_exact(length)
            .map_err(|_| IrError::IdExhausted)?;
        extended.extend_from_slice(&outer.sorts);
        extended.extend_from_slice(sorts);
        Ok(BinderScope {
            epoch: outer.epoch,
            sorts: extended,
        })
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn intern_bound(
        &mut self,
        scope: &BinderScope,
        index: u32,
    ) -> Result<IrId, IrError> {
        self.check_scope(scope)?;
        let sort = scope
            .sorts
            .len()
            .checked_sub(1)
            .and_then(|last| last.checked_sub(index as usize))
            .and_then(|position| scope.sorts.get(position))
            .copied()
            .ok_or(IrError::UnboundVariable(index))?;
        self.intern(IrKind::Bound(index), sort, &[], &[])
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn intern_ground(
        &mut self,
        operator: Operator,
        sort: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, IrError> {
        if matches!(operator, Operator::Apply(_)) {
            return Err(IrError::ApplicationRequiresSignature);
        }
        self.check_ground(operator, sort, arguments)?;
        self.intern_with_source(IrKind::Ground(operator), sort, arguments, &[], None)
    }

    pub(crate) fn intern_bit_vector_descriptor(
        &mut self,
        context: &crate::term::Context,
        operation: crate::term::BitVectorOperation,
        sort: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, IrError> {
        let descriptor = context
            .bit_vector_descriptor(operation)
            .map_err(|_| IrError::ApplicationRequiresSignature)?;
        self.check_arity(Arity::Exact(descriptor.arguments.len()), arguments.len())?;
        if descriptor.result != sort {
            return Err(IrError::SortMismatch {
                expected: descriptor.result,
                actual: sort,
            });
        }
        for (&argument, expected) in arguments.iter().zip(descriptor.arguments) {
            self.check_sort(argument, expected)?;
        }
        self.intern_with_source(
            IrKind::Ground(Operator::BitVector(operation)),
            sort,
            arguments,
            &[],
            None,
        )
    }

    // The helpers this per-node path shares with the quantified interning
    // entry points are always inlined, so the path compiles as one body
    // whether or not those entry points are built.
    #[inline(always)]
    pub(crate) fn intern_captured(
        &mut self,
        term: Term,
        operator: Operator,
        sort: Sort,
        arguments: &[IrId],
        signature: Option<&SnapshotDeclaration>,
    ) -> Result<IrId, IrError> {
        // Capture preserves the authenticated descriptor and maps each child into this arena.
        let (context, generation, ..) = term.identity_key();
        let (source, unclaimed) = self.claim_source(term)?;
        let home = Some(((context, generation), source.owner));
        let kind = self.ground_kind(operator, home)?;
        let sort = self.owned(sort.identity_key(), home)?;
        let id = self.intern_node(kind, sort, Some(source), unclaimed, arguments, &[])?;
        if let Operator::Apply(declaration) = operator {
            let signature = signature.expect("captured application signature");
            self.note_signature(id, declaration, &signature.arguments, signature.result);
        }
        Ok(id)
    }

    #[cfg(test)]
    pub(crate) fn intern_source_ground(
        &mut self,
        source: Term,
        operator: Operator,
        sort: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, IrError> {
        if matches!(operator, Operator::Apply(_)) {
            return Err(IrError::ApplicationRequiresSignature);
        }
        self.check_ground(operator, sort, arguments)?;
        self.intern_with_source(IrKind::Ground(operator), sort, arguments, &[], Some(source))
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn intern_application(
        &mut self,
        declaration: Declaration,
        argument_sorts: &[Sort],
        result: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, IrError> {
        self.intern_application_with_source(declaration, argument_sorts, result, arguments, None)
    }

    #[cfg(test)]
    pub(crate) fn intern_source_application(
        &mut self,
        source: Term,
        declaration: Declaration,
        argument_sorts: &[Sort],
        result: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, IrError> {
        self.intern_application_with_source(
            declaration,
            argument_sorts,
            result,
            arguments,
            Some(source),
        )
    }

    fn intern_application_with_source(
        &mut self,
        declaration: Declaration,
        argument_sorts: &[Sort],
        result: Sort,
        arguments: &[IrId],
        source: Option<Term>,
    ) -> Result<IrId, IrError> {
        self.check_arity(Arity::Exact(argument_sorts.len()), arguments.len())?;
        for (&argument, &expected) in arguments.iter().zip(argument_sorts) {
            self.check_sort(argument, expected)?;
        }
        self.index_pending();
        if let Some((stored_arguments, stored_result)) = self.signatures.get(&declaration) {
            if stored_arguments.as_ref() != argument_sorts || *stored_result != result {
                return Err(IrError::DeclarationSignatureMismatch);
            }
        }
        let id = self.intern_with_source(
            IrKind::Ground(Operator::Apply(declaration)),
            result,
            arguments,
            &[],
            source,
        )?;
        self.note_signature(id, declaration, argument_sorts, result);
        Ok(id)
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn intern_quantifier(
        &mut self,
        outer: &BinderScope,
        quantifier: Quantifier,
        binder_sorts: &[Sort],
        body: IrId,
    ) -> Result<IrId, IrError> {
        self.check_scope(outer)?;
        if binder_sorts.is_empty() {
            return Err(IrError::EmptyBinder);
        }
        self.check_sort(body, self.boolean)?;
        self.check_binding(outer, binder_sorts, body)?;
        let kind = match quantifier {
            Quantifier::Forall => IrKind::Forall,
            Quantifier::Exists => IrKind::Exists,
        };
        self.intern(kind, self.boolean, &[body], binder_sorts)
    }

    fn check(&self, id: IrId) -> Result<u32, IrError> {
        if id.epoch != self.epoch {
            return Err(IrError::ForeignEpoch);
        }
        if (id.index as usize) >= self.nodes.len() {
            return Err(IrError::UnknownId);
        }
        Ok(id.index)
    }

    fn check_scope(&self, scope: &BinderScope) -> Result<(), IrError> {
        if scope.epoch != self.epoch {
            Err(IrError::ForeignEpoch)
        } else {
            Ok(())
        }
    }

    fn check_sort(&self, id: IrId, expected: Sort) -> Result<(), IrError> {
        let actual = self.sort(self.nodes[self.check(id)? as usize].sort);
        if actual == expected {
            Ok(())
        } else {
            Err(IrError::SortMismatch { expected, actual })
        }
    }

    fn check_arity(&self, expected: Arity, actual: usize) -> Result<(), IrError> {
        if expected.admits(actual) {
            Ok(())
        } else {
            Err(IrError::Arity { expected, actual })
        }
    }

    fn check_ground(
        &self,
        operator: Operator,
        sort: Sort,
        arguments: &[IrId],
    ) -> Result<(), IrError> {
        let (arity, expected_result) = match operator {
            Operator::BitVector(_) => return Err(IrError::ApplicationRequiresSignature),
            Operator::BoolConst(_) => (Arity::Exact(0), Some(self.boolean)),
            Operator::Apply(_) => return Err(IrError::ApplicationRequiresSignature),
            Operator::Equal => (Arity::Exact(2), Some(self.boolean)),
            Operator::Distinct => (Arity::AtLeast(2), Some(self.boolean)),
            Operator::Not => (Arity::Exact(1), Some(self.boolean)),
            Operator::And | Operator::Or => (Arity::AtLeast(2), Some(self.boolean)),
            Operator::Implies | Operator::Xor => (Arity::Exact(2), Some(self.boolean)),
            Operator::Ite => (Arity::Exact(3), None),
        };
        self.check_arity(arity, arguments.len())?;
        if let Some(expected) = expected_result {
            if sort != expected {
                return Err(IrError::SortMismatch {
                    expected,
                    actual: sort,
                });
            }
        }
        match operator {
            Operator::BitVector(_) => return Err(IrError::ApplicationRequiresSignature),
            Operator::Equal | Operator::Distinct => {
                let expected = self.view(arguments[0])?.sort;
                for &argument in &arguments[1..] {
                    self.check_sort(argument, expected)?;
                }
            }
            Operator::Ite => {
                self.check_sort(arguments[0], self.boolean)?;
                let expected = self.view(arguments[1])?.sort;
                self.check_sort(arguments[2], expected)?;
                if sort != expected {
                    return Err(IrError::SortMismatch {
                        expected,
                        actual: sort,
                    });
                }
            }
            Operator::Not | Operator::And | Operator::Or | Operator::Implies | Operator::Xor => {
                for &argument in arguments {
                    self.check_sort(argument, self.boolean)?;
                }
            }
            Operator::BoolConst(_) | Operator::Apply(_) => {}
        }
        Ok(())
    }

    fn check_binding(
        &self,
        outer: &BinderScope,
        binders: &[Sort],
        body: IrId,
    ) -> Result<(), IrError> {
        enum Visit {
            Node(u32),
            Restore(usize),
        }
        let length = outer
            .sorts
            .len()
            .checked_add(binders.len())
            .ok_or(IrError::IdExhausted)?;
        let mut scope = Vec::new();
        scope
            .try_reserve_exact(length)
            .map_err(|_| IrError::IdExhausted)?;
        scope.extend_from_slice(&outer.sorts);
        scope.extend_from_slice(binders);
        let body = self.check(body)?;
        let mut pending = Vec::new();
        pending.try_reserve(1).map_err(|_| IrError::IdExhausted)?;
        pending.push(Visit::Node(body));
        let mut visited = FxHashSet::default();
        while let Some(visit) = pending.pop() {
            match visit {
                Visit::Restore(length) => scope.truncate(length),
                Visit::Node(index) => {
                    let mut key = Vec::new();
                    key.try_reserve_exact(scope.len())
                        .map_err(|_| IrError::IdExhausted)?;
                    key.extend_from_slice(&scope);
                    visited.try_reserve(1).map_err(|_| IrError::IdExhausted)?;
                    if !visited.insert((index, key)) {
                        continue;
                    }
                    let node = &self.nodes[index as usize];
                    if let NodeKind::Bound(bound) = node.kind {
                        let expected = scope
                            .len()
                            .checked_sub(1)
                            .and_then(|last| last.checked_sub(bound as usize))
                            .and_then(|position| scope.get(position))
                            .copied()
                            .ok_or(IrError::UnboundVariable(bound))?;
                        let actual = self.sort(node.sort);
                        if actual != expected {
                            return Err(IrError::SortMismatch { expected, actual });
                        }
                    } else if matches!(node.kind, NodeKind::Forall | NodeKind::Exists) {
                        let length = scope.len();
                        scope
                            .try_reserve(self.node_binders(index as usize).len())
                            .map_err(|_| IrError::IdExhausted)?;
                        let additional = self
                            .node_arguments(index as usize)
                            .len()
                            .checked_add(1)
                            .ok_or(IrError::IdExhausted)?;
                        pending
                            .try_reserve(additional)
                            .map_err(|_| IrError::IdExhausted)?;
                        scope.extend_from_slice(self.node_binders(index as usize));
                        pending.push(Visit::Restore(length));
                        pending.extend(
                            self.node_arguments(index as usize)
                                .iter()
                                .rev()
                                .copied()
                                .map(Visit::Node),
                        );
                    } else {
                        pending
                            .try_reserve(self.node_arguments(index as usize).len())
                            .map_err(|_| IrError::IdExhausted)?;
                        pending.extend(
                            self.node_arguments(index as usize)
                                .iter()
                                .rev()
                                .copied()
                                .map(Visit::Node),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    fn intern(
        &mut self,
        kind: IrKind,
        sort: Sort,
        arguments: &[IrId],
        binders: &[Sort],
    ) -> Result<IrId, IrError> {
        for &argument in arguments {
            self.check(argument)?;
        }
        self.intern_with_source(kind, sort, arguments, binders, None)
    }

    /// The key of `source`, and whether no node carried its index before this call, which
    /// marks it carried.
    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn claim_source(&mut self, source: Term) -> Result<(SourceKey, bool), IrError> {
        let (context, generation, incarnation, index) = source.identity_key();
        let identity = (context, generation);
        let owner = match self.last_source_owner {
            Some((last, owner)) if last == identity => owner,
            _ => self.switch_source_owner(identity)?,
        };
        let word = (index / u64::BITS) as usize;
        if word >= self.claimed.len() {
            self.claimed.resize(word + 1, 0);
        }
        let bit = 1 << (index % u64::BITS);
        let unclaimed = self.claimed[word] & bit == 0;
        self.claimed[word] |= bit;
        let key = SourceKey {
            owner,
            index,
            incarnation,
        };
        Ok((key, unclaimed))
    }

    /// The owner of `identity`, new if it had none; `claimed` stays with `last_source_owner`.
    fn source_owner(&mut self, identity: (u64, u64)) -> Result<NonZeroU32, IrError> {
        if let Some(&owner) = self.source_owners.get(&identity) {
            return Ok(owner);
        }
        let next = u32::try_from(self.source_owners.len())
            .ok()
            .and_then(|length| length.checked_add(1))
            .and_then(NonZeroU32::new)
            .ok_or(IrError::IdExhausted)?;
        self.source_owners.insert(identity, next);
        self.owner_keys.push(identity);
        self.parked.push(Vec::new());
        Ok(next)
    }

    /// The sort or declaration of `identity_key` as an `Owned`; `home` is an owner at hand.
    #[inline]
    fn owned(
        &mut self,
        (context, generation, index): (u64, u64, u32),
        home: Option<((u64, u64), NonZeroU32)>,
    ) -> Result<Owned, IrError> {
        let identity = (context, generation);
        let owner = match home {
            Some((known, owner)) if known == identity => owner,
            _ => self.source_owner(identity)?,
        };
        Ok(Owned { owner, index })
    }

    fn identity_key(&self, owned: Owned) -> (u64, u64, u32) {
        let (context, generation) = self.owner_keys[owned.owner.get() as usize - 1];
        (context, generation, owned.index)
    }

    fn sort(&self, sort: Owned) -> Sort {
        Sort::from_identity_key(self.identity_key(sort))
    }

    #[inline]
    fn ground_kind(
        &mut self,
        operator: Operator,
        home: Option<((u64, u64), NonZeroU32)>,
    ) -> Result<NodeKind, IrError> {
        Ok(match operator {
            Operator::BitVector(operation) => {
                NodeKind::BitVectorDescriptor(self.owned(operation.identity_key(), home)?)
            }
            Operator::BoolConst(value) => NodeKind::BoolConst(value),
            Operator::Apply(declaration) => {
                NodeKind::Apply(self.owned(declaration.identity_key(), home)?)
            }
            Operator::Equal => NodeKind::Equal,
            Operator::Distinct => NodeKind::Distinct,
            Operator::Not => NodeKind::Not,
            Operator::And => NodeKind::And,
            Operator::Or => NodeKind::Or,
            Operator::Implies => NodeKind::Implies,
            Operator::Xor => NodeKind::Xor,
            Operator::Ite => NodeKind::Ite,
        })
    }

    fn node_kind(
        &mut self,
        kind: IrKind,
        home: Option<((u64, u64), NonZeroU32)>,
    ) -> Result<NodeKind, IrError> {
        Ok(match kind {
            IrKind::Ground(operator) => self.ground_kind(operator, home)?,
            IrKind::StringRegLan(kind) => NodeKind::StringRegLan(kind),
            IrKind::Bound(index) => NodeKind::Bound(index),
            IrKind::Forall => NodeKind::Forall,
            IrKind::Exists => NodeKind::Exists,
            IrKind::BitVector(kind) => NodeKind::BitVector(kind),
            IrKind::Real(kind) => NodeKind::Real(kind),
        })
    }

    fn kind(&self, kind: NodeKind) -> IrKind {
        match kind {
            NodeKind::BoolConst(value) => IrKind::Ground(Operator::BoolConst(value)),
            NodeKind::BitVectorDescriptor(operation) => IrKind::Ground(Operator::BitVector(
                crate::term::BitVectorOperation::from_identity_key(self.identity_key(operation)),
            )),
            NodeKind::Apply(declaration) => IrKind::Ground(Operator::Apply(
                Declaration::from_identity_key(self.identity_key(declaration)),
            )),
            NodeKind::Equal => IrKind::Ground(Operator::Equal),
            NodeKind::Distinct => IrKind::Ground(Operator::Distinct),
            NodeKind::Not => IrKind::Ground(Operator::Not),
            NodeKind::And => IrKind::Ground(Operator::And),
            NodeKind::Or => IrKind::Ground(Operator::Or),
            NodeKind::Implies => IrKind::Ground(Operator::Implies),
            NodeKind::Xor => IrKind::Ground(Operator::Xor),
            NodeKind::Ite => IrKind::Ground(Operator::Ite),
            NodeKind::StringRegLan(kind) => IrKind::StringRegLan(kind),
            NodeKind::Bound(index) => IrKind::Bound(index),
            NodeKind::Forall => IrKind::Forall,
            NodeKind::Exists => IrKind::Exists,
            NodeKind::BitVector(kind) => IrKind::BitVector(kind),
            NodeKind::Real(kind) => IrKind::Real(kind),
        }
    }

    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn switch_source_owner(&mut self, identity: (u64, u64)) -> Result<NonZeroU32, IrError> {
        let owner = self.source_owner(identity)?;
        if let Some((_, last)) = self.last_source_owner {
            self.parked[last.get() as usize - 1] = std::mem::take(&mut self.claimed);
        }
        self.claimed = std::mem::take(&mut self.parked[owner.get() as usize - 1]);
        self.last_source_owner = Some((identity, owner));
        Ok(owner)
    }

    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn intern_with_source(
        &mut self,
        kind: IrKind,
        sort: Sort,
        arguments: &[IrId],
        binders: &[Sort],
        source: Option<Term>,
    ) -> Result<IrId, IrError> {
        // Checked callers have already authenticated every child. A captured source
        // determines its descriptor; full equality below still resolves hash collisions.
        let (source, unclaimed) = match source {
            Some(source) => {
                let (key, unclaimed) = self.claim_source(source)?;
                (Some(key), unclaimed)
            }
            None => (None, false),
        };
        let home = self.last_source_owner;
        let kind = self.node_kind(kind, home)?;
        let sort = self.owned(sort.identity_key(), home)?;
        self.intern_node(kind, sort, source, unclaimed, arguments, binders)
    }

    /// The node of these parts; `unclaimed` says that no node carries `source`'s index.
    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn intern_node(
        &mut self,
        kind: NodeKind,
        sort: Owned,
        source: Option<SourceKey>,
        unclaimed: bool,
        arguments: &[IrId],
        binders: &[Sort],
    ) -> Result<IrId, IrError> {
        if unclaimed {
            // No node carries this source index, so no node equals this one.
            let index = self.push_node(kind, sort, source, arguments, binders)?;
            return Ok(IrId {
                epoch: self.epoch,
                index,
            });
        }
        self.intern_existing(kind, sort, source, arguments, binders)
    }

    // Keep structural lookup out of the fresh-source capture path.
    #[inline(never)]
    fn intern_existing(
        &mut self,
        kind: NodeKind,
        sort: Owned,
        source: Option<SourceKey>,
        arguments: &[IrId],
        binders: &[Sort],
    ) -> Result<IrId, IrError> {
        self.index_pending();
        let tag = Self::tag(
            kind,
            sort,
            source,
            arguments.iter().map(|argument| argument.index),
            binders,
        );
        self.interned.reserve_one();
        let found = self.interned.search(tag, |index| {
            let node = &self.nodes[index as usize];
            node.kind == kind
                && node.sort == sort
                && node.source == source
                && self
                    .node_arguments(index as usize)
                    .iter()
                    .copied()
                    .eq(arguments.iter().map(|argument| argument.index))
                && self.node_binders(index as usize) == binders
        });
        let index = match found {
            Ok(index) => index,
            Err(vacancy) => {
                let index = self.push_node(kind, sort, source, arguments, binders)?;
                self.interned.insert_at(vacancy, tag, index);
                index
            }
        };
        Ok(IrId {
            epoch: self.epoch,
            index,
        })
    }

    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn tag(
        kind: NodeKind,
        sort: Owned,
        source: Option<SourceKey>,
        arguments: impl ExactSizeIterator<Item = u32>,
        binders: &[Sort],
    ) -> u32 {
        let mut hasher = FxHasher::default();
        if let Some(source) = source {
            hasher
                .write_u64((u64::from(source.index) << u32::BITS) | u64::from(source.owner.get()));
            hasher.write_u64(source.incarnation);
        } else {
            hasher.write_u64(0);
            kind.hash(&mut hasher);
            sort.hash(&mut hasher);
            binders.hash(&mut hasher);
            arguments.len().hash(&mut hasher);
            for argument in arguments {
                argument.hash(&mut hasher);
            }
        }
        (hasher.finish() >> 32) as u32
    }

    fn push_node(
        &mut self,
        kind: NodeKind,
        sort: Owned,
        source: Option<SourceKey>,
        arguments: &[IrId],
        binders: &[Sort],
    ) -> Result<u32, IrError> {
        let index = u32::try_from(self.nodes.len()).map_err(|_| IrError::IdExhausted)?;
        if index == u32::MAX {
            return Err(IrError::IdExhausted);
        }
        let argument_start =
            u32::try_from(self.arguments.len()).map_err(|_| IrError::IdExhausted)?;
        let binder_start = u32::try_from(self.binders.len()).map_err(|_| IrError::IdExhausted)?;
        self.arguments
            .len()
            .checked_add(arguments.len())
            .and_then(|length| u32::try_from(length).ok())
            .ok_or(IrError::IdExhausted)?;
        self.binders
            .len()
            .checked_add(binders.len())
            .and_then(|length| u32::try_from(length).ok())
            .ok_or(IrError::IdExhausted)?;
        self.nodes.push(IrNode {
            kind,
            sort,
            source,
            arguments: argument_start,
            binders: binder_start,
        });
        self.arguments
            .extend(arguments.iter().map(|argument| argument.index));
        self.binders.extend_from_slice(binders);
        Ok(index)
    }

    /// Adds every node that `interned` does not cover to it and to `signatures`.
    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn index_pending(&mut self) {
        let indexed = self.interned.len();
        self.interned.reserve(self.nodes.len() - indexed);
        for index in indexed..self.nodes.len() {
            let node = &self.nodes[index];
            let tag = Self::tag(
                node.kind,
                node.sort,
                node.source,
                self.node_arguments(index).iter().copied(),
                self.node_binders(index),
            );
            self.interned.insert(tag, index as u32);
            if let NodeKind::Apply(declaration) = node.kind {
                let declaration = Declaration::from_identity_key(self.identity_key(declaration));
                if !self.signatures.contains_key(&declaration) {
                    let arguments = self
                        .node_arguments(index)
                        .iter()
                        .map(|&argument| self.sort(self.nodes[argument as usize].sort))
                        .collect();
                    let result = self.sort(node.sort);
                    self.signatures.insert(declaration, (arguments, result));
                }
            }
        }
    }

    /// Records `declaration`'s signature for an application that `interned` covers;
    /// `index_pending` reads any other application's signature from its node.
    // Inlined, as on the capture's per-node path; see `intern_captured`.
    #[inline(always)]
    fn note_signature(
        &mut self,
        application: IrId,
        declaration: Declaration,
        arguments: &[Sort],
        result: Sort,
    ) {
        if (application.index as usize) < self.interned.len() {
            self.signatures
                .entry(declaration)
                .or_insert_with(|| (arguments.into(), result));
        }
    }

    fn node_arguments(&self, index: usize) -> &[u32] {
        let start = self.nodes[index].arguments as usize;
        let end = self
            .nodes
            .get(index + 1)
            .map_or(self.arguments.len(), |node| node.arguments as usize);
        &self.arguments[start..end]
    }

    fn node_binders(&self, index: usize) -> &[Sort] {
        let start = self.nodes[index].binders as usize;
        let end = self
            .nodes
            .get(index + 1)
            .map_or(self.binders.len(), |node| node.binders as usize);
        &self.binders[start..end]
    }
}

#[cfg(test)]
impl IrId {
    /// The arena index, without the run-specific epoch.
    pub(crate) fn test_index(self) -> u32 {
        self.index
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::session::Session;
    use crate::term::Context;

    #[test]
    fn allocation_binder_scope_extension_returns_capacity() {
        let context = Context::new();
        let arena = IrArena::try_new(context.bool_sort()).unwrap();
        let root = arena.root_scope();
        let sorts = vec![context.bool_sort(); 256];
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            arena.enter_binders(&root, &sorts)
        });
        assert!(matches!(result, Err(IrError::IdExhausted)));
        assert!(root.sorts.is_empty());
        let scope = arena.enter_binders(&root, &sorts).unwrap();
        assert_eq!(scope.sorts, sorts);
    }

    #[test]
    fn allocation_binding_traversal_returns_capacity() {
        let context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let truth = arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let root = arena.root_scope();
        let sorts = vec![boolean; 256];
        let before = arena.len();
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            arena.check_binding(&root, &sorts, truth)
        });
        assert_eq!(result, Err(IrError::IdExhausted));
        assert_eq!(arena.len(), before);
        assert_eq!(arena.check_binding(&root, &sorts, truth), Ok(()));
        assert!(arena
            .intern_quantifier(&root, Quantifier::Forall, &sorts, truth)
            .is_ok());
    }

    #[test]
    fn capture_reservation_failure_preserves_arena_and_id_list() {
        let context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        assert!(arena.reserve_capture(usize::MAX, 0).is_err());
        assert!(arena.reserve_capture(0, usize::MAX).is_err());
        assert_eq!(arena.len(), 0);
        assert!(arena.reserve_capture(2, 3).is_ok());
        let mut ids = IrIdList::with_epoch(arena.epoch());
        assert!(ids.reserve_exact(usize::MAX).is_err());
        assert!(ids.reserve_exact(2).is_ok());
        assert_eq!(ids.len(), 0);
    }

    #[test]
    fn typed_atom_ids_reuse_equivalent_terms_and_reject_wrong_sorts() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let left_sort = context.fresh_sort("Left").unwrap();
        let right_sort = context.fresh_sort("Right").unwrap();
        let left_decl = context.declare("x", &[], left_sort).unwrap();
        let right_decl = context.declare("x", &[], right_sort).unwrap();
        let pred_decl = context.declare("p", &[left_sort], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let left = arena
            .intern_application(left_decl, &[], left_sort, &[])
            .unwrap();
        let right = arena
            .intern_application(right_decl, &[], right_sort, &[])
            .unwrap();
        let pred = arena
            .intern_application(pred_decl, &[left_sort], boolean, &[left])
            .unwrap();
        let equality = arena.intern_equality_atom(left, left).unwrap();
        assert_eq!(arena.intern_equality_atom(left, left), Ok(equality));
        assert_eq!(arena.atom(equality), Ok(AtomKind::Equality(left, left)));
        let boolean_atom = arena.intern_boolean_atom(pred).unwrap();
        assert_eq!(arena.intern_boolean_atom(pred), Ok(boolean_atom));
        assert_eq!(arena.atom(boolean_atom), Ok(AtomKind::Boolean(pred)));
        assert_ne!(equality, boolean_atom);
        assert_eq!(arena.atom_len(), 2);
        assert_eq!(
            arena.intern_equality_atom(left, right),
            Err(IrError::SortMismatch {
                expected: left_sort,
                actual: right_sort,
            })
        );
        assert_eq!(
            arena.intern_boolean_atom(left),
            Err(IrError::SortMismatch {
                expected: boolean,
                actual: left_sort,
            })
        );
        let foreign = IrArena::try_new(boolean).unwrap();
        assert_eq!(foreign.atom(equality), Err(IrError::ForeignEpoch));
    }

    #[test]
    fn park_replace_frees_previous_remains() {
        if std::env::var_os("AXIOM_PARK_REPLACE_CHILD").is_some() {
            let context = Context::new();
            let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
            let before = crate::check_control::PARK_DROP_COUNT.load(Ordering::Relaxed);
            arena.park_check_remains(41u32);
            assert!(arena.check_remains_parked());
            arena.park_check_remains(42u32);
            assert_eq!(
                crate::check_control::PARK_DROP_COUNT.load(Ordering::Relaxed),
                before + 1,
                "the replace must free the previous remains"
            );
            std::process::exit(0);
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "engine::ir::tests::park_replace_frees_previous_remains",
                "--nocapture",
            ])
            .env("AXIOM_PARK_REPLACE_CHILD", "1")
            .env("AXIOM_PARK_DROP_PROBE", "1")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let drops = output
            .stderr
            .windows(b"park-dropped".len())
            .filter(|window| *window == b"park-dropped")
            .count();
        assert_eq!(
            drops, 1,
            "only the previous remains must free on the replace: {output:?}"
        );
    }

    #[test]
    fn second_park_holds_the_second_not_the_first() {
        // Two parks into the same slot with no reclaim between them: the second
        // frees the first and holds the second. A park that keeps the previous
        // remains instead of replacing them still frees exactly one (the
        // displaced allocation) but holds the first; the drop count alone cannot
        // tell them apart, so this inspects which remains the slot holds.
        let context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let before = crate::check_control::PARK_DROP_COUNT.load(Ordering::Relaxed);
        arena.park_check_remains(41u32);
        assert!(arena.check_remains_parked());
        arena.park_check_remains(42u32);
        assert_eq!(
            crate::check_control::PARK_DROP_COUNT.load(Ordering::Relaxed),
            before + 1,
            "the second park must free exactly one remains"
        );
        let parked: &u32 = arena
            .parked_remains_for_test()
            .and_then(|remains| remains.downcast_ref())
            .expect("the second park holds the second remains");
        assert_eq!(
            *parked, 42,
            "the second park must hold the second remains, not the first; saw {parked}"
        );
    }

    #[test]
    fn atoms_keep_the_ids_and_kinds_of_a_first_seen_map() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut values = Vec::new();
        let mut flags = Vec::new();
        for index in 0..40 {
            let value = context.declare(format!("c{index}"), &[], sort).unwrap();
            values.push(arena.intern_application(value, &[], sort, &[]).unwrap());
            let flag = context.declare(format!("p{index}"), &[], boolean).unwrap();
            flags.push(arena.intern_application(flag, &[], boolean, &[]).unwrap());
        }
        let mut ids: std::collections::HashMap<AtomKind, AtomId> = Default::default();
        let mut kinds = Vec::new();
        let mut state = 0x9e37_79b9_u32;
        for _ in 0..600 {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            let left = values[(state >> 8) as usize % values.len()];
            let right = values[(state >> 16) as usize % values.len()];
            let flag = flags[(state >> 24) as usize % flags.len()];
            let (kind, found) = if state & 1 == 0 {
                let (low, high) = if left <= right {
                    (left, right)
                } else {
                    (right, left)
                };
                (
                    AtomKind::Equality(low, high),
                    arena.intern_equality_atom(left, right).unwrap(),
                )
            } else {
                (
                    AtomKind::Boolean(flag),
                    arena.intern_boolean_atom(flag).unwrap(),
                )
            };
            let expected = *ids.entry(kind).or_insert_with(|| {
                kinds.push(kind);
                AtomId {
                    epoch: arena.epoch,
                    index: kinds.len() as u32 - 1,
                }
            });
            assert_eq!(found, expected);
        }
        assert!(kinds.len() > 100);
        assert_eq!(arena.atom_len(), kinds.len());
        for (index, &kind) in kinds.iter().enumerate() {
            let id = AtomId {
                epoch: arena.epoch,
                index: index as u32,
            };
            assert_eq!(arena.atom(id), Ok(kind));
            assert_eq!(arena.atom_id(kind), Some(id));
        }
        let unknown = AtomId {
            epoch: arena.epoch,
            index: kinds.len() as u32,
        };
        assert_eq!(arena.atom(unknown), Err(IrError::UnknownId));
    }

    #[test]
    fn atom_lookups_separate_kinds_orders_and_arenas() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let flag = context.declare("p", &[], boolean).unwrap();
        let other = context.declare("q", &[], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let p = arena.intern_application(flag, &[], boolean, &[]).unwrap();
        let q = arena.intern_application(other, &[], boolean, &[]).unwrap();
        let boolean_atom = arena.intern_boolean_atom(p).unwrap();
        let equality = arena.intern_equality_atom(q, p).unwrap();
        assert_eq!(arena.atom(equality), Ok(AtomKind::Equality(p, q)));
        assert_eq!(arena.atom_id(AtomKind::Equality(p, q)), Some(equality));
        assert_eq!(arena.atom_id(AtomKind::Equality(q, p)), None);
        assert_eq!(arena.atom_id(AtomKind::Boolean(p)), Some(boolean_atom));
        assert_eq!(arena.atom_id(AtomKind::Boolean(q)), None);
        assert_eq!(arena.atom_id(AtomKind::Equality(p, p)), None);

        let beyond = IrId {
            epoch: arena.epoch,
            index: u32::MAX,
        };
        assert_eq!(arena.atom_id(AtomKind::Equality(p, beyond)), None);
        assert_eq!(arena.atom_id(AtomKind::Equality(beyond, p)), None);
        assert_eq!(arena.atom_id(AtomKind::Boolean(beyond)), None);

        let mut foreign = IrArena::try_new(boolean).unwrap();
        let foreign_p = foreign.intern_application(flag, &[], boolean, &[]).unwrap();
        let foreign_q = foreign
            .intern_application(other, &[], boolean, &[])
            .unwrap();
        assert_eq!(foreign_p.index, p.index);
        assert_eq!(arena.atom_id(AtomKind::Boolean(foreign_p)), None);
        assert_eq!(arena.atom_id(AtomKind::Equality(foreign_p, q)), None);
        assert_eq!(arena.atom_id(AtomKind::Equality(p, foreign_q)), None);
        assert_eq!(
            arena.intern_boolean_atom(foreign_p),
            Err(IrError::ForeignEpoch)
        );
        assert_eq!(
            arena.intern_equality_atom(p, foreign_q),
            Err(IrError::ForeignEpoch)
        );
    }

    #[test]
    fn an_id_list_returns_its_ids_and_refuses_two_arenas() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut foreign = IrArena::try_new(boolean).unwrap();
        let mut ids = Vec::new();
        for name in ["p", "q", "r"] {
            let flag = context.declare(name, &[], boolean).unwrap();
            ids.push(arena.intern_application(flag, &[], boolean, &[]).unwrap());
            foreign.intern_application(flag, &[], boolean, &[]).unwrap();
        }
        let listed = [ids[2], ids[0], ids[2], ids[1]];
        let list = IrIdList::new(&listed).unwrap();
        for (at, &id) in listed.iter().enumerate() {
            assert_eq!(list.get(at), id);
        }
        let other = IrId {
            epoch: foreign.epoch,
            index: ids[1].index,
        };
        assert!(foreign.view(other).is_ok());
        assert!(IrIdList::new(&[ids[0], other]).is_none());
        assert!(IrIdList::new(&[other, ids[0]]).is_none());
        assert!(IrIdList::new(&[ids[0], ids[1], other]).is_none());
        assert!(IrIdList::new(&[]).is_some());
    }

    #[test]
    fn push_rejects_an_id_from_a_different_arena() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let foreign = IrArena::try_new(boolean).unwrap();
        let id = arena
            .intern_application(
                context.declare("p", &[], boolean).unwrap(),
                &[],
                boolean,
                &[],
            )
            .unwrap();
        let other = IrId {
            epoch: foreign.epoch,
            index: id.index,
        };
        let mut list = IrIdList::with_epoch(arena.epoch());
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| list.push(other))).is_err()
        );
        assert_eq!(list.len(), 0);
    }

    #[test]
    fn bit_vector_storage_stays_lazy_through_boolean_freezing() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        assert!(arena.bit_vectors.is_none());
        let root = arena
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        assert_eq!(arena.bv_width(root), Err(BvError::NotBitVector(boolean)));
        assert_eq!(
            arena.register_bv_sort(&context, boolean),
            Err(BvError::NotBitVector(boolean))
        );
        let frozen = arena.freeze_bv_problem(&[root]).unwrap();
        assert_eq!(frozen.roots()[0].node, root);
        assert!(frozen.widths().is_empty());
        assert!(arena.bit_vectors.is_none());

        let sort = arena.intern_bv_sort(&mut context, 5).unwrap();
        let store = arena.bit_vectors.as_deref().unwrap() as *const BvStore;
        arena.register_bv_sort(&context, sort).unwrap();
        assert_eq!(
            arena.bit_vectors.as_deref().unwrap() as *const BvStore,
            store
        );
        let word = arena
            .intern_bv_constant(sort, &[true, false, true])
            .unwrap();
        assert_eq!(arena.bv_width(word).unwrap().get(), 5);
        assert_eq!(
            arena.bv_constant_bits(word).unwrap(),
            &[true, false, true, false, false]
        );
    }

    #[test]
    fn a_node_takes_forty_eight_bytes() {
        let boolean = Context::new().bool_sort();
        let arena = IrArena::try_new(boolean).unwrap();
        assert_eq!(arena.node_bytes(), 48);
    }

    #[test]
    fn views_return_the_sorts_and_declarations_of_each_context() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let sorts = [
            first.fresh_sort("U").unwrap(),
            second.fresh_sort("U").unwrap(),
        ];
        assert_eq!(sorts[0].identity_key().2, sorts[1].identity_key().2);
        assert_ne!(sorts[0], sorts[1]);
        let values = [
            first.declare("a", &[], sorts[0]).unwrap(),
            second.declare("a", &[], sorts[1]).unwrap(),
        ];
        let functions = [
            first.declare("f", &[sorts[0]], sorts[0]).unwrap(),
            second.declare("f", &[sorts[1]], sorts[1]).unwrap(),
        ];
        assert_eq!(values[0].identity_key().2, values[1].identity_key().2);
        let terms = [
            first.apply(values[0], &[]).unwrap(),
            second.apply(values[1], &[]).unwrap(),
        ];
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut expected = Vec::new();
        for round in 0..3 {
            for owner in [0, 1, 1, 0] {
                let value = if round == 0 {
                    arena
                        .intern_source_application(
                            terms[owner],
                            values[owner],
                            &[],
                            sorts[owner],
                            &[],
                        )
                        .unwrap()
                } else {
                    arena
                        .intern_application(values[owner], &[], sorts[owner], &[])
                        .unwrap()
                };
                let image = arena
                    .intern_application(functions[owner], &[sorts[owner]], sorts[owner], &[value])
                    .unwrap();
                let same = arena
                    .intern_ground(Operator::Equal, boolean, &[value, image])
                    .unwrap();
                expected.push((value, Operator::Apply(values[owner]), sorts[owner]));
                expected.push((image, Operator::Apply(functions[owner]), sorts[owner]));
                expected.push((same, Operator::Equal, boolean));
            }
        }
        assert_eq!(arena.len(), 12);
        for &(id, operator, sort) in &expected {
            let view = arena.view(id).unwrap();
            assert_eq!(view.kind, IrKind::Ground(operator));
            assert_eq!(view.sort, sort);
        }
        let (mine, theirs) = (expected[0].0, expected[3].0);
        assert_eq!(
            arena.intern_equality_atom(mine, theirs),
            Err(IrError::SortMismatch {
                expected: sorts[0],
                actual: sorts[1],
            })
        );
        assert_eq!(
            arena.intern_application(functions[1], &[sorts[1]], sorts[1], &[mine]),
            Err(IrError::SortMismatch {
                expected: sorts[1],
                actual: sorts[0],
            })
        );
    }

    #[test]
    fn views_return_every_ground_operator() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let [p, q] = ["p", "q"].map(|name| {
            let flag = context.declare(name, &[], boolean).unwrap();
            arena.intern_application(flag, &[], boolean, &[]).unwrap()
        });
        let cases: [(Operator, &[IrId]); 10] = [
            (Operator::BoolConst(false), &[]),
            (Operator::BoolConst(true), &[]),
            (Operator::Equal, &[p, q]),
            (Operator::Distinct, &[p, q]),
            (Operator::Not, &[p]),
            (Operator::And, &[p, q]),
            (Operator::Or, &[p, q]),
            (Operator::Implies, &[p, q]),
            (Operator::Xor, &[p, q]),
            (Operator::Ite, &[p, q, p]),
        ];
        let mut ids = Vec::new();
        for (operator, arguments) in cases {
            let id = arena.intern_ground(operator, boolean, arguments).unwrap();
            assert_eq!(arena.view(id).unwrap().kind, IrKind::Ground(operator));
            assert!(!ids.contains(&id));
            ids.push(id);
        }
    }

    #[test]
    fn views_return_bound_variables_and_quantifiers() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let root = arena.root_scope();
        let outer_scope = arena.enter_binders(&root, &[sort]).unwrap();
        let inner_scope = arena.enter_binders(&outer_scope, &[sort]).unwrap();
        let inner = arena.intern_bound(&inner_scope, 0).unwrap();
        let outer = arena.intern_bound(&inner_scope, 1).unwrap();
        let body = arena
            .intern_ground(Operator::Equal, boolean, &[outer, inner])
            .unwrap();
        let exists = arena
            .intern_quantifier(&outer_scope, Quantifier::Exists, &[sort], body)
            .unwrap();
        let forall = arena
            .intern_quantifier(&root, Quantifier::Forall, &[sort], exists)
            .unwrap();
        for (id, kind, node_sort) in [
            (inner, IrKind::Bound(0), sort),
            (outer, IrKind::Bound(1), sort),
            (exists, IrKind::Exists, boolean),
            (forall, IrKind::Forall, boolean),
        ] {
            let view = arena.view(id).unwrap();
            assert_eq!(view.kind, kind);
            assert_eq!(view.sort, node_sort);
        }
    }

    #[test]
    fn views_tell_a_context_generation_from_the_next() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut seen = Vec::new();
        for _ in 0..2 {
            let sort = context.fresh_sort("U").unwrap();
            let value = context.declare("a", &[], sort).unwrap();
            let id = arena.intern_application(value, &[], sort, &[]).unwrap();
            seen.push((id, sort, value));
            context.reset().unwrap();
        }
        let [(old_id, old_sort, old_value), (id, sort, value)] = seen[..] else {
            unreachable!();
        };
        assert_eq!(old_sort.identity_key().2, sort.identity_key().2);
        assert_eq!(old_value.identity_key().2, value.identity_key().2);
        assert_ne!(old_sort, sort);
        assert_ne!(old_id, id);
        for (id, sort, value) in [(old_id, old_sort, old_value), (id, sort, value)] {
            let view = arena.view(id).unwrap();
            assert_eq!(view.sort, sort);
            assert_eq!(view.kind, IrKind::Ground(Operator::Apply(value)));
        }
    }

    #[test]
    fn a_deferred_application_derives_the_sorts_of_its_node() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let constant = context.declare("a", &[], sort).unwrap();
        let function = context.declare("f", &[sort], sort).unwrap();
        let a = context.apply(constant, &[]).unwrap();
        let f_a = context.apply(function, &[a]).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut capture = |term, declaration, name: &str, arguments: &[Sort], children: &[IrId]| {
            arena
                .intern_captured(
                    term,
                    Operator::Apply(declaration),
                    sort,
                    children,
                    Some(&SnapshotDeclaration {
                        name: name.into(),
                        arguments: arguments.to_vec(),
                        result: sort,
                    }),
                )
                .unwrap()
        };
        let a_id = capture(a, constant, "a", &[], &[]);
        capture(f_a, function, "f", &[sort], &[a_id]);
        assert_eq!(arena.signature_len(), 0);
        let flag = context.declare("p", &[], boolean).unwrap();
        let flag_id = arena.intern_application(flag, &[], boolean, &[]).unwrap();
        assert_eq!(arena.signature_len(), 3);
        assert_eq!(
            arena.intern_application(function, &[boolean], sort, &[flag_id]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(
            arena.intern_application(function, &[sort], boolean, &[a_id]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        let again = arena
            .intern_application(function, &[sort], sort, &[a_id])
            .unwrap();
        assert_eq!(arena.view(again).unwrap().sort, sort);
    }

    #[test]
    fn an_atom_takes_twenty_bytes_of_table_and_list() {
        let boolean = Context::new().bool_sort();
        let arena = IrArena::try_new(boolean).unwrap();
        assert_eq!(arena.atom_entry_bytes(), (12, 8));
    }

    #[test]
    fn sourced_nodes_of_two_contexts_never_share_an_id() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let sorts = [
            first.fresh_sort("U").unwrap(),
            second.fresh_sort("U").unwrap(),
        ];
        assert_eq!(sorts[0].identity_key().2, sorts[1].identity_key().2);
        let values = [
            first.declare("a", &[], sorts[0]).unwrap(),
            second.declare("a", &[], sorts[1]).unwrap(),
        ];
        let terms = [
            first.apply(values[0], &[]).unwrap(),
            second.apply(values[1], &[]).unwrap(),
        ];
        let mut arena = IrArena::try_new(boolean).unwrap();
        let sourced = [
            arena
                .intern_source_application(terms[0], values[0], &[], sorts[0], &[])
                .unwrap(),
            arena
                .intern_source_application(terms[1], values[1], &[], sorts[1], &[])
                .unwrap(),
        ];
        assert_ne!(sourced[0], sourced[1]);
        assert_eq!(
            arena
                .intern_source_application(terms[0], values[0], &[], sorts[0], &[])
                .unwrap(),
            sourced[0]
        );
        assert_eq!(
            arena
                .intern_source_application(terms[1], values[1], &[], sorts[1], &[])
                .unwrap(),
            sourced[1]
        );
        assert_eq!(arena.len(), 2);
        let view = arena.view(sourced[0]).unwrap();
        assert_eq!(view.kind, IrKind::Ground(Operator::Apply(values[0])));
        assert_eq!(view.sort, sorts[0]);
        let view = arena.view(sourced[1]).unwrap();
        assert_eq!(view.kind, IrKind::Ground(Operator::Apply(values[1])));
        assert_eq!(view.sort, sorts[1]);
    }

    #[test]
    fn a_reset_generation_does_not_alias_the_previous() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let old_sort = context.fresh_sort("U").unwrap();
        let old_value = context.declare("a", &[], old_sort).unwrap();
        let old = arena
            .intern_application(old_value, &[], old_sort, &[])
            .unwrap();
        context.reset().unwrap();
        let sort = context.fresh_sort("U").unwrap();
        let value = context.declare("a", &[], sort).unwrap();
        assert_eq!(sort.identity_key().2, old_sort.identity_key().2);
        assert_eq!(value.identity_key().2, old_value.identity_key().2);
        let id = arena.intern_application(value, &[], sort, &[]).unwrap();
        assert_ne!(id, old);
        assert_eq!(arena.intern_application(value, &[], sort, &[]).unwrap(), id);
        assert_eq!(arena.len(), 2);
        assert_eq!(arena.view(old).unwrap().sort, old_sort);
        assert_eq!(
            arena.view(old).unwrap().kind,
            IrKind::Ground(Operator::Apply(old_value))
        );
        assert_eq!(arena.view(id).unwrap().sort, sort);
        assert_eq!(
            arena.view(id).unwrap().kind,
            IrKind::Ground(Operator::Apply(value))
        );
    }

    #[test]
    fn a_captured_node_keeps_a_sort_of_another_context() {
        let mut context = Context::new();
        let mut other = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let foreign = other.fresh_sort("U").unwrap();
        assert_eq!(sort.identity_key().2, foreign.identity_key().2);
        let constant = context.declare("a", &[], sort).unwrap();
        let a = context.apply(constant, &[]).unwrap();
        let signature = |result| SnapshotDeclaration {
            name: "a".into(),
            arguments: Vec::new(),
            result,
        };
        let mut arena = IrArena::try_new(boolean).unwrap();
        let id = arena
            .intern_captured(
                a,
                Operator::Apply(constant),
                foreign,
                &[],
                Some(&signature(foreign)),
            )
            .unwrap();
        let view = arena.view(id).unwrap();
        assert_eq!(view.kind, IrKind::Ground(Operator::Apply(constant)));
        assert_eq!(view.sort, foreign);
        assert_eq!(
            arena
                .intern_captured(
                    a,
                    Operator::Apply(constant),
                    foreign,
                    &[],
                    Some(&signature(foreign))
                )
                .unwrap(),
            id
        );
        let own_id = arena
            .intern_captured(
                a,
                Operator::Apply(constant),
                sort,
                &[],
                Some(&signature(sort)),
            )
            .unwrap();
        assert_ne!(own_id, id);
        assert_eq!(arena.view(own_id).unwrap().sort, sort);
        assert_eq!(arena.len(), 2);
    }

    #[test]
    fn typed_nodes_hash_cons_without_sort_or_declaration_aliases() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let a_sort = context.fresh_sort("A").unwrap();
        let b_sort = context.fresh_sort("B").unwrap();
        let a = context.declare("a", &[], a_sort).unwrap();
        let b = context.declare("b", &[], b_sort).unwrap();
        let a2 = context.declare("a", &[], a_sort).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let first = arena.intern_application(a, &[], a_sort, &[]).unwrap();
        assert_eq!(arena.intern_application(a, &[], a_sort, &[]), Ok(first));
        assert_ne!(
            first,
            arena.intern_application(b, &[], b_sort, &[]).unwrap()
        );
        assert_ne!(
            first,
            arena.intern_application(a2, &[], a_sort, &[]).unwrap()
        );
        let equality = arena
            .intern_ground(Operator::Equal, boolean, &[first, first])
            .unwrap();
        assert_eq!(
            arena.intern_ground(Operator::Equal, boolean, &[first, first]),
            Ok(equality)
        );
        assert_ne!(
            equality,
            arena
                .intern_ground(Operator::Distinct, boolean, &[first, first])
                .unwrap()
        );
        let before = arena.len();
        assert_eq!(
            arena.intern_ground(Operator::Equal, a_sort, &[first, first]),
            Err(IrError::SortMismatch {
                expected: boolean,
                actual: a_sort
            })
        );
        assert_eq!(
            arena.intern_application(a, &[a_sort], a_sort, &[first]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(arena.len(), before);
        for index in 0..arena.len() as u32 {
            let id = arena.id(index).unwrap();
            assert!(arena
                .view(id)
                .unwrap()
                .arguments()
                .all(|child| child.index < index));
        }
    }

    #[test]
    fn repeated_declaration_shapes_have_one_id_per_identity() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sorts = [
            context.fresh_sort("S").unwrap(),
            context.fresh_sort("S").unwrap(),
        ];
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut ids = std::collections::HashSet::new();
        for &sort in &sorts {
            for _ in 0..32 {
                let declaration = context.declare("same", &[], sort).unwrap();
                let id = arena
                    .intern_application(declaration, &[], sort, &[])
                    .unwrap();
                assert!(ids.insert(id));
                for _ in 0..3 {
                    assert_eq!(
                        arena.intern_application(declaration, &[], sort, &[]),
                        Ok(id)
                    );
                }
            }
        }
        assert_eq!(ids.len(), 64);
        assert_eq!(arena.len(), 64);
    }

    #[test]
    fn de_bruijn_binders_share_alpha_equivalent_trees_and_preserve_nesting() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let other = context.fresh_sort("V").unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let root = arena.root_scope();
        let x_scope = arena.enter_binders(&root, &[sort]).unwrap();
        let x = arena.intern_bound(&x_scope, 0).unwrap();
        let body = arena
            .intern_ground(Operator::Equal, boolean, &[x, x])
            .unwrap();
        let first = arena
            .intern_quantifier(&root, Quantifier::Forall, &[sort], body)
            .unwrap();
        let renamed_scope = arena.enter_binders(&root, &[sort]).unwrap();
        let y = arena.intern_bound(&renamed_scope, 0).unwrap();
        let renamed_body = arena
            .intern_ground(Operator::Equal, boolean, &[y, y])
            .unwrap();
        assert_eq!(x, y);
        assert_eq!(body, renamed_body);
        assert_eq!(
            arena.intern_quantifier(&root, Quantifier::Forall, &[sort], renamed_body),
            Ok(first)
        );
        let other_scope = arena.enter_binders(&root, &[other]).unwrap();
        let other_bound = arena.intern_bound(&other_scope, 0).unwrap();
        let other_body = arena
            .intern_ground(Operator::Equal, boolean, &[other_bound, other_bound])
            .unwrap();
        assert_ne!(
            first,
            arena
                .intern_quantifier(&root, Quantifier::Forall, &[other], other_body)
                .unwrap()
        );
        let nested_scope = arena.enter_binders(&x_scope, &[sort]).unwrap();
        let inner = arena.intern_bound(&nested_scope, 0).unwrap();
        let outer = arena.intern_bound(&nested_scope, 1).unwrap();
        assert_ne!(inner, outer);
        let nested_body = arena
            .intern_ground(Operator::Equal, boolean, &[outer, inner])
            .unwrap();
        assert_eq!(
            arena.intern_quantifier(&root, Quantifier::Forall, &[sort], nested_body),
            Err(IrError::UnboundVariable(1))
        );
        assert_eq!(
            arena.intern_quantifier(&root, Quantifier::Forall, &[other], body),
            Err(IrError::SortMismatch {
                expected: other,
                actual: sort
            })
        );
        let exists = arena
            .intern_quantifier(&x_scope, Quantifier::Exists, &[sort], nested_body)
            .unwrap();
        let forall = arena
            .intern_quantifier(&root, Quantifier::Forall, &[sort], exists)
            .unwrap();
        assert_eq!(arena.view(forall).unwrap().binders(), &[sort]);
        assert_eq!(
            arena.view(exists).unwrap().arguments().collect::<Vec<_>>(),
            [nested_body]
        );
        assert_ne!(
            forall,
            arena
                .intern_quantifier(&root, Quantifier::Exists, &[sort], exists)
                .unwrap()
        );
    }

    #[test]
    fn source_identity_hash_collisions_preserve_descriptors_and_incarnations() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let source = context.bool_const(true).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let truth = arena
            .intern_source_ground(source, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let falsity = arena
            .intern_source_ground(source, Operator::BoolConst(false), boolean, &[])
            .unwrap();
        assert_ne!(truth, falsity);
        let first = arena
            .intern_source_ground(source, Operator::Not, boolean, &[truth])
            .unwrap();
        let second = arena
            .intern_source_ground(source, Operator::Not, boolean, &[falsity])
            .unwrap();
        assert_ne!(first, second);
        assert_eq!(
            arena.intern_source_ground(source, Operator::Not, boolean, &[truth]),
            Ok(first)
        );
        assert_ne!(
            truth,
            arena
                .intern_ground(Operator::BoolConst(true), boolean, &[])
                .unwrap()
        );

        let keep = context.storage_stats().live_terms;
        let retired = context.not(source).unwrap();
        let retained = arena
            .intern_source_ground(retired, Operator::Not, boolean, &[truth])
            .unwrap();
        context.discard_term_tail(keep).unwrap();
        let replacement = context.bool_const(false).unwrap();
        assert_eq!(retired.identity_key().3, replacement.identity_key().3);
        assert_ne!(retired, replacement);
        let replaced = arena
            .intern_source_ground(replacement, Operator::Not, boolean, &[truth])
            .unwrap();
        assert_ne!(retained, replaced);
        assert_eq!(
            arena.intern_source_ground(retired, Operator::Not, boolean, &[truth]),
            Ok(retained)
        );
        assert_eq!(
            arena
                .view(retained)
                .unwrap()
                .arguments()
                .collect::<Vec<_>>(),
            [truth]
        );
    }

    const COLLISION_OWNER: u32 = 1;
    const COLLISION_INDEX: u32 = 5;

    fn collision_tag(incarnation: u64) -> u32 {
        let owner = NonZeroU32::new(COLLISION_OWNER).unwrap();
        IrArena::tag(
            NodeKind::BoolConst(true),
            Owned { owner, index: 0 },
            Some(SourceKey {
                owner,
                index: COLLISION_INDEX,
                incarnation,
            }),
            [].iter().copied(),
            &[],
        )
    }

    #[test]
    fn sourced_tag_collision_keeps_distinct_incarnations_apart() {
        const FIRST: u64 = 0x009C_5350_E0FD_E0B3;
        const SECOND: u64 = 0xA88E_9BCB_0D98_6CCF;
        assert_eq!(
            collision_tag(FIRST),
            collision_tag(SECOND),
            "the collision pair is stale: re-run sourced_tag_collision_search"
        );
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let constant = context.declare("c", &[], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let term = |incarnation: u64| Term::from_identity_key((0, 0, incarnation, COLLISION_INDEX));
        let first = arena
            .intern_source_application(term(FIRST), constant, &[], boolean, &[])
            .unwrap();
        let second = arena
            .intern_source_application(term(SECOND), constant, &[], boolean, &[])
            .unwrap();
        assert_ne!(first, second);
        assert_eq!(arena.len(), 2);
        assert_eq!(
            arena.intern_source_application(term(FIRST), constant, &[], boolean, &[]),
            Ok(first)
        );
        assert_eq!(
            arena.intern_source_application(term(SECOND), constant, &[], boolean, &[]),
            Ok(second)
        );
        assert_eq!(
            arena.view(first).unwrap().kind,
            IrKind::Ground(Operator::Apply(constant))
        );
        assert_eq!(
            arena.view(second).unwrap().kind,
            IrKind::Ground(Operator::Apply(constant))
        );
    }

    #[test]
    #[ignore = "prints a new colliding pair after the tag hash changes"]
    fn sourced_tag_collision_search() {
        let mut seen = FxHashMap::default();
        let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
        for _ in 0..(1 << 21) {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            if let Some(first) = seen.insert(collision_tag(state), state) {
                println!(
                    "owner {COLLISION_OWNER}, index {COLLISION_INDEX}: \
                     incarnations {first:#x} and {state:#x} collide"
                );
                return;
            }
        }
        panic!("no colliding pair in {} draws", 1 << 21);
    }

    #[test]
    fn source_identity_retains_context_and_generation_across_owner_switches() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let source = first.bool_const(true).unwrap();
        let alien = second.bool_const(true).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let original = arena
            .intern_source_ground(source, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let foreign = arena
            .intern_source_ground(alien, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        assert_ne!(original, foreign);
        assert_eq!(source.identity_key().2, alien.identity_key().2);
        assert_eq!(source.identity_key().3, alien.identity_key().3);
        first.reset().unwrap();
        let replacement = first.bool_const(true).unwrap();
        let reset = arena
            .intern_source_ground(replacement, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        assert_ne!(original, reset);
        assert_eq!(source.identity_key().3, replacement.identity_key().3);
        for (term, id) in [(source, original), (alien, foreign), (replacement, reset)] {
            assert_eq!(
                arena.intern_source_ground(term, Operator::BoolConst(true), boolean, &[]),
                Ok(id)
            );
        }
        assert_eq!(arena.len(), 3);
    }

    /// A Boolean constant, its negation and `p(constant)`, each interned once under its own source.
    fn intern_sources(
        arena: &mut IrArena,
        context: &mut Context,
        declaration: Declaration,
    ) -> [(Term, IrId); 3] {
        let boolean = context.bool_sort();
        let truth = context.bool_const(true).unwrap();
        let negation = context.not(truth).unwrap();
        let application = context.apply(declaration, &[truth]).unwrap();
        let truth_id = arena
            .intern_source_ground(truth, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let negation_id = arena
            .intern_source_ground(negation, Operator::Not, boolean, &[truth_id])
            .unwrap();
        let application_id = arena
            .intern_captured(
                application,
                Operator::Apply(declaration),
                boolean,
                &[truth_id],
                Some(&SnapshotDeclaration {
                    name: "p".into(),
                    arguments: vec![boolean],
                    result: boolean,
                }),
            )
            .unwrap();
        [
            (truth, truth_id),
            (negation, negation_id),
            (application, application_id),
        ]
    }

    #[test]
    fn new_sources_enter_the_tables_at_the_first_lookup() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let declaration = context.declare("p", &[boolean], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let [(truth, truth_id), (negation, negation_id), (_, application_id)] =
            intern_sources(&mut arena, &mut context, declaration);
        assert_eq!(arena.len(), 3);
        assert_eq!((arena.indexed_len(), arena.signature_len()), (0, 0));

        assert_eq!(
            arena.intern_source_ground(negation, Operator::Not, boolean, &[truth_id]),
            Ok(negation_id)
        );
        assert_eq!((arena.indexed_len(), arena.signature_len()), (3, 1));

        let falsity = context.bool_const(false).unwrap();
        let falsity_id = arena
            .intern_source_ground(falsity, Operator::BoolConst(false), boolean, &[])
            .unwrap();
        assert_eq!((arena.len(), arena.indexed_len()), (4, 3));
        for (term, operator, id) in [
            (falsity, Operator::BoolConst(false), falsity_id),
            (truth, Operator::BoolConst(true), truth_id),
        ] {
            assert_eq!(
                arena.intern_source_ground(term, operator, boolean, &[]),
                Ok(id)
            );
        }
        assert_eq!((arena.len(), arena.indexed_len()), (4, 4));
        assert_eq!(
            arena.view(application_id).unwrap().kind,
            IrKind::Ground(Operator::Apply(declaration))
        );
    }

    #[test]
    fn a_long_run_of_new_sources_stays_out_of_the_tables() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut term = context.bool_const(true).unwrap();
        let mut id = arena
            .intern_source_ground(term, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let mut chain = vec![(term, id, None)];
        for _ in 0..200 {
            let child = id;
            term = context.not(term).unwrap();
            id = arena
                .intern_source_ground(term, Operator::Not, boolean, &[child])
                .unwrap();
            chain.push((term, id, Some(child)));
        }
        assert_eq!((arena.len(), arena.indexed_len()), (201, 0));
        for &(term, id, child) in chain.iter().rev() {
            let found = match child {
                Some(child) => arena.intern_source_ground(term, Operator::Not, boolean, &[child]),
                None => arena.intern_source_ground(term, Operator::BoolConst(true), boolean, &[]),
            };
            assert_eq!(found, Ok(id));
        }
        assert_eq!((arena.len(), arena.indexed_len()), (201, 201));
    }

    #[test]
    fn each_source_owner_proves_its_own_sources_new() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let source = first.bool_const(true).unwrap();
        let alien = second.bool_const(true).unwrap();
        assert_eq!(source.identity_key().3, alien.identity_key().3);
        let mut arena = IrArena::try_new(boolean).unwrap();
        let original = arena
            .intern_source_ground(source, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let foreign = arena
            .intern_source_ground(alien, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let later = first.bool_const(false).unwrap();
        let later_id = arena
            .intern_source_ground(later, Operator::BoolConst(false), boolean, &[])
            .unwrap();
        assert_eq!((arena.len(), arena.indexed_len()), (3, 0));
        for (term, value, id) in [
            (alien, true, foreign),
            (source, true, original),
            (later, false, later_id),
        ] {
            assert_eq!(
                arena.intern_source_ground(term, Operator::BoolConst(value), boolean, &[]),
                Ok(id)
            );
        }
        assert_eq!((arena.len(), arena.indexed_len()), (3, 3));
    }

    #[test]
    fn presence_beyond_the_first_word_survives_an_owner_switch() {
        let mut first = Context::new();
        let mut second = Context::new();
        let boolean = first.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let mut term = first.bool_const(true).unwrap();
        let mut id = arena
            .intern_source_ground(term, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let mut chain = vec![(term, id, None)];
        for _ in 0..2 * u64::BITS {
            let child = id;
            term = first.not(term).unwrap();
            id = arena
                .intern_source_ground(term, Operator::Not, boolean, &[child])
                .unwrap();
            chain.push((term, id, Some(child)));
        }
        assert!(term.identity_key().3 >= 2 * u64::BITS);
        let alien = second.bool_const(true).unwrap();
        arena
            .intern_source_ground(alien, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let length = chain.len() + 1;
        assert_eq!((arena.len(), arena.indexed_len()), (length, 0));
        for &(term, id, child) in &chain {
            let found = match child {
                Some(child) => arena.intern_source_ground(term, Operator::Not, boolean, &[child]),
                None => arena.intern_source_ground(term, Operator::BoolConst(true), boolean, &[]),
            };
            assert_eq!(found, Ok(id));
        }
        assert_eq!((arena.len(), arena.indexed_len()), (length, length));
    }

    #[test]
    fn deferred_nodes_keep_the_ids_of_immediate_lookups() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let truth = context.bool_const(true).unwrap();
        let falsity = context.bool_const(false).unwrap();
        let negation = context.not(truth).unwrap();
        // The last two steps reuse a source under another descriptor.
        let steps = [
            (truth, Operator::BoolConst(true), None),
            (falsity, Operator::BoolConst(false), None),
            (negation, Operator::Not, Some(0)),
            (truth, Operator::BoolConst(false), None),
            (negation, Operator::Not, Some(1)),
        ];
        let run = |immediate: bool| {
            let mut arena = IrArena::try_new(boolean).unwrap();
            let mut ids: Vec<IrId> = Vec::new();
            for (term, operator, argument) in steps {
                let arguments: Vec<IrId> = argument.map(|index| ids[index]).into_iter().collect();
                let id = arena
                    .intern_source_ground(term, operator, boolean, &arguments)
                    .unwrap();
                if immediate {
                    assert_eq!(
                        arena.intern_source_ground(term, operator, boolean, &arguments),
                        Ok(id)
                    );
                    assert_eq!(arena.indexed_len(), arena.len());
                }
                ids.push(id);
            }
            for (&id, (term, operator, argument)) in ids.iter().zip(steps) {
                let arguments: Vec<IrId> = argument.map(|index| ids[index]).into_iter().collect();
                assert_eq!(
                    arena.intern_source_ground(term, operator, boolean, &arguments),
                    Ok(id)
                );
            }
            assert_eq!(arena.indexed_len(), arena.len());
            ids.into_iter().map(|id| id.index).collect::<Vec<_>>()
        };
        assert_eq!(run(false), run(true));
        assert_eq!(run(false), [0, 1, 2, 3, 4]);
    }

    #[test]
    fn captured_signatures_reject_a_later_mismatch() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let declaration = context.declare("p", &[boolean], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let [(truth, truth_id), _, (application, application_id)] =
            intern_sources(&mut arena, &mut context, declaration);
        assert_eq!(
            arena.intern_application(declaration, &[], boolean, &[]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(
            arena.intern_source_application(
                application,
                declaration,
                &[boolean],
                boolean,
                &[truth_id]
            ),
            Ok(application_id)
        );
        assert_eq!(arena.signature_len(), 1);

        let sort = context.fresh_sort("U").unwrap();
        let function = context.declare("f", &[boolean], sort).unwrap();
        let value = context.apply(function, &[truth]).unwrap();
        let value_id = arena
            .intern_captured(
                value,
                Operator::Apply(function),
                sort,
                &[truth_id],
                Some(&SnapshotDeclaration {
                    name: "f".into(),
                    arguments: vec![boolean],
                    result: sort,
                }),
            )
            .unwrap();
        assert_eq!(arena.signature_len(), 1);
        assert_eq!(
            arena.intern_application(function, &[boolean], boolean, &[truth_id]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(
            arena.intern_source_application(value, function, &[boolean], sort, &[truth_id]),
            Ok(value_id)
        );
        assert_eq!(arena.signature_len(), 2);
    }

    #[test]
    fn a_captured_application_added_by_a_lookup_records_its_signature() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let declaration = context.declare("p", &[boolean], boolean).unwrap();
        let other = context.declare("q", &[boolean], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let [_, (_, truth_id), (application, application_id)] =
            intern_sources(&mut arena, &mut context, declaration);
        let other_id = arena
            .intern_captured(
                application,
                Operator::Apply(other),
                boolean,
                &[truth_id],
                Some(&SnapshotDeclaration {
                    name: "q".into(),
                    arguments: vec![boolean],
                    result: boolean,
                }),
            )
            .unwrap();
        assert_ne!(other_id, application_id);
        assert_eq!(
            (arena.len(), arena.indexed_len(), arena.signature_len()),
            (4, 4, 2)
        );
        assert_eq!(
            arena.intern_application(other, &[], boolean, &[]),
            Err(IrError::DeclarationSignatureMismatch)
        );
    }

    #[test]
    fn a_checked_signature_survives_a_deferred_capture_of_its_declaration() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let declaration = context.declare("p", &[boolean], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let nullary = arena
            .intern_application(declaration, &[], boolean, &[])
            .unwrap();
        let [(_, truth_id), _, (_, application_id)] =
            intern_sources(&mut arena, &mut context, declaration);
        assert_ne!(application_id, nullary);
        assert_eq!((arena.len(), arena.indexed_len()), (4, 1));
        assert_eq!(
            arena.intern_application(declaration, &[], boolean, &[]),
            Ok(nullary)
        );
        assert_eq!(
            arena.intern_application(declaration, &[boolean], boolean, &[truth_id]),
            Err(IrError::DeclarationSignatureMismatch)
        );
    }

    #[test]
    fn a_deferred_signature_keeps_its_argument_order() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let sort = context.fresh_sort("U").unwrap();
        let constant = context.declare("a", &[], sort).unwrap();
        let function = context.declare("f", &[sort, boolean], boolean).unwrap();
        let value = context.apply(constant, &[]).unwrap();
        let truth = context.bool_const(true).unwrap();
        let application = context.apply(function, &[value, truth]).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let value_id = arena
            .intern_source_application(value, constant, &[], sort, &[])
            .unwrap();
        let truth_id = arena
            .intern_source_ground(truth, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let application_id = arena
            .intern_captured(
                application,
                Operator::Apply(function),
                boolean,
                &[value_id, truth_id],
                Some(&SnapshotDeclaration {
                    name: "f".into(),
                    arguments: vec![sort, boolean],
                    result: boolean,
                }),
            )
            .unwrap();
        assert_eq!((arena.len(), arena.indexed_len()), (3, 0));
        assert_eq!(
            arena.intern_application(function, &[boolean, sort], boolean, &[truth_id, value_id]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(
            arena.intern_source_application(
                application,
                function,
                &[sort, boolean],
                boolean,
                &[value_id, truth_id]
            ),
            Ok(application_id)
        );
    }

    #[test]
    fn source_interning_checks_children_and_signatures_before_reuse() {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let source = context.bool_const(true).unwrap();
        let declaration = context.declare("p", &[boolean], boolean).unwrap();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let truth = arena
            .intern_source_ground(source, Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let application = arena
            .intern_source_application(source, declaration, &[boolean], boolean, &[truth])
            .unwrap();
        let mut foreign = IrArena::try_new(boolean).unwrap();
        let foreign_truth = foreign
            .intern_ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        let unknown = IrId {
            epoch: truth.epoch,
            index: u32::MAX,
        };
        let count = arena.len();
        for (child, error) in [
            (foreign_truth, IrError::ForeignEpoch),
            (unknown, IrError::UnknownId),
        ] {
            assert_eq!(
                arena.intern_source_ground(source, Operator::Not, boolean, &[child]),
                Err(error)
            );
            assert_eq!(
                arena.intern_source_application(source, declaration, &[boolean], boolean, &[child]),
                Err(error)
            );
        }
        assert_eq!(
            arena.intern_source_application(source, declaration, &[], boolean, &[]),
            Err(IrError::DeclarationSignatureMismatch)
        );
        assert_eq!(
            arena.intern_source_application(source, declaration, &[boolean], boolean, &[]),
            Err(IrError::Arity {
                expected: Arity::Exact(1),
                actual: 0
            })
        );
        assert_eq!(arena.len(), count);
        assert_eq!(
            arena.intern_source_application(source, declaration, &[boolean], boolean, &[truth]),
            Ok(application)
        );
    }

    #[test]
    fn scope_and_epoch_reject_invalid_ids_without_reuse() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let root = arena.root_scope();
        assert_eq!(
            arena.intern_bound(&root, 0),
            Err(IrError::UnboundVariable(0))
        );
        session.push(1).unwrap();
        let old_decl = session.declare("p", &[], boolean).unwrap();
        let old = arena
            .intern_application(old_decl, &[], boolean, &[])
            .unwrap();
        session.pop(1).unwrap();
        let new_decl = session.declare("p", &[], boolean).unwrap();
        let new = arena
            .intern_application(new_decl, &[], boolean, &[])
            .unwrap();
        assert_ne!(old, new);
        assert_eq!(
            arena.view(old).unwrap().kind,
            IrKind::Ground(Operator::Apply(old_decl))
        );
        assert_eq!(
            arena
                .view(IrId {
                    epoch: old.epoch,
                    index: u32::MAX
                })
                .err(),
            Some(IrError::UnknownId)
        );
        for index in arena.len() as u32..arena.len() as u32 + 8 {
            assert_eq!(arena.id(index), Err(IrError::UnknownId));
        }
        let before = arena.len();
        assert_eq!(
            arena.intern_ground(
                Operator::Not,
                boolean,
                &[IrId {
                    epoch: old.epoch,
                    index: u32::MAX
                }]
            ),
            Err(IrError::UnknownId)
        );
        assert_eq!(arena.len(), before);
        session.reset().unwrap();
        let mut next = IrArena::try_new(session.bool_sort()).unwrap();
        assert_eq!(next.view(old).err(), Some(IrError::ForeignEpoch));
        assert_eq!(next.intern_bound(&root, 0), Err(IrError::ForeignEpoch));
        let truth = next
            .intern_ground(Operator::BoolConst(true), session.bool_sort(), &[])
            .unwrap();
        assert_eq!(next.id(0), Ok(truth));
        assert_ne!(truth, old);
        assert_eq!(arena.view(old).unwrap().sort, boolean);
    }
}

mod uf_view;

pub(crate) use bv::{BvRootOccurrence, BvSourceNode};
