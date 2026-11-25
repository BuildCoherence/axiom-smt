use super::hash::{FxHashMap, FxHashSet};
mod inspection;
#[cfg(test)]
pub(crate) use inspection::differential as inspection_differential;
pub(crate) use inspection::InspectionPass;
use std::collections::hash_map::Entry;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

static NEXT_ANSWER_LEDGER_ID: AtomicU64 = AtomicU64::new(1);

use super::lit::Lit;
use crate::engine::ir::IrId;
use crate::query::{QueryCaptureIdentity, QuerySnapshot, ScopeIdentity};
use crate::session::AssertionId;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum PassDiscipline {
    Local,
    Scoped,
    SingleQuery,
}

pub(crate) trait DeclaredPass {
    const DISCIPLINE: PassDiscipline;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArtifactError {
    AnswerContextMismatch,
    EmptyProvenance,
    DuplicateSupport(AssertionId),
    MissingSupport(AssertionId),
    RetiredSupport(AssertionId),
    AlienSupport(AssertionId),
    AlienProvenanceOwner,
    MissingIrCapture,
    AssumptionCountMismatch,
    AssumptionOrdinalOverflow,
    MissingAssumptionOccurrence,
    DisciplineContextMismatch,
    DuplicateAnswerSlot(u32),
    DuplicateReconstruction(IrId),
    InconsistentReconstruction(IrId),
    IncompatibleScopedContexts,
    IncompatibleSingleQueryContexts,
    MissingReconstruction(IrId),
    ReconstructionCycle(IrId),
    ReconstructionSortMismatch(IrId),
    UnknownArtifact,
    UnknownAnswerSlot(u32),
    UnknownReconstructionId(IrId),
    UnknownArtifactId(u32),
    SuspectLedger,
    InvalidPhysicalGuard,
    InvalidRetainedContext,
    JoinShapeMismatch,
    AntecedentSpaceExhausted,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArtifactInspectionError {
    Artifact(ArtifactError),
    Stopped(crate::check_control::StopReason),
}

impl From<ArtifactError> for ArtifactInspectionError {
    fn from(error: ArtifactError) -> Self {
        Self::Artifact(error)
    }
}

impl From<crate::check_control::StopReason> for ArtifactInspectionError {
    fn from(error: crate::check_control::StopReason) -> Self {
        Self::Stopped(error)
    }
}

impl ArtifactError {
    pub(crate) fn is_reconstruction(&self) -> bool {
        matches!(
            self,
            Self::DuplicateAnswerSlot(_)
                | Self::DuplicateReconstruction(_)
                | Self::InconsistentReconstruction(_)
                | Self::MissingReconstruction(_)
                | Self::ReconstructionCycle(_)
                | Self::ReconstructionSortMismatch(_)
                | Self::UnknownAnswerSlot(_)
                | Self::UnknownReconstructionId(_)
        )
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ProvenanceSet {
    owner: u64,
    ids: AssertionSupport,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum AssertionSupport {
    Empty,
    One(AssertionId),
    Two([AssertionId; 2]),
    Many(Arc<Vec<AssertionId>>),
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct CompositionWork {
    pub(super) compositions: usize,
    pub(super) membership_comparisons: usize,
    pub(super) merged_ids: usize,
}

#[cfg(test)]
std::thread_local! {
    static COMPOSITION_WORK: std::cell::Cell<CompositionWork> = const {
        std::cell::Cell::new(CompositionWork {
            compositions: 0,
            membership_comparisons: 0,
            merged_ids: 0,
        })
    };
}

#[cfg(test)]
pub(super) fn take_composition_work() -> CompositionWork {
    COMPOSITION_WORK.with(|work| work.replace(CompositionWork::default()))
}

impl AssertionSupport {
    fn from_sorted(ids: Vec<AssertionId>) -> Self {
        match ids.as_slice() {
            [] => Self::Empty,
            &[id] => Self::One(id),
            &[first, second] => Self::Two([first, second]),
            _ => Self::Many(Arc::new(ids)),
        }
    }

    fn as_slice(&self) -> &[AssertionId] {
        match self {
            Self::Empty => &[],
            Self::One(id) => std::slice::from_ref(id),
            Self::Two(ids) => ids,
            Self::Many(ids) => ids,
        }
    }

    fn shares_storage(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Empty, Self::Empty) => true,
            (Self::One(left), Self::One(right)) => left == right,
            (Self::Two(left), Self::Two(right)) => left == right,
            (Self::Many(left), Self::Many(right)) => Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

impl ProvenanceSet {
    #[cfg(test)]
    pub(super) fn support_weak_for_test(&self) -> Option<std::sync::Weak<Vec<AssertionId>>> {
        match &self.ids {
            AssertionSupport::Many(ids) => Some(Arc::downgrade(ids)),
            _ => None,
        }
    }

    pub(crate) fn for_snapshot(
        support: impl IntoIterator<Item = AssertionId>,
        snapshot: &QuerySnapshot,
    ) -> Result<Self, ArtifactError> {
        let mut ids = support.into_iter().collect::<Vec<_>>();
        ids.sort_unstable();
        if let Some(duplicate) = ids
            .windows(2)
            .find(|pair| pair[0] == pair[1])
            .map(|pair| pair[0])
        {
            return Err(ArtifactError::DuplicateSupport(duplicate));
        }
        if ids.is_empty() {
            return Err(ArtifactError::EmptyProvenance);
        }
        let provenance = Self {
            owner: snapshot.owner(),
            ids: AssertionSupport::from_sorted(ids),
        };
        provenance.validate_for(snapshot)?;
        Ok(provenance)
    }

    pub(super) fn for_assumption(
        snapshot: &QuerySnapshot,
        ordinal: usize,
    ) -> Result<Self, ArtifactError> {
        if snapshot.assumptions().get(ordinal).is_none() {
            return Err(ArtifactError::MissingAssumptionOccurrence);
        }
        Ok(Self {
            owner: snapshot.owner(),
            ids: AssertionSupport::Empty,
        })
    }

    pub(super) fn for_local_scaffolding(snapshot: &QuerySnapshot) -> Self {
        Self {
            owner: snapshot.owner(),
            ids: AssertionSupport::Empty,
        }
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        if self.owner != snapshot.owner() {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        for &id in self.ids.as_slice() {
            validate_assertion(id, snapshot)?;
        }
        Ok(())
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn union(&self, other: &Self) -> Result<Self, ArtifactError> {
        let mut result = self.clone();
        result.union_assign(other)?;
        Ok(result)
    }

    fn union_assign(&mut self, other: &Self) -> Result<(), ArtifactError> {
        if self.owner != other.owner {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        if other.ids.as_slice().is_empty() || self.ids.shares_storage(&other.ids) {
            return Ok(());
        }
        if self.ids.as_slice().is_empty() {
            self.ids = other.ids.clone();
            return Ok(());
        }
        if self.ids.as_slice() == other.ids.as_slice() {
            return Ok(());
        }
        if self.ids.as_slice().last() < other.ids.as_slice().first() {
            match &mut self.ids {
                AssertionSupport::One(id) => {
                    if let [other] = other.ids.as_slice() {
                        self.ids = AssertionSupport::Two([*id, *other]);
                        return Ok(());
                    }
                    let mut ids = Vec::with_capacity(1 + other.ids.as_slice().len());
                    ids.push(*id);
                    ids.extend_from_slice(other.ids.as_slice());
                    self.ids = AssertionSupport::Many(Arc::new(ids));
                }
                AssertionSupport::Two(current) => {
                    let mut ids = Vec::with_capacity(2 + other.ids.as_slice().len());
                    ids.extend_from_slice(current);
                    ids.extend_from_slice(other.ids.as_slice());
                    self.ids = AssertionSupport::Many(Arc::new(ids));
                }
                AssertionSupport::Many(ids) => {
                    Arc::make_mut(ids).extend_from_slice(other.ids.as_slice());
                }
                AssertionSupport::Empty => unreachable!(),
            }
            return Ok(());
        }
        if self.contains(other) {
            return Ok(());
        }
        let left_ids = self.ids.as_slice();
        let right_ids = other.ids.as_slice();
        let mut ids = Vec::with_capacity(left_ids.len() + right_ids.len());
        let (mut left, mut right) = (0, 0);
        while left < left_ids.len() || right < right_ids.len() {
            let next = match (left_ids.get(left), right_ids.get(right)) {
                (Some(&a), Some(&b)) if a < b => {
                    left += 1;
                    a
                }
                (Some(&a), Some(&b)) if b < a => {
                    right += 1;
                    b
                }
                (Some(&a), Some(_)) => {
                    left += 1;
                    right += 1;
                    a
                }
                (Some(&a), None) => {
                    left += 1;
                    a
                }
                (None, Some(&b)) => {
                    right += 1;
                    b
                }
                (None, None) => unreachable!(),
            };
            #[cfg(test)]
            COMPOSITION_WORK.with(|work| {
                let mut count = work.get();
                count.merged_ids += 1;
                work.set(count);
            });
            ids.push(next);
        }
        self.ids = AssertionSupport::from_sorted(ids);
        Ok(())
    }

    fn contains(&self, other: &Self) -> bool {
        if self.ids.shares_storage(&other.ids) {
            return true;
        }
        Self::contains_ids(self.ids.as_slice(), other.ids.as_slice())
    }

    fn contains_ids(left_ids: &[AssertionId], right_ids: &[AssertionId]) -> bool {
        if right_ids.len() > left_ids.len() {
            return false;
        }
        if right_ids.len() <= 2 {
            right_ids.iter().all(|id| {
                left_ids
                    .binary_search_by(|candidate| {
                        #[cfg(test)]
                        COMPOSITION_WORK.with(|work| {
                            let mut count = work.get();
                            count.membership_comparisons += 1;
                            work.set(count);
                        });
                        candidate.cmp(id)
                    })
                    .is_ok()
            })
        } else {
            let mut candidates = left_ids.iter();
            right_ids.iter().all(|id| {
                candidates.by_ref().find(|&candidate| {
                    #[cfg(test)]
                    COMPOSITION_WORK.with(|work| {
                        let mut count = work.get();
                        count.membership_comparisons += 1;
                        work.set(count);
                    });
                    candidate >= id
                }) == Some(id)
            })
        }
    }

    pub(crate) fn as_slice(&self) -> &[AssertionId] {
        self.ids.as_slice()
    }
}

fn validate_assertion(id: AssertionId, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
    if id.owner() != snapshot.owner() {
        return Err(ArtifactError::AlienSupport(id));
    }
    if snapshot.contains_assertion(id) {
        return Ok(());
    }
    if id.index() < snapshot.assertion_high_water() {
        Err(ArtifactError::RetiredSupport(id))
    } else {
        Err(ArtifactError::MissingSupport(id))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ScopeToken(Arc<ScopeIdentity>);

impl PartialEq for ScopeToken {
    fn eq(&self, other: &Self) -> bool {
        self.0.owner == other.0.owner && self.0.id == other.0.id
    }
}

impl Eq for ScopeToken {}

impl ScopeToken {
    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn from_identity(identity: Arc<ScopeIdentity>) -> Self {
        Self(identity)
    }
    pub(crate) fn for_snapshot(snapshot: &QuerySnapshot) -> Self {
        Self(Arc::clone(snapshot.scope()))
    }

    pub(crate) fn for_assertion(
        snapshot: &QuerySnapshot,
        id: AssertionId,
    ) -> Result<Self, ArtifactError> {
        snapshot
            .assertion_scope(id)
            .map(|scope| Self(Arc::clone(scope)))
            .ok_or(ArtifactError::MissingSupport(id))
    }

    #[cfg(test)]
    pub(crate) fn identity(&self) -> &Arc<ScopeIdentity> {
        &self.0
    }

    pub(crate) fn scope_id(&self) -> u64 {
        self.0.id
    }

    pub(crate) fn matches_lineage_identity(&self, owner: u64, id: u64, depth: usize) -> bool {
        self.0.owner == owner && self.0.id == id && self.0.depth == depth
    }

    fn is_ancestor_of(&self, other: &Self) -> bool {
        self.is_ancestor_identity(&other.0)
    }

    fn is_ancestor_identity(&self, other: &Arc<ScopeIdentity>) -> bool {
        self.0.owner == other.owner
            && other
                .ancestor_at(self.0.depth)
                .is_some_and(|scope| scope.id == self.0.id)
    }

    pub(crate) fn is_valid_for(&self, snapshot: &QuerySnapshot) -> bool {
        self.is_ancestor_identity(snapshot.scope())
    }

    fn require_live(&self) -> Result<(), ArtifactError> {
        if self.0.is_live() {
            Ok(())
        } else {
            Err(ArtifactError::IncompatibleScopedContexts)
        }
    }

    fn compose(&self, other: &Self) -> Result<Self, ArtifactError> {
        self.require_live()?;
        other.require_live()?;
        if self.is_ancestor_of(other) {
            Ok(other.clone())
        } else if other.is_ancestor_of(self) {
            Ok(self.clone())
        } else {
            Err(ArtifactError::IncompatibleScopedContexts)
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PhysicalGuards(Option<Arc<Vec<Lit>>>);

impl PhysicalGuards {
    pub(crate) fn new(mut guards: Vec<Lit>) -> Result<Self, ArtifactError> {
        if guards.iter().any(|lit| !lit.is_negated()) {
            return Err(ArtifactError::InvalidPhysicalGuard);
        }
        guards.sort_unstable();
        guards.dedup();
        Ok(if guards.is_empty() {
            Self::default()
        } else {
            Self(Some(Arc::new(guards)))
        })
    }

    pub(crate) fn as_slice(&self) -> &[Lit] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }

    fn union(&self, other: &Self) -> Self {
        if self.0.is_none() || self == other {
            return other.clone();
        }
        if other.0.is_none() {
            return self.clone();
        }
        let mut guards = self.as_slice().to_vec();
        guards.extend_from_slice(other.as_slice());
        Self::new(guards).expect("negative selector literals")
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AssumptionOccurrence {
    pub(crate) ordinal: u32,
    pub(crate) term: IrId,
    pub(crate) atom: IrId,
    pub(crate) negated: bool,
}

fn assumption_occurrences(
    snapshot: &QuerySnapshot,
) -> Result<Box<[AssumptionOccurrence]>, ArtifactError> {
    let ir = snapshot
        .ir_assumptions()
        .ok_or(ArtifactError::MissingIrCapture)?;
    if ir.len() != snapshot.assumptions().len() {
        return Err(ArtifactError::AssumptionCountMismatch);
    }
    snapshot
        .assumptions()
        .iter()
        .zip(ir)
        .enumerate()
        .map(|(ordinal, (assumption, &(term, atom)))| {
            Ok(AssumptionOccurrence {
                ordinal: ordinal
                    .try_into()
                    .map_err(|_| ArtifactError::AssumptionOrdinalOverflow)?,
                term,
                atom,
                negated: assumption.negated,
            })
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Vec::into_boxed_slice)
}

#[derive(Clone, Debug)]
pub(crate) struct SingleQueryKey {
    capture: QueryCaptureIdentity,
    scope: ScopeToken,
    assumptions: Box<[AssumptionOccurrence]>,
}

impl SingleQueryKey {
    pub(crate) fn for_snapshot(snapshot: &QuerySnapshot) -> Result<Arc<Self>, ArtifactError> {
        Ok(Arc::new(Self {
            capture: snapshot.capture_identity(),
            scope: ScopeToken::for_snapshot(snapshot),
            assumptions: assumption_occurrences(snapshot)?,
        }))
    }

    pub(crate) fn is_valid_for(&self, snapshot: &QuerySnapshot) -> bool {
        self.capture.same_capture(snapshot)
            && snapshot.ir_assumptions().is_some_and(|ir| {
                ir.len() == self.assumptions.len()
                    && snapshot.assumptions().len() == self.assumptions.len()
                    && snapshot
                        .assumptions()
                        .iter()
                        .zip(ir)
                        .zip(&self.assumptions)
                        .enumerate()
                        .all(|(ordinal, ((assumption, &(term, atom)), expected))| {
                            expected.ordinal as usize == ordinal
                                && expected.term == term
                                && expected.atom == atom
                                && expected.negated == assumption.negated
                        })
            })
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn assumptions(&self) -> &[AssumptionOccurrence] {
        &self.assumptions
    }
}

impl PartialEq for SingleQueryKey {
    fn eq(&self, other: &Self) -> bool {
        self.capture.same_identity(&other.capture) && self.assumptions == other.assumptions
    }
}

impl Eq for SingleQueryKey {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ValidityContext {
    Local,
    Scoped(ScopeToken),
    SingleQuery(Arc<SingleQueryKey>),
}

impl ValidityContext {
    fn discipline(&self) -> PassDiscipline {
        match self {
            Self::Local => PassDiscipline::Local,
            Self::Scoped(_) => PassDiscipline::Scoped,
            Self::SingleQuery(_) => PassDiscipline::SingleQuery,
        }
    }

    fn require_live(&self) -> Result<(), ArtifactError> {
        match self {
            Self::Local => Ok(()),
            Self::Scoped(scope) => scope.require_live(),
            Self::SingleQuery(query) => query.scope.require_live(),
        }
    }

    fn compose(&self, other: &Self) -> Result<Self, ArtifactError> {
        self.require_live()?;
        other.require_live()?;
        match (self, other) {
            (Self::Local, context) | (context, Self::Local) => Ok(context.clone()),
            (Self::Scoped(left), Self::Scoped(right)) => left.compose(right).map(Self::Scoped),
            (Self::SingleQuery(left), Self::SingleQuery(right))
                if Arc::ptr_eq(left, right) || left == right =>
            {
                Ok(Self::SingleQuery(left.clone()))
            }
            (Self::SingleQuery(_), Self::SingleQuery(_)) => {
                Err(ArtifactError::IncompatibleSingleQueryContexts)
            }
            (Self::Scoped(scope), Self::SingleQuery(query))
            | (Self::SingleQuery(query), Self::Scoped(scope)) => {
                if query.scope.0.is_live() && scope.is_ancestor_of(&query.scope) {
                    Ok(Self::SingleQuery(query.clone()))
                } else {
                    Err(ArtifactError::IncompatibleScopedContexts)
                }
            }
        }
    }

    fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        match self {
            Self::Local => Ok(()),
            Self::Scoped(scope) if scope.is_valid_for(snapshot) => Ok(()),
            Self::Scoped(_) => Err(ArtifactError::IncompatibleScopedContexts),
            Self::SingleQuery(query) if query.is_valid_for(snapshot) => Ok(()),
            Self::SingleQuery(_) => Err(ArtifactError::IncompatibleSingleQueryContexts),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArtifactMeta {
    discipline: PassDiscipline,
    provenance: ProvenanceSet,
    validity: ValidityContext,
    guards: PhysicalGuards,
}

impl ArtifactMeta {
    pub(crate) fn new(
        discipline: PassDiscipline,
        provenance: ProvenanceSet,
        validity: ValidityContext,
    ) -> Result<Self, ArtifactError> {
        if discipline != validity.discipline() {
            return Err(ArtifactError::DisciplineContextMismatch);
        }
        Ok(Self {
            discipline,
            provenance,
            validity,
            guards: PhysicalGuards::default(),
        })
    }

    #[inline]
    pub(crate) fn compose(&self, other: &Self) -> Result<Self, ArtifactError> {
        let mut result = self.clone();
        result.compose_assign(other)?;
        Ok(result)
    }

    pub(crate) fn compose_assign(&mut self, other: &Self) -> Result<(), ArtifactError> {
        #[cfg(test)]
        COMPOSITION_WORK.with(|work| {
            let mut count = work.get();
            count.compositions += 1;
            work.set(count);
        });
        let validity = self.validity.compose(&other.validity)?;
        self.provenance.union_assign(&other.provenance)?;
        self.discipline = self.discipline.max(other.discipline);
        self.validity = validity;
        self.guards = self.guards.union(&other.guards);
        Ok(())
    }

    pub(crate) fn compose_all<'a>(
        mut metadata: impl Iterator<Item = &'a Self> + Clone,
    ) -> Result<Option<Self>, ArtifactError> {
        let Some(first) = metadata.next() else {
            return Ok(None);
        };
        first.validity.require_live()?;
        let mut combined = first.clone();
        let mut widest = &first.provenance;
        for item in metadata.clone() {
            #[cfg(test)]
            COMPOSITION_WORK.with(|work| {
                let mut count = work.get();
                count.compositions += 1;
                work.set(count);
            });
            let validity = combined.validity.compose(&item.validity)?;
            if combined.provenance.owner != item.provenance.owner {
                return Err(ArtifactError::AlienProvenanceOwner);
            }
            combined.discipline = combined.discipline.max(item.discipline);
            combined.validity = validity;
            combined.guards = combined.guards.union(&item.guards);
            if item.provenance.as_slice().len() > widest.as_slice().len() {
                widest = &item.provenance;
            }
        }
        let mut additional = Vec::new();
        let mut seen = FxHashSet::default();
        for item in std::iter::once(first).chain(metadata) {
            let support = &item.provenance;
            if widest.contains(support) {
                continue;
            }
            if let AssertionSupport::Many(ids) = &support.ids {
                if !seen.insert(Arc::as_ptr(ids)) {
                    continue;
                }
            }
            additional.push(support);
        }
        if additional.is_empty() {
            combined.provenance = widest.clone();
        } else {
            let capacity = widest.as_slice().len()
                + additional
                    .iter()
                    .map(|support| support.as_slice().len())
                    .sum::<usize>();
            let mut ids = Vec::with_capacity(capacity);
            ids.extend_from_slice(widest.as_slice());
            for support in additional {
                ids.extend_from_slice(support.as_slice());
            }
            ids.sort_unstable();
            ids.dedup();
            combined.provenance.ids = AssertionSupport::from_sorted(ids);
        }
        Ok(Some(combined))
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        self.provenance.validate_for(snapshot)?;
        self.validity.validate_for(snapshot)
    }

    #[cfg(test)]
    pub(crate) fn discipline(&self) -> PassDiscipline {
        self.discipline
    }

    pub(crate) fn provenance(&self) -> &ProvenanceSet {
        &self.provenance
    }

    pub(crate) fn single_query_key(&self) -> Option<&SingleQueryKey> {
        match &self.validity {
            ValidityContext::SingleQuery(query) => Some(query),
            ValidityContext::Local | ValidityContext::Scoped(_) => None,
        }
    }

    pub(crate) fn validity(&self) -> &ValidityContext {
        &self.validity
    }

    pub(crate) fn with_guards(mut self, guards: PhysicalGuards) -> Self {
        self.guards = self.guards.union(&guards);
        self
    }

    pub(crate) fn guards(&self) -> &[Lit] {
        self.guards.as_slice()
    }

    fn is_local_scaffolding(&self) -> bool {
        self.discipline == PassDiscipline::Local
            && self.provenance.as_slice().is_empty()
            && self.guards.as_slice().is_empty()
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ArtifactId(u32);

impl ArtifactId {
    pub(crate) const LOCAL: Self = Self(u32::MAX);

    pub(super) const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    pub(super) const fn raw(self) -> u32 {
        self.0
    }

    pub(crate) const fn is_local(self) -> bool {
        self.0 == u32::MAX
    }

    /// A synthetic id no registry owns: real registries assign ids from zero, and the
    /// audit damage tests need an id the graph does not hold (not the local id).
    #[cfg(all(test, any(feature = "certify", feature = "proofs")))]
    pub(crate) const fn unowned_for_test() -> Self {
        Self::from_raw(u32::MAX - 1)
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
use ancestry::{RegistryIdentity, RegistryVec};
#[cfg(not(any(test, feature = "certify", feature = "proofs")))]
type RegistryVec<T> = Vec<T>;

#[derive(Debug)]
#[cfg_attr(
    not(any(test, feature = "certify", feature = "proofs")),
    derive(Default)
)]
pub(crate) struct ArtifactRegistry {
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    identity: Arc<RegistryIdentity>,
    capture: ArtifactCapture,
    entries: RegistryVec<ArtifactEntry>,
    contexts: RegistryVec<ArtifactContext>,
    metadata: RegistryVec<ArtifactMeta>,
    memoized: OnceLock<Vec<OnceLock<Box<ArtifactMeta>>>>,
    leaves: FxHashMap<ArtifactKey, ArtifactId>,
    admission: ArtifactAdmission,
    support: OnceLock<ProvenanceSet>,
    failure: Option<ArtifactError>,
    /// Every assertion of a fresh registry's query, read at its first admission.
    whole: Option<AssertionSupport>,
    /// The full-support leaf of each context that a fresh registry's joins past [`EXACT_ENTRIES`] compose into.
    saturated: FxHashMap<u32, ArtifactId>,
}

#[cfg(any(test, feature = "certify"))]
#[derive(Clone)]
pub(crate) struct OccurrenceRegistryStamp {
    identity: Arc<RegistryIdentity>,
    containers: [u64; 3],
    revision: u64,
}

#[cfg(any(test, feature = "certify"))]
impl OccurrenceRegistryStamp {
    #[cfg(test)]
    pub(crate) fn damage_revision_for_test(&mut self) {
        self.revision ^= 1;
    }

    #[cfg(test)]
    pub(crate) fn damage_identity_for_test(&mut self) {
        self.identity = Arc::default();
    }

    #[cfg(test)]
    pub(crate) fn damage_container_for_test(&mut self) {
        self.containers[0] ^= 1;
    }

    pub(crate) fn same_state(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.identity, &other.identity)
            && self.containers == other.containers
            && self.revision == other.revision
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
impl Default for ArtifactRegistry {
    fn default() -> Self {
        let identity = Arc::<RegistryIdentity>::default();
        Self {
            entries: RegistryVec::new(identity.clone(), Vec::new()),
            contexts: RegistryVec::new(identity.clone(), Vec::new()),
            metadata: RegistryVec::new(identity.clone(), Vec::new()),
            identity,
            capture: ArtifactCapture::default(),
            memoized: OnceLock::new(),
            leaves: FxHashMap::default(),
            admission: ArtifactAdmission::default(),
            support: OnceLock::new(),
            failure: None,
            whole: None,
            saturated: FxHashMap::default(),
        }
    }
}

/// How a registry records a derived artifact.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) enum JoinShape {
    /// Two parents per join entry.
    #[default]
    Pairs,
    /// One antecedent list per join entry; its support and context materialize on demand.
    AntecedentLists,
}

impl JoinShape {
    #[inline]
    fn require(self, expected: Self) -> Result<(), ArtifactError> {
        if self == expected {
            Ok(())
        } else {
            Err(ArtifactError::JoinShapeMismatch)
        }
    }
}

/// Join records of an antecedent-list registry, with the capture the registry is bound to.
#[derive(Debug)]
struct AntecedentLists {
    capture: Option<QueryCaptureIdentity>,
    /// Antecedents of every join, back to back.
    stored: Vec<ArtifactId>,
    /// The first full-support leaf of the top context, or `LOCAL`; read through [`Self::absorber`].
    absorber: ArtifactId,
    /// The context that absorbs each of the first `accounted` contexts, while one does.
    top: Option<u32>,
    accounted: usize,
    /// Entries and contexts the last conclusion check covered.
    concluded: (usize, usize),
    #[cfg(test)]
    shadow: Option<Box<pairwise_shadow::PairwiseShadow>>,
}

impl Default for AntecedentLists {
    fn default() -> Self {
        Self {
            capture: None,
            stored: Vec::new(),
            absorber: ArtifactId::LOCAL,
            top: None,
            accounted: 0,
            concluded: (0, 0),
            #[cfg(test)]
            shadow: None,
        }
    }
}

impl AntecedentLists {
    /// The antecedent store, for a join about to be written.
    #[inline]
    fn store(&mut self) -> &mut Vec<ArtifactId> {
        if self.stored.capacity() == 0 {
            self.stored.reserve(FIRST_ANTECEDENTS);
        }
        &mut self.stored
    }

    /// The artifact whose join with any artifacts of the ledger is itself, or `LOCAL`.
    #[inline]
    fn absorber(&mut self, contexts: &[ArtifactContext], entries: &[ArtifactEntry]) -> ArtifactId {
        if self.accounted != contexts.len() {
            self.account(contexts, entries);
        }
        self.absorber
    }

    /// Accounts for leaf `id`, which the ledger just admitted. Contexts wait for [`Self::account`].
    #[inline]
    fn note_leaf(&mut self, id: ArtifactId, contexts: usize, entries: &[ArtifactEntry]) {
        if self.absorber.is_local() && self.accounted == contexts {
            let entry = &entries[id.raw() as usize];
            if entry.has_full_support() && self.top == Some(entry.context()) {
                self.absorber = id;
            }
        }
    }

    /// Two contexts that do not absorb each other, or a guard, leave the ledger without a top for good.
    #[cold]
    fn account(&mut self, contexts: &[ArtifactContext], entries: &[ArtifactEntry]) {
        let known = self.top;
        while self.accounted < contexts.len() {
            let context = &contexts[self.accounted];
            self.top = if self.accounted == 0 {
                context.absorbs(context).then_some(0)
            } else {
                self.top.and_then(|top| {
                    let current = &contexts[top as usize];
                    if current.absorbs(context) {
                        Some(top)
                    } else if context.absorbs(current) {
                        Some(self.accounted as u32)
                    } else {
                        None
                    }
                })
            };
            self.accounted += 1;
        }
        // Leaves admitted while a context waited were not looked at.
        if self.top != known || self.absorber.is_local() {
            self.absorber = Self::full_leaf(self.top, entries);
        }
        debug_assert_eq!(
            self.absorber,
            Self::full_leaf(Self::top_of(contexts), entries)
        );
    }

    /// The first full-support leaf of context `top`.
    fn full_leaf(top: Option<u32>, entries: &[ArtifactEntry]) -> ArtifactId {
        top.and_then(|top| {
            entries.iter().position(|entry| {
                entry.right.is_local() && entry.has_full_support() && entry.context() == top
            })
        })
        .map_or(ArtifactId::LOCAL, |index| ArtifactId(index as u32))
    }

    /// The top by definition: no context carries a guard (composition adds guards, so no leaf context would
    /// stay the composed one), and every context composes into it.
    fn top_of(contexts: &[ArtifactContext]) -> Option<u32> {
        if contexts
            .iter()
            .any(|context| !context.guards.as_slice().is_empty())
        {
            return None;
        }
        contexts
            .iter()
            .position(|top| {
                contexts
                    .iter()
                    .all(|other| top.joined(other).is_ok_and(|joined| joined == *top))
            })
            .map(|top| top as u32)
    }

    /// Forgets every record and keeps the capture; a test build keeps its shadow.
    fn reset(&mut self) {
        let capture = self.capture.take();
        #[cfg(test)]
        let shadow = self.shadow.take();
        *self = Self {
            capture,
            ..Self::default()
        };
        #[cfg(test)]
        {
            self.shadow = shadow;
        }
    }
}

#[derive(Debug, Default)]
enum ArtifactCapture {
    #[default]
    Empty,
    Fresh(QueryCaptureIdentity),
    Detached(Option<Box<FxHashMap<ArtifactId, usize>>>),
    /// A fresh capture whose registry records joins as antecedent lists. The variant adds no bytes to a registry.
    Listed(Box<AntecedentLists>),
}

impl ArtifactCapture {
    fn as_ref(&self) -> Option<&QueryCaptureIdentity> {
        match self {
            Self::Fresh(capture) => Some(capture),
            Self::Listed(lists) => lists.capture.as_ref(),
            _ => None,
        }
    }

    /// Binds a registry without a capture to `capture`.
    fn bind(&mut self, capture: QueryCaptureIdentity) {
        match self {
            Self::Listed(lists) => lists.capture = Some(capture),
            _ => *self = Self::Fresh(capture),
        }
    }

    fn take(&mut self) -> Option<QueryCaptureIdentity> {
        match std::mem::take(self) {
            Self::Fresh(capture) => Some(capture),
            Self::Listed(mut lists) => {
                let capture = lists.capture.take();
                *self = Self::Listed(lists);
                capture
            }
            _ => None,
        }
    }

    #[cfg(test)]
    fn is_none(&self) -> bool {
        self.as_ref().is_none()
    }

    fn live_entries(&self) -> Option<&FxHashMap<ArtifactId, usize>> {
        match self {
            Self::Detached(live) => live.as_deref(),
            _ => None,
        }
    }

    fn live_entries_mut(&mut self) -> Option<&mut FxHashMap<ArtifactId, usize>> {
        match self {
            Self::Detached(live) => live.as_deref_mut(),
            _ => None,
        }
    }

    fn take_live_entries(&mut self) -> Option<Box<FxHashMap<ArtifactId, usize>>> {
        match self {
            Self::Detached(live) => live.take(),
            _ => None,
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct ArtifactRetirement {
    expired: FxHashMap<ArtifactId, bool>,
}

impl ArtifactRetirement {
    pub(crate) fn retains(&self, id: ArtifactId) -> bool {
        id.is_local() || self.expired.contains_key(&id)
    }

    pub(crate) fn expires(&self, id: ArtifactId) -> bool {
        self.expired.get(&id).copied().unwrap_or(false)
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
mod ancestry;
#[cfg(test)]
pub(crate) use ancestry::differential as ancestry_differential;
#[cfg(any(test, feature = "certify", feature = "proofs"))]
pub(crate) use ancestry::{AncestryMatchingPass, AncestryStore, ArtifactAncestry};

#[cfg(not(any(test, feature = "certify", feature = "proofs")))]
#[derive(Eq, PartialEq)]
pub(crate) struct ArtifactAncestry {
    nodes: Box<[ArtifactAncestryNode]>,
}

/// The structural defects of a captured ancestry, for the retained graph audit: a parent
/// that is not present (missing), a parent at a node that is not strictly earlier (cyclic,
/// including a self-parent), or two nodes claiming one id (duplicate).
#[cfg(any(test, feature = "certify", feature = "proofs"))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    not(test),
    allow(dead_code, reason = "Immutable slots prevent ancestry defects.")
)]
pub(crate) enum AncestryDefect {
    Missing,
    Cyclic,
    Duplicate,
}

#[cfg(test)]
fn assert_released_validity(validity: &ValidityContext, snapshot: &QuerySnapshot) {
    if let ValidityContext::SingleQuery(key) = validity {
        assert!(
            !key.capture.same_capture(snapshot),
            "expired capture retained"
        );
    }
}

#[derive(Clone, Eq, PartialEq)]
pub(crate) struct ArtifactAncestryNode {
    id: ArtifactId,
    context: ArtifactContext,
    source: ArtifactAncestrySource,
}

#[derive(Clone, Eq, PartialEq)]
enum ArtifactAncestrySource {
    Leaf(ArtifactMeta),
    Join(ArtifactId, ArtifactId),
}

const FULL_SUPPORT: u32 = 1 << 31;
/// Entries a fresh registry records exactly. Past them a pair join is the full-support leaf of its context,
/// which absorbs every later join: support only grows, and no certificate reads joins. Entries are 12 bytes,
/// so the exact part stays under 768 MiB.
const EXACT_ENTRIES: usize = 1 << 26;

#[cfg(test)]
thread_local! {
    /// A test's [`EXACT_ENTRIES`], for the registries this thread builds.
    pub(crate) static EXACT_ENTRIES_FOR_TEST: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}
/// First capacity of the antecedent store, in identities: the joins of a small query fit without reallocation.
const FIRST_ANTECEDENTS: usize = 64;

/// `context` of an antecedent-list join: `left` is its offset in `AntecedentLists::stored`, `right` its
/// antecedent count. It indexes no context, which is how a reader of contexts tells such a join apart.
const DEFERRED_CONTEXT: u32 = FULL_SUPPORT - 1;

#[derive(Debug)]
struct ArtifactEntry {
    left: ArtifactId,
    right: ArtifactId,
    context: u32,
}

impl ArtifactEntry {
    /// The two parents of a pair join.
    #[inline]
    fn parents(&self) -> (ArtifactId, ArtifactId) {
        debug_assert!(!self.right.is_local() && !self.lists_antecedents());
        (self.left, self.right)
    }

    /// Whether this is a join of an antecedent-list registry, whose fields are an offset and a count.
    #[inline]
    fn lists_antecedents(&self) -> bool {
        self.context == DEFERRED_CONTEXT && !self.right.is_local()
    }

    #[inline]
    fn context(&self) -> u32 {
        self.context & !FULL_SUPPORT
    }

    #[inline]
    fn has_full_support(&self) -> bool {
        self.context & FULL_SUPPORT != 0
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ArtifactContext {
    owner: u64,
    validity: ValidityContext,
    guards: PhysicalGuards,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ArtifactKey {
    context: u32,
    provenance: ProvenanceSet,
}

#[derive(Debug, Default)]
enum ArtifactAdmission {
    #[default]
    Fresh,
    FreshLeaf(ArtifactId),
    Persistent,
    PersistentLeaf(ArtifactId),
}

impl ArtifactAdmission {
    fn persistent(&self) -> bool {
        matches!(self, Self::Persistent | Self::PersistentLeaf(_))
    }

    fn last(&self) -> Option<ArtifactId> {
        match self {
            Self::FreshLeaf(id) | Self::PersistentLeaf(id) => Some(*id),
            _ => None,
        }
    }

    fn remember(&mut self, id: ArtifactId) {
        *self = if self.persistent() {
            Self::PersistentLeaf(id)
        } else {
            Self::FreshLeaf(id)
        };
    }

    fn clear(&mut self) {
        *self = if self.persistent() {
            Self::Persistent
        } else {
            Self::Fresh
        };
    }
}

impl ArtifactRegistry {
    #[cfg(test)]
    pub(super) fn support_cache_weak_for_test(&self) -> Option<std::sync::Weak<Vec<AssertionId>>> {
        self.support.get().unwrap().support_weak_for_test()
    }

    #[cfg(test)]
    pub(super) fn observe_sizes_for_test(&self) {
        use super::sat::observe::attribution_population;
        attribution_population(
            "metadata_headers",
            self.entries.len(),
            self.entries.len() * std::mem::size_of::<ArtifactEntry>(),
        );
        attribution_population(
            "metadata_contexts",
            self.contexts.len(),
            self.contexts.len() * std::mem::size_of::<ArtifactContext>(),
        );
        attribution_population(
            "metadata_leaves",
            self.metadata.len(),
            self.metadata.len() * std::mem::size_of::<ArtifactMeta>(),
        );
        attribution_population(
            "metadata_support_slots",
            self.metadata
                .iter()
                .map(|meta| meta.provenance.as_slice().len())
                .sum(),
            0,
        );
        attribution_population(
            "metadata_guard_slots",
            self.contexts
                .iter()
                .map(|context| context.guards.as_slice().len())
                .sum(),
            0,
        );
        attribution_population(
            "metadata_live_headers",
            self.capture
                .live_entries()
                .map_or(self.entries.len(), |live| live.len()),
            0,
        );
    }

    #[cfg(test)]
    pub(super) fn released_payloads_for_test(&self, snapshot: &QuerySnapshot) -> [usize; 4] {
        assert!(!self
            .capture
            .as_ref()
            .is_some_and(|capture| capture.same_capture(snapshot)));
        for context in &self.contexts {
            assert_released_validity(&context.validity, snapshot);
        }
        for metadata in &self.metadata {
            assert_released_validity(metadata.validity(), snapshot);
        }
        for key in self.leaves.keys() {
            assert_released_validity(&self.contexts[key.context as usize].validity, snapshot);
        }
        assert!(
            self.support.get().is_none(),
            "support cache survives pruning"
        );
        if let Some(id) = self.admission.last() {
            let context = &self.contexts[self.entry(id).unwrap().context() as usize];
            assert_released_validity(&context.validity, snapshot);
        }
        if let Some(memoized) = self.memoized.get() {
            for metadata in memoized.iter().filter_map(OnceLock::get) {
                assert_released_validity(metadata.validity(), snapshot);
            }
        }
        [
            self.entries.len(),
            self.capture.live_entries().unwrap().len(),
            self.contexts.len(),
            self.metadata.len(),
        ]
    }

    #[cfg(test)]
    pub(crate) fn for_snapshot(snapshot: &QuerySnapshot, capacity: usize) -> Self {
        let mut ledger = Self::with_capacity(capacity);
        ledger.capture = ArtifactCapture::Fresh(snapshot.capture_identity());
        ledger.whole = Some(Self::whole(snapshot));
        ledger
    }

    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            ..Self::default()
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        let mut registry = Self::default();
        registry.entries.reserve(capacity);
        registry
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn validation_revision(&self) -> Option<u64> {
        // Foreign containers disable prefix reuse; complete reads still run.
        (self.entries.bound_to(&self.identity)
            && self.contexts.bound_to(&self.identity)
            && self.metadata.bound_to(&self.identity))
        .then(|| self.identity.revision())
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn validation_containers(&self) -> [u64; 3] {
        [
            self.entries.generation(),
            self.contexts.generation(),
            self.metadata.generation(),
        ]
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn occurrence_registry_stamp(&self) -> Option<OccurrenceRegistryStamp> {
        if self.failure.is_some() || self.shape() != JoinShape::Pairs {
            return None;
        }
        Some(OccurrenceRegistryStamp {
            identity: self.identity.clone(),
            containers: self.validation_containers(),
            revision: self.validation_revision()?,
        })
    }

    /// A registry whose joins are antecedent lists, checked by [`Self::conclude`]. Its leaves enter through
    /// [`Self::admit_listed`].
    pub(crate) fn with_antecedent_lists() -> Self {
        #[cfg_attr(not(test), allow(unused_mut))]
        let mut lists = Box::<AntecedentLists>::default();
        #[cfg(test)]
        {
            lists.shadow = Some(Box::default());
        }
        Self {
            capture: ArtifactCapture::Listed(lists),
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn join_shape(&self) -> JoinShape {
        self.shape()
    }

    fn push_entry(&mut self, metadata: ArtifactMeta, full_support: bool) -> ArtifactId {
        debug_assert!(self.failure.is_none());
        let context = self
            .contexts
            .iter()
            .position(|context| {
                context.owner == metadata.provenance.owner
                    && context.validity == metadata.validity
                    && context.guards == metadata.guards
            })
            .unwrap_or_else(|| {
                let index = self.contexts.len();
                self.contexts.push(ArtifactContext {
                    owner: metadata.provenance.owner,
                    validity: metadata.validity.clone(),
                    guards: metadata.guards.clone(),
                });
                index
            });
        let context = u32::try_from(context).expect("artifact context identity space exhausted");
        assert!(
            context < FULL_SUPPORT,
            "artifact context identity space exhausted"
        );
        let key = ArtifactKey {
            context,
            provenance: metadata.provenance.clone(),
        };
        let id = Self::next_id(self.entries.len());
        match self.leaves.entry(key) {
            Entry::Occupied(entry) => {
                let id = *entry.get();
                if full_support {
                    self.entries[id.raw() as usize].context |= FULL_SUPPORT;
                }
                id
            }
            Entry::Vacant(entry) => {
                entry.insert(id);
                self.entries.push(ArtifactEntry {
                    left: ArtifactId::from_raw(
                        u32::try_from(self.metadata.len())
                            .expect("artifact leaf identity space exhausted"),
                    ),
                    right: ArtifactId::LOCAL,
                    context: context | if full_support { FULL_SUPPORT } else { 0 },
                });
                if let Some(live) = self.capture.live_entries_mut() {
                    live.insert(id, live.len());
                }
                self.metadata.push(metadata);
                self.memoized.take();
                self.support.take();
                id
            }
        }
    }

    pub(crate) fn reserve_leaves(&mut self, additional: usize) {
        self.entries.reserve(additional);
        self.metadata.reserve(additional);
        self.leaves.reserve(additional);
    }

    #[inline]
    fn next_id(len: usize) -> ArtifactId {
        if len < u32::MAX as usize {
            ArtifactId(len as u32)
        } else {
            Self::identity_exhausted(len)
        }
    }

    #[cold]
    #[inline(never)]
    fn identity_exhausted(len: usize) -> ! {
        let id =
            ArtifactId(u32::try_from(len).expect("artifact ledger exceeds u32 identity space"));
        assert_ne!(
            id,
            ArtifactId::LOCAL,
            "artifact ledger exhausted identity space"
        );
        unreachable!()
    }

    #[cfg(test)]
    pub(crate) fn insert(&mut self, metadata: ArtifactMeta) -> ArtifactId {
        let id = self.push_entry(metadata, false);
        ancestry::differential::mutation(self);
        id
    }

    #[cfg(test)]
    pub(crate) fn get(&self, id: ArtifactId) -> &ArtifactMeta {
        self.try_get(id).expect("artifact exists")
    }

    pub(crate) fn try_get(&self, id: ArtifactId) -> Result<&ArtifactMeta, ArtifactError> {
        let entry = self.entry(id)?;
        if entry.right.is_local() {
            return Ok(&self.metadata[entry.left.raw() as usize]);
        }
        if let Some(live) = self.capture.live_entries() {
            self.materialize::<true>(id, entry, live.len(), |index| {
                live[&ArtifactId::from_raw(index as u32)]
            })
        } else {
            self.materialize::<false>(id, entry, self.entries.len(), |index| index)
        }
    }

    fn materialize<const PERSISTENT: bool>(
        &self,
        id: ArtifactId,
        entry: &ArtifactEntry,
        len: usize,
        cache_index: impl Fn(usize) -> usize,
    ) -> Result<&ArtifactMeta, ArtifactError> {
        let memoized = self
            .memoized
            .get_or_init(|| (0..len).map(|_| OnceLock::new()).collect());
        let cached = &memoized[cache_index(id.raw() as usize)];
        if cached.get().is_none() {
            let Some(context) = self.contexts.get(entry.context() as usize) else {
                return self.materialize_list(id);
            };
            let ids = Self::collect_support::<PERSISTENT>(
                &self.entries,
                &self.metadata,
                id,
                |index, ids| {
                    if let Some(metadata) = memoized[cache_index(index)].get() {
                        ids.extend_from_slice(metadata.provenance.as_slice());
                        true
                    } else {
                        false
                    }
                },
            )?;
            let metadata = ArtifactMeta::new(
                context.validity.discipline(),
                ProvenanceSet {
                    owner: context.owner,
                    ids: AssertionSupport::from_sorted(ids),
                },
                context.validity.clone(),
            )?
            .with_guards(context.guards.clone());
            let _ = cached.set(Box::new(metadata));
        }
        Ok(cached.get().expect("materialized dependency"))
    }

    /// Reads pair joins: an antecedent-list join is rejected.
    fn collect_support<const PERSISTENT: bool>(
        entries: &[ArtifactEntry],
        metadata: &[ArtifactMeta],
        id: ArtifactId,
        mut cached: impl FnMut(usize, &mut Vec<AssertionId>) -> bool,
    ) -> Result<Vec<AssertionId>, ArtifactError> {
        if entries[id.raw() as usize].lists_antecedents() {
            return Err(ArtifactError::JoinShapeMismatch);
        }
        let mut ids = Vec::new();
        let mut pending = vec![id];
        let mut seen = if PERSISTENT {
            Vec::new()
        } else {
            vec![false; id.raw() as usize + 1]
        };
        let mut sparse = crate::engine::hash::FxHashSet::default();
        while let Some(next) = pending.pop() {
            let index = next.raw() as usize;
            if if PERSISTENT {
                !sparse.insert(next)
            } else {
                std::mem::replace(&mut seen[index], true)
            } {
                continue;
            }
            let dependency = &entries[index];
            if dependency.right.is_local() {
                ids.extend_from_slice(
                    metadata[dependency.left.raw() as usize]
                        .provenance
                        .as_slice(),
                );
            } else if !cached(index, &mut ids) {
                let (left, right) = dependency.parents();
                pending.push(left);
                pending.push(right);
            }
        }
        ids.sort_unstable();
        ids.dedup();
        Ok(ids)
    }

    fn persistent_support(
        entries: &[ArtifactEntry],
        metadata: &[ArtifactMeta],
        mut memoized: Option<&mut Vec<OnceLock<Box<ArtifactMeta>>>>,
        positions: Option<&FxHashMap<ArtifactId, usize>>,
        id: ArtifactId,
    ) -> Result<Vec<AssertionId>, ArtifactError> {
        let entry = &entries[id.raw() as usize];
        if entry.right.is_local() {
            return Ok(metadata[entry.left.raw() as usize]
                .provenance
                .as_slice()
                .to_vec());
        }
        Self::collect_support::<true>(entries, metadata, id, |index, ids| {
            let index = positions.map_or(index, |positions| {
                positions[&ArtifactId::from_raw(index as u32)]
            });
            if let Some(metadata) = memoized
                .as_deref_mut()
                .and_then(|cache| cache[index].get_mut())
            {
                ids.extend_from_slice(metadata.provenance.as_slice());
                true
            } else {
                false
            }
        })
    }

    pub(crate) fn contains(&self, id: ArtifactId) -> bool {
        id.is_local() || self.entry(id).is_ok()
    }

    #[inline]
    fn entry(&self, id: ArtifactId) -> Result<&ArtifactEntry, ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        self.entries
            .get(id.0 as usize)
            .filter(|entry| entry.context != u32::MAX)
            .ok_or(ArtifactError::UnknownArtifactId(id.0))
    }

    pub(crate) fn discipline(&self, id: ArtifactId) -> Result<PassDiscipline, ArtifactError> {
        let entry = self.entry(id)?;
        match self.contexts.get(entry.context() as usize) {
            Some(context) => Ok(context.validity.discipline()),
            None => self
                .materialize_list(id)
                .map(|metadata| metadata.discipline),
        }
    }

    pub(crate) fn metadata(&self, id: ArtifactId) -> Result<ArtifactMeta, ArtifactError> {
        self.try_get(id).cloned()
    }

    #[inline]
    fn neutral(&self, entry: &ArtifactEntry) -> bool {
        entry.right.is_local() && self.metadata[entry.left.raw() as usize].is_local_scaffolding()
    }

    pub(crate) fn guards(&self, id: ArtifactId) -> Result<&[Lit], ArtifactError> {
        if id.is_local() {
            return Ok(&[]);
        }
        let entry = self.entry(id)?;
        match self.contexts.get(entry.context() as usize) {
            Some(context) => Ok(context.guards.as_slice()),
            None => self.materialize_list(id).map(ArtifactMeta::guards),
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn inspected_local_context(&self, id: ArtifactId) -> Result<bool, ArtifactError> {
        Ok(id.is_local() || self.neutral(self.entry(id)?))
    }

    pub(crate) fn require_local_context(
        &mut self,
        id: ArtifactId,
    ) -> Result<ArtifactId, ArtifactError> {
        let result = (|| {
            self.require(id)?;
            if id.is_local() || self.neutral(self.entry(id)?) {
                Ok(id)
            } else {
                Err(ArtifactError::DisciplineContextMismatch)
            }
        })();
        result.map_err(|error| self.quarantine(error))
    }

    fn compose_context(&mut self, left: u32, right: u32) -> Result<u32, ArtifactError> {
        let a = &self.contexts[left as usize];
        a.validity.require_live()?;
        if left == right {
            return Ok(left);
        }
        let b = &self.contexts[right as usize];
        b.validity.require_live()?;
        if a.owner != b.owner {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        let strongest = match (&a.validity, &b.validity) {
            (ValidityContext::Local, _) => right,
            (_, ValidityContext::Local) => left,
            (ValidityContext::Scoped(a), ValidityContext::Scoped(b)) => {
                if a.is_ancestor_of(b) {
                    right
                } else if b.is_ancestor_of(a) {
                    left
                } else {
                    return Err(ArtifactError::IncompatibleScopedContexts);
                }
            }
            (ValidityContext::SingleQuery(a), ValidityContext::SingleQuery(b)) => {
                if Arc::ptr_eq(a, b) || a == b {
                    left
                } else {
                    return Err(ArtifactError::IncompatibleSingleQueryContexts);
                }
            }
            (ValidityContext::Scoped(scope), ValidityContext::SingleQuery(query))
                if scope.is_ancestor_of(&query.scope) =>
            {
                right
            }
            (ValidityContext::SingleQuery(query), ValidityContext::Scoped(scope))
                if scope.is_ancestor_of(&query.scope) =>
            {
                left
            }
            _ => return Err(ArtifactError::IncompatibleScopedContexts),
        };
        if a.guards == b.guards {
            return Ok(strongest);
        }
        let guards = a.guards.union(&b.guards);
        let chosen = &self.contexts[strongest as usize];
        if guards == chosen.guards {
            return Ok(strongest);
        }
        if let Some(index) = self.contexts.iter().position(|context| {
            context.owner == chosen.owner
                && context.validity == chosen.validity
                && context.guards == guards
        }) {
            return Ok(index as u32);
        }
        let context = ArtifactContext {
            owner: chosen.owner,
            validity: chosen.validity.clone(),
            guards,
        };
        let index = self.contexts.len();
        assert!(
            index < FULL_SUPPORT as usize,
            "artifact context identity space exhausted"
        );
        self.contexts.push(context);
        Ok(index as u32)
    }

    /// Every assertion of `snapshot`, the support of a full-support leaf.
    fn whole(snapshot: &QuerySnapshot) -> AssertionSupport {
        let mut whole: Vec<AssertionId> = snapshot
            .assertions()
            .iter()
            .map(|assertion| assertion.id)
            .collect();
        whole.sort_unstable();
        AssertionSupport::from_sorted(whole)
    }

    fn exact_entries(&self) -> usize {
        #[cfg(test)]
        if let Some(entries) = EXACT_ENTRIES_FOR_TEST.with(std::cell::Cell::get) {
            return entries;
        }
        EXACT_ENTRIES
    }

    /// The full-support leaf of `context`, whose provenance is every assertion of the query; `None` before the
    /// first admission read the query.
    #[cold]
    #[inline(never)]
    fn saturated(&mut self, context: u32) -> Option<ArtifactId> {
        if let Some(&id) = self.saturated.get(&context) {
            return Some(id);
        }
        let chosen = &self.contexts[context as usize];
        let provenance = ProvenanceSet {
            owner: chosen.owner,
            ids: self.whole.clone()?,
        };
        let metadata = ArtifactMeta::new(
            chosen.validity.discipline(),
            provenance,
            chosen.validity.clone(),
        )
        .ok()?
        .with_guards(chosen.guards.clone());
        let id = self.push_entry(metadata, true);
        self.saturated.insert(context, id);
        Some(id)
    }

    fn require_live_artifact(&mut self, id: ArtifactId) -> Result<ArtifactId, ArtifactError> {
        if !id.is_local() {
            let entry = self.entry(id)?;
            self.contexts[entry.context() as usize]
                .validity
                .require_live()?;
        }
        self.require(id)
    }
    pub(crate) fn compose(
        &mut self,
        left: ArtifactId,
        right: ArtifactId,
    ) -> Result<ArtifactId, ArtifactError> {
        debug_assert_eq!(self.shape(), JoinShape::Pairs);
        let result = (|| {
            if left == right || right.is_local() {
                return self.require_live_artifact(left);
            }
            if left.is_local() {
                return self.require_live_artifact(right);
            }
            let a = self.entry(left)?;
            let b = self.entry(right)?;
            let context = self.compose_context(a.context(), b.context())?;
            let a = &self.entries[left.raw() as usize];
            let b = &self.entries[right.raw() as usize];
            if a.has_full_support() && context == a.context() {
                return Ok(left);
            }
            if b.has_full_support() && context == b.context() {
                return Ok(right);
            }
            if self.admission.persistent() {
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                let support_containers = self
                    .validation_revision()
                    .map(|_| self.validation_containers());
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                let support_memo =
                    support_containers.map(|containers| (self.identity.support_memo(), containers));
                if let Some(id) = Self::persistent_dominance(
                    &self.entries,
                    &self.metadata,
                    self.memoized.get_mut(),
                    self.capture.live_entries(),
                    left,
                    right,
                    context,
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    support_memo,
                ) {
                    return Ok(id);
                }
            }
            let full_support = (a.context | b.context) & FULL_SUPPORT;
            if self.neutral(a) {
                return Ok(right);
            }
            if self.neutral(b) {
                return Ok(left);
            }
            if self.entries.len() >= self.exact_entries() && !self.admission.persistent() {
                if let Some(id) = self.saturated(context) {
                    return Ok(id);
                }
            }
            let id = Self::next_id(self.entries.len());
            if self.memoized.get().is_some() {
                self.memoized.take();
            }
            self.entries.push(ArtifactEntry {
                left,
                right,
                context: context | full_support,
            });
            if let Some(live) = self.capture.live_entries_mut() {
                live.insert(id, live.len());
            }
            Ok(id)
        })();
        let result = result.map_err(|error| self.quarantine(error));
        #[cfg(test)]
        ancestry::differential::mutation(self);
        result
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "The memo supplements the existing dominance inputs."
    )]
    #[inline(never)]
    fn persistent_dominance(
        entries: &[ArtifactEntry],
        metadata: &[ArtifactMeta],
        mut memoized: Option<&mut Vec<OnceLock<Box<ArtifactMeta>>>>,
        positions: Option<&FxHashMap<ArtifactId, usize>>,
        left: ArtifactId,
        right: ArtifactId,
        context: u32,
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        support_memo: persistent_support::BoundMemo<'_>,
    ) -> Option<ArtifactId> {
        let left_context = entries[left.raw() as usize].context();
        let right_context = entries[right.raw() as usize].context();
        if context != left_context && context != right_context {
            return None;
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        let left_ids =
            Self::persistent_support(entries, metadata, memoized.as_deref_mut(), positions, left)
                .ok()?;
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        let right_ids =
            Self::persistent_support(entries, metadata, memoized, positions, right).ok()?;
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        let left_ids = persistent_support::read(
            entries,
            metadata,
            memoized.as_deref_mut(),
            positions,
            left,
            support_memo,
        )
        .ok()?;
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        let right_ids =
            persistent_support::read(entries, metadata, memoized, positions, right, support_memo)
                .ok()?;
        if context == left_context
            && ProvenanceSet::contains_ids(left_ids.as_slice(), right_ids.as_slice())
        {
            return Some(left);
        }
        if context == right_context
            && ProvenanceSet::contains_ids(right_ids.as_slice(), left_ids.as_slice())
        {
            return Some(right);
        }
        None
    }

    #[inline]
    pub(crate) fn require(&mut self, id: ArtifactId) -> Result<ArtifactId, ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        if self.contains(id) {
            Ok(id)
        } else {
            Err(self.quarantine(ArtifactError::UnknownArtifactId(id.0)))
        }
    }

    pub(crate) fn admit(
        &mut self,
        metadata: ArtifactMeta,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactId, ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        if self.admission.persistent() {
            metadata
                .validate_for(snapshot)
                .map_err(|error| self.quarantine(error))?;
        }
        match self.capture.as_ref() {
            Some(capture) if !capture.same_capture(snapshot) => {
                return Err(self.quarantine(ArtifactError::IncompatibleSingleQueryContexts))
            }
            Some(_) => {}
            None if !self.admission.persistent() => {
                self.capture.bind(snapshot.capture_identity());
                self.whole = Some(Self::whole(snapshot));
            }
            None => {}
        }
        if let Some(id) = self.admission.last() {
            let entry = &self.entries[id.raw() as usize];
            let previous = &self.metadata[entry.left.raw() as usize];
            if previous.provenance.owner == metadata.provenance.owner
                && previous
                    .provenance
                    .ids
                    .shares_storage(&metadata.provenance.ids)
                && previous.validity == metadata.validity
                && previous.guards == metadata.guards
            {
                return Ok(id);
            }
        }
        match metadata.validate_for(snapshot) {
            Ok(()) => {
                let full_support = !self.admission.persistent()
                    && metadata.provenance.as_slice().len() == snapshot.assertions().len();
                let id = self.push_entry(metadata, full_support);
                #[cfg(test)]
                ancestry::differential::mutation(self);
                self.admission.remember(id);
                Ok(id)
            }
            Err(error) => Err(self.quarantine(error)),
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn admit_distinct_leaf(
        &mut self,
        metadata: ArtifactMeta,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactId, ArtifactError> {
        let canonical = self.admit(metadata, snapshot)?;
        self.shape()
            .require(JoinShape::Pairs)
            .map_err(|error| self.quarantine(error))?;
        self.duplicate_entry(canonical)
            .map_err(|error| self.quarantine(error))
    }

    #[cfg(any(test, feature = "certify"))]
    fn duplicate_entry(&mut self, source: ArtifactId) -> Result<ArtifactId, ArtifactError> {
        let original = self.entry(source)?;
        let entry = ArtifactEntry {
            left: original.left,
            right: original.right,
            context: original.context,
        };
        let id = Self::next_id(self.entries.len());
        self.entries.push(entry);
        if let Some(live) = self.capture.live_entries_mut() {
            live.insert(id, live.len());
        }
        self.memoized.take();
        self.support.take();
        #[cfg(test)]
        ancestry::differential::mutation(self);
        Ok(id)
    }

    /// [`Self::admit`] for an antecedent-list registry, whose absorber is a full-support leaf.
    #[inline]
    pub(crate) fn admit_listed(
        &mut self,
        metadata: ArtifactMeta,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactId, ArtifactError> {
        #[cfg(test)]
        let pairwise = self.shadow_admit(&metadata, snapshot);
        let id = self.admit(metadata, snapshot);
        if let Ok(leaf) = id {
            match &mut self.capture {
                ArtifactCapture::Listed(lists) => {
                    lists.note_leaf(leaf, self.contexts.len(), &self.entries)
                }
                _ => return Err(self.quarantine(ArtifactError::JoinShapeMismatch)),
            }
        }
        #[cfg(test)]
        self.shadow_admitted(&id, pairwise);
        id
    }

    pub(crate) fn validate_admission(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        if self.admission.persistent() {
            return Ok(());
        }
        if !self
            .capture
            .as_ref()
            .is_some_and(|capture| capture.same_capture(snapshot))
        {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        Ok(())
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        self.validate_admission(snapshot)?;
        for context in &self.contexts {
            if context.owner != snapshot.owner() {
                return Err(ArtifactError::AlienProvenanceOwner);
            }
            context.validity.validate_for(snapshot)?;
        }
        self.support
            .get_or_init(|| {
                let mut ids = Vec::new();
                for metadata in &self.metadata {
                    ids.extend_from_slice(metadata.provenance.as_slice());
                }
                ids.sort_unstable();
                ids.dedup();
                ProvenanceSet {
                    owner: snapshot.owner(),
                    ids: AssertionSupport::from_sorted(ids),
                }
            })
            .validate_for(snapshot)
    }

    #[cold]
    pub(crate) fn quarantine(&mut self, error: ArtifactError) -> ArtifactError {
        let error = self.failure.unwrap_or(error);
        self.entries.clear();
        self.contexts.clear();
        self.metadata.clear();
        self.memoized.take();
        self.leaves.clear();
        self.admission.clear();
        self.support.take();
        self.saturated.clear();
        self.failure = Some(error);
        match &mut self.capture {
            ArtifactCapture::Detached(live) => *live = None,
            ArtifactCapture::Listed(lists) => lists.reset(),
            _ => {}
        }
        error
    }

    pub(crate) fn failure(&self) -> Option<ArtifactError> {
        self.failure
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    pub(crate) fn check(
        self,
        snapshot: &QuerySnapshot,
    ) -> Result<CheckedArtifactLedger, ArtifactError> {
        self.into_answer(snapshot).map(|export| export.ledger)
    }

    pub(crate) fn into_answer(
        mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactExport, ArtifactError> {
        self.validate_for(snapshot)?;
        let ids = self.current_answer_ids(snapshot)?;
        self.leaves = FxHashMap::default();
        self.admission.clear();
        let capture = self
            .capture
            .take()
            .unwrap_or_else(|| snapshot.capture_identity());
        Ok(ArtifactExport {
            ledger: CheckedArtifactLedger {
                identity: ids.identity(),
                capture,
                registry: self,
            },
            ids,
        })
    }

    pub(crate) fn current_answer_ids(
        &self,
        snapshot: &QuerySnapshot,
    ) -> Result<ArtifactIdMap, ArtifactError> {
        if self.admission.persistent() {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        self.validate_admission(snapshot)?;
        Ok(ArtifactIdMap(ArtifactIdMapping::Identity {
            identity: AnswerLedgerIdentity::new(),
            len: self.entries.len(),
        }))
    }

    pub(crate) fn detach(&mut self) -> Result<(), ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        self.shape().require(JoinShape::Pairs)?;
        self.capture = ArtifactCapture::Detached(self.capture.take_live_entries());
        self.admission = ArtifactAdmission::Persistent;
        for entry in &mut self.entries {
            if entry.context != u32::MAX {
                entry.context &= !FULL_SUPPORT;
            }
        }
        #[cfg(test)]
        ancestry::differential::mutation(self);
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn represented_ancestry(&self, id: ArtifactId) -> Vec<ArtifactId> {
        let mut pending = vec![id];
        let mut seen = crate::engine::hash::FxHashSet::default();
        while let Some(id) = pending.pop() {
            if id.is_local() || !seen.insert(id) {
                continue;
            }
            let entry = self.entry(id).unwrap();
            if entry.right.is_local() {
                continue;
            }
            match self.shape() {
                JoinShape::Pairs => {
                    let (left, right) = entry.parents();
                    pending.extend([left, right]);
                }
                JoinShape::AntecedentLists => {
                    pending.extend_from_slice(self.antecedents(entry).unwrap());
                }
            }
        }
        seen.into_iter().collect()
    }

    #[cfg(test)]
    pub(super) fn replace_leaf_ancestry_for_test(
        &mut self,
        id: ArtifactId,
        replacement: ArtifactId,
    ) {
        assert!(self.entries[id.raw() as usize].right.is_local());
        assert!(self.entries[replacement.raw() as usize].right.is_local());
        self.entries[id.raw() as usize].left = self.entries[replacement.raw() as usize].left;
    }

    #[cfg(test)]
    pub(super) fn clear_context_guards_for_test(&mut self, id: ArtifactId) {
        let context = self.entries[id.raw() as usize].context() as usize;
        self.contexts[context].guards = PhysicalGuards::default();
    }

    #[cfg(test)]
    pub(super) fn corrupt_dependency_for_test(&mut self, id: ArtifactId) {
        let entry = &mut self.entries[id.raw() as usize];
        assert!(!entry.right.is_local());
        entry.left = id;
    }

    pub(crate) fn stored_context(
        &self,
        id: ArtifactId,
    ) -> Result<(&ValidityContext, &[Lit]), ArtifactError> {
        let entry = self.entry(id)?;
        let context = self
            .contexts
            .get(entry.context() as usize)
            .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?;
        Ok((&context.validity, context.guards.as_slice()))
    }

    #[cfg(test)]
    pub(crate) fn clear_inspected_join_guards_for_test(&mut self, id: ArtifactId) -> bool {
        let Ok(entry) = self.entry(id) else {
            return false;
        };
        if entry.right.is_local() {
            return false;
        }
        let Ok(metadata) = self.metadata(id) else {
            return false;
        };
        if metadata.guards().is_empty() {
            return false;
        }
        let index = self
            .capture
            .live_entries()
            .map_or(id.raw() as usize, |live| live[&id]);
        let memoized = self.memoized.get_mut().expect("materialized join metadata");
        memoized[index]
            .get_mut()
            .expect("materialized join metadata")
            .guards = PhysicalGuards::default();
        true
    }

    pub(crate) fn inspected_metadata_context(
        &self,
        id: ArtifactId,
    ) -> Result<(&ValidityContext, &[Lit]), ArtifactError> {
        let entry = self.entry(id)?;
        if entry.right.is_local() {
            let metadata = &self.metadata[entry.left.raw() as usize];
            return Ok((metadata.validity(), metadata.guards()));
        }
        if let Some(memoized) = self.memoized.get() {
            let index = self
                .capture
                .live_entries()
                .map_or(id.raw() as usize, |live| live[&id]);
            if let Some(metadata) = memoized[index].get() {
                return Ok((metadata.validity(), metadata.guards()));
            }
        }
        self.stored_context(id)
    }

    fn selected_roots(
        &self,
        roots: impl IntoIterator<Item = ArtifactId>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<Vec<ArtifactId>, ArtifactInspectionError> {
        if let Some(error) = self.failure {
            return Err(error.into());
        }
        self.shape().require(JoinShape::Pairs)?;
        poll()?;
        let mut selected = crate::engine::hash::FxHashSet::default();
        let mut pending: Vec<_> = roots.into_iter().collect();
        while let Some(id) = pending.pop() {
            poll()?;
            if id.is_local() || !selected.insert(id) {
                continue;
            }
            let entry = self.entry(id)?;
            if !entry.right.is_local() {
                let (left, right) = entry.parents();
                if left.raw() >= id.raw() || right.raw() >= id.raw() {
                    return Err(ArtifactError::SuspectLedger.into());
                }
                pending.extend([left, right]);
            }
        }
        let mut ordered: Vec<_> = selected.into_iter().collect();
        ordered.sort_unstable_by_key(|id| id.raw());
        poll()?;
        Ok(ordered)
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    fn ancestry_node_matches(
        &self,
        id: ArtifactId,
        node: &ArtifactAncestryNode,
    ) -> Result<bool, ArtifactError> {
        self.shape().require(JoinShape::Pairs)?;
        let entry = self.entry(id)?;
        let context = self
            .contexts
            .get(entry.context() as usize)
            .ok_or(ArtifactError::SuspectLedger)?;
        let same_source = if entry.right.is_local() {
            let metadata = self
                .metadata
                .get(entry.left.raw() as usize)
                .ok_or(ArtifactError::SuspectLedger)?;
            matches!(&node.source, ArtifactAncestrySource::Leaf(known) if known == metadata)
        } else {
            let (left, right) = entry.parents();
            node.source == ArtifactAncestrySource::Join(left, right)
        };
        Ok(node.id == id && node.context == *context && same_source)
    }

    fn ancestry_node(&self, id: ArtifactId) -> Result<ArtifactAncestryNode, ArtifactError> {
        self.shape().require(JoinShape::Pairs)?;
        let entry = self.entry(id)?;
        let context = self
            .contexts
            .get(entry.context() as usize)
            .ok_or(ArtifactError::SuspectLedger)?
            .clone();
        let source = if entry.right.is_local() {
            ArtifactAncestrySource::Leaf(
                self.metadata
                    .get(entry.left.raw() as usize)
                    .ok_or(ArtifactError::SuspectLedger)?
                    .clone(),
            )
        } else {
            let (left, right) = entry.parents();
            ArtifactAncestrySource::Join(left, right)
        };
        Ok(ArtifactAncestryNode {
            id,
            context,
            source,
        })
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(crate) fn capture_ancestry(
        &self,
        root: ArtifactId,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        let selected = self.selected_roots([root], &mut || Ok(()))?;
        let mut nodes = Vec::with_capacity(selected.len());
        for id in selected {
            nodes.push(self.ancestry_node(id)?);
        }
        let result = Ok(ArtifactAncestry::Owned {
            nodes: nodes.into_boxed_slice(),
        });
        #[cfg(test)]
        if ancestry::differential::enabled() {
            self.assert_stored_capture_reference(root, &result);
        }
        result
    }

    #[cfg(test)]
    pub(crate) fn capture_ancestry_controlled(
        &self,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        let selected = self.selected_roots([root], poll)?;
        let mut nodes = Vec::with_capacity(selected.len());
        for id in selected {
            poll()?;
            nodes.push(self.ancestry_node(id)?);
        }
        poll()?;
        let result = Ok(ArtifactAncestry::Owned {
            nodes: nodes.into_boxed_slice(),
        });
        if ancestry::differential::enabled() {
            self.assert_stored_capture_reference(root, &result);
        }
        result
    }

    #[cfg(test)]
    fn assert_stored_capture_reference(
        &self,
        root: ArtifactId,
        result: &Result<ArtifactAncestry, ArtifactInspectionError>,
    ) {
        ancestry::differential::check(self, root, result);
        let stored = Arc::new(AncestryStore::default()).capture(self, root, &mut || Ok(()));
        assert_eq!(
            result.as_ref().map(|_| ()).map_err(|error| *error),
            stored.as_ref().map(|_| ()).map_err(|error| *error),
            "capture root {}",
            root.raw()
        );
        if let (Ok(owned), Ok(stored)) = (result.as_ref(), stored.as_ref()) {
            assert!(owned == stored, "capture root {}", root.raw());
        }
    }

    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
    pub(crate) fn capture_ancestry(
        &self,
        root: ArtifactId,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        let nodes = self
            .selected_roots([root], &mut || Ok(()))?
            .into_iter()
            .map(|id| self.ancestry_node(id))
            .collect::<Result<_, _>>()?;
        Ok(ArtifactAncestry { nodes })
    }

    pub(crate) fn matches_ancestry(
        &self,
        ancestry: &ArtifactAncestry,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<bool, ArtifactInspectionError> {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            ancestry.matches(self, poll)
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            for node in &ancestry.nodes {
                poll()?;
                if self.ancestry_node(node.id)? != *node {
                    return Ok(false);
                }
            }
            poll()?;
            Ok(true)
        }
    }

    pub(crate) fn classify_retirement(
        &self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
        retired: &crate::engine::hash::FxHashSet<Lit>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<ArtifactRetirement, ArtifactInspectionError> {
        #[cfg(test)]
        let _attribution = super::sat::observe::AttributionSpan::new("classify_retirement");
        self.shape().require(JoinShape::Pairs)?;
        let ordered = self.selected_roots(roots, poll)?;
        let mut result = ArtifactRetirement::default();
        for id in ordered {
            #[cfg(test)]
            super::sat::observe::attribution_visit("classified_closure", 1);
            poll()?;
            let entry = self.entry(id)?;
            let context = self
                .contexts
                .get(entry.context() as usize)
                .ok_or(ArtifactError::SuspectLedger)?;
            if context.owner != snapshot.owner() {
                return Err(ArtifactError::AlienProvenanceOwner.into());
            }
            let mut expired = false;
            if entry.right.is_local() {
                let metadata = self
                    .metadata
                    .get(entry.left.raw() as usize)
                    .ok_or(ArtifactError::SuspectLedger)?;
                if metadata.validity != context.validity
                    || metadata.guards != context.guards
                    || metadata.provenance.owner != context.owner
                {
                    return Err(ArtifactError::SuspectLedger.into());
                }
                for &source in metadata.provenance.as_slice() {
                    poll()?;
                    match validate_assertion(source, snapshot) {
                        Ok(()) => {}
                        Err(ArtifactError::RetiredSupport(_)) => expired = true,
                        Err(error) => return Err(error.into()),
                    }
                }
            } else {
                let parents = entry.parents();
                let left = &self.contexts[self.entry(parents.0)?.context() as usize];
                let right = &self.contexts[self.entry(parents.1)?.context() as usize];
                let validity = match (&left.validity, &right.validity) {
                    (ValidityContext::Local, b) | (b, ValidityContext::Local) => b,
                    (ValidityContext::Scoped(a), ValidityContext::Scoped(b))
                        if a.is_ancestor_of(b) =>
                    {
                        &right.validity
                    }
                    (ValidityContext::Scoped(a), ValidityContext::Scoped(b))
                        if b.is_ancestor_of(a) =>
                    {
                        &left.validity
                    }
                    (ValidityContext::SingleQuery(a), ValidityContext::SingleQuery(b))
                        if a == b =>
                    {
                        &left.validity
                    }
                    (ValidityContext::Scoped(a), ValidityContext::SingleQuery(b))
                        if a.is_ancestor_of(&b.scope) =>
                    {
                        &right.validity
                    }
                    (ValidityContext::SingleQuery(a), ValidityContext::Scoped(b))
                        if b.is_ancestor_of(&a.scope) =>
                    {
                        &left.validity
                    }
                    _ => return Err(ArtifactError::SuspectLedger.into()),
                };
                if left.owner != context.owner
                    || right.owner != context.owner
                    || &context.validity != validity
                    || context.guards != left.guards.union(&right.guards)
                {
                    return Err(ArtifactError::SuspectLedger.into());
                }
                expired |= result.expires(parents.0) || result.expires(parents.1);
            }
            match context.validity.validate_for(snapshot) {
                Ok(()) => {}
                Err(
                    ArtifactError::IncompatibleScopedContexts
                    | ArtifactError::IncompatibleSingleQueryContexts,
                ) => expired = true,
                Err(error) => return Err(error.into()),
            }
            expired |= context
                .guards
                .as_slice()
                .iter()
                .any(|guard| retired.contains(guard));
            result.expired.insert(id, expired);
        }
        poll()?;
        Ok(result)
    }

    pub(crate) fn prune_retired(
        &mut self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(), ArtifactInspectionError> {
        self.shape().require(JoinShape::Pairs)?;
        let classification =
            self.classify_retirement(snapshot, roots, &Default::default(), poll)?;
        if classification.expired.values().any(|&expired| expired) {
            return Err(ArtifactError::SuspectLedger.into());
        }
        let mut contexts = Vec::new();
        let mut mapped_contexts = FxHashMap::default();
        let mut metadata = Vec::new();
        let mut leaves = FxHashMap::default();
        let live: Vec<_> = self
            .capture
            .take_live_entries()
            .map(|live| live.into_keys().collect())
            .unwrap_or_else(|| {
                (0..self.entries.len())
                    .map(|index| ArtifactId::from_raw(index as u32))
                    .collect()
            });
        #[cfg(any(test, feature = "certify"))]
        let canonical_leaves: FxHashSet<_> = self.leaves.values().copied().collect();
        #[cfg(any(test, feature = "certify"))]
        let mut mapped_metadata = FxHashMap::default();
        let mut kept = FxHashMap::default();
        for id in live {
            #[cfg(test)]
            super::sat::observe::attribution_visit("pruned_live_headers", 1);
            poll()?;
            let entry = &mut self.entries[id.raw() as usize];
            if !classification.retains(id) {
                *entry = ArtifactEntry {
                    left: ArtifactId::LOCAL,
                    right: ArtifactId::LOCAL,
                    context: u32::MAX,
                };
                continue;
            }
            let old_context = entry.context();
            let context = *mapped_contexts.entry(old_context).or_insert_with(|| {
                let old = &self.contexts[old_context as usize];
                let index = contexts.len() as u32;
                contexts.push(ArtifactContext {
                    owner: old.owner,
                    validity: old.validity.clone(),
                    guards: old.guards.clone(),
                });
                index
            });
            entry.context = context;
            if entry.right.is_local() {
                #[cfg(any(test, feature = "certify"))]
                {
                    let leaf = &self.metadata[entry.left.raw() as usize];
                    if canonical_leaves.contains(&id) {
                        leaves.insert(
                            ArtifactKey {
                                context,
                                provenance: leaf.provenance.clone(),
                            },
                            id,
                        );
                    }
                    let index = *mapped_metadata.entry(entry.left).or_insert_with(|| {
                        let index = metadata.len() as u32;
                        metadata.push(leaf.clone());
                        index
                    });
                    entry.left = ArtifactId::from_raw(index);
                }
                #[cfg(not(any(test, feature = "certify")))]
                {
                    let leaf = self.metadata[entry.left.raw() as usize].clone();
                    leaves.insert(
                        ArtifactKey {
                            context,
                            provenance: leaf.provenance.clone(),
                        },
                        id,
                    );
                    entry.left = ArtifactId::from_raw(metadata.len() as u32);
                    metadata.push(leaf);
                }
            }
            kept.insert(id, kept.len());
        }
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            self.contexts.replace(contexts);
            self.metadata.replace(metadata);
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            self.contexts = contexts;
            self.metadata = metadata;
        }
        self.leaves = leaves;
        self.capture = ArtifactCapture::Detached(Some(Box::new(kept)));
        self.memoized.take();
        self.support.take();
        self.admission.clear();
        poll()?;
        #[cfg(test)]
        ancestry::differential::mutation(self);
        Ok(())
    }

    pub(crate) fn inspect_roots(
        &self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<Vec<ArtifactId>, ArtifactInspectionError> {
        self.shape().require(JoinShape::Pairs)?;
        let selected = self.selected_roots(roots, poll)?;
        for &id in &selected {
            poll()?;
            let entry = self.entry(id)?;
            if entry.right.is_local() {
                let provenance = &self
                    .metadata
                    .get(entry.left.raw() as usize)
                    .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?
                    .provenance;
                if provenance.owner != snapshot.owner() {
                    return Err(ArtifactError::AlienProvenanceOwner.into());
                }
                for &source in provenance.as_slice() {
                    poll()?;
                    validate_assertion(source, snapshot)?;
                }
            }
        }
        for &id in &selected {
            poll()?;
            let context = self
                .contexts
                .get(self.entry(id)?.context() as usize)
                .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?;
            if context.owner != snapshot.owner() {
                return Err(ArtifactError::AlienProvenanceOwner.into());
            }
            context.validity.validate_for(snapshot)?;
        }
        poll()?;
        Ok(selected)
    }

    #[cfg(test)]
    pub(crate) fn export(
        &self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
    ) -> Result<ArtifactExport, ArtifactError> {
        self.export_controlled(snapshot, roots, &mut || Ok(()))
            .map_err(|error| match error {
                ArtifactInspectionError::Artifact(error) => error,
                ArtifactInspectionError::Stopped(_) => unreachable!(),
            })
    }

    pub(crate) fn export_controlled(
        &self,
        snapshot: &QuerySnapshot,
        roots: impl IntoIterator<Item = ArtifactId>,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<ArtifactExport, ArtifactInspectionError> {
        self.shape().require(JoinShape::Pairs)?;
        let selected = self.inspect_roots(snapshot, roots, poll)?;
        let mut answer = Self::with_capacity(selected.len());
        answer.capture = ArtifactCapture::Fresh(snapshot.capture_identity());
        let mut mapped = FxHashMap::default();
        for storage in selected {
            poll()?;
            let entry = self.entry(storage)?;
            let context = &self.contexts[entry.context() as usize];
            if context.owner != snapshot.owner() {
                return Err(ArtifactError::AlienProvenanceOwner.into());
            }
            context.validity.validate_for(snapshot)?;
            let id = if entry.right.is_local() {
                answer.admit(self.metadata[entry.left.raw() as usize].clone(), snapshot)?
            } else {
                let parent = |id: ArtifactId| {
                    mapped
                        .get(&id)
                        .copied()
                        .ok_or(ArtifactError::UnknownArtifactId(id.raw()))
                };
                let (left, right) = entry.parents();
                answer.compose(parent(left)?, parent(right)?)?
            };
            mapped.insert(storage, id);
        }
        poll()?;
        let mut exported = answer.into_answer(snapshot)?;
        let mut ids = FxHashMap::default();
        for (storage, id) in mapped {
            poll()?;
            ids.insert(storage, exported.ids.answer_id(id)?);
        }
        exported.ids = ArtifactIdMap(ArtifactIdMapping::Projected {
            identity: exported.ledger.identity,
            ids,
        });
        poll()?;
        Ok(exported)
    }
}

impl ArtifactContext {
    /// Whichever of the two contexts carries the validity `compose_context` selects for the pair. Scope
    /// liveness is the conclusion check's.
    fn stronger<'a>(&'a self, other: &'a Self) -> Result<&'a Self, ArtifactError> {
        if self.owner != other.owner {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        Ok(match (&self.validity, &other.validity) {
            (ValidityContext::Local, _) => other,
            (_, ValidityContext::Local) => self,
            (ValidityContext::Scoped(a), ValidityContext::Scoped(b)) => {
                if a.is_ancestor_of(b) {
                    other
                } else if b.is_ancestor_of(a) {
                    self
                } else {
                    return Err(ArtifactError::IncompatibleScopedContexts);
                }
            }
            (ValidityContext::SingleQuery(a), ValidityContext::SingleQuery(b)) => {
                if Arc::ptr_eq(a, b) || a == b {
                    self
                } else {
                    return Err(ArtifactError::IncompatibleSingleQueryContexts);
                }
            }
            (ValidityContext::Scoped(scope), ValidityContext::SingleQuery(query))
                if scope.is_ancestor_of(&query.scope) =>
            {
                other
            }
            (ValidityContext::SingleQuery(query), ValidityContext::Scoped(scope))
                if scope.is_ancestor_of(&query.scope) =>
            {
                self
            }
            _ => return Err(ArtifactError::IncompatibleScopedContexts),
        })
    }

    /// The context `compose_context` gives the pair.
    fn joined(&self, other: &Self) -> Result<Self, ArtifactError> {
        Ok(Self {
            owner: self.owner,
            validity: self.stronger(other)?.validity.clone(),
            guards: self.guards.union(&other.guards),
        })
    }

    /// Whether joining `other` with this context gives this context.
    fn absorbs(&self, other: &Self) -> bool {
        self.guards.as_slice().is_empty()
            && other.guards.as_slice().is_empty()
            && self
                .stronger(other)
                .is_ok_and(|stronger| stronger.validity == self.validity)
    }
}

/// Offset and count of a join's antecedents as entry fields, for `count` antecedents stored from `offset` on.
/// `u32::MAX` in the count field marks a leaf.
fn antecedent_span(offset: usize, count: usize) -> Result<(u32, u32), ArtifactError> {
    match offset.checked_add(count) {
        Some(end) if end < u32::MAX as usize => Ok((offset as u32, count as u32)),
        _ => Err(ArtifactError::AntecedentSpaceExhausted),
    }
}

/// Whether `absorber`, when there is one, is among `noted`. The antecedents an absorber replaces are stored
/// nowhere, so an identity beyond the `known` ones is rejected here.
#[inline]
fn absorbed(
    absorber: ArtifactId,
    noted: &[ArtifactId],
    known: usize,
) -> Result<bool, ArtifactError> {
    if absorber.is_local() {
        return Ok(false);
    }
    let mut absorbed = false;
    let mut newest = 0;
    for &id in noted {
        absorbed |= id == absorber;
        newest = newest.max(id.raw());
    }
    if newest as usize >= known {
        return Err(ArtifactError::UnknownArtifactId(newest));
    }
    Ok(absorbed)
}

/// Antecedent-list joins. Recording stores identities only; [`Self::conclude`] makes the checks pair
/// composition makes per pair, and [`Self::try_get`] materializes a join's support and context.
impl ArtifactRegistry {
    #[inline]
    fn shape(&self) -> JoinShape {
        match self.capture {
            ArtifactCapture::Listed(_) => JoinShape::AntecedentLists,
            _ => JoinShape::Pairs,
        }
    }

    fn lists(&self) -> Result<&AntecedentLists, ArtifactError> {
        match &self.capture {
            ArtifactCapture::Listed(lists) => Ok(lists),
            _ => Err(ArtifactError::JoinShapeMismatch),
        }
    }

    /// The join of `noted`, none of them `LOCAL`: the artifact itself when it is alone, the absorber when it is
    /// among them, else a new join.
    #[inline(never)]
    pub(crate) fn join_antecedents(
        &mut self,
        noted: &[ArtifactId],
    ) -> Result<ArtifactId, ArtifactError> {
        match noted {
            [] => Err(self.quarantine(ArtifactError::SuspectLedger)),
            &[only] => Ok(only),
            _ => match &mut self.capture {
                ArtifactCapture::Listed(lists) => {
                    let stored = lists.store();
                    let offset = stored.len();
                    stored.extend_from_slice(noted);
                    self.join_stored(offset)
                }
                _ => Err(self.quarantine(ArtifactError::JoinShapeMismatch)),
            },
        }
    }

    /// The join of `seed` and `rest` as one record; a pair registry composes them in this order. `neutral` is
    /// the solver's local artifact, which no join stores.
    #[inline]
    pub(crate) fn join(
        &mut self,
        seed: ArtifactId,
        rest: impl Iterator<Item = ArtifactId>,
        neutral: ArtifactId,
    ) -> Result<ArtifactId, ArtifactError> {
        #[cfg(test)]
        let (rest, shadow) = {
            let rest: Vec<ArtifactId> = rest.collect();
            let mut shadow = self.shadow_open(seed);
            for &id in &rest {
                self.shadow_compose(&mut shadow, id);
            }
            (rest.into_iter(), shadow)
        };
        let ArtifactCapture::Listed(lists) = &mut self.capture else {
            return Err(self.quarantine(ArtifactError::JoinShapeMismatch));
        };
        let stored = lists.store();
        let offset = stored.len();
        // Without a substantive antecedent a pair registry returns the seed, or else the neutral artifact.
        let mut scaffold = seed;
        let mut last = seed;
        if !(seed.is_local() || seed == neutral) {
            stored.push(seed);
        }
        for id in rest {
            if id.is_local() || id == last {
                continue;
            }
            if id == neutral {
                if scaffold.is_local() {
                    scaffold = id;
                }
                continue;
            }
            last = id;
            stored.push(id);
        }
        let joined = match stored.len() - offset {
            0 => Ok(scaffold),
            1 => Ok(stored.pop().unwrap_or(scaffold)),
            _ => self.join_stored(offset),
        };
        #[cfg(test)]
        if let Ok(id) = joined {
            self.shadow_bind(id, shadow);
        }
        joined
    }

    /// Makes the antecedents stored from `offset` on one join, or removes them when the absorber is among
    /// them. A failure quarantines the ledger.
    #[inline(always)]
    fn join_stored(&mut self, offset: usize) -> Result<ArtifactId, ArtifactError> {
        let joined = match (self.failure, &mut self.capture) {
            (Some(error), _) => Err(error),
            (None, ArtifactCapture::Listed(lists)) => {
                let absorber = lists.absorber(&self.contexts, &self.entries);
                match absorbed(absorber, &lists.stored[offset..], self.entries.len()) {
                    Ok(true) => {
                        lists.stored.truncate(offset);
                        return Ok(absorber);
                    }
                    Ok(false) => antecedent_span(offset, lists.stored.len() - offset),
                    Err(error) => Err(error),
                }
            }
            (None, _) => Err(ArtifactError::JoinShapeMismatch),
        };
        match joined {
            Ok((offset, count)) => {
                let id = Self::next_id(self.entries.len());
                if self.memoized.get().is_some() {
                    self.memoized.take();
                }
                self.entries.push(ArtifactEntry {
                    left: ArtifactId(offset),
                    right: ArtifactId(count),
                    context: DEFERRED_CONTEXT,
                });
                Ok(id)
            }
            Err(error) => Err(self.quarantine(error)),
        }
    }

    /// The antecedents of join `entry`.
    fn antecedents(&self, entry: &ArtifactEntry) -> Result<&[ArtifactId], ArtifactError> {
        let lists = self.lists()?;
        let offset = entry.left.raw() as usize;
        lists
            .stored
            .get(offset..offset + entry.right.raw() as usize)
            .filter(|_| entry.context == DEFERRED_CONTEXT)
            .ok_or(ArtifactError::SuspectLedger)
    }

    /// The checks pair composition makes at every pair, once per conclusion: every context is live and
    /// composes with every other, and every join names at least two earlier entries. A failure quarantines the
    /// ledger.
    pub(crate) fn conclude(&mut self) -> Result<(), ArtifactError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        let concluded = self
            .lists()
            .and_then(|lists| self.conclusion(lists.concluded));
        if let Err(error) = concluded {
            return Err(self.quarantine(error));
        }
        let covered = (self.entries.len(), self.contexts.len());
        if let ArtifactCapture::Listed(lists) = &mut self.capture {
            lists.concluded = covered;
        }
        Ok(())
    }

    /// [`Self::conclude`] for the entries from `concluded.0` on and the context pairs with a member from
    /// `concluded.1` on; liveness is checked for every context.
    fn conclusion(&self, concluded: (usize, usize)) -> Result<(), ArtifactError> {
        let stored = self.lists()?.stored.as_slice();
        // A join carries `DEFERRED_CONTEXT` where a leaf carries its context: no context may have that index.
        if self.contexts.len() > DEFERRED_CONTEXT as usize {
            return Err(ArtifactError::SuspectLedger);
        }
        Self::compatible_contexts(&self.contexts, concluded.1)?;
        let entries = self
            .entries
            .get(concluded.0..)
            .ok_or(ArtifactError::SuspectLedger)?;
        for (entry, index) in entries.iter().zip(concluded.0..) {
            if entry.right.is_local() {
                continue;
            }
            let offset = entry.left.raw() as usize;
            let antecedents = stored
                .get(offset..offset + entry.right.raw() as usize)
                .ok_or(ArtifactError::SuspectLedger)?;
            let mut newest = 0;
            for id in antecedents {
                newest = newest.max(id.raw());
            }
            if antecedents.len() < 2 || entry.context != DEFERRED_CONTEXT {
                return Err(ArtifactError::SuspectLedger);
            }
            if newest as usize >= index {
                return Err(ArtifactError::UnknownArtifactId(newest));
            }
        }
        Ok(())
    }

    /// The context half of [`Self::conclusion`]: every context must be live, and every pair with a member
    /// from `checked` on must compose. Pairs that all compose at once are proven instead of tested.
    fn compatible_contexts(
        contexts: &[ArtifactContext],
        checked: usize,
    ) -> Result<(), ArtifactError> {
        for context in contexts {
            context.validity.require_live()?;
        }
        if checked >= contexts.len() || Self::provably_compatible(contexts) {
            return Ok(());
        }
        Self::pairs_compatible(contexts, checked)
    }

    /// Whether every pair of `contexts` composes: one owner, the scoped contexts one chain, at most one
    /// single query, under the chain's deepest scope.
    fn provably_compatible(contexts: &[ArtifactContext]) -> bool {
        let Some(owner) = contexts.first().map(|context| context.owner) else {
            return true;
        };
        let mut query = None;
        let mut deepest = None;
        for context in contexts {
            if context.owner != owner {
                return false;
            }
            match &context.validity {
                ValidityContext::Local => {}
                ValidityContext::Scoped(scope) => match &deepest {
                    None => deepest = Some(scope),
                    Some(current) => {
                        if scope.0.depth > current.0.depth {
                            if !current.is_ancestor_of(scope) {
                                return false;
                            }
                            deepest = Some(scope);
                        } else if scope.0.depth < current.0.depth {
                            if !scope.is_ancestor_of(current) {
                                return false;
                            }
                        } else if scope != *current {
                            return false;
                        }
                    }
                },
                ValidityContext::SingleQuery(current) => match query {
                    None => query = Some(current),
                    Some(first) if Arc::ptr_eq(first, current) || first == current => {}
                    Some(_) => return false,
                },
            }
        }
        match (query, deepest) {
            (Some(query), Some(deepest)) => deepest.is_ancestor_of(&query.scope),
            _ => true,
        }
    }

    /// The all-pairs check [`Self::compatible_contexts`] falls back to: every pair with a member from
    /// `checked` on must compose.
    fn pairs_compatible(contexts: &[ArtifactContext], checked: usize) -> Result<(), ArtifactError> {
        for (index, context) in contexts.iter().enumerate().skip(checked) {
            for earlier in &contexts[..index] {
                earlier.stronger(context)?;
            }
        }
        Ok(())
    }

    /// Support and context of antecedent-list join `id`, memoized.
    #[inline(never)]
    fn materialize_list(&self, id: ArtifactId) -> Result<&ArtifactMeta, ArtifactError> {
        self.lists()?;
        let memoized = self
            .memoized
            .get_or_init(|| (0..self.entries.len()).map(|_| OnceLock::new()).collect());
        let cached = memoized
            .get(id.raw() as usize)
            .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?;
        if cached.get().is_none() {
            let mut ids = Vec::new();
            let mut context: Option<ArtifactContext> = None;
            let mut join = |antecedent: ArtifactContext| -> Result<(), ArtifactError> {
                context = Some(match context.take() {
                    Some(context) => context.joined(&antecedent)?,
                    None => antecedent,
                });
                Ok(())
            };
            let mut leaf_contexts = vec![false; self.contexts.len()];
            let mut pending = vec![id];
            let mut seen = vec![false; id.raw() as usize + 1];
            while let Some(next) = pending.pop() {
                let index = next.raw() as usize;
                let visited = seen.get_mut(index).ok_or(ArtifactError::SuspectLedger)?;
                if std::mem::replace(visited, true) {
                    continue;
                }
                let entry = &self.entries[index];
                if entry.right.is_local() {
                    let leaf_context = entry.context() as usize;
                    if !std::mem::replace(&mut leaf_contexts[leaf_context], true) {
                        join(self.contexts[leaf_context].clone())?;
                    }
                    ids.extend_from_slice(
                        self.metadata[entry.left.raw() as usize]
                            .provenance
                            .as_slice(),
                    );
                } else if let Some(metadata) = memoized[index].get() {
                    join(ArtifactContext {
                        owner: metadata.provenance.owner,
                        validity: metadata.validity.clone(),
                        guards: metadata.guards.clone(),
                    })?;
                    ids.extend_from_slice(metadata.provenance.as_slice());
                } else {
                    let antecedents = self.antecedents(entry)?;
                    if antecedents.iter().any(|id| id.raw() as usize >= index) {
                        return Err(ArtifactError::SuspectLedger);
                    }
                    pending.extend_from_slice(antecedents);
                }
            }
            let context = context.ok_or(ArtifactError::SuspectLedger)?;
            ids.sort_unstable();
            ids.dedup();
            let metadata = ArtifactMeta::new(
                context.validity.discipline(),
                ProvenanceSet {
                    owner: context.owner,
                    ids: AssertionSupport::from_sorted(ids),
                },
                context.validity,
            )?
            .with_guards(context.guards);
            let _ = cached.set(Box::new(metadata));
        }
        Ok(cached.get().expect("materialized dependency"))
    }
}

#[cfg(test)]
impl ArtifactRegistry {
    fn shadow(&self) -> Option<&pairwise_shadow::PairwiseShadow> {
        self.lists().ok()?.shadow.as_deref()
    }

    fn lists_mut(&mut self) -> Option<&mut AntecedentLists> {
        match &mut self.capture {
            ArtifactCapture::Listed(lists) => Some(lists),
            _ => None,
        }
    }

    fn shadow_mut(&mut self) -> Option<&mut pairwise_shadow::PairwiseShadow> {
        self.lists_mut()?.shadow.as_deref_mut()
    }
}

#[cfg(test)]
mod pairwise_shadow;
#[cfg(test)]
pub(crate) use pairwise_shadow::{ShadowAudit, ShadowJoin};

pub(crate) type ArtifactLedger = ArtifactRegistry;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct AnswerLedgerIdentity(NonZeroU64);

impl AnswerLedgerIdentity {
    fn new() -> Self {
        Self::allocate(&NEXT_ANSWER_LEDGER_ID)
    }

    fn allocate(counter: &AtomicU64) -> Self {
        let identity = counter
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("answer ledger identity space exhausted");
        Self(NonZeroU64::new(identity).expect("answer ledger identities are nonzero"))
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct AnswerArtifactId {
    identity: AnswerLedgerIdentity,
    index: u32,
}

impl AnswerArtifactId {
    pub(crate) fn identity(self) -> AnswerLedgerIdentity {
        self.identity
    }

    #[cfg(test)]
    pub(super) const fn index(self) -> u32 {
        self.index
    }

    #[cfg(test)]
    pub(super) const fn with_index(self, index: u32) -> Self {
        Self { index, ..self }
    }
}

pub(crate) struct ArtifactIdMap(ArtifactIdMapping);

enum ArtifactIdMapping {
    Identity {
        identity: AnswerLedgerIdentity,
        len: usize,
    },
    Projected {
        identity: AnswerLedgerIdentity,
        ids: FxHashMap<ArtifactId, AnswerArtifactId>,
    },
}

impl ArtifactIdMap {
    pub(crate) fn identity(&self) -> AnswerLedgerIdentity {
        match &self.0 {
            ArtifactIdMapping::Identity { identity, .. }
            | ArtifactIdMapping::Projected { identity, .. } => *identity,
        }
    }

    pub(crate) fn answer_id(&self, id: ArtifactId) -> Result<AnswerArtifactId, ArtifactError> {
        match &self.0 {
            ArtifactIdMapping::Identity { identity, len } if (id.raw() as usize) < *len => {
                Ok(AnswerArtifactId {
                    identity: *identity,
                    index: id.raw(),
                })
            }
            ArtifactIdMapping::Projected { ids, .. } => ids
                .get(&id)
                .copied()
                .ok_or(ArtifactError::UnknownArtifactId(id.raw())),
            _ => Err(ArtifactError::UnknownArtifactId(id.raw())),
        }
    }
}

pub(crate) struct ArtifactExport {
    pub(crate) ledger: CheckedArtifactLedger,
    pub(crate) ids: ArtifactIdMap,
}

#[derive(Debug)]
pub(crate) struct CheckedArtifactLedger {
    identity: AnswerLedgerIdentity,
    capture: QueryCaptureIdentity,
    registry: ArtifactRegistry,
}

impl CheckedArtifactLedger {
    pub(crate) fn identity(&self) -> AnswerLedgerIdentity {
        self.identity
    }

    #[cfg(test)]
    fn answer_id_for_test(&self, index: u32) -> AnswerArtifactId {
        AnswerArtifactId {
            identity: self.identity,
            index,
        }
    }

    pub(crate) fn try_get(&self, id: AnswerArtifactId) -> Result<&ArtifactMeta, ArtifactError> {
        if id.identity != self.identity {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        self.registry
            .try_get(ArtifactId(id.index))
            .map_err(|error| match error {
                ArtifactError::UnknownArtifactId(_) => ArtifactError::UnknownArtifact,
                error => error,
            })
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        if self.capture.same_capture(snapshot) {
            Ok(())
        } else {
            Err(ArtifactError::AnswerContextMismatch)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Derived<T> {
    value: T,
    metadata: ArtifactMeta,
}

impl<T> Derived<T> {
    pub(crate) fn new(value: T, metadata: ArtifactMeta) -> Self {
        Self { value, metadata }
    }

    #[cfg(test)]
    pub(crate) fn value(&self) -> &T {
        &self.value
    }

    #[cfg(test)]
    pub(crate) fn metadata(&self) -> &ArtifactMeta {
        &self.metadata
    }

    pub(crate) fn into_parts(self) -> (T, ArtifactMeta) {
        (self.value, self.metadata)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;
    use crate::term::{Operator, Term};

    mod antecedent_lists;

    fn boolean(session: &mut Session, name: &str) -> Term {
        let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
        session
            .construct(Operator::Apply(declaration), &[])
            .unwrap()
    }

    #[test]
    fn retained_prune_preserves_live_ids_and_releases_expired_query_payloads() {
        let mut session = Session::new();
        let p = boolean(&mut session, "prune");
        let source = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::default();
        registry.detach().unwrap();
        let live = registry
            .admit(scoped_metadata(&snapshot, &[source]), &snapshot)
            .unwrap();
        let mut previous = None;
        for ordinal in 0..32 {
            let key = SingleQueryKey::for_snapshot(&snapshot).unwrap();
            let weak = Arc::downgrade(&key);
            let guard = Lit((ordinal + 100) * 2 + 1);
            let metadata = ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::SingleQuery(key),
            )
            .unwrap()
            .with_guards(PhysicalGuards::new(vec![guard]).unwrap());
            let query = registry.admit(metadata, &snapshot).unwrap();
            let joined = registry.compose(live, query).unwrap();
            registry.try_get(joined).unwrap();
            let retirement = registry
                .classify_retirement(
                    &snapshot,
                    [joined],
                    &[guard].into_iter().collect(),
                    &mut || Ok(()),
                )
                .unwrap();
            assert!(retirement.expires(query));
            assert!(retirement.expires(joined));
            assert!(!retirement.expires(live));
            registry
                .prune_retired(&snapshot, [live], &mut || Ok(()))
                .unwrap();
            registry.detach().unwrap();
            assert!(weak.upgrade().is_none());
            assert!(!registry.contains(query));
            assert!(!registry.contains(joined));
            if let Some(previous) = previous {
                assert!(query.raw() > previous);
            }
            previous = Some(joined.raw());
            registry.try_get(live).unwrap();
            assert_eq!(registry.metadata.len(), 1);
            assert_eq!(registry.contexts.len(), 1);
            assert_eq!(registry.capture.live_entries().unwrap().len(), 1);
            let export = registry.export(&snapshot, [live]).unwrap();
            export.ids.answer_id(live).unwrap();
            assert_eq!(
                export.ids.answer_id(query),
                Err(ArtifactError::UnknownArtifactId(query.raw()))
            );
        }
    }

    #[test]
    fn retained_classification_rejects_corrupt_summaries_and_dependencies() {
        let mut session = Session::new();
        let p = boolean(&mut session, "hidden");
        let source = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for corruption in 0..8 {
            let mut registry = ArtifactRegistry::default();
            registry.detach().unwrap();
            let live = registry
                .admit(scoped_metadata(&snapshot, &[source]), &snapshot)
                .unwrap();
            let guard = Lit(201);
            let query = registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::SingleQuery,
                        ProvenanceSet::for_local_scaffolding(&snapshot),
                        ValidityContext::SingleQuery(
                            SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                        ),
                    )
                    .unwrap()
                    .with_guards(PhysicalGuards::new(vec![guard]).unwrap()),
                    &snapshot,
                )
                .unwrap();
            let joined = registry.compose(live, query).unwrap();
            assert!(!registry.entry(joined).unwrap().right.is_local());
            let leaf_index = registry.entry(query).unwrap().left.raw() as usize;
            let leaf_context = registry.entry(query).unwrap().context() as usize;
            let derived_context = registry.entry(joined).unwrap().context() as usize;
            match corruption {
                0 => {
                    registry.entries[joined.raw() as usize].context =
                        registry.entry(live).unwrap().context
                }
                1 => registry.contexts[derived_context].guards = PhysicalGuards::default(),
                2 => registry.contexts[leaf_context].guards = PhysicalGuards::default(),
                3 => registry.entries[joined.raw() as usize].left = joined,
                4 => {
                    registry.entries[query.raw() as usize].left = ArtifactId::from_raw(u32::MAX - 1)
                }
                5 => registry.entries[query.raw() as usize].context = FULL_SUPPORT - 1,
                6 => registry.metadata[leaf_index].validity = ValidityContext::Local,
                7 => {
                    registry.entries[joined.raw() as usize].right =
                        ArtifactId::from_raw(u32::MAX - 1)
                }
                _ => unreachable!(),
            }
            assert!(matches!(
                registry.classify_retirement(
                    &snapshot,
                    [joined],
                    &[guard].into_iter().collect(),
                    &mut || Ok(())
                ),
                Err(ArtifactInspectionError::Artifact(
                    ArtifactError::SuspectLedger
                ))
            ));
            assert_eq!(registry.failure(), None);
        }
    }

    #[test]
    fn retained_pruning_rejects_expired_survivor_roots() {
        let mut session = Session::new();
        let p = boolean(&mut session, "expired");
        session.push(1).unwrap();
        let source = session.assert(p, None).unwrap();
        let old = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::default();
        registry.detach().unwrap();
        let id = registry
            .admit(scoped_metadata(&old, &[source]), &old)
            .unwrap();
        session.pop(1).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            registry.prune_retired(&next, [id], &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::SuspectLedger
            ))
        ));
        assert!(registry.contains(id));
        assert_eq!(registry.failure(), None);
    }

    fn scoped_metadata(snapshot: &QuerySnapshot, ids: &[AssertionId]) -> ArtifactMeta {
        ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot(ids.iter().copied(), snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(snapshot)),
        )
        .unwrap()
    }

    #[test]
    fn persistent_registry_preserves_appended_support_and_exported_ancestry() {
        let mut session = Session::new();
        let p = boolean(&mut session, "persistent");
        let first_id = session.assert(p, None).unwrap();
        let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        let old = registry
            .admit(
                scoped_metadata(&first, &[first_id]).with_guards(
                    PhysicalGuards::new(vec![super::super::lit::Var(0).neg()]).unwrap(),
                ),
                &first,
            )
            .unwrap();
        assert!(registry.entry(old).unwrap().has_full_support());
        registry.detach().unwrap();
        assert!(registry.capture.is_none());
        assert!(!registry.entry(old).unwrap().has_full_support());
        let historical = registry.export(&first, [old]).unwrap();
        let old_answer = historical.ids.answer_id(old).unwrap();
        let second_id = session.assert(p, None).unwrap();
        let second = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let new = registry
            .admit(
                scoped_metadata(&second, &[second_id]).with_guards(
                    PhysicalGuards::new(vec![super::super::lit::Var(1).neg()]).unwrap(),
                ),
                &second,
            )
            .unwrap();
        let joined = registry.compose(old, new).unwrap();
        assert_ne!(joined, old);
        assert_eq!(
            registry.guards(joined).unwrap(),
            &[
                super::super::lit::Var(0).neg(),
                super::super::lit::Var(1).neg()
            ]
        );
        assert_eq!(
            registry.metadata(joined).unwrap().provenance().as_slice(),
            &[first_id, second_id]
        );
        let current = registry.export(&second, [joined, joined]).unwrap();
        assert_eq!(current.ledger.registry.len(), 3);
        for storage in [old, new, joined] {
            assert_eq!(
                current
                    .ledger
                    .try_get(current.ids.answer_id(storage).unwrap())
                    .unwrap(),
                &registry.metadata(storage).unwrap()
            );
        }
        assert_eq!(registry.compose(joined, old).unwrap(), joined);
        assert_eq!(registry.compose(new, joined).unwrap(), joined);
        assert!(registry.capture.is_none());
        assert_eq!(
            historical
                .ledger
                .try_get(old_answer)
                .unwrap()
                .provenance()
                .as_slice(),
            &[first_id]
        );
        historical.ledger.validate_for(&first).unwrap();
        assert_eq!(
            historical.ledger.validate_for(&second),
            Err(ArtifactError::AnswerContextMismatch)
        );
        drop(registry);
        historical.ledger.validate_for(&first).unwrap();
        current.ledger.validate_for(&second).unwrap();
    }

    #[test]
    fn registry_export_remaps_filtered_storage_and_rejects_unselected_ids() {
        let mut session = Session::new();
        let p = boolean(&mut session, "filtered");
        let ids: Vec<_> = (0..3).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let unused = registry
            .admit(scoped_metadata(&snapshot, &ids[..1]), &snapshot)
            .unwrap();
        let left = registry
            .admit(scoped_metadata(&snapshot, &ids[1..2]), &snapshot)
            .unwrap();
        let right = registry
            .admit(scoped_metadata(&snapshot, &ids[2..]), &snapshot)
            .unwrap();
        let root = registry.compose(left, right).unwrap();
        let exported = registry.export(&snapshot, [root]).unwrap();
        assert_eq!(exported.ids.answer_id(left).unwrap().index, 0);
        assert_eq!(
            exported.ids.answer_id(unused),
            Err(ArtifactError::UnknownArtifactId(unused.raw()))
        );
        assert_eq!(exported.ledger.registry.len(), 3);
        assert_eq!(
            exported
                .ledger
                .try_get(exported.ids.answer_id(root).unwrap())
                .unwrap()
                .provenance()
                .as_slice(),
            &ids[1..]
        );
        assert!(registry
            .export(&snapshot, [ArtifactId::from_raw(99)])
            .is_err());
    }

    #[test]
    fn registry_export_rejects_changed_query_retired_and_alien_support() {
        let mut session = Session::new();
        let p = boolean(&mut session, "stale");
        session.push(1).unwrap();
        let id = session.assert(p, None).unwrap();
        let first = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let scoped = registry
            .admit(scoped_metadata(&first, &[id]), &first)
            .unwrap();
        let query = registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::SingleQuery,
                    ProvenanceSet::for_snapshot([id], &first).unwrap(),
                    ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&first).unwrap()),
                )
                .unwrap(),
                &first,
            )
            .unwrap();
        let joined = registry.compose(scoped, query).unwrap();
        let historical = registry.export(&first, [joined]).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            registry.export(&changed, [joined]),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        ));
        registry.export(&changed, [scoped]).unwrap();
        session.pop(1).unwrap();
        let popped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            registry.export(&popped, [joined]),
            Err(ArtifactError::RetiredSupport(_))
        ));
        let alien = Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        assert!(matches!(
            registry.export(&alien, [scoped]),
            Err(ArtifactError::AlienProvenanceOwner)
        ));
        historical.ledger.validate_for(&first).unwrap();
    }

    #[test]
    fn artifact_ids_check_reserved_and_overflow_boundaries() {
        for len in [0, 1, u32::MAX as usize - 1] {
            let id = ArtifactLedger::next_id(len);
            assert!(!id.is_local());
            assert_eq!(id.raw() as usize, len);
        }
        for len in std::iter::once(u32::MAX as usize)
            .chain((u32::MAX as usize).checked_add(1))
            .chain((usize::BITS > u32::BITS).then_some(usize::MAX))
        {
            let original = std::panic::catch_unwind(|| {
                let id = ArtifactId(
                    u32::try_from(len).expect("artifact ledger exceeds u32 identity space"),
                );
                assert_ne!(
                    id,
                    ArtifactId::LOCAL,
                    "artifact ledger exhausted identity space"
                );
                id
            })
            .unwrap_err();
            let outlined = std::panic::catch_unwind(|| ArtifactLedger::next_id(len)).unwrap_err();
            assert_eq!(
                outlined.downcast_ref::<String>().unwrap(),
                original.downcast_ref::<String>().unwrap()
            );
        }
    }

    #[test]
    fn ledger_join_ids_are_bounded_and_match_eager_metadata() {
        let mut session = Session::new();
        let p = boolean(&mut session, "join");
        let assertions: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let contexts = [
            ValidityContext::Local,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        ];
        let guards = [
            PhysicalGuards::default(),
            PhysicalGuards::new(vec![super::super::lit::Var(0).neg()]).unwrap(),
        ];
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 0);
        let mut leaves = Vec::new();
        for validity in contexts {
            for guard in &guards {
                for mask in 1..1 << assertions.len() {
                    let support = assertions
                        .iter()
                        .enumerate()
                        .filter_map(|(index, &id)| (mask & (1 << index) != 0).then_some(id));
                    let metadata = ArtifactMeta::new(
                        validity.discipline(),
                        ProvenanceSet::for_snapshot(support, &snapshot).unwrap(),
                        validity.clone(),
                    )
                    .unwrap()
                    .with_guards(guard.clone());
                    let id = ledger.admit(metadata.clone(), &snapshot).unwrap();
                    assert!(!id.is_local());
                    assert!((id.raw() as usize) < ledger.entries.len());
                    leaves.push((id, metadata));
                }
            }
        }
        let mut joins = Vec::new();
        for (left, a) in &leaves {
            for (right, b) in &leaves {
                let id = ledger.compose(*left, *right).unwrap();
                assert!(!id.is_local());
                assert!((id.raw() as usize) < ledger.entries.len());
                joins.push((id, a.compose(b).unwrap()));
            }
        }
        let checked = ledger.check(&snapshot).unwrap();
        for (id, expected) in joins {
            assert_eq!(
                checked
                    .try_get(checked.answer_id_for_test(id.raw()))
                    .unwrap(),
                &expected
            );
        }
    }

    #[test]
    fn provenance_unions_preserve_exact_support_and_reuse_contained_sets() {
        let mut session = Session::new();
        let p = boolean(&mut session, "support");
        let assertions: Vec<_> = (0..6).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let supports: Vec<_> = (0..1 << assertions.len())
            .map(|mask| {
                let ids: Vec<_> = assertions
                    .iter()
                    .enumerate()
                    .filter_map(|(index, &id)| (mask & (1 << index) != 0).then_some(id))
                    .collect();
                if ids.is_empty() {
                    ProvenanceSet::for_local_scaffolding(&snapshot)
                } else {
                    ProvenanceSet::for_snapshot(ids, &snapshot).unwrap()
                }
            })
            .collect();
        for (left, target) in supports.iter().enumerate() {
            for (right, incoming) in supports.iter().enumerate() {
                let mut union = target.clone();
                union.union_assign(incoming).unwrap();
                assert_eq!(union, supports[left | right]);
                union.validate_for(&snapshot).unwrap();
                if left & right == right {
                    assert!(union.ids.shares_storage(&target.ids));
                }
            }
        }

        let mut alien_session = Session::new();
        let alien_snapshot = alien_session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let alien = ProvenanceSet::for_local_scaffolding(&alien_snapshot);
        let mut wide = supports.last().unwrap().clone();
        let before = wide.clone();
        assert_eq!(
            wide.union_assign(&alien),
            Err(ArtifactError::AlienProvenanceOwner)
        );
        assert_eq!(wide, before);
    }

    #[test]
    fn contained_support_still_composes_and_rejects_incompatible_validity() {
        let mut session = Session::new();
        let p = boolean(&mut session, "validity");
        let assertions: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let wide = ProvenanceSet::for_snapshot(assertions.clone(), &snapshot).unwrap();
        let subset =
            ProvenanceSet::for_snapshot([assertions[1], assertions[3]], &snapshot).unwrap();
        let mut combined =
            ArtifactMeta::new(PassDiscipline::Local, wide.clone(), ValidityContext::Local).unwrap();
        let scoped = ArtifactMeta::new(
            PassDiscipline::Scoped,
            subset.clone(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap();
        combined.compose_assign(&scoped).unwrap();
        assert_eq!(combined.provenance(), &wide);
        assert!(combined.provenance.ids.shares_storage(&wide.ids));
        assert_eq!(combined.discipline(), PassDiscipline::Scoped);
        let query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            subset.clone(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap();
        combined.compose_assign(&query).unwrap();
        assert_eq!(combined.discipline(), PassDiscipline::SingleQuery);
        combined.validate_for(&snapshot).unwrap();
        let before = combined.clone();
        let recaptured = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let incompatible = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            subset,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&recaptured).unwrap()),
        )
        .unwrap();
        assert_eq!(
            combined.compose_assign(&incompatible),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(combined, before);
    }

    #[test]
    fn distinct_leaf_admission_shares_metadata_without_changing_canonical_identity() {
        let mut session = Session::new();
        let p = boolean(&mut session, "producer");
        let sources: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let metadata = scoped_metadata(&snapshot, &sources)
            .with_guards(PhysicalGuards::new(vec![Lit(21)]).unwrap());
        let mut registry = ArtifactRegistry::default();
        registry.detach().unwrap();
        registry
            .prune_retired(&snapshot, [], &mut || Ok(()))
            .unwrap();
        let canonical = registry.admit(metadata.clone(), &snapshot).unwrap();
        let producers: Vec<_> = (0..3)
            .map(|_| {
                registry
                    .admit_distinct_leaf(metadata.clone(), &snapshot)
                    .unwrap()
            })
            .collect();
        assert_eq!(producers.iter().copied().collect::<FxHashSet<_>>().len(), 3);
        assert_eq!(
            registry.admit(metadata.clone(), &snapshot).unwrap(),
            canonical
        );
        assert_eq!(registry.admission.last(), Some(canonical));
        assert_eq!(registry.leaves.len(), 1);
        assert_eq!(registry.metadata.len(), 1);
        assert_eq!(registry.capture.live_entries().unwrap().len(), 4);
        for producer in producers {
            assert_ne!(producer, canonical);
            assert!(std::ptr::eq(
                registry.try_get(producer).unwrap(),
                registry.try_get(canonical).unwrap(),
            ));
            assert_eq!(registry.metadata(producer).unwrap(), metadata);
            let ancestry = registry.capture_ancestry(producer).unwrap();
            assert!(registry
                .matches_ancestry(&ancestry, &mut || Ok(()))
                .unwrap());
        }
        registry.validate_for(&snapshot).unwrap();
    }

    #[test]
    fn distinct_leaf_pruning_preserves_producer_identity_and_canonical_membership() {
        for keep_canonical in [false, true] {
            let mut session = Session::new();
            let p = boolean(&mut session, "producer-prune");
            let sources: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
            let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let metadata = scoped_metadata(&first, &sources)
                .with_guards(PhysicalGuards::new(vec![Lit(21)]).unwrap());
            let mut registry = ArtifactRegistry::default();
            registry.detach().unwrap();
            let canonical = registry.admit(metadata.clone(), &first).unwrap();
            let producers: Vec<_> = (0..2)
                .map(|_| {
                    registry
                        .admit_distinct_leaf(metadata.clone(), &first)
                        .unwrap()
                })
                .collect();
            let ancestry = registry.capture_ancestry(producers[0]).unwrap();
            let second = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let mut roots = producers.clone();
            if keep_canonical {
                roots.push(canonical);
            }
            registry
                .prune_retired(&second, roots.iter().copied(), &mut || Ok(()))
                .unwrap();
            assert_eq!(registry.contains(canonical), keep_canonical);
            assert_eq!(registry.metadata.len(), 1);
            assert_eq!(registry.leaves.len(), usize::from(keep_canonical));
            assert!(registry
                .matches_ancestry(&ancestry, &mut || Ok(()))
                .unwrap());
            assert!(std::ptr::eq(
                registry.try_get(producers[0]).unwrap(),
                registry.try_get(producers[1]).unwrap(),
            ));
            let next_canonical = registry.admit(metadata.clone(), &second).unwrap();
            if keep_canonical {
                assert_eq!(next_canonical, canonical);
            } else {
                assert!(next_canonical.raw() > producers[1].raw());
            }
            assert!(!producers.contains(&next_canonical));
            let next_producer = registry
                .admit_distinct_leaf(metadata.clone(), &second)
                .unwrap();
            assert!(next_producer.raw() > next_canonical.raw());
            assert!(next_producer.raw() > producers[1].raw());
            roots.extend([next_canonical, next_producer]);
            registry
                .prune_retired(&second, roots, &mut || Ok(()))
                .unwrap();
            assert_eq!(
                registry.admit(metadata.clone(), &second).unwrap(),
                next_canonical
            );
            assert!(registry
                .matches_ancestry(&ancestry, &mut || Ok(()))
                .unwrap());
            for producer in producers.into_iter().chain([next_producer]) {
                assert_eq!(registry.metadata(producer).unwrap(), metadata);
                assert_ne!(producer, next_canonical);
            }
        }
    }

    #[test]
    fn distinct_leaf_admission_preserves_validation_and_first_failure() {
        let mut session = Session::new();
        let p = boolean(&mut session, "producer-invalid");
        let source = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let metadata = scoped_metadata(&snapshot, &[source]);
        let alien = Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        for prior_failure in [None, Some(ArtifactError::InvalidPhysicalGuard)] {
            let mut registry = ArtifactRegistry::default();
            registry.detach().unwrap();
            registry
                .admit_distinct_leaf(metadata.clone(), &snapshot)
                .unwrap();
            if let Some(error) = prior_failure {
                registry.quarantine(error);
            }
            let expected = prior_failure.unwrap_or(ArtifactError::AlienProvenanceOwner);
            assert_eq!(
                registry.admit_distinct_leaf(metadata.clone(), &alien),
                Err(expected),
            );
            assert_eq!(registry.failure(), Some(expected));
            assert_eq!(registry.len(), 0);
        }
    }

    #[test]
    fn repeated_admission_reuses_exact_leaf_and_keeps_capture_quarantine() {
        let mut session = Session::new();
        let p = boolean(&mut session, "admission");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 1);
        let id = ledger.admit(metadata.clone(), &snapshot).unwrap();
        assert_eq!(ledger.admit(metadata.clone(), &snapshot).unwrap(), id);
        assert_eq!(ledger.len(), 1);
        ledger.validate_admission(&snapshot).unwrap();
        assert!(ledger.support.get().is_none());
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(id.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[assertion]
        );
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 1);
        ledger.admit(metadata.clone(), &snapshot).unwrap();
        let other = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            ledger.admit(metadata, &other),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(
            ledger.failure(),
            Some(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(ledger.len(), 0);
    }

    #[test]
    fn retained_dependencies_materialize_exact_support_without_recursive_expansion() {
        let mut session = Session::new();
        let p = boolean(&mut session, "dependency");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let third = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 3);
        let mut leaf = |support, validity: ValidityContext| {
            ledger
                .admit(
                    ArtifactMeta::new(
                        validity.discipline(),
                        ProvenanceSet::for_snapshot([support], &snapshot).unwrap(),
                        validity,
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        };
        let scoped = leaf(
            first,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        );
        let query = leaf(
            second,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        );
        let count = ledger.len();
        let same = ledger.compose(scoped, scoped).unwrap();
        assert_eq!(ledger.compose(same, ArtifactId::LOCAL).unwrap(), scoped);
        assert_eq!(ledger.len(), count);
        ledger.validate_for(&snapshot).unwrap();
        let mut root = scoped;
        for _ in 0..20_000 {
            root = ledger.compose(root, query).unwrap();
        }
        assert_eq!(
            ledger.discipline(root).unwrap(),
            PassDiscipline::SingleQuery
        );
        let metadata = ledger.get(root);
        assert_eq!(metadata.provenance().as_slice(), &[first, second]);
        assert!(std::ptr::eq(metadata, ledger.get(root)));
        let extra = ledger
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([third], &snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                )
                .unwrap(),
                &snapshot,
            )
            .unwrap();
        let previous = root;
        root = ledger.compose(root, extra).unwrap();
        root = ledger.compose(root, previous).unwrap();
        ledger.validate_for(&snapshot).unwrap();
        assert_eq!(
            ledger.support.get().unwrap().as_slice(),
            &[first, second, third]
        );
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[first, second, third]
        );
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .discipline(),
            PassDiscipline::SingleQuery
        );
    }

    #[test]
    fn full_support_composition_preserves_exact_support_and_promotes_validity() {
        let mut session = Session::new();
        let p = boolean(&mut session, "full");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let third = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 3);
        let mut admit = |support: &[AssertionId], validity: ValidityContext| {
            ledger
                .admit(
                    ArtifactMeta::new(
                        validity.discipline(),
                        ProvenanceSet::for_snapshot(support.iter().copied(), &snapshot).unwrap(),
                        validity,
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        };
        let scope = ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot));
        let full = admit(&[first, second, third], scope.clone());
        let partial = admit(&[first], scope);
        let query = admit(
            &[second],
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        );
        let count = ledger.len();
        assert_eq!(ledger.compose(full, partial).unwrap(), full);
        assert_eq!(ledger.compose(partial, full).unwrap(), full);
        assert_eq!(ledger.len(), count);
        let root = ledger.compose(full, query).unwrap();
        assert_ne!(root, full);
        assert_eq!(
            ledger.discipline(root).unwrap(),
            PassDiscipline::SingleQuery
        );
        let count = ledger.len();
        for _ in 0..20_000 {
            assert_eq!(ledger.compose(root, partial).unwrap(), root);
            assert_eq!(ledger.compose(query, root).unwrap(), root);
        }
        assert_eq!(ledger.len(), count);
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[first, second, third]
        );
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .discipline(),
            PassDiscipline::SingleQuery
        );
    }

    #[test]
    fn joins_past_the_exact_entries_compose_into_the_full_support_leaf_of_their_context() {
        let mut session = Session::new();
        let p = boolean(&mut session, "saturated");
        let ids: Vec<_> = (0..6).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 0);
        let scope = ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot));
        let query = ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap());
        let mut admit = |support: &[AssertionId], validity: &ValidityContext| {
            ledger
                .admit(
                    ArtifactMeta::new(
                        validity.discipline(),
                        ProvenanceSet::for_snapshot(support.iter().copied(), &snapshot).unwrap(),
                        validity.clone(),
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        };
        let leaves: Vec<_> = ids.iter().map(|&id| admit(&[id], &scope)).collect();
        let single = admit(&ids[..1], &query);
        EXACT_ENTRIES_FOR_TEST.with(|entries| entries.set(Some(ledger.len() + 2)));
        let pair = ledger.compose(leaves[0], leaves[1]).unwrap();
        assert_eq!(ledger.get(pair).provenance().as_slice(), &ids[..2]);
        let triple = ledger.compose(pair, leaves[2]).unwrap();
        assert_eq!(ledger.get(triple).provenance().as_slice(), &ids[..3]);
        let count = ledger.len();
        let saturated = ledger.compose(triple, leaves[3]).unwrap();
        assert!(ledger.entry(saturated).unwrap().has_full_support());
        assert_eq!(
            ledger.get(saturated).provenance().as_slice(),
            ids.as_slice()
        );
        assert_eq!(
            ledger.discipline(saturated).unwrap(),
            PassDiscipline::Scoped
        );
        assert_eq!(ledger.len(), count + 1);
        for (left, right) in [
            (leaves[4], leaves[5]),
            (leaves[0], leaves[5]),
            (pair, leaves[4]),
        ] {
            assert_eq!(ledger.compose(left, right).unwrap(), saturated);
        }
        let other = ledger.compose(triple, single).unwrap();
        assert_ne!(other, saturated);
        assert!(ledger.entry(other).unwrap().has_full_support());
        assert_eq!(ledger.get(other).provenance().as_slice(), ids.as_slice());
        assert_eq!(
            ledger.discipline(other).unwrap(),
            PassDiscipline::SingleQuery
        );
        assert_eq!(ledger.compose(pair, single).unwrap(), other);
        assert_eq!(ledger.len(), count + 2);
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(saturated.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            ids.as_slice()
        );
        let mut persistent = ArtifactRegistry::default();
        let first = persistent
            .admit(scoped_metadata(&snapshot, &ids[..1]), &snapshot)
            .unwrap();
        let second = persistent
            .admit(scoped_metadata(&snapshot, &ids[1..2]), &snapshot)
            .unwrap();
        persistent.detach().unwrap();
        EXACT_ENTRIES_FOR_TEST.with(|entries| entries.set(Some(0)));
        let joined = persistent.compose(first, second).unwrap();
        assert!(!persistent.entry(joined).unwrap().has_full_support());
        assert_eq!(
            persistent.metadata(joined).unwrap().provenance().as_slice(),
            &ids[..2]
        );
        EXACT_ENTRIES_FOR_TEST.with(|entries| entries.set(None));
    }

    #[test]
    fn overlapping_partial_support_does_not_absorb_an_unseen_assertion() {
        let mut session = Session::new();
        let p = boolean(&mut session, "partial");
        let ids: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 3);
        let mut admit = |support: &[AssertionId]| {
            ledger
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Scoped,
                        ProvenanceSet::for_snapshot(support.iter().copied(), &snapshot).unwrap(),
                        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        };
        let a = admit(&ids[..2]);
        let b = admit(&ids[1..3]);
        let c = admit(&ids[3..]);
        let pair = ledger.compose(a, b).unwrap();
        assert_eq!(ledger.get(pair).provenance().as_slice(), &ids[..3]);
        let root = ledger.compose(pair, c).unwrap();
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            ids.as_slice()
        );
    }

    #[test]
    fn full_support_composition_still_rejects_incompatible_and_unknown_dependencies() {
        let mut session = Session::new();
        let p = boolean(&mut session, "invalid");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let full_metadata = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let full = ledger.admit(full_metadata.clone(), &snapshot).unwrap();
        let incompatible = ledger.insert(
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_snapshot([assertion], &changed).unwrap(),
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&changed).unwrap()),
            )
            .unwrap(),
        );
        assert_eq!(
            ledger.compose(full, incompatible),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(ledger.len(), 0);
        assert_eq!(
            ledger.require(ArtifactId::LOCAL),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );

        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 1);
        let full = ledger.admit(full_metadata.clone(), &snapshot).unwrap();
        assert_eq!(
            ledger.compose(full, ArtifactId::from_raw(17)),
            Err(ArtifactError::UnknownArtifactId(17))
        );
        assert_eq!(ledger.len(), 0);

        let alien = Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let full = ledger.admit(full_metadata, &snapshot).unwrap();
        let neutral = ledger.insert(
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(&alien),
                ValidityContext::Local,
            )
            .unwrap(),
        );
        assert_eq!(
            ledger.compose(full, neutral),
            Err(ArtifactError::AlienProvenanceOwner)
        );
        assert_eq!(ledger.len(), 0);
    }

    #[test]
    fn bulk_composition_retains_shared_support_and_every_validity_context() {
        let mut session = Session::new();
        let p = boolean(&mut session, "bulk");
        let ids: Vec<_> = (0..4).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let wide = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot(ids[..3].iter().copied(), &snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap();
        let query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            wide.provenance.clone(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap();
        let extra = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([ids[3]], &snapshot).unwrap(),
            wide.validity.clone(),
        )
        .unwrap();
        let mut items = vec![wide; 64];
        items.push(query);
        items.push(extra);
        for _ in 0..2 {
            let combined = ArtifactMeta::compose_all(items.iter()).unwrap().unwrap();
            assert_eq!(combined.provenance().as_slice(), ids.as_slice());
            assert_eq!(combined.discipline(), PassDiscipline::SingleQuery);
            assert_eq!(
                combined.single_query_key(),
                items.iter().find_map(ArtifactMeta::single_query_key)
            );
            combined.validate_for(&snapshot).unwrap();
            items.reverse();
        }
        assert!(ArtifactMeta::compose_all(std::iter::empty())
            .unwrap()
            .is_none());
        let single = ArtifactMeta::compose_all(items[..1].iter())
            .unwrap()
            .unwrap();
        assert_eq!(single, items[0]);
    }

    #[test]
    fn bulk_composition_rejects_errors_in_input_order_before_deduplicating_support() {
        let mut session = Session::new();
        let p = boolean(&mut session, "bulk-invalid");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let first = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap();
        let incompatible = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            first.provenance.clone(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&changed).unwrap()),
        )
        .unwrap();
        let alien = Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let alien = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&alien),
            ValidityContext::Local,
        )
        .unwrap();
        assert_eq!(
            ArtifactMeta::compose_all([&first, &incompatible].into_iter()),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(
            ArtifactMeta::compose_all([&first, &alien, &incompatible].into_iter()),
            Err(ArtifactError::AlienProvenanceOwner)
        );
    }

    #[test]
    fn checked_ledger_releases_admission_storage_and_keeps_exact_metadata() {
        let mut session = Session::new();
        let p = boolean(&mut session, "checked");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let mut admit = |support| {
            ledger
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Scoped,
                        ProvenanceSet::for_snapshot([support], &snapshot).unwrap(),
                        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap()
        };
        let a = admit(first);
        let b = admit(second);
        let root = ledger.compose(a, b).unwrap();
        assert!(ledger.leaves.capacity() > 0);
        let checked = ledger.check(&snapshot).unwrap();
        assert_eq!(checked.registry.leaves.capacity(), 0);
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(a.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[first]
        );
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(b.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[second]
        );
        assert_eq!(
            checked
                .try_get(checked.answer_id_for_test(root.raw()))
                .unwrap()
                .provenance()
                .as_slice(),
            &[first, second]
        );
        checked.validate_for(&snapshot).unwrap();
    }

    #[test]
    fn retained_dependency_summary_rejects_incompatible_contexts_and_owners() {
        let mut session = Session::new();
        let p = boolean(&mut session, "context");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let make = |snapshot: &QuerySnapshot, validity: ValidityContext| {
            ArtifactMeta::new(
                validity.discipline(),
                ProvenanceSet::for_snapshot([assertion], snapshot).unwrap(),
                validity,
            )
            .unwrap()
        };
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let first = ledger.insert(make(
            &snapshot,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        ));
        let second = ledger.insert(make(
            &changed,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&changed).unwrap()),
        ));
        assert_eq!(
            ledger.compose(first, second),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );
        assert_eq!(ledger.len(), 0);
        assert_eq!(
            ledger.check(&snapshot).unwrap_err(),
            ArtifactError::IncompatibleSingleQueryContexts
        );

        session.push(1).unwrap();
        let pushed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let first = ledger.insert(make(
            &snapshot,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        ));
        let second = ledger.insert(make(
            &pushed,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&pushed)),
        ));
        let descendant = ledger.compose(first, second).unwrap();
        assert_eq!(
            ledger.get(descendant).validity,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&pushed))
        );

        let mut other = Session::new();
        let q = boolean(&mut other, "alien");
        let alien = other.assert(q, None).unwrap();
        let alien_snapshot = other.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let first = ledger.insert(make(&snapshot, ValidityContext::Local));
        let second = ledger.insert(
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_snapshot([alien], &alien_snapshot).unwrap(),
                ValidityContext::Local,
            )
            .unwrap(),
        );
        assert_eq!(
            ledger.compose(first, second),
            Err(ArtifactError::AlienProvenanceOwner)
        );
        assert_eq!(ledger.len(), 0);
    }

    #[test]
    fn provenance_set_canonicalizes_source_permutation_and_rejects_missing_duplicate_retired_and_alien_support(
    ) {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let owning = session.prepare_query(&[], CheckLimits::default()).unwrap();

        let forward = ProvenanceSet::for_snapshot([first, second], &owning).unwrap();
        let reverse = ProvenanceSet::for_snapshot([second, first], &owning).unwrap();
        assert_eq!(forward, reverse);
        assert_eq!(forward.as_slice(), &[first, second]);
        assert_eq!(
            ProvenanceSet::for_snapshot([first, first], &owning),
            Err(ArtifactError::DuplicateSupport(first))
        );

        let missing = session.assert(p, None).unwrap();
        assert_eq!(
            ProvenanceSet::for_snapshot([missing], &owning),
            Err(ArtifactError::MissingSupport(missing))
        );

        session.push(1).unwrap();
        let retired = session.assert(p, None).unwrap();
        session.pop(1).unwrap();
        let after_pop = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            ProvenanceSet::for_snapshot([retired], &after_pop),
            Err(ArtifactError::RetiredSupport(retired))
        );

        let mut other = Session::new();
        let other_p = boolean(&mut other, "p");
        let alien = other.assert(other_p, None).unwrap();
        assert_eq!(
            ProvenanceSet::for_snapshot([alien], &after_pop),
            Err(ArtifactError::AlienSupport(alien))
        );
        assert_eq!(
            ProvenanceSet::for_snapshot([], &after_pop),
            Err(ArtifactError::EmptyProvenance)
        );
    }

    #[test]
    fn single_query_context_rejects_changed_assumptions_pop_and_reset() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let assertion = session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let owning = session
            .prepare_query(&[p, q], CheckLimits::default())
            .unwrap();
        let key = SingleQueryKey::for_snapshot(&owning).unwrap();
        assert!(key.is_valid_for(&owning));
        assert_eq!(key.assumptions().len(), 2);

        let removed = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        assert!(ScopeToken::for_snapshot(&owning).is_valid_for(&removed));
        assert!(!key.is_valid_for(&removed));

        for assumptions in [&[p, q, p][..], &[not_p, q], &[q, p]] {
            let changed = session
                .prepare_query(assumptions, CheckLimits::default())
                .unwrap();
            assert!(!key.is_valid_for(&changed));
        }

        let provenance = ProvenanceSet::for_snapshot([assertion], &owning).unwrap();
        let local = ArtifactMeta::new(
            PassDiscipline::Local,
            provenance.clone(),
            ValidityContext::Local,
        )
        .unwrap();
        let scoped = ArtifactMeta::new(
            PassDiscipline::Scoped,
            provenance.clone(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&owning)),
        )
        .unwrap();
        let query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            provenance,
            ValidityContext::SingleQuery(key.clone()),
        )
        .unwrap();
        assert_eq!(
            local.compose(&scoped).unwrap().discipline(),
            PassDiscipline::Scoped
        );
        assert_eq!(
            scoped.compose(&query).unwrap().discipline(),
            PassDiscipline::SingleQuery
        );
        assert_eq!(query.validate_for(&owning), Ok(()));

        let reordered = session
            .prepare_query(&[q, p], CheckLimits::default())
            .unwrap();
        let reordered_key = SingleQueryKey::for_snapshot(&reordered).unwrap();
        let incompatible_query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_snapshot([assertion], &reordered).unwrap(),
            ValidityContext::SingleQuery(reordered_key),
        )
        .unwrap();
        assert_eq!(
            query.compose(&incompatible_query),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );

        session.pop(1).unwrap();
        let after_pop = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!key.is_valid_for(&after_pop));
        assert!(key.is_valid_for(&owning));
        assert!(!ScopeToken::for_snapshot(&owning).is_valid_for(&after_pop));
        let after_pop_scoped = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([assertion], &after_pop).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&after_pop)),
        )
        .unwrap();
        assert_eq!(
            scoped.compose(&after_pop_scoped),
            Err(ArtifactError::IncompatibleScopedContexts)
        );
        assert_eq!(
            query.validate_for(&after_pop),
            Err(ArtifactError::IncompatibleSingleQueryContexts)
        );

        session.reset().unwrap();
        let after_reset = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!key.is_valid_for(&after_reset));
        assert!(key.is_valid_for(&owning));
    }
    #[test]
    fn scope_lineage_composes_live_ancestors_and_rejects_retired_siblings() {
        let mut session = Session::new();
        let p = boolean(&mut session, "lineage");
        let base_id = session.assert(p, None).unwrap();
        let base = session.prepare_query(&[], CheckLimits::default()).unwrap();
        session.push(2).unwrap();
        let child_id = session.assert(p, None).unwrap();
        let child = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let base_token = ScopeToken::for_snapshot(&base);
        let child_token = ScopeToken::for_snapshot(&child);
        assert_eq!(child_token.identity().depth, 2);
        assert_eq!(child_token.identity().parent.as_ref().unwrap().depth, 1);
        assert_eq!(
            ScopeToken::for_assertion(&child, base_id).unwrap(),
            base_token
        );
        assert_eq!(
            ScopeToken::for_assertion(&child, child_id).unwrap(),
            child_token
        );
        let make = |snapshot: &QuerySnapshot, ids: &[AssertionId], token: ScopeToken| {
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_snapshot(ids.iter().copied(), snapshot).unwrap(),
                ValidityContext::Scoped(token),
            )
            .unwrap()
        };
        let a = make(&base, &[base_id], base_token.clone());
        let b = make(&child, &[child_id], child_token.clone());
        let combined = a.compose(&b).unwrap();
        assert_eq!(
            combined.validity(),
            &ValidityContext::Scoped(child_token.clone())
        );
        assert_eq!(combined.provenance().as_slice(), &[base_id, child_id]);
        assert_eq!(b.compose(&a).unwrap(), combined);
        combined.validate_for(&child).unwrap();
        let query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_snapshot([child_id], &child).unwrap(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&child).unwrap()),
        )
        .unwrap();
        assert_eq!(
            a.compose(&query).unwrap().discipline(),
            PassDiscipline::SingleQuery
        );
        session.pop(2).unwrap();
        session.push(2).unwrap();
        let sibling = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(sibling.scope().id > child.scope().id);
        assert!(!child_token.is_valid_for(&sibling));
        let c = make(&sibling, &[base_id], ScopeToken::for_snapshot(&sibling));
        for (left, right) in [(&b, &c), (&b, &b), (&a, &b), (&b, &query)] {
            assert_eq!(
                left.compose(right),
                Err(ArtifactError::IncompatibleScopedContexts)
            );
        }
        let mut ledger = ArtifactLedger::for_snapshot(&sibling, 2);
        let old = ledger.insert(b.clone());
        let live = ledger.insert(c);
        assert_eq!(
            ledger.compose(old, live),
            Err(ArtifactError::IncompatibleScopedContexts)
        );
        assert_eq!(
            ledger.admit(a.clone(), &sibling),
            Err(ArtifactError::IncompatibleScopedContexts)
        );
        let mut ledger = ArtifactLedger::for_snapshot(&sibling, 1);
        assert_eq!(
            ledger.admit(b, &sibling),
            Err(ArtifactError::RetiredSupport(child_id))
        );
        session.reset_assertions().unwrap();
        let reset = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!base_token.is_valid_for(&reset));
        assert_eq!(
            a.compose(&a),
            Err(ArtifactError::IncompatibleScopedContexts)
        );
        let reset_token = ScopeToken::for_snapshot(&reset);
        assert!(reset_token.identity().id > sibling.scope().id);
        session.reset().unwrap();
        let fresh = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(!reset_token.is_valid_for(&fresh));
        assert_eq!(
            ValidityContext::Scoped(reset_token.clone())
                .compose(&ValidityContext::Scoped(reset_token)),
            Err(ArtifactError::IncompatibleScopedContexts)
        );
    }

    #[test]
    fn physical_guard_union_survives_full_support_and_strongest_validity() {
        let mut session = Session::new();
        let p = boolean(&mut session, "guard-union");
        let id = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let scoped = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([id], &snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(vec![Lit(1)]).unwrap());
        let query = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            scoped.provenance().clone(),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(vec![Lit(3)]).unwrap());
        assert_eq!(scoped.compose(&query).unwrap().guards(), &[Lit(1), Lit(3)]);
        let mut ledger = ArtifactLedger::for_snapshot(&snapshot, 2);
        let a = ledger.admit(scoped, &snapshot).unwrap();
        let b = ledger.admit(query, &snapshot).unwrap();
        let union = ledger.compose(a, b).unwrap();
        assert_eq!(ledger.guards(union).unwrap(), &[Lit(1), Lit(3)]);
        assert_eq!(ledger.get(union).guards(), &[Lit(1), Lit(3)]);
        assert_eq!(ledger.get(union).discipline(), PassDiscipline::SingleQuery);
        ledger.check(&snapshot).unwrap();
    }

    #[test]
    fn scoped_artifact_validates_own_snapshot_but_rejects_pop_and_reset_reuse() {
        for reset in [false, true] {
            let mut session = Session::new();
            session.push(1).unwrap();
            let owning = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let token = ScopeToken::for_snapshot(&owning);
            let artifact = ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_local_scaffolding(&owning),
                ValidityContext::Scoped(token.clone()),
            )
            .unwrap();
            assert_eq!(artifact.validate_for(&owning), Ok(()));
            if reset {
                session.reset().unwrap();
            } else {
                session.pop(1).unwrap();
            }
            let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
            assert!(!token.identity().is_live());
            assert_eq!(artifact.validate_for(&owning), Ok(()));
            assert_eq!(
                artifact.validate_for(&next),
                Err(ArtifactError::IncompatibleScopedContexts)
            );
            let live = ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_local_scaffolding(&next),
                ValidityContext::Scoped(ScopeToken::for_snapshot(&next)),
            )
            .unwrap();
            for (left, right) in [
                (&artifact, &artifact),
                (&artifact, &live),
                (&live, &artifact),
            ] {
                assert_eq!(
                    left.compose(right),
                    Err(ArtifactError::IncompatibleScopedContexts)
                );
            }
            assert_eq!(
                ArtifactMeta::compose_all(std::iter::once(&artifact)),
                Err(ArtifactError::IncompatibleScopedContexts)
            );
        }
    }
    #[test]
    fn cross_export_answer_id_must_be_rejected() {
        let mut session = Session::new();
        let p = boolean(&mut session, "foreign");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let left = registry
            .admit(scoped_metadata(&snapshot, &[first]), &snapshot)
            .unwrap();
        let right = registry
            .admit(scoped_metadata(&snapshot, &[second]), &snapshot)
            .unwrap();
        let old = registry.export(&snapshot, [left]).unwrap();
        let new = registry.export(&snapshot, [right]).unwrap();
        new.ledger.validate_for(&snapshot).unwrap();
        let old_id = old.ids.answer_id(left).unwrap();
        let observed = new.ledger.try_get(old_id);
        assert!(
            observed.is_err(),
            "another export's answer ID accepted as current support"
        );
    }

    #[test]
    fn detached_registry_rejects_fresh_identity_map() {
        let mut session = Session::new();
        let p = boolean(&mut session, "detached");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        let id = registry
            .admit(scoped_metadata(&snapshot, &[assertion]), &snapshot)
            .unwrap();
        registry.detach().unwrap();
        assert!(registry.current_answer_ids(&snapshot).is_err());
        let answer = registry.export(&snapshot, [id]).unwrap();
        assert_eq!(
            answer
                .ledger
                .try_get(answer.ids.answer_id(id).unwrap())
                .unwrap()
                .provenance()
                .as_slice(),
            &[assertion]
        );
    }

    #[test]
    fn persistent_equal_guard_joins_match_eager_union() {
        let mut session = Session::new();
        let p = boolean(&mut session, "joins");
        let assertions: Vec<_> = (0..12).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let mut root = registry
            .admit(scoped_metadata(&snapshot, &assertions[..1]), &snapshot)
            .unwrap();
        for i in 1..assertions.len() {
            let id = registry
                .admit(scoped_metadata(&snapshot, &assertions[i..i + 1]), &snapshot)
                .unwrap();
            root = registry.compose(root, id).unwrap();
            assert_eq!(
                registry.metadata(root).unwrap().provenance().as_slice(),
                &assertions[..i + 1]
            );
            let answer = registry.export(&snapshot, [root]).unwrap();
            assert_eq!(
                answer
                    .ledger
                    .try_get(answer.ids.answer_id(root).unwrap())
                    .unwrap()
                    .provenance()
                    .as_slice(),
                &assertions[..i + 1]
            );
        }
    }

    #[test]
    fn fresh_answer_map_rejects_out_of_bounds_storage() {
        let mut session = Session::new();
        let p = boolean(&mut session, "bounds");
        let assertion = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry
            .admit(scoped_metadata(&snapshot, &[assertion]), &snapshot)
            .unwrap();
        let ids = registry.current_answer_ids(&snapshot).unwrap();
        assert!(ids.answer_id(ArtifactId::from_raw(1)).is_err());
        assert!(ids.answer_id(ArtifactId::LOCAL).is_err());
    }

    #[test]
    fn answer_ledger_identity_exhaustion_never_reuses_an_issuer() {
        let counter = AtomicU64::new(u64::MAX - 1);
        assert_eq!(
            AnswerLedgerIdentity::allocate(&counter).0.get(),
            u64::MAX - 1
        );
        for _ in 0..2 {
            assert!(std::panic::catch_unwind(|| AnswerLedgerIdentity::allocate(&counter)).is_err());
            assert_eq!(counter.load(Ordering::Relaxed), u64::MAX);
        }
    }

    #[test]
    fn retained_registry_binding_corruption_is_typed_and_non_quarantining() {
        let mut session = Session::new();
        let p = boolean(&mut session, "inspection");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for corruption in 0..7 {
            let mut registry = ArtifactRegistry::with_capacity(0);
            registry.detach().unwrap();
            let left = registry
                .admit(scoped_metadata(&snapshot, &[first]), &snapshot)
                .unwrap();
            let right = registry
                .admit(scoped_metadata(&snapshot, &[second]), &snapshot)
                .unwrap();
            let root = registry.compose(left, right).unwrap();
            assert_ne!(root, left);
            assert_ne!(root, right);
            let expected = match corruption {
                0 => {
                    registry.entries[left.raw() as usize].left = ArtifactId::from_raw(900);
                    ArtifactError::UnknownArtifactId(left.raw())
                }
                1 => {
                    registry.entries[left.raw() as usize].context = 900;
                    ArtifactError::UnknownArtifactId(left.raw())
                }
                2 => {
                    let context = registry.entries[left.raw() as usize].context();
                    registry.contexts[context as usize].owner += 1;
                    ArtifactError::AlienProvenanceOwner
                }
                3 => {
                    registry.entries[root.raw() as usize].left = root;
                    ArtifactError::SuspectLedger
                }
                4 => {
                    registry.entries[root.raw() as usize].right = root;
                    ArtifactError::SuspectLedger
                }
                5 => {
                    registry.entries[root.raw() as usize].left =
                        ArtifactId::from_raw(root.raw() + 1);
                    ArtifactError::SuspectLedger
                }
                6 => {
                    let metadata = registry.entries[left.raw() as usize].left.raw() as usize;
                    registry.metadata[metadata].provenance.owner += 1;
                    ArtifactError::AlienProvenanceOwner
                }
                _ => unreachable!(),
            };
            assert_eq!(
                registry.inspect_roots(&snapshot, [root], &mut || Ok(())),
                Err(ArtifactInspectionError::Artifact(expected)),
                "corruption {corruption}"
            );
            assert_eq!(registry.failure(), None);
        }
    }

    #[test]
    fn retained_inspection_provenance_precedes_expired_query_context() {
        let mut session = Session::new();
        let p = boolean(&mut session, "precedence");
        let first = session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let expired_query = registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::SingleQuery,
                    ProvenanceSet::for_snapshot([first], &snapshot).unwrap(),
                    ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
                )
                .unwrap(),
                &snapshot,
            )
            .unwrap();
        let scoped = registry
            .admit(scoped_metadata(&snapshot, &[second]), &snapshot)
            .unwrap();
        let root = registry.compose(expired_query, scoped).unwrap();
        session.pop(1).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            registry.inspect_roots(&next, [root], &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::RetiredSupport(second)
            ))
        );
        assert_eq!(registry.failure(), None);
    }

    #[test]
    fn retained_export_reports_retired_support_before_expired_context_across_roots() {
        let mut session = Session::new();
        let p = boolean(&mut session, "precedence-roots");
        let first = session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let expired_query = registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::SingleQuery,
                    ProvenanceSet::for_snapshot([first], &snapshot).unwrap(),
                    ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
                )
                .unwrap(),
                &snapshot,
            )
            .unwrap();
        let retired = registry
            .admit(scoped_metadata(&snapshot, &[second]), &snapshot)
            .unwrap();
        session.pop(1).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            registry
                .export(&next, [retired, expired_query])
                .map(|_| ())
                .unwrap_err(),
            ArtifactError::RetiredSupport(second)
        );
    }

    #[test]
    fn retained_controlled_ancestry_inspection_observes_stop() {
        use crate::check_control::StopReason;
        let mut session = Session::new();
        let p = boolean(&mut session, "ancestry");
        let sources: Vec<_> = (0..96).map(|_| session.assert(p, None).unwrap()).collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let mut root = registry
            .admit(scoped_metadata(&snapshot, &sources[..1]), &snapshot)
            .unwrap();
        for source in &sources[1..] {
            let next = registry
                .admit(scoped_metadata(&snapshot, &[*source]), &snapshot)
                .unwrap();
            root = registry.compose(root, next).unwrap();
        }
        let mut polls = 0;
        let selected = registry
            .inspect_roots(&snapshot, [root], &mut || {
                polls += 1;
                Ok(())
            })
            .unwrap();
        assert_eq!(selected.len(), 191);
        assert!(polls > 400);
        for stop_at in [2, 99, polls / 2, polls - 1] {
            let mut seen = 0;
            assert_eq!(
                registry.inspect_roots(&snapshot, [root], &mut || {
                    seen += 1;
                    if seen == stop_at {
                        Err(StopReason::Cancelled)
                    } else {
                        Ok(())
                    }
                }),
                Err(ArtifactInspectionError::Stopped(StopReason::Cancelled))
            );
            assert_eq!(registry.failure(), None);
        }
    }
    #[test]
    fn retained_capture_ancestry_rejects_unreadable_parent_nodes() {
        let mut session = Session::new();
        let p = boolean(&mut session, "ancestry");
        let source = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for corruption in 0..2 {
            let mut registry = ArtifactRegistry::default();
            registry.detach().unwrap();
            let live = registry
                .admit(scoped_metadata(&snapshot, &[source]), &snapshot)
                .unwrap();
            let guard = Lit(401);
            let query = registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::SingleQuery,
                        ProvenanceSet::for_local_scaffolding(&snapshot),
                        ValidityContext::SingleQuery(
                            SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                        ),
                    )
                    .unwrap()
                    .with_guards(PhysicalGuards::new(vec![guard]).unwrap()),
                    &snapshot,
                )
                .unwrap();
            let joined = registry.compose(live, query).unwrap();
            match corruption {
                0 => registry.entries[query.raw() as usize].context = FULL_SUPPORT - 1,
                _ => {
                    registry.entries[query.raw() as usize].left = ArtifactId::from_raw(u32::MAX - 1)
                }
            }
            assert!(registry.selected_roots([joined], &mut || Ok(())).is_ok());
            assert!(matches!(
                registry.capture_ancestry(joined),
                Err(ArtifactInspectionError::Artifact(
                    ArtifactError::SuspectLedger
                ))
            ));
            assert!(matches!(
                registry.capture_ancestry_controlled(joined, &mut || Ok(())),
                Err(ArtifactInspectionError::Artifact(
                    ArtifactError::SuspectLedger
                ))
            ));
            assert_eq!(registry.failure(), None);
        }
    }

    #[test]
    fn retirement_expires_a_join_when_only_one_local_parent_loses_support() {
        let mut session = Session::new();
        let p = boolean(&mut session, "support");
        let live_source = session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let removed_source = session.assert(p, None).unwrap();
        let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::default();
        registry.detach().unwrap();
        let mut admit = |source| {
            registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Local,
                        ProvenanceSet::for_snapshot([source], &first).unwrap(),
                        ValidityContext::Local,
                    )
                    .unwrap(),
                    &first,
                )
                .unwrap()
        };
        let live = admit(live_source);
        let removed = admit(removed_source);
        let joined = registry.compose(live, removed).unwrap();
        session.pop(1).unwrap();
        let current = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let retirement = registry
            .classify_retirement(&current, [joined], &Default::default(), &mut || Ok(()))
            .unwrap();
        assert!(!retirement.expires(live));
        assert!(retirement.expires(removed));
        assert!(retirement.expires(joined));
    }

    #[test]
    fn retained_prune_keeps_kept_id_capture_stable_and_never_reuses_dropped_ids() {
        let mut session = Session::new();
        let p = boolean(&mut session, "cache");
        let source = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::default();
        registry.detach().unwrap();
        let live = registry
            .admit(scoped_metadata(&snapshot, &[source]), &snapshot)
            .unwrap();
        let guard = Lit(501);
        let query_metadata = ArtifactMeta::new(
            PassDiscipline::SingleQuery,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(vec![guard]).unwrap());
        let query = registry.admit(query_metadata.clone(), &snapshot).unwrap();
        registry.compose(live, query).unwrap();
        let kept_ancestry = registry.capture_ancestry(live).unwrap();
        let kept_metadata = registry.metadata(live).unwrap();
        registry
            .prune_retired(&snapshot, [live], &mut || Ok(()))
            .unwrap();
        assert!(!registry.contains(query));
        assert_eq!(
            registry.metadata(query),
            Err(ArtifactError::UnknownArtifactId(query.raw()))
        );
        assert!(matches!(
            registry.capture_ancestry(query),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::UnknownArtifactId(id)
            )) if id == query.raw()
        ));
        let re_live = registry
            .admit(scoped_metadata(&snapshot, &[source]), &snapshot)
            .unwrap();
        assert_eq!(re_live, live);
        assert!(registry.capture_ancestry(live).unwrap() == kept_ancestry);
        assert_eq!(registry.metadata(live).unwrap(), kept_metadata);
        let re_query = registry.admit(query_metadata, &snapshot).unwrap();
        assert_ne!(re_query, query);
        assert!(!registry.contains(query));
        assert!(matches!(
            registry.capture_ancestry(query),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::UnknownArtifactId(id)
            )) if id == query.raw()
        ));
    }
}

#[test]
fn retained_empty_root_inspection_preserves_latched_failure_precedence() {
    let mut session = crate::session::Session::new();
    let snapshot = session
        .prepare_query(&[], crate::query::CheckLimits::default())
        .unwrap();
    let mut registry = ArtifactRegistry::with_capacity(0);
    registry.quarantine(ArtifactError::UnknownArtifactId(900));
    assert_eq!(
        registry.inspect_roots(&snapshot, [], &mut || Err(
            crate::check_control::StopReason::Cancelled
        )),
        Err(ArtifactInspectionError::Artifact(
            ArtifactError::UnknownArtifactId(900)
        ))
    );
}

#[test]
fn retained_direct_inspection_rejects_expired_contexts_with_live_provenance() {
    use crate::query::CheckLimits;
    use crate::session::Session;
    for scoped in [false, true] {
        let mut session = Session::new();
        let declaration = session
            .declare("live-support", &[], session.bool_sort())
            .unwrap();
        let p = session
            .construct(crate::term::Operator::Apply(declaration), &[])
            .unwrap();
        let assertion = session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let validity = if scoped {
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot))
        } else {
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap())
        };
        let meta = ArtifactMeta::new(
            if scoped {
                PassDiscipline::Scoped
            } else {
                PassDiscipline::SingleQuery
            },
            ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
            validity,
        )
        .unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let id = registry.admit(meta, &snapshot).unwrap();
        if scoped {
            session.pop(1).unwrap();
        }
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert_eq!(
            registry.inspect_roots(&next, [id], &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(if scoped {
                ArtifactError::IncompatibleScopedContexts
            } else {
                ArtifactError::IncompatibleSingleQueryContexts
            }))
        );
        assert_eq!(registry.failure(), None);
        assert_eq!(registry.len(), 1);
    }
}

#[cfg(test)]
impl ArtifactRegistry {
    pub(crate) fn remove_entry_for_test(&mut self, id: ArtifactId) {
        assert!(!id.is_local());
        self.entries[id.raw() as usize].context = u32::MAX;
    }
}

#[cfg(test)]
impl ArtifactMeta {
    /// Test damage: retarget the provenance to a foreign revision with no
    /// asserted ids.
    pub(crate) fn damage_provenance_owner_for_test(&mut self, owner: u64) {
        self.provenance = ProvenanceSet {
            owner,
            ids: AssertionSupport::Empty,
        };
    }
}

#[cfg(test)]
impl ArtifactRegistry {
    pub(crate) fn duplicate_entry_for_test(&mut self, source: ArtifactId) -> ArtifactId {
        let id = self.duplicate_entry(source).unwrap();
        assert_eq!(self.try_get(source).unwrap(), self.try_get(id).unwrap());
        id
    }
}

#[cfg(test)]
impl ArtifactExport {
    pub(crate) fn duplicate_answer_entry_for_test(&mut self, source: ArtifactId) {
        let original = self.ids.answer_id(source).unwrap();
        let duplicate = self
            .ledger
            .registry
            .duplicate_entry_for_test(ArtifactId(original.index));
        let replacement = AnswerArtifactId {
            identity: original.identity,
            index: duplicate.raw(),
        };
        assert_ne!(original, replacement);
        assert_eq!(
            self.ledger.try_get(original).unwrap(),
            self.ledger.try_get(replacement).unwrap()
        );
        let ArtifactIdMapping::Projected { ids, .. } = &mut self.ids.0 else {
            panic!("projected export");
        };
        ids.insert(source, replacement);
    }

    pub(crate) fn replace_answer_metadata_for_test(
        &mut self,
        id: AnswerArtifactId,
        metadata: ArtifactMeta,
    ) {
        assert_eq!(id.identity, self.ledger.identity);
        assert_ne!(self.ledger.try_get(id).unwrap(), &metadata);
        let registry = &mut self.ledger.registry;
        let entry = &mut registry.entries[id.index as usize];
        entry.left = ArtifactId::from_raw(registry.metadata.len() as u32);
        entry.right = ArtifactId::LOCAL;
        registry.metadata.push(metadata);
        registry.memoized.take();
        registry.support.take();
    }
}

#[cfg(any(test, feature = "certify", feature = "proofs"))]
mod persistent_support;

#[cfg(test)]
pub(crate) struct DelayedOccurrenceEntries(RegistryVec<ArtifactEntry>);

#[cfg(test)]
impl ArtifactRegistry {
    pub(crate) fn prepare_delayed_occurrence_entries_for_test(
        &self,
        target: ArtifactId,
    ) -> DelayedOccurrenceEntries {
        let mut values: Vec<_> = self
            .entries
            .iter()
            .map(|entry| ArtifactEntry {
                left: entry.left,
                right: entry.right,
                context: entry.context,
            })
            .collect();
        values[target.raw() as usize].left = target;
        values[target.raw() as usize].right = target;
        DelayedOccurrenceEntries(RegistryVec::new(self.identity.clone(), values))
    }

    pub(crate) fn install_delayed_occurrence_entries_for_test(
        &mut self,
        delayed: DelayedOccurrenceEntries,
    ) {
        self.entries = delayed.0;
    }
}

#[test]
fn occurrence_stamp_refuses_latched_failure() {
    let mut registry = ArtifactRegistry::default();
    assert!(registry.occurrence_registry_stamp().is_some());
    registry.failure = Some(ArtifactError::InvalidPhysicalGuard);
    assert!(registry.occurrence_registry_stamp().is_none());
}

#[test]
fn occurrence_stamp_requires_pair_joins() {
    assert!(ArtifactRegistry::default()
        .occurrence_registry_stamp()
        .is_some());
    assert!(ArtifactRegistry::with_antecedent_lists()
        .occurrence_registry_stamp()
        .is_none());
}

#[test]
fn occurrence_stamp_refuses_foreign_containers() {
    for field in 0..3 {
        let mut registry = ArtifactRegistry::default();
        let foreign = ArtifactRegistry::default();
        match field {
            0 => registry.entries = foreign.entries,
            1 => registry.contexts = foreign.contexts,
            2 => registry.metadata = foreign.metadata,
            _ => unreachable!(),
        }
        assert!(registry.occurrence_registry_stamp().is_none());
    }
}

#[cfg(test)]
pub(crate) use ancestry::{count_node_visits_for_test, equality_tests::growing_context};

#[cfg(test)]
impl ArtifactRetirement {
    pub(in crate::engine) fn same_retirement_for_test(&self, other: &Self) -> bool {
        self.expired == other.expired
    }
}
