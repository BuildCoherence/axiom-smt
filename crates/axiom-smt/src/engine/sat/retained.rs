#[cfg(test)]
mod epoch_tests;
mod occurrence;
#[cfg(any(test, feature = "certify"))]
pub(crate) use occurrence::OccurrenceFallback;
#[cfg(test)]
pub(crate) use occurrence::{
    damage_full_seal_result_for_test, observe_occurrence_seals_for_test,
    probe_occurrence_seal_for_test, record_whole_seal_comparison_for_test,
    same_occurrence_ancestries_for_test, take_full_seal_result_damage_for_test, OccurrenceFault,
};
#[allow(unused_imports, reason = "Consumed by retained certificate replay.")]
pub(crate) use occurrence::{
    CensusReplayAccess, CheckedOccurrence, CheckedOccurrenceError, CheckedOccurrenceSnapshot,
    CheckedOccurrenceSource, CheckedReplayStamp, RetirementCompletion,
};

use super::certificate::ConsumptionSink;
use super::lrat::ClauseIds;
use super::{Reason, ReasonKind, Solver};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::artifact::ArtifactInspectionError;
use crate::engine::artifact::{
    ArtifactAncestry, ArtifactError, ArtifactId, ArtifactMeta, ArtifactRegistry,
    ArtifactRetirement, InspectionPass, PhysicalGuards, ScopeToken, ValidityContext,
};
use crate::engine::artifact::{PassDiscipline, ProvenanceSet};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::{LBool, Lit, Var};
use crate::engine::retained::{RetainedAbort, RetainedPreparationError, ReuseRejection};
use crate::engine::theory::Theory;
use crate::query::QuerySnapshot;
#[cfg(any(test, feature = "certify", feature = "proofs"))]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

pub(crate) use crate::certify::RetainedCertificateIssuer as RetainedCheckId;

impl RetainedCheckId {
    pub(crate) fn matches_consuming_issuer(&self, other: &Self) -> bool {
        self.same_transaction(other) && self.capture.same_identity(&other.capture)
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn same_transaction(&self, other: &Self) -> bool {
        (self.owner, self.incarnation, self.ordinal)
            == (other.owner, other.incarnation, other.ordinal)
    }

    #[cfg(test)]
    pub(crate) fn corrupted_for_test(
        &self,
        corruption: usize,
        different: &QuerySnapshot,
        alien: &Self,
    ) -> Self {
        let mut token = self.clone();
        match corruption {
            0 => token = alien.clone(),
            1 => token.owner += 1,
            2 => token.ordinal = 0,
            3 => token.ordinal += 1,
            4 => token.capture = different.capture_identity(),
            5 => token.incarnation += 1,
            _ => unreachable!(),
        }
        token
    }
}

#[derive(Clone)]
pub(crate) struct CheckedSelectorView {
    transaction: RetainedCheckId,
    projection: SelectorProjection,
}

#[derive(Clone)]
pub(crate) struct SelectorProjection {
    limit: u32,
    selectors: FxHashMap<Var, bool>,
    activation: Vec<Lit>,
}

impl std::ops::Deref for CheckedSelectorView {
    type Target = SelectorProjection;
    fn deref(&self) -> &Self::Target {
        &self.projection
    }
}

impl SelectorProjection {
    pub(crate) fn is_selector(&self, var: Var) -> bool {
        self.selectors.contains_key(&var)
    }
    pub(crate) fn activation(&self) -> &[Lit] {
        &self.activation
    }
    pub(crate) fn active_guard(&self, lit: Lit) -> bool {
        lit.is_negated() && self.selectors.get(&lit.var()) == Some(&true)
    }
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
#[derive(Clone)]
pub(crate) struct ProspectiveCheck {
    owner: u64,
    incarnation: u64,
    ordinal: u64,
    capture: crate::query::QueryCaptureIdentity,
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(crate) struct CompatibilitySeed {
    pub(crate) root: RootCheckpoint,
    pub(crate) consumers: ConsumerCounts,
    pub(crate) descriptor: ProspectiveCheck,
    pub(crate) retirement: ArtifactRetirement,
    pub(crate) projection: SelectorProjection,
    pub(crate) survivors: Vec<(CheckedOccurrenceSource, InspectedRawEmission, bool)>,
    #[cfg(any(test, feature = "certify"))]
    pub(crate) obsolete: crate::engine::hash::FxHashSet<CheckedOccurrenceSource>,
}

impl ProspectiveCheck {
    #[cfg(test)]
    pub(crate) fn shift_ordinal_for_test(&mut self) {
        self.ordinal += 1;
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn matches_issued(&self, issued: &RetainedCheckId) -> bool {
        (self.owner, self.incarnation, self.ordinal)
            == (issued.owner, issued.incarnation, issued.ordinal)
            && self.capture.same_identity(&issued.capture)
    }
}

fn successor_ordinal(current: u64) -> Result<u64, RetainedPreparationError> {
    current
        .checked_add(1)
        .ok_or(RetainedPreparationError::Aborted(
            RetainedAbort::IdentityCapacity,
        ))
}

fn retained_reason_replacement(reason: Reason, retirement: &ArtifactRetirement) -> Option<Reason> {
    retirement
        .expires(reason.artifact())
        .then(|| Reason::unit(ArtifactId::LOCAL))
}

#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
impl CheckedSelectorView {
    #[cfg(test)]
    pub(crate) fn corrupt_current_readiness_for_test(&mut self, limit: bool) {
        if limit {
            self.projection.limit += 1;
        } else {
            self.transaction.ordinal += 1;
        }
    }
    pub(crate) fn transaction(&self) -> &RetainedCheckId {
        &self.transaction
    }

    pub(crate) fn same_transaction(&self, other: &Self) -> bool {
        self.transaction.same_transaction(&other.transaction)
            && self
                .transaction
                .capture
                .same_identity(&other.transaction.capture)
    }
    pub(crate) fn same_check(&self, other: &Self) -> bool {
        self.same_transaction(other)
            && self.selectors == other.selectors
            && self.activation == other.activation
    }

    pub(crate) fn limit(&self) -> u32 {
        self.limit
    }
    pub(crate) fn is_selector(&self, var: Var) -> bool {
        self.projection.is_selector(var)
    }
    pub(crate) fn selector_variables(&self) -> impl Iterator<Item = Var> + '_ {
        self.selectors.keys().copied()
    }
    pub(crate) fn active_guard(&self, lit: Lit) -> bool {
        self.projection.active_guard(lit)
    }
    pub(crate) fn matches_binding(&self, binding: &crate::certify::CheckBinding) -> bool {
        binding.matches_capture(&self.transaction.capture)
    }
    pub(crate) fn activation(&self) -> &[Lit] {
        self.projection.activation()
    }
}

#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
pub(crate) struct CheckedRawEmission {
    view: Arc<CheckedSelectorView>,
    inspection: InspectedRawEmission,
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(crate) struct InspectedRawEmission {
    artifact: ArtifactId,
    ancestry: ArtifactAncestry,
    raw: Vec<Lit>,
    semantic: Vec<Lit>,
    positions: Vec<Option<u32>>,
}

impl std::ops::Deref for CheckedRawEmission {
    type Target = InspectedRawEmission;
    fn deref(&self) -> &Self::Target {
        &self.inspection
    }
}

#[cfg(test)]
impl std::ops::DerefMut for CheckedRawEmission {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inspection
    }
}

#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
impl InspectedRawEmission {
    #[cfg(any(test, feature = "certify"))]
    fn copy_for_baseline(&self) -> Self {
        Self {
            artifact: self.artifact,
            ancestry: self.ancestry.clone(),
            raw: self.raw.clone(),
            semantic: self.semantic.clone(),
            positions: self.positions.clone(),
        }
    }

    pub(crate) fn artifact(&self) -> ArtifactId {
        self.artifact
    }

    pub(crate) fn raw(&self) -> &[Lit] {
        &self.raw
    }
    pub(crate) fn semantic(&self) -> &[Lit] {
        &self.semantic
    }
    pub(crate) fn positions(&self) -> &[Option<u32>] {
        &self.positions
    }
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ancestry_contains(&self, id: crate::engine::artifact::ArtifactId) -> bool {
        self.ancestry.contains(id)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn ancestry_ids(&self) -> impl Iterator<Item = ArtifactId> + '_ {
        self.ancestry.ids()
    }
}

static NEXT_INCARNATION: AtomicU64 = AtomicU64::new(1);

fn allocate_incarnation(counter: &AtomicU64) -> Result<u64, RetainedPreparationError> {
    counter
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
        .map_err(|_| RetainedPreparationError::Aborted(RetainedAbort::IdentityCapacity))
}

#[test]
fn retained_incarnation_exhaustion_never_wraps() {
    let counter = AtomicU64::new(u64::MAX - 1);
    assert_eq!(allocate_incarnation(&counter), Ok(u64::MAX - 1));
    for _ in 0..2 {
        assert_eq!(
            allocate_incarnation(&counter),
            Err(RetainedPreparationError::Aborted(
                RetainedAbort::IdentityCapacity
            ))
        );
    }
    assert_eq!(counter.load(Ordering::Relaxed), u64::MAX);
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ConsumerCounts {
    pub(crate) units: usize,
    pub(crate) binary_edges: usize,
    pub(crate) long_clauses: usize,
    pub(crate) reasons: usize,
}

pub(super) struct LiveConsumerCensus {
    pub(super) roots: Vec<ArtifactId>,
    pub(super) counts: ConsumerCounts,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[allow(
    dead_code,
    reason = "Retained for a planned consumer; currently unused code is intentional."
)]
pub(crate) struct RootCheckpoint {
    pub(crate) trail: usize,
    pub(crate) boolean_head: usize,
    pub(crate) theory_head: usize,
}

#[derive(Debug)]
#[allow(
    dead_code,
    reason = "Retained for a planned consumer; currently unused code is intentional."
)]
pub(crate) struct PreparedRetainedCheck<'a> {
    pub(crate) transaction: &'a RetainedCheckId,
    pub(crate) activation: &'a [Lit],
    pub(crate) root: RootCheckpoint,
    pub(crate) consumers: ConsumerCounts,
}

pub(super) struct RetainedPreflight {
    pub(super) transaction: RetainedCheckId,
    root: RootCheckpoint,
    consumers: ConsumerCounts,
    retirement: ArtifactRetirement,
    repeat: bool,
    #[cfg(any(test, feature = "certify"))]
    semantic_retirement: crate::engine::hash::FxHashSet<CheckedOccurrenceSource>,
    #[cfg(test)]
    corrupt_survivor_census: bool,
}

impl RetainedPreflight {
    #[cfg(any(test, feature = "certify"))]
    pub(in crate::engine::sat) fn from_preview(
        transaction: &RetainedCheckId,
        preparation: super::transport::DetachPreparation,
    ) -> Result<Self, RetainedPreparationError> {
        let (descriptor, root, consumers, retirement, semantic_retirement) =
            preparation.into_parts();
        if !descriptor.matches_issued(transaction) {
            return Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(
                    crate::engine::retained::ReplayIncompatibility::AlienRecipe,
                ),
            ));
        }
        Ok(Self {
            transaction: transaction.clone(),
            root,
            consumers,
            retirement,
            repeat: false,
            semantic_retirement,
            #[cfg(test)]
            corrupt_survivor_census: false,
        })
    }
    #[inline(always)]
    fn retires(&self, source: CheckedOccurrenceSource) -> bool {
        #[cfg(any(test, feature = "certify"))]
        {
            self.semantic_retirement.contains(&source)
        }
        #[cfg(not(any(test, feature = "certify")))]
        {
            let _ = source;
            false
        }
    }
    #[cfg(test)]
    pub(super) fn corrupt_survivor_census_for_test(&mut self) {
        self.corrupt_survivor_census = true;
    }
}

impl From<ArtifactInspectionError> for RetainedPreparationError {
    fn from(error: ArtifactInspectionError) -> Self {
        match error {
            ArtifactInspectionError::Stopped(reason) => {
                Self::Aborted(RetainedAbort::Stopped(reason))
            }
            ArtifactInspectionError::Artifact(error) => Self::Rejected(match error {
                ArtifactError::IncompatibleScopedContexts
                | ArtifactError::IncompatibleSingleQueryContexts
                | ArtifactError::RetiredSupport(_) => ReuseRejection::ExpiredConsumer(error),
                _ => ReuseRejection::Artifact(error),
            }),
        }
    }
}

pub(super) struct RootJustification {
    artifact: ArtifactId,
    source: Box<[Lit]>,
    ancestry: Option<ArtifactAncestry>,
}

#[derive(Default)]
pub(super) struct RetainedContext {
    #[cfg(any(test, feature = "certify"))]
    occurrence_baseline: std::sync::Mutex<Option<occurrence::OccurrenceBaseline>>,
    owner: u64,
    pub(super) scopes: FxHashMap<u64, Var>,
    live: Vec<(ScopeToken, Var)>,
    retired: Vec<Var>,
    retired_selectors: crate::engine::hash::FxHashSet<Var>,
    root_justifications: FxHashMap<Lit, RootJustification>,
    #[cfg(test)]
    semantic_previews: std::sync::Mutex<
        Vec<(
            ProspectiveCheck,
            crate::engine::hash::FxHashSet<CheckedOccurrenceSource>,
        )>,
    >,
    #[cfg(test)]
    pub(super) retirement_work: usize,
    incarnation: u64,
    next_transaction: u64,
    query: Option<(crate::query::QueryCaptureIdentity, Var)>,
    query_ordinal: u64,
    /// Marks the preparation phase: bumped once per selector-role or activation transition.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    phase: u64,
    /// Bumped by every mutation of selector role, frozen or assumption state.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    selector_state_stamp: u64,
    /// The selector view held for the phase, built only at decision level zero.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    held: Option<Arc<CheckedSelectorView>>,
    /// Phase at which `held` was built.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    held_phase: u64,
    /// Selector-state stamp at which `held` was built.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    held_state_stamp: u64,
    /// Trail prefix verified free of selector assignments for `held`.
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    held_seen: AtomicUsize,
    #[cfg(test)]
    pub(super) view_constructions: AtomicUsize,
    pub(super) assumptions: Vec<Lit>,
}

impl RetainedContext {
    /// Authority of the actual consuming query, independent of current selector valuations.
    pub(super) fn consuming_issuer<C: ConsumptionSink>(&self) -> Option<RetainedCheckId> {
        if !C::CHECK_TRANSIENT {
            return None;
        }
        let (capture, _) = self.query.as_ref()?;
        (self.query_ordinal == self.next_transaction).then(|| RetainedCheckId {
            owner: self.owner,
            incarnation: self.incarnation,
            ordinal: self.query_ordinal,
            capture: capture.clone(),
        })
    }

    #[cfg(test)]
    pub(super) fn assert_released_capture_for_test(&self, snapshot: &QuerySnapshot) {
        assert!(!self
            .query
            .as_ref()
            .is_some_and(|(capture, _)| capture.same_capture(snapshot)));
        for root in self.root_justifications.values() {
            if let Some(ancestry) = &root.ancestry {
                ancestry.assert_released_capture_for_test(snapshot);
            }
        }
    }

    #[cfg(test)]
    pub(super) fn root_justifications_for_test(&self) -> Vec<(Lit, ArtifactId, Vec<Lit>)> {
        self.root_justifications
            .iter()
            .map(|(&lit, root)| (lit, root.artifact, root.source.to_vec()))
            .collect()
    }

    #[cfg(test)]
    pub(super) fn is_retired_selector_for_test(&self, variable: Var) -> bool {
        self.retired_selectors.contains(&variable)
    }

    #[cfg(test)]
    pub(super) fn selectors_for_test(&self) -> Vec<Var> {
        let mut selectors: Vec<_> = self.scopes.values().copied().collect();
        selectors.extend(self.query.iter().map(|(_, var)| *var));
        selectors.extend(self.retired_selectors.iter().copied());
        selectors.sort_unstable();
        selectors.dedup();
        selectors
    }

    pub(super) fn record_root(
        &mut self,
        lit: Lit,
        artifact: ArtifactId,
        source: &[Lit],
        registry: &ArtifactRegistry,
    ) {
        self.root_justifications.insert(
            lit,
            RootJustification {
                artifact,
                source: source.into(),
                ancestry: registry.capture_ancestry(artifact).ok(),
            },
        );
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    #[cfg(test)]
    pub(crate) fn root_sources_for_test(&self) -> Vec<(Lit, ArtifactId, Vec<Lit>)> {
        self.retained
            .as_ref()
            .unwrap()
            .root_justifications_for_test()
    }

    #[cfg(test)]
    pub(crate) fn preview_readback_for_test(&self) -> String {
        format!(
            "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
            self.retained.as_ref().map(|context| (
                context.owner,
                context.incarnation,
                context.next_transaction,
                context.query_ordinal,
                context.root_justifications_for_test(),
                (
                    &context.scopes,
                    &context.live,
                    &context.retired,
                    &context.retired_selectors,
                    &context.assumptions,
                    context.retirement_work
                )
            )),
            self.retained
                .as_ref()
                .and_then(|context| context.query.as_ref())
                .map(|(capture, var)| (capture, var)),
            self.values,
            self.trail,
            self.levels,
            self.reasons
                .iter()
                .map(|reason| (reason.packed, reason.artifact()))
                .collect::<Vec<_>>(),
            self.arena.data,
            self.artifacts,
            (
                self.qhead,
                self.theory_head,
                self.ok,
                &self.unknown,
                self.certificate_pending.is_some()
            ),
            (
                &self.units,
                &self.bins,
                &self.originals,
                &self.learnts,
                &self.explanations
            ),
            (&self.frozen, &self.trail_lim),
            &self.watches,
            &self.is_theory
        )
    }

    #[cfg(test)]
    pub(crate) fn shorten_semantic_set_for_test(&mut self) -> (Vec<Lit>, Vec<Lit>) {
        let selectors = self.retained.as_ref().unwrap().selectors_for_test();
        let reference = *self
            .originals
            .iter()
            .find(|&&reference| {
                !self.arena.is_deleted(reference)
                    && self
                        .arena
                        .lits(reference)
                        .iter()
                        .filter(|lit| !selectors.contains(&lit.var()))
                        .count()
                        >= 3
            })
            .expect("original with three semantic literals");
        let raw = self.arena.lits(reference);
        let positions: Vec<_> = raw
            .iter()
            .enumerate()
            .filter(|(_, lit)| !selectors.contains(&lit.var()))
            .map(|(index, _)| index)
            .collect();
        let before = positions.iter().map(|&index| raw[index]).collect();
        let tail = *positions.iter().rev().find(|&&index| index >= 2).unwrap();
        let repeated = raw[*positions.iter().find(|&&index| index != tail).unwrap()];
        self.arena.data[reference as usize + super::clause::HEADER + tail] = repeated;
        let after = positions
            .iter()
            .map(|&index| self.arena.lits(reference)[index])
            .collect();
        (before, after)
    }

    #[cfg(test)]
    pub(crate) fn remove_retained_context_for_test(&mut self) {
        self.retained = None;
    }

    #[cfg(test)]
    pub(crate) fn preview_mark_root_theory_for_test(&mut self) {
        self.is_theory[self.trail[0].var().index()] = true;
    }

    #[cfg(test)]
    pub(crate) fn preview_extend_expired_root_source_for_test(&mut self, snapshot: &QuerySnapshot) {
        let context = self.retained.as_ref().unwrap();
        let root = context
            .live
            .iter()
            .find_map(|(scope, var)| {
                (!scope.is_valid_for(snapshot) && self.trail.contains(&var.neg()))
                    .then_some(var.neg())
            })
            .unwrap();
        let earlier = self.trail[0];
        assert_ne!(earlier, root);
        self.corrupt_retained_root_source_for_test(root, &[root, !earlier]);
    }

    #[cfg(test)]
    pub(crate) fn duplicate_artifact_for_test(&mut self, source: ArtifactId) -> ArtifactId {
        self.artifacts.duplicate_entry_for_test(source)
    }

    #[cfg(test)]
    pub(crate) fn capture_preview_artifact_for_test(&mut self, id: ArtifactId) {
        self.certificate
            .capture_clause_artifact(id, &self.artifacts)
            .unwrap();
    }

    #[cfg(test)]
    pub(crate) fn retained_identity_for_test(&self) -> (u64, u64) {
        let context = self.retained.as_ref().unwrap();
        (context.owner, context.incarnation)
    }

    #[cfg(test)]
    pub(crate) fn retired_selector_root_for_test(
        &self,
        variable: Var,
    ) -> (LBool, u32, bool, ArtifactId) {
        (
            self.value(variable.neg()),
            self.level(variable.neg()),
            matches!(
                self.reasons[variable.index()].kind(),
                super::ReasonKind::Unit
            ),
            self.reasons[variable.index()].artifact(),
        )
    }

    #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
    pub(crate) fn checked_selector_view(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> Result<CheckedSelectorView, ArtifactError> {
        self.checked_selector_view_inner(snapshot, transaction, false)
    }

    #[allow(dead_code, reason = "The checked insertion terminal is fenced.")]
    pub(crate) fn report_retained_insertion_terminal(
        &mut self,
        assumptions: &[Lit],
    ) -> Result<bool, C::Error> {
        if !C::CAPTURE_ROOTS || !self.ok {
            return Ok(false);
        }
        let witness = assumptions.iter().copied().find(|&assumption| {
            let reason = self.reasons[assumption.var().index()];
            self.value(assumption) == LBool::False
                && self.level(assumption) == 0
                && matches!(reason.kind(), ReasonKind::Unit)
                && self.retained.as_ref().is_some_and(|context| {
                    context
                        .root_justifications
                        .get(&!assumption)
                        .is_some_and(|root| {
                            root.artifact == reason.artifact()
                                && root.source.as_ref() == [!assumption]
                                && root.ancestry.as_ref().is_some_and(|ancestry| {
                                    self.artifacts
                                        .matches_ancestry(ancestry, &mut || Ok(()))
                                        .ok()
                                        == Some(true)
                                })
                        })
                })
        });
        let Some(assumption) = witness else {
            return Ok(false);
        };
        self.assumptions.clear();
        self.assumptions.extend_from_slice(assumptions);
        self.analyze_final(assumption)?;
        self.check_failed_conflict()?;
        let source = self.reasons[self.failed[0].var().index()].artifact();
        let raw = self.failed.iter().map(|lit| !*lit).collect();
        self.record_search_terminal(source, raw, true);
        self.certificate.clear_transient_pending();
        Ok(true)
    }

    #[cfg(test)]
    pub(crate) fn corrupt_insertion_witness_for_test(&mut self, assumptions: &[Lit], case: u8) {
        let literal = !assumptions
            .iter()
            .copied()
            .find(|&assumption| {
                self.value(assumption) == LBool::False && self.level(assumption) == 0
            })
            .expect("actual root-failed assumption");
        let root = self
            .retained
            .as_mut()
            .unwrap()
            .root_justifications
            .get_mut(&literal)
            .unwrap();
        assert_eq!(root.source.as_ref(), [literal]);
        assert!(root.ancestry.is_some());
        match case {
            0 => root.artifact = self.local_artifact,
            1 => root.source = vec![!literal].into(),
            2 => root.ancestry = None,
            3 => {
                let antecedent = self
                    .trail
                    .iter()
                    .copied()
                    .find(|other| {
                        other.var() != literal.var() && self.levels[other.var().index()] == 0
                    })
                    .expect("another actual root literal");
                let reason = Reason::binary(!antecedent, root.artifact);
                self.reasons[literal.var().index()] = reason;
                assert!(matches!(reason.kind(), ReasonKind::Binary(_)));
                assert_eq!(root.artifact, reason.artifact());
                assert_eq!(root.source.as_ref(), [literal]);
                assert!(self
                    .artifacts
                    .matches_ancestry(root.ancestry.as_ref().unwrap(), &mut || Ok(()))
                    .unwrap());
                assert_eq!(self.value(!literal), LBool::False);
                assert_eq!(self.level(!literal), 0);
            }
            _ => unreachable!(),
        }
    }

    /// Whether the retained context authorizes a selector view for `transaction` against
    /// `snapshot`.
    fn view_gate(
        &self,
        context: &RetainedContext,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> bool {
        context.owner == snapshot.owner()
            && context.owner == transaction.owner
            && context.incarnation == transaction.incarnation
            && context.next_transaction == transaction.ordinal
            && context.query_ordinal <= transaction.ordinal
            && transaction.capture.same_capture(snapshot)
            && (context.query_ordinal != transaction.ordinal
                || context
                    .query
                    .as_ref()
                    .is_some_and(|(capture, _)| capture.same_capture(snapshot)))
            && context.retired.is_empty()
            && snapshot.scope().is_live()
    }

    fn checked_selector_view_inner(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        terminal: bool,
    ) -> Result<CheckedSelectorView, ArtifactError> {
        #[cfg(test)]
        {
            if let Some(context) = self.retained.as_ref() {
                context.view_constructions.fetch_add(1, Ordering::Relaxed);
            }
        }
        let context = self
            .retained
            .as_ref()
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        if !self.view_gate(context, snapshot, transaction) {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        Ok(CheckedSelectorView {
            transaction: transaction.clone(),
            projection: self.inspect_selector_projection(
                snapshot,
                transaction.ordinal,
                terminal,
            )?,
        })
    }

    /// Reuses the selector view held for the current phase, or constructs a fresh one and
    /// holds it while the solver stays at decision level zero.
    pub(crate) fn checked_selector_view_held(
        &mut self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> Result<Arc<CheckedSelectorView>, ArtifactError> {
        if let Some(held) = self.held_view_live(snapshot, transaction) {
            return Ok(held);
        }
        let view = Arc::new(self.checked_selector_view_inner(snapshot, transaction, false)?);
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        if self.decision_level() == 0 {
            let context = self.retained.as_mut().unwrap();
            context.held = Some(Arc::clone(&view));
            context.held_phase = context.phase;
            context.held_state_stamp = context.selector_state_stamp;
            context.held_seen.store(self.trail.len(), Ordering::Relaxed);
        }
        Ok(view)
    }

    /// The held view when it is still live against the current gate, transaction, decision
    /// level and trail; `None` demands a fresh construction. A root trail shorter than the one
    /// last examined is not a state the view was validated against, so it also rebuilds.
    fn held_view_live(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> Option<Arc<CheckedSelectorView>> {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            let context = self.retained.as_ref()?;
            if !self.view_gate(context, snapshot, transaction) || self.decision_level() != 0 {
                return None;
            }
            let held = context.held.as_ref()?;
            if context.held_phase != context.phase
                || context.held_state_stamp != context.selector_state_stamp
                || !held.transaction().matches_consuming_issuer(transaction)
            {
                return None;
            }
            let seen = context.held_seen.load(Ordering::Relaxed);
            if self.trail.len() < seen || self.trail_suffix_assigns_selector(held, seen) {
                return None;
            }
            context.held_seen.store(self.trail.len(), Ordering::Relaxed);
            Some(Arc::clone(held))
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            let _ = (snapshot, transaction);
            None
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Whether the trail suffix from `seen` assigns a variable the held view counts as a
    /// selector.
    fn trail_suffix_assigns_selector(&self, view: &CheckedSelectorView, seen: usize) -> bool {
        self.trail[seen..]
            .iter()
            .any(|&lit| view.is_selector(lit.var()))
    }

    /// The held view when live; otherwise a fresh construction, stored only by
    /// [`Self::checked_selector_view_held`].
    fn held_or_built_view(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> Result<Arc<CheckedSelectorView>, ArtifactError> {
        match self.held_view_live(snapshot, transaction) {
            Some(held) => Ok(held),
            None => Ok(Arc::new(self.checked_selector_view_inner(
                snapshot,
                transaction,
                false,
            )?)),
        }
    }

    pub(super) fn current_terminal_view(
        &self,
        snapshot: &QuerySnapshot,
        event: &super::certificate::SearchTerminal,
    ) -> Result<CheckedSelectorView, ArtifactError> {
        let issuer = self
            .retained
            .as_deref()
            .and_then(RetainedContext::consuming_issuer::<C>)
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        if !issuer.matches_consuming_issuer(event.issuer())
            || self.assumptions != event.assumptions()
            || event.failed_assumption
                && (event.raw().is_empty()
                    || event
                        .raw()
                        .iter()
                        .any(|lit| !self.assumptions.contains(&!*lit)))
        {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        let view = self.checked_selector_view_inner(snapshot, &issuer, true)?;
        let metadata = self.artifact_metadata(event.source())?;
        metadata.validate_for(snapshot)?;
        let semantic_assumption =
            event.failed_assumption && event.raw().iter().any(|lit| !view.is_selector(lit.var()));
        if metadata.provenance().as_slice().is_empty() && !semantic_assumption {
            return Err(ArtifactError::InvalidPhysicalGuard);
        }
        Ok(view)
    }

    fn inspect_selector_projection(
        &self,
        snapshot: &QuerySnapshot,
        ordinal: u64,
        terminal: bool,
    ) -> Result<SelectorProjection, ArtifactError> {
        let context = self
            .retained
            .as_ref()
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        let mut selectors = FxHashMap::default();
        for &var in context
            .scopes
            .values()
            .chain(context.query.iter().map(|(_, var)| var))
        {
            if var.0 >= self.num_vars()
                || !self.is_frozen(var)
                || selectors.insert(var, false).is_some()
            {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
        }
        for &var in &context.retired_selectors {
            if var.0 >= self.num_vars() || !self.is_frozen(var) {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            selectors.entry(var).or_insert(false);
        }
        let mut activation = Vec::new();
        let mut lineage = Vec::new();
        let mut scope = Some(snapshot.scope());
        while let Some(identity) = scope {
            lineage.push((identity, false));
            scope = identity.parent.as_ref();
        }
        let transitioned = context.query_ordinal == ordinal;
        if transitioned && context.live.len() != lineage.len() {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        let mut positions = FxHashMap::default();
        if transitioned {
            for (position, (identity, _)) in lineage.iter().enumerate() {
                positions.insert(identity.id, position);
            }
        }
        for (scope, var) in &context.live {
            if context.scopes.get(&scope.scope_id()) != Some(var) {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            if let Some(&position) = positions.get(&scope.scope_id()) {
                let (identity, witnessed) = &mut lineage[position];
                *witnessed |= scope.matches_lineage_identity(
                    snapshot.scope().owner,
                    identity.id,
                    identity.depth,
                );
            }
        }
        for (identity, witnessed) in lineage.into_iter().rev() {
            let Some(&var) = context.scopes.get(&identity.id) else {
                if transitioned {
                    return Err(ArtifactError::InvalidRetainedContext);
                }
                continue;
            };
            // A live scope refuted at level zero by its own recorded guard unit is
            // satisfied, not a guard violation; a falsified selector without that
            // exact unit witness is still rejected.
            if !terminal
                && self.value(var.neg()) == LBool::True
                && !{
                    let reason = self.reasons[var.index()];
                    self.level(var.neg()) == 0
                        && matches!(reason.kind(), ReasonKind::Unit)
                        && context
                            .root_justifications
                            .get(&var.neg())
                            .is_some_and(|root| {
                                root.artifact == reason.artifact()
                                    && root.source.as_ref() == [var.neg()]
                                    && root.ancestry.as_ref().is_some_and(|ancestry| {
                                        self.artifacts
                                            .matches_ancestry(ancestry, &mut || Ok(()))
                                            .ok()
                                            == Some(true)
                                    })
                            })
                }
            {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            if transitioned && !witnessed {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            selectors.insert(var, true);
            activation.push(var.pos());
        }
        if transitioned {
            let query = context.query.as_ref().unwrap().1;
            if !terminal && self.value(query.neg()) == LBool::True {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            selectors.insert(query, true);
            activation.push(query.pos());
            if activation != context.assumptions {
                return Err(ArtifactError::InvalidRetainedContext);
            }
        }
        Ok(SelectorProjection {
            limit: self.num_vars(),
            selectors,
            activation,
        })
    }

    #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
    pub(crate) fn bind_checked_raw_emission(
        &mut self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        raw: &[Lit],
        artifact: ArtifactId,
    ) -> Result<CheckedRawEmission, ArtifactError> {
        let view = self.checked_selector_view_held(snapshot, transaction)?;
        let inspection = self.inspect_raw_emission(snapshot, &view, raw, artifact, None)?;
        Ok(CheckedRawEmission { view, inspection })
    }

    #[cfg(any(test, feature = "certify"))]
    #[inline]
    fn inspect_required_guards(
        &self,
        view: &SelectorProjection,
        artifact: ArtifactId,
    ) -> Result<(), ArtifactError> {
        if !artifact.is_local() {
            let (validity, stored_guards) = self.artifacts.inspected_metadata_context(artifact)?;
            let context = self.retained.as_ref().unwrap();
            let required = match validity {
                ValidityContext::Local => Vec::new(),
                ValidityContext::Scoped(scope) => context
                    .scopes
                    .get(&scope.scope_id())
                    .map(|var| vec![var.neg()])
                    .unwrap_or_default(),
                ValidityContext::SingleQuery(_) => {
                    view.activation.iter().map(|lit| !*lit).collect()
                }
            };
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            let missing = required
                .iter()
                .any(|guard| stored_guards.binary_search(guard).is_err());
            if missing {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
        }
        Ok(())
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    #[inline]
    fn inspect_raw_projection(
        &self,
        view: &SelectorProjection,
        raw: &[Lit],
        artifact: ArtifactId,
    ) -> Result<(Vec<Lit>, Vec<Option<u32>>), ArtifactError> {
        let guards = self.artifacts.guards(artifact)?;
        let mut found = crate::engine::hash::FxHashSet::default();
        let mut semantic = Vec::new();
        let mut positions = Vec::with_capacity(raw.len());
        for &lit in raw {
            if lit.var().0 >= self.num_vars() {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            if view.is_selector(lit.var()) {
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                let guarded = guards.binary_search(&lit).is_ok();
                if !view.active_guard(lit) || !guarded || !found.insert(lit) {
                    return Err(ArtifactError::InvalidPhysicalGuard);
                }
                positions.push(None);
            } else {
                positions.push(Some(
                    u32::try_from(semantic.len())
                        .map_err(|_| ArtifactError::InvalidRetainedContext)?,
                ));
                semantic.push(lit);
            }
        }
        if found.len() != guards.len() {
            return Err(ArtifactError::InvalidPhysicalGuard);
        }
        Ok((semantic, positions))
    }

    fn inspect_raw_emission(
        &self,
        snapshot: &QuerySnapshot,
        view: &SelectorProjection,
        raw: &[Lit],
        artifact: ArtifactId,
        pass: Option<&mut InspectionPass<'_>>,
    ) -> Result<InspectedRawEmission, ArtifactError> {
        let mut pass = if C::CAPTURE_ROOTS { pass } else { None };
        match pass.as_deref_mut() {
            Some(pass) => pass
                .inspect(artifact, &mut || Ok(()))
                .map_err(|error| match error {
                    ArtifactInspectionError::Artifact(error) => error,
                    ArtifactInspectionError::Stopped(_) => unreachable!("uncontrolled inspection"),
                })?,
            None => {
                self.artifacts
                    .inspect_roots(snapshot, [artifact], &mut || Ok(()))
                    .map_err(|error| match error {
                        ArtifactInspectionError::Artifact(error) => error,
                        ArtifactInspectionError::Stopped(_) => {
                            unreachable!("uncontrolled inspection")
                        }
                    })?;
            }
        }
        if !artifact.is_local() {
            let (validity, stored_guards) = self.artifacts.inspected_metadata_context(artifact)?;
            let context = self.retained.as_ref().unwrap();
            let required = match validity {
                ValidityContext::Local => Vec::new(),
                ValidityContext::Scoped(scope) => context
                    .scopes
                    .get(&scope.scope_id())
                    .map(|var| vec![var.neg()])
                    .unwrap_or_default(),
                ValidityContext::SingleQuery(_) => {
                    view.activation.iter().map(|lit| !*lit).collect()
                }
            };
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            let missing = required
                .iter()
                .any(|guard| stored_guards.binary_search(guard).is_err());
            #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
            let missing = required.iter().any(|guard| !stored_guards.contains(guard));
            if missing {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
        }
        let ancestry = match pass {
            Some(pass) => pass.capture(artifact),
            None => self.artifacts.capture_ancestry(artifact),
        }
        .map_err(|error| match error {
            ArtifactInspectionError::Artifact(error) => error,
            ArtifactInspectionError::Stopped(_) => unreachable!("uncontrolled inspection"),
        })?;
        let guards = self.artifacts.guards(artifact)?;
        let mut found = crate::engine::hash::FxHashSet::default();
        let mut semantic = Vec::new();
        let mut positions = Vec::with_capacity(raw.len());
        for &lit in raw {
            if lit.var().0 >= self.num_vars() {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
            if view.is_selector(lit.var()) {
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                let guarded = guards.binary_search(&lit).is_ok();
                #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                let guarded = guards.contains(&lit);
                if !view.active_guard(lit) || !guarded || !found.insert(lit) {
                    return Err(ArtifactError::InvalidPhysicalGuard);
                }
                positions.push(None);
            } else {
                positions.push(Some(
                    u32::try_from(semantic.len())
                        .map_err(|_| ArtifactError::InvalidRetainedContext)?,
                ));
                semantic.push(lit);
            }
        }
        if found.len() != guards.len() {
            return Err(ArtifactError::InvalidPhysicalGuard);
        }
        Ok(InspectedRawEmission {
            artifact,
            ancestry,
            raw: raw.into(),
            semantic,
            positions,
        })
    }

    #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
    pub(crate) fn add_checked_raw_emission(
        &mut self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        clause: CheckedRawEmission,
    ) -> Result<bool, C::Error>
    where
        C: super::certificate::AttachmentSink,
    {
        self.approve_checked_raw_emission(snapshot, transaction, &clause)?;
        self.add_clause_with_artifact(&clause.raw, clause.artifact)
            .map_err(Into::into)
    }

    pub(crate) fn approve_checked_raw_emission(
        &mut self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        clause: &CheckedRawEmission,
    ) -> Result<(), C::Error>
    where
        C: super::certificate::AttachmentSink,
    {
        let current = self.checked_selector_view_held(snapshot, transaction)?;
        if !clause.view.same_transaction(&current)
            || clause.view.limit > current.limit
            || !self
                .artifacts
                .matches_ancestry(&clause.ancestry, &mut || Ok(()))
                .map_err(|error| match error {
                    ArtifactInspectionError::Artifact(error) => error,
                    ArtifactInspectionError::Stopped(_) => unreachable!("uncontrolled inspection"),
                })?
        {
            return Err(ArtifactError::InvalidRetainedContext.into());
        }
        if C::CHECK_TRANSIENT {
            let raw: Vec<_> = clause.raw.iter().copied().map(Into::into).collect();
            let semantic: Vec<_> = clause.semantic.iter().copied().map(Into::into).collect();
            self.certificate
                .check_retained_raw(&clause.view, &raw, &semantic)?;
        }
        if C::CAPTURE_ROOTS {
            self.certificate
                .capture_clause_artifact(clause.artifact, &self.artifacts)?;
        }
        Ok(())
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    /// Synchronous borrowed admission of an emitted clause by the retained checked
    /// producer. Admits through the held selector view and the borrowed projection
    /// classification — no owned envelope and no ancestry re-derivation — while the
    /// consuming issuer, the capture and the native guarded insertion keep their
    /// existing gates. The entry held-view gate is retained.
    pub(crate) fn admit_checked_raw_emission(
        &mut self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        raw: &[Lit],
        artifact: ArtifactId,
    ) -> Result<bool, C::Error>
    where
        C: super::certificate::AttachmentSink,
    {
        #[cfg(test)]
        let entry = crate::engine::recompute_switch::gate_admission_reference().then(|| {
            let guards: Vec<Lit> = self
                .artifacts
                .guards(artifact)
                .expect("the admitted artifact's guard set is readable")
                .to_vec();
            (self.artifacts.occurrence_registry_stamp(), guards)
        });
        let view = self.checked_selector_view_held(snapshot, transaction)?;
        let (semantic, _positions) = self.inspect_raw_projection(&view, raw, artifact)?;
        #[cfg(test)]
        if entry.is_some() {
            let reference = self
                .inspect_raw_emission(snapshot, &view, raw, artifact, None)
                .expect(
                    "the delayed raw inspection rejects a clause the borrowed admission admitted",
                );
            assert_eq!(reference.semantic, semantic);
            assert_eq!(reference.positions, _positions);
        }
        if C::CHECK_TRANSIENT {
            let raw_s: Vec<_> = raw.iter().copied().map(Into::into).collect();
            let sem_s: Vec<_> = semantic.iter().copied().map(Into::into).collect();
            self.certificate.check_retained_raw(&view, &raw_s, &sem_s)?;
        }
        if C::CAPTURE_ROOTS {
            self.certificate
                .capture_clause_artifact(artifact, &self.artifacts)?;
        }
        #[cfg(test)]
        if let Some((entry_stamp, entry_guards)) = entry {
            assert!(
                matches!(
                    (&entry_stamp, self.artifacts.occurrence_registry_stamp()),
                    (Some(before), Some(after)) if before.same_state(&after)
                ),
                "the registry state changed between admission entry and insertion"
            );
            assert_eq!(
                entry_guards,
                self.artifacts
                    .guards(artifact)
                    .expect("the admitted artifact's guard set is readable"),
                "the admitted artifact's guard set changed between entry and insertion"
            );
        }
        self.add_clause_with_artifact(raw, artifact)
            .map_err(Into::into)
    }

    #[cfg(test)]
    pub(crate) fn clear_retained_artifact_guards_for_test(&mut self, artifact: ArtifactId) {
        self.artifacts.clear_context_guards_for_test(artifact);
    }

    #[cfg(test)]
    pub(crate) fn replace_retained_leaf_ancestry_for_test(
        &mut self,
        id: ArtifactId,
        replacement: ArtifactId,
    ) {
        self.artifacts
            .replace_leaf_ancestry_for_test(id, replacement);
    }

    #[cfg(test)]
    pub(super) fn retained_query_for_test(&self) -> Option<Var> {
        self.retained
            .as_ref()
            .and_then(|context| context.query.as_ref().map(|(_, var)| *var))
    }

    #[cfg(test)]
    pub(super) fn corrupt_retained_root_source_for_test(&mut self, lit: Lit, source: &[Lit]) {
        self.retained
            .as_mut()
            .unwrap()
            .root_justifications
            .get_mut(&lit)
            .unwrap()
            .source = source.into();
    }

    pub(super) fn record_retained_root(&mut self, lit: Lit, artifact: ArtifactId, source: &[Lit]) {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            self.record_retained_root_source(lit, artifact, source, artifact);
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        if let Some(context) = self.retained.as_mut() {
            context.record_root(lit, artifact, source, &self.artifacts);
        }
    }

    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(super) fn record_retained_root_source(
        &mut self,
        lit: Lit,
        artifact: ArtifactId,
        source: &[Lit],
        source_artifact: ArtifactId,
    ) {
        if let Some(context) = self.retained.as_mut() {
            context.record_root(lit, artifact, source, &self.artifacts);
            if C::CAPTURE_ROOTS {
                self.certificate
                    .root_source_recorded(lit, source, source_artifact);
            }
        }
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn begin_retained_check(
        &mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<RetainedCheckId, RetainedPreparationError> {
        self.retained_abort(control)?;
        self.issue_retained_check(snapshot)
    }

    #[cfg(test)]
    pub(crate) fn initialize_empty_retained_for_test(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<RetainedCheckId, RetainedPreparationError> {
        assert!(
            self.retained.is_none()
                && self.trail.is_empty()
                && self.units.is_empty()
                && self.originals.is_empty()
                && self.learnts.is_empty()
        );
        let transaction = self.issue_retained_check(snapshot)?;
        let mut context = self.retained.take().unwrap();
        let result = self.transition_retained(&mut context, snapshot, &transaction);
        self.retained = Some(context);
        result
            .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        Ok(transaction)
    }

    #[cfg(test)]
    pub(crate) fn foreign_detach_owner_for_test(&mut self, snapshot: &QuerySnapshot) {
        let context = self.retained.as_mut().unwrap();
        assert_eq!(context.owner, snapshot.owner());
        context.owner += 1;
        assert_ne!(context.owner, snapshot.owner());
    }

    pub(super) fn issue_retained_check(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<RetainedCheckId, RetainedPreparationError> {
        if !snapshot.scope().is_live()
            || self
                .retained
                .as_ref()
                .is_some_and(|context| context.owner != snapshot.owner())
        {
            return Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidTransaction,
            ));
        }
        if C::DEFERS_ARTIFACT_JOINS {
            return Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ));
        }
        if self.retained.is_none() {
            let incarnation = allocate_incarnation(&NEXT_INCARNATION)?;
            self.retained = Some(Box::new(RetainedContext {
                owner: snapshot.owner(),
                incarnation,
                ..RetainedContext::default()
            }));
        }
        let context = self.retained.as_mut().unwrap();
        context.next_transaction = successor_ordinal(context.next_transaction)?;
        Ok(RetainedCheckId {
            owner: context.owner,
            incarnation: context.incarnation,
            ordinal: context.next_transaction,
            capture: snapshot.capture_identity(),
        })
    }

    fn retained_abort(&self, control: &CheckControl) -> Result<(), RetainedPreparationError> {
        if let Some(error) = self.artifacts.failure() {
            return Err(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                error,
            )));
        }
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        if !self.ok
            || self.unknown.is_some()
            || self.certificate_pending.is_some()
            || C::CHECK_TRANSIENT
            || self.extensions.is_some()
        {
            return Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ));
        }
        Ok(())
    }

    pub(crate) fn latch_retained_preparation_failure(&mut self)
    where
        C: super::certificate::AttachmentSink,
    {
        self.ok = false;
        self.certificate.revoke_retained_authority();
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn prepare_retained_transaction<'a>(
        &'a mut self,
        snapshot: &QuerySnapshot,
        transaction: &'a RetainedCheckId,
        control: &CheckControl,
    ) -> Result<PreparedRetainedCheck<'a>, RetainedPreparationError> {
        self.prepare_retained_transaction_with_roots(snapshot, transaction, control, &[], |_| {
            Ok(Vec::new())
        })
    }

    pub(crate) fn prepare_retained_transaction_with_roots<'a>(
        &'a mut self,
        snapshot: &QuerySnapshot,
        transaction: &'a RetainedCheckId,
        control: &CheckControl,
        roots: &[ArtifactId],
        retain: impl FnOnce(&ArtifactRetirement) -> Result<Vec<ArtifactId>, ArtifactInspectionError>,
    ) -> Result<PreparedRetainedCheck<'a>, RetainedPreparationError> {
        self.retained_abort(control)?;
        let preflight =
            self.preflight_retained_transaction(snapshot, transaction, control, roots)?;
        self.purge_retained_preflight(snapshot, &preflight, control, retain)?;
        self.complete_retained_preflight(snapshot, transaction, preflight, control)
    }

    pub(super) fn preflight_retained_transaction(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        control: &CheckControl,
        roots: &[ArtifactId],
    ) -> Result<RetainedPreflight, RetainedPreparationError> {
        #[cfg(test)]
        GENERIC_PREFLIGHT_WALKS.with(|walks| walks.set(walks.get() + 1));
        let (root, census, retirement) = self.inspect_retained_transaction_with_roots(
            snapshot,
            transaction,
            roots,
            &mut || control.poll(),
        )?;
        let context = self.retained.as_ref().unwrap();
        let repeat = context.query.is_some()
            && context.query_ordinal == transaction.ordinal
            && !census
                .roots
                .iter()
                .chain(roots)
                .any(|&id| retirement.expires(id));
        Ok(RetainedPreflight {
            transaction: transaction.clone(),
            root,
            consumers: census.counts,
            retirement,
            repeat,
            #[cfg(any(test, feature = "certify"))]
            semantic_retirement: Default::default(),
            #[cfg(test)]
            corrupt_survivor_census: false,
        })
    }

    pub(super) fn purge_retained_preflight(
        &mut self,
        snapshot: &QuerySnapshot,
        preflight: &RetainedPreflight,
        control: &CheckControl,
        retain: impl FnOnce(&ArtifactRetirement) -> Result<Vec<ArtifactId>, ArtifactInspectionError>,
    ) -> Result<(), RetainedPreparationError> {
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        if preflight.repeat {
            return Ok(());
        }
        let retirement = &preflight.retirement;
        self.backtrack(0);
        self.set_artifact_context(ArtifactId::LOCAL, ArtifactId::LOCAL)
            .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        self.purge_selected_consumers(retirement, control, |source| preflight.retires(source))?;
        let after_mutation = |error| match error {
            ArtifactInspectionError::Stopped(reason) => {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            }
            ArtifactInspectionError::Artifact(error) => {
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
            }
        };
        #[cfg(test)]
        let attribution = super::observe::AttributionSpan::new("recipe_prune");
        let mut roots = retain(retirement).map_err(after_mutation)?;
        #[cfg(test)]
        drop(attribution);
        #[cfg(test)]
        if preflight.corrupt_survivor_census {
            self.originals.push(u32::MAX - 1);
        }
        let survivors = self.live_consumer_census(self.trail.len(), &mut || control.poll())?;
        roots.extend(survivors.roots);
        for &id in &roots {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            if retirement.expires(id) {
                return Err(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    ArtifactError::SuspectLedger,
                )));
            }
        }
        self.validate_retained_guards_controlled::<false, ArtifactInspectionError, _>(
            &mut || control.poll().map_err(ArtifactInspectionError::from),
            None,
        )
        .map_err(after_mutation)?;
        #[cfg(test)]
        let attribution = super::observe::AttributionSpan::new("metadata_prune");
        self.artifacts
            .prune_retired(snapshot, roots, &mut || control.poll())
            .map_err(|error| match error {
                ArtifactInspectionError::Stopped(reason) => {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                }
                ArtifactInspectionError::Artifact(error) => {
                    RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
                }
            })?;
        #[cfg(test)]
        drop(attribution);
        self.artifacts
            .detach()
            .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        Ok(())
    }

    pub(super) fn complete_retained_preflight<'a>(
        &'a mut self,
        snapshot: &QuerySnapshot,
        transaction: &'a RetainedCheckId,
        preflight: RetainedPreflight,
        control: &CheckControl,
    ) -> Result<PreparedRetainedCheck<'a>, RetainedPreparationError> {
        if C::CHECK_TRANSIENT {
            return Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ));
        }
        self.continue_retained_preflight(snapshot, transaction, preflight, control)
    }

    pub(super) fn continue_retained_preflight<'a>(
        &'a mut self,
        snapshot: &QuerySnapshot,
        transaction: &'a RetainedCheckId,
        preflight: RetainedPreflight,
        control: &CheckControl,
    ) -> Result<PreparedRetainedCheck<'a>, RetainedPreparationError> {
        if preflight.repeat {
            return Ok(PreparedRetainedCheck {
                transaction,
                activation: &self.retained.as_ref().unwrap().assumptions,
                root: preflight.root,
                consumers: preflight.consumers,
            });
        }
        let mut context = self.retained.take().unwrap();
        let result = self.transition_retained(&mut context, snapshot, transaction);
        let checkpoint = RootCheckpoint {
            trail: self.trail.len(),
            boolean_head: self.qhead,
            theory_head: self.theory_head,
        };
        self.retained = Some(context);
        result.map_err(|error| {
            RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                self.artifacts.quarantine(error),
            ))
        })?;
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        let local = self
            .artifacts
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::Local,
                    ProvenanceSet::for_local_scaffolding(snapshot),
                    ValidityContext::Local,
                )
                .unwrap(),
                snapshot,
            )
            .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        self.set_artifact_context(local, local)
            .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        let context = self.retained.as_ref().unwrap();
        Ok(PreparedRetainedCheck {
            transaction,
            activation: &context.assumptions,
            root: checkpoint,
            consumers: preflight.consumers,
        })
    }

    #[cfg(test)]
    pub(crate) fn repeat_checked_transaction_for_test(
        &mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Vec<Lit> {
        let transaction = self.consuming_retained_transaction_for_test();
        let preflight = self
            .preflight_retained_transaction(snapshot, &transaction, control, &[])
            .unwrap();
        assert!(preflight.repeat);
        let before = self.local_artifact;
        self.purge_retained_preflight(snapshot, &preflight, control, |_| {
            panic!("repeat called retain")
        })
        .unwrap();
        let prepared = self
            .continue_retained_preflight(snapshot, &transaction, preflight, control)
            .unwrap();
        let activation = prepared.activation.to_vec();
        assert_eq!(self.local_artifact, before);
        assert!(self
            .consuming_retained_transaction_for_test()
            .same_transaction(&transaction));
        activation
    }

    #[cfg(test)]
    pub(crate) fn prepare_retained_check(
        &mut self,
        snapshot: &QuerySnapshot,
    ) -> Result<&[Lit], ArtifactError> {
        self.backtrack(0);
        if let Some(error) = self.artifacts.failure() {
            return Err(error);
        }
        if let Err(error) = self.validate_retained_guards() {
            return Err(self.artifacts.quarantine(error));
        }
        let transaction = match self.retained.as_ref() {
            Some(context)
                if context
                    .query
                    .as_ref()
                    .is_some_and(|(capture, _)| capture.same_capture(snapshot)) =>
            {
                RetainedCheckId {
                    owner: context.owner,
                    incarnation: context.incarnation,
                    ordinal: context.query_ordinal,
                    capture: context.query.as_ref().unwrap().0.clone(),
                }
            }
            _ => self
                .begin_retained_check(
                    snapshot,
                    &CheckControl::new(&crate::query::CheckLimits::default()),
                )
                .map_err(|_| ArtifactError::InvalidRetainedContext)?,
        };
        self.artifacts.detach()?;
        let local = self.artifacts.admit(
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::Local,
            )?,
            snapshot,
        )?;
        self.set_artifact_context(local, local)?;
        let mut context = self.retained.take().unwrap();
        let result = self.transition_retained(&mut context, snapshot, &transaction);
        self.retained = Some(context);
        result.map_err(|error| self.artifacts.quarantine(error))?;
        Ok(&self.retained.as_ref().unwrap().assumptions)
    }

    pub(crate) fn checked_live_clause(
        &self,
        c: super::clause::CRef,
    ) -> Result<Option<(&[Lit], ArtifactId)>, ArtifactError> {
        let start = c as usize;
        let header = self
            .arena
            .data
            .get(start..start + super::clause::HEADER)
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        let end = start + super::clause::HEADER + header[0].0 as usize;
        let lits = self
            .arena
            .data
            .get(start + super::clause::HEADER..end)
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        Ok((!self.arena.is_deleted(c)).then(|| (lits, self.arena.artifact(c))))
    }

    #[cfg(test)]
    pub(crate) fn corrupt_retained_consumer_artifact_for_test(&mut self) {
        let reference = self.originals[0] as usize;
        self.arena.data[reference + 2] = Lit(u32::MAX - 1);
    }

    #[cfg(test)]
    pub(crate) fn consuming_retained_transaction_for_test(&self) -> RetainedCheckId {
        self.retained
            .as_ref()
            .unwrap()
            .consuming_issuer::<C>()
            .unwrap()
    }

    #[cfg(test)]
    pub(crate) fn invalidate_retained_owner_for_test(&mut self) {
        self.ok = false;
    }

    #[cfg(test)]
    pub(crate) fn force_retiring_query_conflict_for_test(&mut self) -> Var {
        assert_eq!(self.decision_level(), 0);
        let context = self.retained.as_ref().unwrap();
        assert_ne!(context.query_ordinal, context.next_transaction);
        let query = context.query.as_ref().unwrap().1;
        assert_eq!(self.value(query.pos()), LBool::Undef);
        self.assign(query.pos(), Reason::unit(ArtifactId::LOCAL));
        assert!(self.ok);
        query
    }

    #[cfg(test)]
    pub(crate) fn exhaust_retained_ordinals_for_test(&mut self) {
        self.retained.as_mut().unwrap().next_transaction = u64::MAX;
    }

    #[cfg(test)]
    pub(crate) fn corrupt_retained_binding_for_test(&mut self, corruption: usize) {
        let context = self.retained.as_mut().unwrap();
        context.selector_state_stamp += 1;
        let query = context.query.as_ref().unwrap().1;
        match corruption {
            0 => context.assumptions[0] = query.pos(),
            1 => {
                context.scopes.insert(context.live[0].0.scope_id(), query);
            }
            2 => context.live[0].1 = query,
            3 => context.query.as_mut().unwrap().1 = Var(self.levels.len() as u32),
            4 => context.retired.push(query),
            5 => {
                context.scopes.remove(&context.live[0].0.scope_id());
            }
            6 => {
                context.assumptions.pop();
            }
            7 => context.assumptions.push(query.pos()),
            8 => {
                context.scopes.insert(u64::MAX, query);
            }
            _ => unreachable!(),
        }
    }

    #[cfg(test)]
    pub(crate) fn corrupt_retained_selector_role_for_test(&mut self, variable: Var, active: bool) {
        self.freeze_var(variable);
        self.retained.as_mut().unwrap().selector_state_stamp += 1;
        let context = self.retained.as_mut().unwrap();
        if !active {
            context.retired_selectors.insert(variable);
            return;
        }
        let scope = context.live[0].0.scope_id();
        context.scopes.insert(scope, variable);
        context.live[0].1 = variable;
        context.assumptions[0] = variable.pos();
    }

    #[cfg(test)]
    pub(crate) fn corrupt_retained_driver_storage_for_test(&mut self) {
        assert!(!self.originals.is_empty());
        self.originals.clear();
    }

    #[cfg(test)]
    pub(crate) fn corrupt_retained_driver_queue_for_test(&mut self, theory: bool) {
        if theory {
            self.theory_head = self.trail.len() + 1;
        } else {
            self.qhead = self.trail.len() + 1;
        }
    }

    #[cfg(test)]
    pub(crate) fn corrupt_frozen_variable_for_test(&mut self, variable: Var) {
        self.frozen[variable.index()] = false;
        if let Some(context) = self.retained.as_mut() {
            context.selector_state_stamp += 1;
        }
    }

    pub(super) fn live_consumer_census(
        &self,
        trail_end: usize,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<LiveConsumerCensus, ArtifactInspectionError> {
        #[cfg(test)]
        let _attribution = super::observe::AttributionSpan::new("consumer_root_census");
        let mut census = LiveConsumerCensus {
            roots: Vec::new(),
            counts: ConsumerCounts::default(),
        };
        for unit in &self.units {
            poll()?;
            census.roots.push(unit.artifact);
            census.counts.units += 1;
        }
        for edges in &self.bins {
            poll()?;
            for edge in edges.iter() {
                poll()?;
                census.roots.push(edge.artifact);
                census.counts.binary_edges += 1;
            }
        }
        for list in [&self.originals, &self.learnts, &self.explanations] {
            for &c in list {
                poll()?;
                if let Some((_, artifact)) = self.checked_live_clause(c)? {
                    census.roots.push(artifact);
                    census.counts.long_clauses += 1;
                }
            }
        }
        for &lit in &self.trail[..trail_end] {
            #[cfg(test)]
            super::observe::attribution_visit("consumer_root_trail", 1);
            poll()?;
            census
                .roots
                .push(self.reasons[lit.var().index()].artifact());
            census.counts.reasons += 1;
        }
        poll()?;
        Ok(census)
    }

    #[cfg(test)]
    pub(super) fn inspect_retained_transaction(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(RootCheckpoint, LiveConsumerCensus), RetainedPreparationError> {
        self.inspect_retained_transaction_with_roots(snapshot, transaction, &[], poll)
            .map(|(root, census, _)| (root, census))
    }

    fn inspect_retained_transaction_with_roots(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        extra_roots: &[ArtifactId],
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(RootCheckpoint, LiveConsumerCensus, ArtifactRetirement), RetainedPreparationError>
    {
        #[cfg(test)]
        let _attribution = super::observe::AttributionSpan::new("preparation_audit");
        if let Some(error) = self.artifacts.failure() {
            return Err(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                error,
            )));
        }
        let reject = RetainedPreparationError::Rejected;
        let stopped = |reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason));
        poll().map_err(stopped)?;
        let context = self
            .retained
            .as_ref()
            .ok_or(reject(ReuseRejection::InvalidTransaction))?;
        let same = context.query.is_some() && context.query_ordinal == transaction.ordinal;
        if transaction.owner != context.owner
            || transaction.incarnation != context.incarnation
            || (transaction.ordinal != context.next_transaction && !same)
            || !transaction.capture.same_capture(snapshot)
            || !snapshot.scope().is_live()
        {
            return Err(reject(ReuseRejection::InvalidTransaction));
        }
        self.inspect_retained_state(snapshot, same, extra_roots, poll)
    }

    fn inspect_retained_state(
        &self,
        snapshot: &QuerySnapshot,
        same: bool,
        extra_roots: &[ArtifactId],
        poll: &mut dyn FnMut() -> Result<(), StopReason>,
    ) -> Result<(RootCheckpoint, LiveConsumerCensus, ArtifactRetirement), RetainedPreparationError>
    {
        let context = self.retained.as_ref().unwrap();
        let reject = RetainedPreparationError::Rejected;
        let stopped = |reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason));
        #[cfg(test)]
        {
            super::observe::attribution_population(
                "root_justifications",
                context.root_justifications.len(),
                context.root_justifications.len() * std::mem::size_of::<RootJustification>(),
            );
            super::observe::attribution_population(
                "retired_selectors",
                context.retired_selectors.len(),
                context.retired_selectors.len() * std::mem::size_of::<Var>(),
            );
            super::observe::attribution_population(
                "scope_selectors",
                context.scopes.len(),
                context.scopes.len() * std::mem::size_of::<(u64, Var)>(),
            );
        }
        let root_len = self.trail_lim.first().copied().unwrap_or(self.trail.len());
        if self.qhead > self.trail.len()
            || self.theory_head > self.trail.len()
            || self.qhead < root_len
        {
            return Err(reject(ReuseRejection::InvalidQueue));
        }
        let mut previous = 0;
        for &limit in &self.trail_lim {
            poll().map_err(stopped)?;
            if limit < previous || limit > self.trail.len() {
                return Err(reject(ReuseRejection::InvalidQueue));
            }
            previous = limit;
        }
        let vars = self.levels.len();
        if self.values.len() != 2 * vars
            || self.reasons.len() != vars
            || self.is_theory.len() != vars
            || self.frozen.len() != vars
        {
            return Err(reject(ReuseRejection::InvalidRoot));
        }
        let mut seen = crate::engine::hash::FxHashSet::default();
        let mut level = 0;
        for (index, &lit) in self.trail.iter().enumerate() {
            poll().map_err(stopped)?;
            while self
                .trail_lim
                .get(level)
                .is_some_and(|&limit| limit <= index)
            {
                poll().map_err(stopped)?;
                level += 1;
            }
            let var = lit.var().index();
            if var >= vars
                || !seen.insert(var)
                || self.value(lit) != LBool::True
                || self.value(!lit) != LBool::False
                || self.levels[var] as usize != level
            {
                return Err(reject(ReuseRejection::InvalidRoot));
            }
            if index < root_len && !matches!(self.reasons[var].kind(), ReasonKind::Unit) {
                return Err(reject(ReuseRejection::InvalidRoot));
            }
        }
        for var in 0..vars {
            #[cfg(test)]
            super::observe::attribution_visit("permanent_variable_slots", 1);
            poll().map_err(stopped)?;
            if !seen.contains(&var)
                && (self.values[2 * var] != LBool::Undef
                    || self.values[2 * var + 1] != LBool::Undef)
            {
                return Err(reject(ReuseRejection::InvalidRoot));
            }
        }
        let root = RootCheckpoint {
            trail: root_len,
            boolean_head: root_len,
            theory_head: self.theory_head.min(root_len),
        };
        let census = self.live_consumer_census(root_len, poll)?;
        let mut selectors = crate::engine::hash::FxHashSet::default();
        for &var in context
            .scopes
            .values()
            .chain(context.query.iter().map(|(_, var)| var))
        {
            #[cfg(test)]
            super::observe::attribution_visit("permanent_scope_selectors", 1);
            poll().map_err(stopped)?;
            if var.0 >= self.num_vars() || !self.is_frozen(var) || !selectors.insert(var) {
                return Err(reject(ReuseRejection::InvalidSelector));
            }
        }
        for &var in &context.retired_selectors {
            #[cfg(test)]
            super::observe::attribution_visit("permanent_retired_selectors", 1);
            poll().map_err(stopped)?;
            if var.0 >= self.num_vars() || !self.is_frozen(var) {
                return Err(reject(ReuseRejection::InvalidSelector));
            }
            selectors.insert(var);
        }
        for (scope, var) in &context.live {
            poll().map_err(stopped)?;
            if context.scopes.get(&scope.scope_id()) != Some(var)
                || (scope.is_valid_for(snapshot) && self.value(var.neg()) == LBool::True)
            {
                return Err(reject(ReuseRejection::InvalidSelector));
            }
        }
        let mut expected = Vec::new();
        for (_, var) in &context.live {
            poll().map_err(stopped)?;
            expected.push(var.pos());
        }
        if let Some((_, var)) = &context.query {
            expected.push(var.pos());
        }
        if context.assumptions.len() != expected.len()
            || !context.retired.is_empty()
            || (same
                && context
                    .query
                    .as_ref()
                    .is_some_and(|(_, var)| self.value(var.neg()) == LBool::True))
        {
            return Err(reject(ReuseRejection::InvalidSelector));
        }
        for (&actual, required) in context.assumptions.iter().zip(expected) {
            poll().map_err(stopped)?;
            if actual != required {
                return Err(reject(ReuseRejection::InvalidSelector));
            }
        }
        for &artifact in census.roots.iter().chain(extra_roots) {
            poll().map_err(stopped)?;
            if artifact.is_local() {
                continue;
            }
            let (validity, guards) = self
                .artifacts
                .stored_context(artifact)
                .map_err(ArtifactInspectionError::from)?;
            let required: Vec<_> = match validity {
                ValidityContext::Local => Vec::new(),
                ValidityContext::Scoped(scope) => vec![context
                    .scopes
                    .get(&scope.scope_id())
                    .ok_or(reject(ReuseRejection::InvalidSelector))?
                    .neg()],
                ValidityContext::SingleQuery(_) => {
                    let mut required = Vec::new();
                    for &lit in &context.assumptions {
                        poll().map_err(stopped)?;
                        required.push(!lit);
                    }
                    required
                }
            };
            for required in required {
                poll().map_err(stopped)?;
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                let found = guards.binary_search(&required).is_ok();
                #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                let found = {
                    let mut found = false;
                    for &guard in guards {
                        poll().map_err(stopped)?;
                        found |= guard == required;
                    }
                    found
                };
                if !found {
                    return Err(reject(ReuseRejection::Artifact(
                        ArtifactError::InvalidPhysicalGuard,
                    )));
                }
            }
            for &guard in guards {
                poll().map_err(stopped)?;
                if !selectors.contains(&guard.var()) {
                    return Err(reject(ReuseRejection::InvalidSelector));
                }
                if context
                    .query
                    .as_ref()
                    .is_some_and(|(_, var)| *var == guard.var())
                {
                } else {
                    let mut live = false;
                    for (scope, var) in &context.live {
                        poll().map_err(stopped)?;
                        live |= *var == guard.var() && scope.is_valid_for(snapshot);
                    }
                    if !live
                        && !context.scopes.values().any(|var| {
                            #[cfg(test)]
                            super::observe::attribution_visit("permanent_scope_membership", 1);
                            *var == guard.var()
                        })
                        && !context.retired_selectors.contains(&guard.var())
                    {
                        return Err(reject(ReuseRejection::InvalidSelector));
                    }
                }
            }
        }
        self.validate_retained_guards_controlled::<true, ArtifactInspectionError, _>(
            &mut || poll().map_err(ArtifactInspectionError::from),
            Some(&selectors),
        )?;
        let mut mirrors = FxHashMap::default();
        for (index, edges) in self.bins.iter().enumerate() {
            for edge in edges.iter() {
                poll().map_err(stopped)?;
                let lit = Lit(index as u32);
                let (a, b, side) = if lit < edge.other {
                    (lit, edge.other, 0)
                } else {
                    (edge.other, lit, 1)
                };
                let count = mirrors.entry((a, b, edge.artifact)).or_insert([0usize; 2]);
                count[side] += 1;
            }
        }
        for count in mirrors.values() {
            poll().map_err(stopped)?;
            if count[0] != count[1] {
                return Err(reject(ReuseRejection::Artifact(
                    ArtifactError::InvalidRetainedContext,
                )));
            }
        }
        let mut watched = FxHashMap::default();
        for clauses in [&self.originals, &self.learnts] {
            for &clause in clauses {
                poll().map_err(stopped)?;
                if let Some((lits, _)) = self
                    .checked_live_clause(clause)
                    .map_err(ArtifactInspectionError::from)?
                {
                    if lits.len() < 2 || watched.insert(clause, [0usize; 2]).is_some() {
                        return Err(reject(ReuseRejection::InvalidRoot));
                    }
                }
            }
        }
        for (index, watches) in self.watches.iter().enumerate() {
            for watch in watches {
                poll().map_err(stopped)?;
                if watch.blocker.var().0 >= self.num_vars() {
                    return Err(reject(ReuseRejection::InvalidRoot));
                }
                if let Some((lits, _)) = self
                    .checked_live_clause(watch.cref)
                    .map_err(ArtifactInspectionError::from)?
                {
                    if lits.len() < 2 || !lits[..2].contains(&Lit(index as u32)) {
                        return Err(reject(ReuseRejection::InvalidRoot));
                    }
                    if !lits.contains(&watch.blocker) {
                        return Err(reject(ReuseRejection::InvalidRoot));
                    }
                    let count = watched
                        .get_mut(&watch.cref)
                        .ok_or(reject(ReuseRejection::InvalidRoot))?;
                    count[usize::from(lits[0] != Lit(index as u32))] += 1;
                }
            }
        }
        if watched.values().any(|count| *count != [1, 1]) {
            return Err(reject(ReuseRejection::InvalidRoot));
        }
        if !self.pending_theory.is_empty()
            || !self.requests.is_empty()
            || !self.requests.conflict.is_empty()
            || self.theory_phase_hint.is_some()
            || self.theory_decision_hint.is_some()
        {
            return Err(reject(ReuseRejection::InvalidQueue));
        }
        let mut retired = crate::engine::hash::FxHashSet::default();
        for var in &context.retired_selectors {
            poll().map_err(stopped)?;
            retired.insert(var.neg());
        }
        if !same {
            retired.extend(context.query.iter().map(|(_, var)| var.neg()));
            retired.extend(
                context
                    .live
                    .iter()
                    .filter(|(scope, _)| !scope.is_valid_for(snapshot))
                    .map(|(_, var)| var.neg()),
            );
        }
        let retirement = self.artifacts.classify_retirement(
            snapshot,
            census
                .roots
                .iter()
                .copied()
                .chain(extra_roots.iter().copied()),
            &retired,
            poll,
        )?;
        let mut root_positions = FxHashMap::default();
        for (index, &lit) in self.trail[..root_len].iter().enumerate() {
            #[cfg(test)]
            super::observe::attribution_visit("permanent_root_trail", 1);
            poll().map_err(stopped)?;
            root_positions.insert(lit, index);
        }
        for (index, &lit) in self.trail[..root_len].iter().enumerate() {
            #[cfg(test)]
            super::observe::attribution_visit("permanent_root_trail", 1);
            poll().map_err(stopped)?;
            if self.is_theory[lit.var().index()]
                || (retirement.expires(self.reasons[lit.var().index()].artifact())
                    && !retired.contains(&lit))
            {
                return Err(reject(ReuseRejection::UnsupportedRoot));
            }
            if context.retired_selectors.contains(&lit.var())
                && self.reasons[lit.var().index()].artifact() != ArtifactId::LOCAL
            {
                return Err(reject(ReuseRejection::InvalidRoot));
            }
            if !retired.contains(&lit) {
                #[cfg(test)]
                super::observe::attribution_visit("permanent_root_justifications", 1);
                let justification = context
                    .root_justifications
                    .get(&lit)
                    .ok_or(reject(ReuseRejection::InvalidRoot))?;
                if justification.artifact != self.reasons[lit.var().index()].artifact() {
                    return Err(reject(ReuseRejection::InvalidRoot));
                }
                let ancestry = justification
                    .ancestry
                    .as_ref()
                    .ok_or(reject(ReuseRejection::InvalidRoot))?;
                if !self.artifacts.matches_ancestry(ancestry, poll)? {
                    return Err(reject(ReuseRejection::InvalidRoot));
                }
                let mut occurrences = 0;
                for &other in &justification.source {
                    poll().map_err(stopped)?;
                    if other == lit {
                        occurrences += 1;
                    } else if root_positions
                        .get(&!other)
                        .is_none_or(|&parent| parent >= index)
                    {
                        return Err(reject(ReuseRejection::InvalidRoot));
                    }
                }
                if occurrences != 1 {
                    return Err(reject(ReuseRejection::InvalidRoot));
                }
            }
        }
        poll().map_err(stopped)?;
        Ok((root, census, retirement))
    }

    #[cfg(test)]
    fn purge_retained_consumers(
        &mut self,
        retirement: &ArtifactRetirement,
        control: &CheckControl,
    ) -> Result<(), RetainedPreparationError> {
        self.purge_selected_consumers(retirement, control, |_| false)
    }

    fn purge_selected_consumers(
        &mut self,
        retirement: &ArtifactRetirement,
        control: &CheckControl,
        selected: impl Fn(CheckedOccurrenceSource) -> bool,
    ) -> Result<(), RetainedPreparationError> {
        #[cfg(any(test, feature = "certify"))]
        self.invalidate_occurrence_baseline(OccurrenceFallback::Prune);
        #[cfg(test)]
        let _attribution = super::observe::AttributionSpan::new("purge");
        let poll = || {
            control
                .poll()
                .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))
        };
        for list in 0..3 {
            let clauses = match list {
                0 => std::mem::take(&mut self.originals),
                1 => std::mem::take(&mut self.learnts),
                _ => std::mem::take(&mut self.explanations),
            };
            let mut kept = Vec::with_capacity(clauses.len());
            for c in clauses {
                poll()?;
                if self.arena.is_deleted(c) {
                    continue;
                }
                if retirement.expires(self.arena.artifact(c))
                    || selected(CheckedOccurrenceSource::Long {
                        role: list as u8,
                        reference: c,
                    })
                {
                    if list == 2 {
                        self.delete_stored_clause(c);
                    } else {
                        self.delete_clause(c);
                    }
                } else {
                    kept.push(c);
                }
            }
            match list {
                0 => self.originals = kept,
                1 => self.learnts = kept,
                _ => self.explanations = kept,
            }
        }
        let mut deleted = crate::engine::hash::FxHashSet::default();
        for (index, edges) in self.bins.iter_mut().enumerate() {
            poll()?;
            let old = std::mem::take(edges);
            let mut kept = super::propagate::BinaryEdges::default();
            for (position, edge) in old.iter().enumerate() {
                poll()?;
                let proof = self
                    .proof_clauses
                    .enabled()
                    .and_then(|proof| proof.binaries.remove(&(Lit(index as u32), position)));
                if retirement.expires(edge.artifact)
                    || selected(CheckedOccurrenceSource::Binary {
                        bucket: Lit(index as u32),
                        slot: position,
                    })
                {
                    if C::CAPTURE_ROOTS {
                        self.certificate.record_storage_mutation();
                        let literal = Lit(index as u32);
                        // Each binary has two edges; only its lower endpoint retires its store.
                        if literal < edge.other {
                            let body = [literal, edge.other];
                            if self.certificate.has_transient_store(&body, edge.artifact) {
                                self.certificate
                                    .transient_clause_deleted(&body, edge.artifact);
                            }
                        }
                    }
                    if let Some(id) = proof {
                        deleted.insert(id);
                    }
                } else {
                    if let Some(id) = proof {
                        self.proof_clauses
                            .enabled()
                            .unwrap()
                            .binaries
                            .insert((Lit(index as u32), kept.len()), id);
                    }
                    kept.push(edge);
                }
            }
            *edges = kept;
        }
        if let Some(proof) = self.proof_clauses.enabled() {
            use super::lrat::ClauseIds;
            for id in deleted {
                proof.delete(Some(id));
            }
        }
        let mut slot = 0;
        self.units.retain(|unit| {
            let source = CheckedOccurrenceSource::Unit {
                slot,
                role: unit.kind as u8,
            };
            slot += 1;
            let keep = !retirement.expires(unit.artifact) && !selected(source);
            if C::CAPTURE_ROOTS && !keep {
                self.certificate.record_storage_mutation();
                let body = [unit.lit];
                if self.certificate.has_transient_store(&body, unit.artifact) {
                    self.certificate
                        .transient_clause_deleted(&body, unit.artifact);
                }
            }
            keep
        });
        for &lit in &self.trail {
            poll()?;
            let reason = &mut self.reasons[lit.var().index()];
            if let Some(replacement) = retained_reason_replacement(*reason, retirement) {
                if C::CAPTURE_ROOTS {
                    self.certificate.record_storage_mutation();
                }
                *reason = replacement;
                if let Some(proof) = self.proof_clauses.enabled() {
                    if let Some(id) = proof.roots.remove(&lit) {
                        use super::lrat::ClauseIds;
                        proof.delete(Some(id));
                    }
                }
            }
        }
        for (index, reason) in self.reasons.iter_mut().enumerate() {
            poll()?;
            if self.values[2 * index] == LBool::Undef {
                if C::CAPTURE_ROOTS && *reason != super::Reason::DECISION {
                    self.certificate.record_storage_mutation();
                }
                *reason = super::Reason::DECISION;
            }
        }
        self.flush_dirty_watches();
        for watches in &mut self.watches {
            poll()?;
            watches.retain(|watch| !self.arena.is_deleted(watch.cref));
        }
        self.model.clear();
        self.failed.clear();
        self.assumptions.clear();
        self.theory_lits.clear();
        self.conflict_lits.clear();
        self.clause_buf.clear();
        self.lemma_buf.clear();
        self.explain_buf.clear();
        self.reduce_buf.clear();
        self.learnt.clear();
        self.minimize_stack.clear();
        self.analyzed.clear();
        self.minimized.clear();
        self.seen.fill(0);
        poll()?;
        Ok(())
    }

    fn transition_retained(
        &mut self,
        context: &mut RetainedContext,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
    ) -> Result<(), ArtifactError> {
        #[cfg(test)]
        let _attribution = super::observe::AttributionSpan::new("selector_retirement");
        if context.owner != snapshot.owner() || !self.ok || !snapshot.scope().is_live() {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        if context.query.is_some() && context.query_ordinal == transaction.ordinal {
            return Ok(());
        }
        #[cfg(any(test, feature = "certify"))]
        if context
            .live
            .iter()
            .any(|(scope, _)| !scope.is_valid_for(snapshot))
        {
            if let Some(baseline) = context.occurrence_baseline.lock().unwrap().as_mut() {
                baseline.invalidate(OccurrenceFallback::Pop);
            }
        }
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            context.phase += 1;
        }
        if let Some((_, var)) = context.query.take() {
            context.retired.push(var);
        }
        for (scope, var) in &context.live {
            if !scope.is_valid_for(snapshot) {
                context.retired.push(*var);
            }
        }
        let retired: crate::engine::hash::FxHashSet<_> =
            context.retired.iter().map(|var| var.neg()).collect();
        self.units.retain(|unit| {
            let keep = !retired.contains(&unit.lit);
            if C::CAPTURE_ROOTS && !keep {
                self.certificate.record_storage_mutation();
            }
            keep
        });
        for var in context.retired.drain(..) {
            #[cfg(test)]
            super::observe::attribution_visit("selectors_retired", 1);
            #[cfg(test)]
            {
                context.retirement_work += 1;
            }
            if self.value(var.neg()) != LBool::True {
                if !self.add_clause_with_artifact(&[var.neg()], ArtifactId::LOCAL)? {
                    return Err(ArtifactError::InvalidRetainedContext);
                }
            } else {
                if C::CAPTURE_ROOTS {
                    self.certificate.record_storage_mutation();
                }
                self.units.push(super::UnitClause {
                    lit: var.neg(),
                    kind: super::clause::Kind::Original,
                    artifact: ArtifactId::LOCAL,
                });
            }
            if self.value(var.neg()) != LBool::True || self.level(var.neg()) != 0 {
                return Err(ArtifactError::InvalidRetainedContext);
            }
            self.reasons[var.index()] = super::Reason::unit(ArtifactId::LOCAL);
            if C::CAPTURE_ROOTS {
                self.certificate.record_storage_mutation();
            }
            context.retired_selectors.insert(var);
            if context.root_justifications.remove(&var.neg()).is_some() {
                #[cfg(any(test, feature = "certify", feature = "proofs"))]
                if C::CAPTURE_ROOTS {
                    self.certificate.root_source_retired(var.neg());
                }
            }
        }
        context.live.clear();
        context.assumptions.clear();
        let mut lineage = Vec::with_capacity(snapshot.scope().depth + 1);
        let mut identity = Some(snapshot.scope());
        while let Some(scope) = identity {
            lineage.push(scope);
            identity = scope.parent.as_ref();
        }
        for identity in lineage.into_iter().rev() {
            if !identity.is_live() {
                return Err(ArtifactError::InvalidRetainedContext);
            }
            let var = *context.scopes.entry(identity.id).or_insert_with(|| {
                let var = self.new_var();
                self.freeze_var(var);
                var
            });
            if self.value(var.neg()) == LBool::True {
                return Err(ArtifactError::InvalidRetainedContext);
            }
            context
                .live
                .push((ScopeToken::from_identity(identity.clone()), var));
            context.assumptions.push(var.pos());
        }
        let query = self.new_var();
        self.freeze_var(query);
        context.query = Some((transaction.capture.clone(), query));
        context.query_ordinal = transaction.ordinal;
        context.assumptions.push(query.pos());
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            // Scope rows retire with their scopes, so per-view cost follows the
            // live depth, not every scope id ever transitioned.
            let live_ids: crate::engine::hash::FxHashSet<u64> = context
                .live
                .iter()
                .map(|(scope, _)| scope.scope_id())
                .collect();
            context.scopes.retain(|id, _| live_ids.contains(id));
        }
        Ok(())
    }

    fn guards_for_metadata(
        &self,
        snapshot: &QuerySnapshot,
        metadata: &ArtifactMeta,
    ) -> Result<Vec<Lit>, ArtifactError> {
        let context = self
            .retained
            .as_ref()
            .ok_or(ArtifactError::InvalidRetainedContext)?;
        if !context
            .query
            .as_ref()
            .is_some_and(|(capture, _)| capture.same_capture(snapshot))
        {
            return Err(ArtifactError::InvalidRetainedContext);
        }
        metadata.validate_for(snapshot)?;
        match metadata.validity() {
            ValidityContext::Local => Ok(Vec::new()),
            ValidityContext::Scoped(scope) => {
                let var = context
                    .live
                    .iter()
                    .find(|(live, _)| live == scope)
                    .map(|(_, var)| *var)
                    .ok_or(ArtifactError::InvalidRetainedContext)?;
                Ok(vec![var.neg()])
            }
            ValidityContext::SingleQuery(_) => {
                Ok(context.assumptions.iter().map(|lit| !*lit).collect())
            }
        }
    }

    #[allow(
        dead_code,
        reason = "Retained for a planned consumer; currently unused code is intentional."
    )]
    pub(crate) fn admit_guarded_artifact(
        &mut self,
        snapshot: &QuerySnapshot,
        metadata: ArtifactMeta,
    ) -> Result<ArtifactId, ArtifactError> {
        let result = (|| {
            let guards = PhysicalGuards::new(self.guards_for_metadata(snapshot, &metadata)?)?;
            self.admit_artifact(snapshot, metadata.with_guards(guards))
        })();
        result.map_err(|error| self.artifacts.quarantine(error))
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn admit_guarded_producer_artifact(
        &mut self,
        snapshot: &QuerySnapshot,
        metadata: ArtifactMeta,
    ) -> Result<ArtifactId, ArtifactError> {
        let result = (|| {
            let guards = PhysicalGuards::new(self.guards_for_metadata(snapshot, &metadata)?)?;
            let metadata = metadata.with_guards(guards);
            self.check_guarded_metadata(snapshot, &metadata)?;
            self.artifacts.admit_distinct_leaf(metadata, snapshot)
        })();
        result.map_err(|error| self.artifacts.quarantine(error))
    }

    pub(super) fn check_guarded_metadata(
        &self,
        snapshot: &QuerySnapshot,
        metadata: &ArtifactMeta,
    ) -> Result<(), ArtifactError> {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            let stored = metadata.guards();
            for guard in self.guards_for_metadata(snapshot, metadata)? {
                if stored.binary_search(&guard).is_err() {
                    return Err(ArtifactError::InvalidPhysicalGuard);
                }
            }
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            for guard in self.guards_for_metadata(snapshot, metadata)? {
                if !metadata.guards().contains(&guard) {
                    return Err(ArtifactError::InvalidPhysicalGuard);
                }
            }
        }
        for guard in metadata.guards() {
            if guard.var().0 >= self.num_vars() || !self.is_frozen(guard.var()) {
                return Err(ArtifactError::InvalidPhysicalGuard);
            }
        }
        Ok(())
    }

    pub(crate) fn validate_retained_guards(&self) -> Result<(), ArtifactError> {
        if self.retained.is_none() {
            return Ok(());
        }
        self.validate_retained_guards_controlled::<false, ArtifactError, _>(&mut || Ok(()), None)
    }

    pub(super) fn validate_retained_guards_controlled<
        const INSPECT_BINDINGS: bool,
        E: From<ArtifactError>,
        P: FnMut() -> Result<(), E> + ?Sized,
    >(
        &self,
        poll: &mut P,
        selectors: Option<&crate::engine::hash::FxHashSet<Var>>,
    ) -> Result<(), E> {
        let check = |lits: &[Lit], artifact, poll: &mut P| -> Result<(), E> {
            poll()?;
            if INSPECT_BINDINGS {
                for &lit in lits {
                    poll()?;
                    if lit.var().0 >= self.num_vars() {
                        return Err(ArtifactError::InvalidRetainedContext.into());
                    }
                    if !lit.is_negated()
                        && selectors.is_some_and(|selectors| selectors.contains(&lit.var()))
                    {
                        return Err(ArtifactError::InvalidPhysicalGuard.into());
                    }
                }
            }
            for &guard in self.artifacts.guards(artifact)? {
                poll()?;
                if !INSPECT_BINDINGS && !self.is_frozen(guard.var()) {
                    return Err(ArtifactError::InvalidPhysicalGuard.into());
                }
                let found = if INSPECT_BINDINGS {
                    let mut found = false;
                    for &lit in lits {
                        poll()?;
                        found |= lit == guard;
                    }
                    found
                } else {
                    lits.contains(&guard)
                };
                if !found {
                    return Err(ArtifactError::InvalidPhysicalGuard.into());
                }
            }
            Ok(())
        };
        for list in [&self.originals, &self.learnts, &self.explanations] {
            for &c in list {
                poll()?;
                if INSPECT_BINDINGS {
                    if let Some((lits, artifact)) = self.checked_live_clause(c)? {
                        check(lits, artifact, poll)?;
                    }
                } else if !self.arena.is_deleted(c) {
                    check(self.arena.lits(c), self.arena.artifact(c), poll)?;
                }
            }
        }
        for (index, edges) in self.bins.iter().enumerate() {
            poll()?;
            for edge in edges.iter() {
                check(&[Lit(index as u32), edge.other], edge.artifact, poll)?;
            }
        }
        for unit in &self.units {
            check(&[unit.lit], unit.artifact, poll)?;
        }
        for &lit in &self.trail {
            poll()?;
            let reason = self.reasons[lit.var().index()];
            if matches!(reason.kind(), ReasonKind::Unit) {
                check(&[lit], reason.artifact(), poll)?;
            }
        }
        poll()?;
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn remove_encoding_clauses_for_test(&mut self, variable: Option<Var>) {
        self.backtrack(0);
        let selected =
            |lits: &[Lit]| variable.is_none_or(|var| lits.iter().any(|lit| lit.var() == var));
        for edges in &mut self.bins {
            let mut kept = super::propagate::BinaryEdges::default();
            for edge in edges.iter() {
                if variable.is_some_and(|var| edge.other.var() != var) {
                    kept.push(edge);
                }
            }
            *edges = kept;
        }
        if let Some(var) = variable {
            self.bins[var.pos().index()] = super::propagate::BinaryEdges::default();
            self.bins[var.neg().index()] = super::propagate::BinaryEdges::default();
        }
        for list in [&self.originals, &self.learnts, &self.explanations] {
            for &clause in list {
                if !self.arena.is_deleted(clause) && selected(self.arena.lits(clause)) {
                    self.arena.delete(clause);
                }
            }
        }
    }

    pub(crate) fn admit_encoding_artifact(
        &mut self,
        snapshot: &QuerySnapshot,
        metadata: ArtifactMeta,
    ) -> Result<ArtifactId, ArtifactError> {
        if self.retained.is_some() {
            self.admit_guarded_artifact(snapshot, metadata)
        } else {
            self.admit_artifact(snapshot, metadata)
        }
    }

    pub(crate) fn compose_encoding_roots(
        &mut self,
        snapshot: &QuerySnapshot,
        roots: &[ArtifactId],
        control: &CheckControl,
    ) -> Result<ArtifactId, ArtifactInspectionError> {
        self.artifacts
            .inspect_roots(snapshot, roots.iter().copied(), &mut || control.poll())?;
        let mut root = ArtifactId::LOCAL;
        for &next in roots {
            control.poll()?;
            root = self.artifacts.compose(root, next)?;
        }
        Ok(root)
    }

    pub(crate) fn encoding_clause_coverage(
        &self,
        snapshot: &QuerySnapshot,
        lits: &[Lit],
        artifact: ArtifactId,
        control: &CheckControl,
    ) -> Result<Option<Vec<ArtifactId>>, ArtifactInspectionError> {
        control.poll()?;
        self.artifacts
            .inspect_roots(snapshot, [artifact], &mut || control.poll())?;
        if self.retained.is_some() {
            self.check_guarded_metadata(snapshot, &self.artifacts.metadata(artifact)?)?;
        }
        let mut expected = lits.to_vec();
        expected.extend_from_slice(self.artifacts.guards(artifact)?);
        expected.sort_unstable();
        expected.dedup();
        for &lit in &expected {
            control.poll()?;
            if lit.var().0 >= self.num_vars() || !self.is_frozen(lit.var()) {
                return Err(ArtifactError::InvalidRetainedContext.into());
            }
        }
        if expected.windows(2).any(|pair| pair[0] == !pair[1]) {
            return Ok(Some(vec![artifact]));
        }
        let usable = |id: ArtifactId| -> Result<bool, ArtifactInspectionError> {
            control.poll()?;
            if id.is_local() {
                return Ok(true);
            }
            let metadata = self.artifacts.metadata(id)?;
            match metadata.validate_for(snapshot) {
                Err(
                    ArtifactError::IncompatibleScopedContexts
                    | ArtifactError::IncompatibleSingleQueryContexts
                    | ArtifactError::RetiredSupport(_),
                ) => return Ok(false),
                Err(error) => return Err(error.into()),
                Ok(()) => {}
            }
            for &guard in metadata.guards() {
                control.poll()?;
                if !self
                    .retained
                    .as_ref()
                    .is_some_and(|context| context.assumptions.contains(&!guard))
                {
                    return Ok(false);
                }
            }
            if self.retained.is_some() {
                self.check_guarded_metadata(snapshot, &metadata)?;
            }
            self.artifacts
                .inspect_roots(snapshot, [id], &mut || control.poll())?;
            Ok(true)
        };
        for &lit in &expected {
            control.poll()?;
            if self.level(lit) == 0 && self.value(lit) == LBool::True {
                let reason = self.reasons[lit.var().index()].artifact();
                if usable(reason)? {
                    return Ok(Some(vec![artifact, reason]));
                }
            }
        }
        let covers = |clause: &[Lit], id| -> Result<bool, ArtifactInspectionError> {
            control.poll()?;
            if clause.is_empty() || !clause.iter().all(|lit| expected.contains(lit)) {
                return Ok(false);
            }
            if !self
                .artifacts
                .guards(id)?
                .iter()
                .all(|guard| clause.contains(guard))
            {
                return Err(ArtifactError::InvalidPhysicalGuard.into());
            }
            usable(id)
        };
        for unit in &self.units {
            if covers(&[unit.lit], unit.artifact)? {
                return Ok(Some(vec![artifact, unit.artifact]));
            }
        }
        for (index, edges) in self.bins.iter().enumerate() {
            control.poll()?;
            for edge in edges.iter() {
                if covers(&[Lit(index as u32), edge.other], edge.artifact)? {
                    return Ok(Some(vec![artifact, edge.artifact]));
                }
            }
        }
        for list in [&self.originals, &self.learnts, &self.explanations] {
            for &clause in list {
                control.poll()?;
                if let Some((lits, id)) = self.checked_live_clause(clause)? {
                    if covers(lits, id)? {
                        return Ok(Some(vec![artifact, id]));
                    }
                }
            }
        }
        Ok(None)
    }

    pub(super) fn preserve_guards(
        &self,
        clause: &mut Vec<Lit>,
        artifact: ArtifactId,
    ) -> Result<(), ArtifactError> {
        if self.retained.is_some() {
            for &guard in self.artifacts.guards(artifact)? {
                if !self.is_frozen(guard.var()) {
                    return Err(ArtifactError::InvalidPhysicalGuard);
                }
                if !clause.contains(&guard) {
                    clause.push(guard);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
impl InspectedRawEmission {
    pub(crate) fn replace_ancestry_for_test(&mut self, ancestry: ArtifactAncestry) {
        self.ancestry = ancestry;
    }
}

#[cfg(any(test, feature = "certify"))]
impl InspectedRawEmission {
    pub(crate) fn ancestry(&self) -> &ArtifactAncestry {
        &self.ancestry
    }
}

#[cfg(test)]
mod selector_view_tests {
    include!("retained_selector_view_tests.rs");
}

#[cfg(test)]
mod root_selector_tests {
    include!("retained/root_selector_tests.rs");
}

#[cfg(test)]
thread_local! {
    static GENERIC_PREFLIGHT_WALKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(in crate::engine) fn generic_preflight_walks_for_test() -> u64 {
    GENERIC_PREFLIGHT_WALKS.with(std::cell::Cell::get)
}

impl RetainedContext {
    pub(super) fn is_quality_selector(&self, variable: Var) -> bool {
        self.assumptions.iter().any(|lit| lit.var() == variable)
            || self.retired_selectors.contains(&variable)
    }
}

#[cfg(test)]
mod quality_role_tests {
    use super::*;
    use crate::engine::theory::NoTheory;
    use crate::query::CheckLimits;
    use crate::session::Session;

    #[test]
    fn retained_quality_selector_membership_tracks_roles_instead_of_frozen_state() {
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut solver = Solver::new(NoTheory);
        solver
            .initialize_empty_retained_for_test(&snapshot)
            .unwrap();
        let retired = solver.new_var();
        let semantic = solver.new_var();
        solver.freeze_var(semantic);
        let context = solver.retained.as_mut().unwrap();
        context.retired_selectors.insert(retired);
        assert!(context.is_quality_selector(retired));
        for &activation in &context.assumptions {
            assert!(context.is_quality_selector(activation.var()));
        }
        assert!(!context.is_quality_selector(semantic));
    }
}
