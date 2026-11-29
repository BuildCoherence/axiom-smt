use super::certificate::ConsumptionSink;
use super::{Reason, ReasonKind, Solver};
use crate::engine::artifact::{ArtifactError, ArtifactId, ArtifactMeta};
use crate::engine::lit::{Lit, Var};
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx};
use std::cell::{Cell, RefCell};

#[derive(Clone, Debug)]
pub(crate) enum Event {
    Assigned(Lit, ArtifactId, Option<u32>),
    Consumed(ArtifactId),
    Learned(ArtifactId, Vec<Lit>),
    Explained(Lit, ArtifactId, Vec<Lit>, bool),
    Normalized(ArtifactId, ArtifactId, Vec<Lit>, Vec<Lit>),
    AnalysisStarted(ArtifactId, Vec<Lit>),
    ReasonConsumed(Lit, PhysicalReason),
    AnalysisFinished(ArtifactId, Vec<Lit>),
    ExplanationStored(Lit, PhysicalReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PhysicalReason {
    pub(crate) artifact: ArtifactId,
    pub(crate) lits: Vec<Lit>,
    pub(crate) location: (&'static str, usize),
    pub(crate) occurrences: Vec<(usize, usize)>,
}

#[allow(private_bounds)]
pub(super) fn physical_reason<T: Theory, C: ConsumptionSink>(
    solver: &Solver<T, C>,
    lit: Lit,
    reason: Reason,
) -> PhysicalReason {
    let artifact = reason.artifact();
    match reason.kind() {
        ReasonKind::Clause(c) => {
            assert!(!solver.arena.is_deleted(c));
            assert_eq!(solver.arena.artifact(c), artifact);
            let kind = if solver.learnts.contains(&c) {
                "learned"
            } else if solver.explanations.contains(&c) {
                "explanation"
            } else {
                assert!(solver.originals.contains(&c));
                "original"
            };
            let occurrences = solver
                .watches
                .iter()
                .enumerate()
                .flat_map(|(i, list)| {
                    list.iter()
                        .enumerate()
                        .filter_map(move |(j, watch)| (watch.cref == c).then_some((i, j)))
                })
                .collect();
            PhysicalReason {
                artifact,
                lits: solver.arena.lits(c).to_vec(),
                location: (kind, c as usize),
                occurrences,
            }
        }
        ReasonKind::Binary(other) => {
            let occurrences = [lit, other]
                .into_iter()
                .flat_map(|a| {
                    solver.bins[a.index()]
                        .iter()
                        .enumerate()
                        .filter_map(move |(j, edge)| {
                            (edge.artifact == artifact
                                && edge.other == if a == lit { other } else { lit })
                            .then_some((a.index(), j))
                        })
                })
                .collect();
            PhysicalReason {
                artifact,
                lits: vec![lit, other],
                location: ("binary", lit.index()),
                occurrences,
            }
        }
        _ => panic!("physical explanation must be a stored clause: {reason:?}"),
    }
}

thread_local! {
    static UNCACHED: Cell<bool> = const { Cell::new(false) };
    static REPEATED: Cell<bool> = const { Cell::new(false) };
    static EVENTS: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

pub(super) fn is_attached() -> bool {
    EVENTS.with(|events| events.borrow().is_some())
}

pub(crate) fn record(event: impl FnOnce() -> Event) {
    EVENTS.with(|events| {
        if let Some(events) = events.borrow_mut().as_mut() {
            events.push(event());
        }
    });
}

/// Theory conflicts and explanations counted by the branch that stores their clause.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct TheoryBranches {
    /// Conflicts at level 0 or longer than `CACHE_THEORY_CLAUSE`, analyzed without a learned clause.
    pub(crate) long_conflicts: usize,
    /// Short conflicts with two literals on the conflict level, swapped to the watches and learned.
    pub(crate) swapped_conflicts: usize,
    /// Short conflicts with one literal on the conflict level.
    pub(crate) other_conflicts: usize,
    /// Explanations stored as watched learned clauses.
    pub(crate) cached_explanations: usize,
    /// Explanations stored as unwatched reasons.
    pub(crate) uncached_explanations: usize,
}

thread_local! {
    static THEORY_BRANCHES: Cell<TheoryBranches> = const {
        Cell::new(TheoryBranches {
            long_conflicts: 0,
            swapped_conflicts: 0,
            other_conflicts: 0,
            cached_explanations: 0,
            uncached_explanations: 0,
        })
    };
}

pub(super) fn theory_branch(branch: fn(&mut TheoryBranches) -> &mut usize) {
    THEORY_BRANCHES.with(|cell| {
        let mut branches = cell.get();
        *branch(&mut branches) += 1;
        cell.set(branches);
    });
}

/// Returns this thread's branch counts since the last call and resets them.
pub(crate) fn take_theory_branches_for_test() -> TheoryBranches {
    THEORY_BRANCHES.with(Cell::take)
}

/// Repeated theory clause checks by outcome, and `explain_var` calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RepeatedChecks {
    /// Calls of `explain_var`.
    pub(crate) explained: usize,
    /// Submissions left out because the check before them accepted the same literals.
    pub(crate) skipped: usize,
    /// Second checks kept because selector guards were added or duplicates removed.
    pub(crate) kept: usize,
}

thread_local! {
    static REPEATED_CHECKS: Cell<RepeatedChecks> = const {
        Cell::new(RepeatedChecks {
            explained: 0,
            skipped: 0,
            kept: 0,
        })
    };
    static ACCEPTED_THEORY_CLAUSE: RefCell<Option<Vec<Lit>>> = const { RefCell::new(None) };
}

fn repeated_check(count: fn(&mut RepeatedChecks) -> &mut usize) {
    REPEATED_CHECKS.with(|cell| {
        let mut checks = cell.get();
        *count(&mut checks) += 1;
        cell.set(checks);
    });
}

pub(super) fn explained_var() {
    repeated_check(|checks| &mut checks.explained);
}

/// Notes the literals, in submission order, of the theory clause a check has just accepted.
pub(super) fn theory_clause_accepted(clause: &[Lit]) {
    ACCEPTED_THEORY_CLAUSE.with(|accepted| *accepted.borrow_mut() = Some(clause.to_vec()));
}

/// Counts a theory clause check left out as a repeat. Under a checking sink, the check before it
/// must have accepted the same literals, sorted with duplicates kept, as retained capture matches
/// a stored body to its pending submissions. `last` consumes that acceptance, so no later repeat
/// can lean on it.
pub(super) fn repeated_theory_check_skipped<C: ConsumptionSink>(clause: &[Lit], last: bool) {
    if C::CHECK_TRANSIENT {
        let accepted = ACCEPTED_THEORY_CLAUSE.with(|accepted| {
            let mut accepted = accepted.borrow_mut();
            if last {
                accepted.take()
            } else {
                accepted.clone()
            }
        });
        let mut accepted = accepted.expect("a check accepted the repeated theory clause");
        let mut repeated = clause.to_vec();
        accepted.sort_unstable();
        repeated.sort_unstable();
        assert_eq!(
            repeated, accepted,
            "a skipped theory clause check has other literals than the accepted one"
        );
    }
    repeated_check(|checks| &mut checks.skipped);
}

pub(super) fn repeated_theory_check_kept() {
    repeated_check(|checks| &mut checks.kept);
}

/// Returns this thread's repeated check counts since the last call and resets them.
pub(crate) fn take_repeated_checks_for_test() -> RepeatedChecks {
    REPEATED_CHECKS.with(Cell::take)
}

pub(crate) fn explanation_cache_limit_for_test() -> usize {
    super::analyze::CACHE_THEORY_CLAUSE
}

pub(crate) fn explanation_cache(requested: bool) -> bool {
    requested && !UNCACHED.with(Cell::get)
}

/// Whether an observation keeps every second theory clause check, unchanged literals included.
pub(super) fn keeps_repeated_checks() -> bool {
    REPEATED.with(Cell::get)
}

#[derive(Clone, Debug)]
pub(crate) struct ReductionDeletion {
    pub(crate) lane: &'static str,
    pub(crate) artifact: ArtifactId,
    pub(crate) clause: Vec<Lit>,
}

thread_local! {
    static REDUCTION_DELETIONS: RefCell<Option<Vec<ReductionDeletion>>> = const { RefCell::new(None) };
}

pub(super) fn reduction_deletion(lane: &'static str, artifact: ArtifactId, clause: &[Lit]) {
    REDUCTION_DELETIONS.with(|deletions| {
        if let Some(deletions) = deletions.borrow_mut().as_mut() {
            deletions.push(ReductionDeletion {
                lane,
                artifact,
                clause: clause.to_vec(),
            });
        }
    });
}

pub(crate) struct ReductionProbe;

impl ReductionProbe {
    pub(crate) fn start() -> Self {
        REDUCTION_DELETIONS.with(|deletions| {
            assert!(deletions.borrow().is_none());
            *deletions.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub(crate) fn take(&self) -> Vec<ReductionDeletion> {
        REDUCTION_DELETIONS
            .with(|deletions| std::mem::take(deletions.borrow_mut().as_mut().unwrap()))
    }
}

impl Drop for ReductionProbe {
    fn drop(&mut self) {
        REDUCTION_DELETIONS.with(|deletions| *deletions.borrow_mut() = None);
    }
}

pub(crate) fn without_observation<R>(f: impl FnOnce() -> R) -> R {
    struct Restore(Option<Vec<Event>>, Option<Attribution>);
    impl Drop for Restore {
        fn drop(&mut self) {
            EVENTS.with(|events| *events.borrow_mut() = self.0.take());
            ATTRIBUTION.with(|value| *value.borrow_mut() = self.1.take());
        }
    }
    let _restore = Restore(
        EVENTS.with(|events| events.borrow_mut().take()),
        ATTRIBUTION.with(|value| value.borrow_mut().take()),
    );
    f()
}

thread_local! {
    static REPLAY_MUTATIONS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

pub(super) fn replay_mutation(store: bool) {
    REPLAY_MUTATIONS.with(|counts| {
        let (insertions, hooks) = counts.get();
        counts.set((insertions + usize::from(!store), hooks + usize::from(store)));
    });
}

pub(crate) fn replay_mutations_for_test() -> (usize, usize) {
    REPLAY_MUTATIONS.with(Cell::get)
}

pub(crate) fn reset_replay_mutations_for_test() {
    REPLAY_MUTATIONS.with(|counts| counts.set((0, 0)));
}

pub(crate) struct Observation;

impl Observation {
    pub(crate) fn start() -> Self {
        EVENTS.with(|events| {
            assert!(events.borrow().is_none());
            *events.borrow_mut() = Some(Vec::new());
        });
        Self
    }

    pub(crate) fn uncached(&self) {
        UNCACHED.with(|cache| cache.set(true));
    }

    /// Keeps the second check of every theory conflict and explanation, as before repeat removal,
    /// so a stored clause links both submissions of its literals: a fixture for origins with
    /// several links, which search no longer produces on its own.
    pub(crate) fn keep_repeated_checks(&self) {
        REPEATED.with(|repeated| repeated.set(true));
    }

    pub(crate) fn take(&self) -> Vec<Event> {
        EVENTS.with(|events| std::mem::take(events.borrow_mut().as_mut().unwrap()))
    }
}

impl Drop for Observation {
    fn drop(&mut self) {
        EVENTS.with(|events| *events.borrow_mut() = None);
        UNCACHED.with(|cache| cache.set(false));
        REPEATED.with(|repeated| repeated.set(false));
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Consumer {
    pub(crate) artifact: ArtifactId,
    pub(crate) lits: Vec<Lit>,
    pub(crate) location: (&'static str, usize, usize),
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn duplicate_transient_store_for_test(
        &mut self,
        body: &[Lit],
        artifact: ArtifactId,
    ) {
        self.backtrack(0);
        self.add_learnt_clause(body, 9, artifact);
    }
    pub(crate) fn delete_one_matching_long_for_test(&mut self, body: &[Lit]) -> bool {
        let mut expected = body.to_vec();
        expected.sort();
        let c = self
            .learnts
            .iter()
            .copied()
            .find(|&c| {
                if self.arena.is_deleted(c) || self.is_locked(c) {
                    return false;
                }
                let mut raw = self.arena.lits(c).to_vec();
                raw.sort();
                raw == expected
            })
            .unwrap();
        self.delete_clause(c);
        true
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn admit_redundant_clause_for_test(&mut self, body: &[Lit]) -> Result<(), C::Error> {
        self.admit_redundant_with_artifact_for_test(body, ArtifactId::LOCAL)
    }

    pub(crate) fn admit_redundant_with_artifact_for_test(
        &mut self,
        body: &[Lit],
        artifact: ArtifactId,
    ) -> Result<(), C::Error> {
        assert_eq!(self.decision_level(), 0);
        super::certificate::check_transient(
            &mut self.certificate,
            crate::certify::TransientSite::LearnedClause,
            body.iter().copied(),
            || crate::certify::TransientPayload::TrustedLearnedClause,
        )?;
        if let [literal] = body {
            self.record_unit(
                *literal,
                super::clause::Kind::Learnt,
                artifact,
                Default::default(),
            );
            assert!(self.value(*literal).is_undef());
            self.assign(*literal, Reason::unit(artifact));
        } else {
            self.add_learnt_clause(body, body.len() as u32, artifact);
        }
        self.capture_stored_transient(body, artifact)
    }

    pub(crate) fn propagate_redundant_roots_for_test(&mut self) {
        assert!(self.propagate().is_none());
    }

    pub(crate) fn reduce_all_unlocked_for_test(&mut self) {
        DELETE_ALL_UNPROTECTED.with(|flag| flag.set(true));
        for _ in 0..4 {
            self.reduce();
        }
        DELETE_ALL_UNPROTECTED.with(|flag| flag.set(false));
    }

    pub(crate) fn age_long_learned_clauses_for_test(&mut self) {
        for &clause in &self.learnts {
            if self.arena.size(clause) > 2 {
                self.arena.set_glue(clause, super::analyze::TIER2_GLUE + 1);
            }
        }
    }
    pub(crate) fn deleted_originals_for_test(&self) -> usize {
        self.originals
            .iter()
            .filter(|&&c| self.arena.is_deleted(c))
            .count()
    }

    pub(crate) fn captured_ancestry_for_test(
        &self,
        id: ArtifactId,
    ) -> crate::engine::artifact::ArtifactAncestry {
        self.artifacts.capture_ancestry(id).unwrap()
    }

    pub(crate) fn support_cache_weak_for_test(
        &mut self,
        snapshot: &crate::query::QuerySnapshot,
    ) -> Option<std::sync::Weak<Vec<crate::session::AssertionId>>> {
        self.validate_artifacts(snapshot).unwrap();
        self.artifacts.support_cache_weak_for_test()
    }

    pub(crate) fn released_payloads_for_test(
        &self,
        snapshot: &crate::query::QuerySnapshot,
    ) -> [usize; 8] {
        let context = self.retained.as_ref().unwrap();
        context.assert_released_capture_for_test(snapshot);
        let [headers, live, contexts, leaves] = self.artifacts.released_payloads_for_test(snapshot);
        [
            headers,
            live,
            contexts,
            leaves,
            context.selectors_for_test().len(),
            self.units.len(),
            context.retirement_work,
            self.trail.len(),
        ]
    }

    pub(crate) fn consumers_for_test(&self) -> Vec<Consumer> {
        let mut consumers = Vec::new();
        for (i, unit) in self.units.iter().enumerate() {
            consumers.push(Consumer {
                artifact: unit.artifact,
                lits: vec![unit.lit],
                location: ("unit", i, 0),
            });
        }
        for (i, edges) in self.bins.iter().enumerate() {
            for (j, edge) in edges.iter().enumerate() {
                consumers.push(Consumer {
                    artifact: edge.artifact,
                    lits: vec![Lit(i as u32), edge.other],
                    location: ("binary", i, j),
                });
            }
        }
        for (kind, list) in [
            ("original", &self.originals),
            ("learned", &self.learnts),
            ("explanation", &self.explanations),
        ] {
            for &c in list {
                if !self.arena.is_deleted(c) {
                    consumers.push(Consumer {
                        artifact: self.arena.artifact(c),
                        lits: self.arena.lits(c).to_vec(),
                        location: (kind, c as usize, 0),
                    });
                }
            }
        }
        for &lit in &self.trail {
            let reason = self.reasons[lit.var().index()];
            if let ReasonKind::Clause(c) = reason.kind() {
                assert!(!self.arena.is_deleted(c));
                assert_eq!(self.arena.artifact(c), reason.artifact());
            }
            consumers.push(Consumer {
                artifact: reason.artifact(),
                lits: vec![lit],
                location: ("reason", lit.var().index(), 0),
            });
        }
        for (i, list) in self.watches.iter().enumerate() {
            for (j, watch) in list.iter().enumerate() {
                assert!(!self.arena.is_deleted(watch.cref));
                assert!(self.arena.lits(watch.cref).contains(&watch.blocker));
                consumers.push(Consumer {
                    artifact: self.arena.artifact(watch.cref),
                    lits: self.arena.lits(watch.cref).to_vec(),
                    location: ("watch", i, j),
                });
            }
        }
        consumers
    }

    pub(crate) fn deleted_clauses_for_test(&self) -> (usize, usize, usize) {
        (
            self.originals
                .iter()
                .filter(|&&c| self.arena.is_deleted(c))
                .count(),
            self.learnts
                .iter()
                .filter(|&&c| self.arena.is_deleted(c))
                .count(),
            self.explanations
                .iter()
                .filter(|&&c| self.arena.is_deleted(c))
                .count(),
        )
    }

    pub(crate) fn root_reason_kinds_for_test(&self) -> Vec<(&'static str, Lit)> {
        self.trail
            .iter()
            .filter(|lit| self.level(**lit) == 0)
            .map(|&lit| {
                let kind = match self.reasons[lit.var().index()].kind() {
                    ReasonKind::Decision => "decision",
                    ReasonKind::Unit => "unit",
                    ReasonKind::Theory => "theory",
                    ReasonKind::Binary(_) => "binary",
                    ReasonKind::Clause(_) => "clause",
                };
                (kind, lit)
            })
            .collect()
    }

    pub(crate) fn trail_dump_for_test(&self) -> Vec<(Lit, u32, &'static str)> {
        self.trail
            .iter()
            .map(|&lit| {
                let kind = match self.reasons[lit.var().index()].kind() {
                    ReasonKind::Decision => "decision",
                    ReasonKind::Unit => "unit",
                    ReasonKind::Theory => "theory",
                    ReasonKind::Binary(_) => "binary",
                    ReasonKind::Clause(_) => "clause",
                };
                (lit, self.level(lit), kind)
            })
            .collect()
    }

    pub(crate) fn conflict_scratch_for_test(&self) -> &[Lit] {
        &self.conflict_lits
    }

    pub(crate) fn expected_guards_for_test(&self, id: ArtifactId) -> Vec<Lit> {
        use crate::engine::artifact::ValidityContext;
        let context = self.retained.as_ref().expect("retained selector authority");
        let mut expected = Vec::new();
        for ancestor in self.artifacts.represented_ancestry(id) {
            if ancestor.is_local() {
                continue;
            }
            let metadata = self.artifacts.metadata(ancestor).unwrap();
            match metadata.validity() {
                ValidityContext::Local => {}
                ValidityContext::Scoped(scope) => {
                    expected.push(context.scopes[&scope.scope_id()].neg());
                }
                ValidityContext::SingleQuery(_) => {
                    expected.extend(context.assumptions.iter().map(|lit| !*lit));
                }
            }
        }
        expected.sort_unstable();
        expected.dedup();
        expected
    }

    pub(crate) fn assert_guards_for_test(&self, id: ArtifactId, clause: &[Lit]) {
        let expected = self.expected_guards_for_test(id);
        let metadata = self.artifacts.metadata(id).unwrap();
        assert_eq!(
            metadata.guards(),
            expected,
            "metadata selector union: {id:?}"
        );
        let selectors = self.retained.as_ref().unwrap().selectors_for_test();
        let mut actual: Vec<_> = clause
            .iter()
            .copied()
            .filter(|lit| selectors.contains(&lit.var()))
            .collect();
        actual.sort_unstable();
        actual.dedup();
        assert_eq!(actual, expected, "physical selector union: {id:?}");
    }

    pub(crate) fn assert_barrier_for_test(&self, expired: &[ArtifactId]) {
        let mut offset = 0;
        while offset < self.arena.data.len() {
            let clause = u32::try_from(offset).unwrap();
            let end = offset
                .checked_add(super::clause::HEADER + self.arena.size(clause))
                .unwrap();
            assert!(end <= self.arena.data.len());
            if !self.arena.is_deleted(clause) {
                let artifact = self.arena.artifact(clause);
                assert!(
                    !expired.contains(&artifact),
                    "expired undeleted arena allocation: {clause} {artifact:?}"
                );
            }
            offset = end;
        }
        assert_eq!(offset, self.arena.data.len());
        let consumers = self.consumers_for_test();
        for consumer in &consumers {
            assert!(
                !expired.contains(&consumer.artifact),
                "expired barrier consumer: {consumer:?}"
            );
        }
        for (index, reason) in self.reasons.iter().enumerate() {
            assert!(
                !expired.contains(&reason.artifact()),
                "expired reason slot {index}: {reason:?}"
            );
        }
        for (lit, artifact, source) in self
            .retained
            .as_ref()
            .unwrap()
            .root_justifications_for_test()
        {
            assert!(
                !expired.contains(&artifact),
                "expired retained root authority: {lit:?}"
            );
            assert_eq!(artifact, self.reasons[lit.var().index()].artifact());
            assert!(self.value(lit).is_true());
            assert_eq!(self.level(lit), 0);
            let position = self
                .trail
                .iter()
                .position(|&assigned| assigned == lit)
                .unwrap();
            assert_eq!(source.iter().filter(|&&other| other == lit).count(), 1);
            for &other in source.iter().filter(|&&other| other != lit) {
                assert!(self.trail[..position].contains(&!other));
                assert_eq!(self.level(other), 0);
            }
            if !artifact.is_local() {
                self.assert_guards_for_test(artifact, &source);
                assert!(!self
                    .artifacts
                    .represented_ancestry(artifact)
                    .iter()
                    .any(|id| expired.contains(id)));
            }
        }
        for &lit in &self.pending_theory {
            assert_eq!(self.level(lit), 0);
            assert!(self.value(lit).is_true());
            assert!(!expired.contains(&self.reasons[lit.var().index()].artifact()));
        }
        assert!(self.requests.is_empty(), "unconsumed callback requests");
        assert!(self.requests.conflict.is_empty());
        assert!(self.requests.lemmas().next().is_none());
        assert!(self.conflict_lits.is_empty());
        assert!(self.explain_buf.is_empty());
        assert!(self.learnt.is_empty());
        assert!(self.analyzed.is_empty());
        assert!(self.minimized.is_empty());
        assert!(self.minimize_stack.is_empty());
        assert!(self.seen.iter().all(|mark| *mark == 0));
        assert!(self.clause_buf.len() <= 1);
        for &lit in &self.clause_buf {
            assert!(lit.is_negated());
            assert!(self
                .retained
                .as_ref()
                .unwrap()
                .is_retired_selector_for_test(lit.var()));
            assert!(self.value(lit).is_true());
            assert_eq!(self.level(lit), 0);
            assert!(self.reasons[lit.var().index()].artifact().is_local());
            assert!(matches!(
                self.reasons[lit.var().index()].kind(),
                ReasonKind::Unit
            ));
            assert!(self.trail.contains(&lit));
        }
        assert!(self.lemma_buf.is_empty());
        assert!(self.reduce_buf.is_empty());
        assert!(self.theory_lits.is_empty());
        assert!(self.model.is_empty());
        assert!(self.failed.is_empty());
        assert!(self.assumptions.is_empty());
        for hint in [self.theory_phase_hint, self.theory_decision_hint]
            .into_iter()
            .flatten()
        {
            self.check_lit(hint);
        }
        let census = self
            .live_consumer_census(self.trail.len(), &mut || Ok(()))
            .unwrap();
        let mut independent: Vec<_> = consumers
            .iter()
            .filter(|consumer| consumer.location.0 != "watch")
            .map(|consumer| consumer.artifact)
            .collect();
        let mut exported = census.roots;
        independent.sort_unstable_by_key(|id| id.raw());
        exported.sort_unstable_by_key(|id| id.raw());
        assert_eq!(exported, independent, "reason-inclusive export root census");
        for id in expired {
            assert!(
                !self.artifacts.contains(*id),
                "expired export ancestry: {id:?}"
            );
        }
    }

    pub(crate) fn metadata_for_test(&self, id: ArtifactId) -> Option<ArtifactMeta> {
        self.artifacts
            .contains(id)
            .then(|| self.artifacts.metadata(id).unwrap())
    }

    pub(crate) fn ancestry_for_test(&self, id: ArtifactId) -> Vec<ArtifactId> {
        self.artifacts.represented_ancestry(id)
    }

    pub(crate) fn prioritize_decision_for_test(&mut self, variable: crate::engine::lit::Var) {
        for _ in 0..1000 {
            self.scores.bump(variable.0);
        }
        self.vmtf
            .bump(variable.0, self.value(variable.pos()).is_undef());
    }

    pub(crate) fn learn_decision_for_test(
        &mut self,
        activation: &[Lit],
        decision: Lit,
    ) -> ArtifactId {
        self.learn_decisions_for_test(activation, &[decision])
    }

    pub(crate) fn learn_decisions_for_test(
        &mut self,
        activation: &[Lit],
        decisions: &[Lit],
    ) -> ArtifactId {
        self.backtrack(0);
        self.assumptions = activation.to_vec();
        for &lit in activation {
            self.new_level();
            if self.value(lit).is_undef() {
                self.assign(lit, Reason::DECISION);
            }
            assert!(self.propagate().is_none());
        }
        let (decision, prefix) = decisions.split_last().expect("at least one decision");
        for &lit in prefix {
            assert!(self.value(lit).is_undef());
            self.new_level();
            self.assign(lit, Reason::DECISION);
            assert!(self.propagate().is_none());
        }
        assert!(self.value(*decision).is_undef());
        self.new_level();
        self.assign(*decision, Reason::DECISION);
        let conflict = self.propagate().expect("forced Boolean conflict");
        let level = self.decision_level();
        assert!(matches!(self.on_conflict(conflict, level), Ok(true)));
        let asserting = self.learnt[0];
        assert!(self.value(asserting).is_true());
        let learned = self.reasons[asserting.var().index()].artifact();
        self.backtrack(0);
        learned
    }

    pub(crate) fn explain_theory_assignment_for_test(
        &mut self,
        assumptions: &[Lit],
        target: Var,
    ) -> Result<Option<u32>, C::Error> {
        self.backtrack(0);
        if T::HAS_EXTENSIONS {
            if let Some(extension) = self.extensions.as_mut() {
                extension.begin_solve(assumptions);
            }
        }
        for &lit in assumptions {
            self.check_lit(lit);
            if self.retained.is_some() {
                self.freeze_var(lit.var());
            }
        }
        self.assumptions.clear();
        self.assumptions.extend_from_slice(assumptions);
        let lit = target.pos();
        loop {
            let conflict = self.propagate_to_unit_reasons();
            if let Some(conflict) = conflict {
                let level = self.decision_level();
                match self.on_conflict(conflict, level) {
                    Ok(true) => {}
                    Ok(false) => return Ok(None),
                    Err(error) => return Err(error),
                }
                continue;
            }
            if self.theory_pending() {
                match self.theory_assert() {
                    super::Step::Unsat => return Ok(None),
                    super::Step::Certificate(error) => return Err(C::certificate_error(error)),
                    super::Step::Artifact => {
                        let error = self
                            .artifacts
                            .failure()
                            .unwrap_or(ArtifactError::SuspectLedger);
                        return Err(error.into());
                    }
                    super::Step::Progress => {
                        if self.value(lit).is_true()
                            && self.reasons[target.index()].is_theory()
                            && self.level(lit) > 0
                        {
                            let level = self.level(lit);
                            self.explain_var(target, true)?;
                            self.backtrack(0);
                            return Ok(Some(level));
                        }
                        continue;
                    }
                    super::Step::Idle => {}
                }
            }
            if self.restart_due() {
                self.restart();
                continue;
            }
            if self.stats.conflicts >= self.next_reduce {
                self.reduce();
            }
            if self.mode_switch_due() {
                self.switch_mode();
                continue;
            }
            match self.decide() {
                super::Decision::Assigned => {}
                super::Decision::Rejected(error) => return Err(error),
                super::Decision::AssumptionFailed => {
                    self.check_failed_conflict()?;
                    return Ok(None);
                }
                super::Decision::Complete => return Ok(None),
            }
        }
    }

    pub(crate) fn delete_sources_for_test(&mut self, artifact: ArtifactId) -> usize {
        self.backtrack(0);
        let removed: Vec<_> = self
            .originals
            .iter()
            .copied()
            .filter(|&c| !self.arena.is_deleted(c) && self.arena.artifact(c) == artifact)
            .collect();
        for &c in &removed {
            assert!(!self.is_locked(c));
            self.delete_clause(c);
        }
        self.originals.retain(|&c| !self.arena.is_deleted(c));
        self.collect_garbage();
        removed.len()
    }

    pub(crate) fn delete_clause_for_test(&mut self, c: super::clause::CRef) {
        self.delete_clause(c);
    }

    pub(crate) fn delete_one_unlocked_long_for_test(&mut self) -> bool {
        let clause = self
            .learnts
            .iter()
            .chain(&self.originals)
            .copied()
            .find(|&c| !self.arena.is_deleted(c) && !self.is_locked(c));
        let Some(clause) = clause else {
            return false;
        };
        self.delete_clause(clause);
        true
    }

    pub(crate) fn collect_garbage_for_test(&mut self) {
        self.collect_garbage();
    }

    pub(crate) fn inprocess_pass_for_test(
        &mut self,
        activation: &[Lit],
        pass: ArtifactId,
        equality: Lit,
        truth: Lit,
    ) -> ArtifactId {
        let dummy = [
            self.new_var().pos(),
            self.new_var().pos(),
            self.new_var().pos(),
        ];
        self.add_clause(&dummy);
        let garbage = *self.originals.last().unwrap();
        self.add_clause_with_artifact(&[equality, !truth], pass)
            .unwrap();
        let a = self.new_var().pos();
        let b = self.new_var().pos();
        let decision = self.new_var().pos();
        self.add_clause(&[!equality, a]);
        self.add_clause(&[!a, b]);
        let partner = self.new_var().pos();
        self.add_clause(&[!decision, partner]);
        let mut clause = vec![!decision, !partner, !a, !b, !equality, !activation[0]];
        clause.extend_from_slice(self.artifacts.guards(pass).unwrap());
        self.add_clause(&clause);
        self.assumptions = activation.to_vec();
        for &lit in activation {
            self.new_level();
            if self.value(lit).is_undef() {
                self.assign(lit, Reason::DECISION);
            }
            assert!(self.propagate().is_none());
        }
        assert!(self.value(equality).is_true());
        let minimized = self.stats.minimized_literals;
        self.new_level();
        self.assign(decision, Reason::DECISION);
        let conflict = self.propagate().unwrap();
        let level = self.decision_level();
        assert!(matches!(self.on_conflict(conflict, level), Ok(true)));
        assert!(self.stats.minimized_literals > minimized);
        let reason = self.reasons[decision.var().index()];
        let ReasonKind::Clause(old) = reason.kind() else {
            panic!("guarded learned long required");
        };
        assert!(self.is_locked(old));
        let id = reason.artifact();
        assert!(self.artifacts.represented_ancestry(id).contains(&pass));
        self.delete_clause(garbage);
        self.originals.retain(|&c| !self.arena.is_deleted(c));
        self.collect_garbage();
        let relocated = self.reasons[decision.var().index()];
        let ReasonKind::Clause(new) = relocated.kind() else {
            unreachable!()
        };
        assert_ne!(old, new);
        assert_eq!(relocated.artifact(), id);
        assert_eq!(self.arena.artifact(new), id);
        assert!(self.is_locked(new));
        self.consumers_for_test();
        self.backtrack(0);
        id
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn root_inprocessing_for_test(
        &mut self,
        root: Lit,
        root_artifact: ArtifactId,
        parents: &[ArtifactId],
    ) -> ArtifactId {
        assert!(self.retained.is_none());
        assert!(self.value(root).is_true());
        assert_eq!(self.level(root), 0);
        assert_eq!(self.reasons[root.var().index()].artifact(), root_artifact);
        let dummy = [
            self.new_var().pos(),
            self.new_var().pos(),
            self.new_var().pos(),
        ];
        self.add_clause(&dummy);
        let garbage = *self.originals.last().unwrap();
        let activation = [self.new_var().pos(), self.new_var().pos()];
        let a = self.new_var().pos();
        let b = self.new_var().pos();
        let decision = self.new_var().pos();
        let partner = self.new_var().pos();
        self.add_clause(&[!activation[0], a]);
        self.add_clause(&[!a, b]);
        self.add_clause(&[!decision, partner]);
        self.add_clause(&[
            !decision,
            !partner,
            !a,
            !b,
            !activation[0],
            !activation[1],
            !root,
        ]);
        self.assumptions = activation.to_vec();
        for &lit in &activation {
            self.new_level();
            self.assign(lit, Reason::DECISION);
            assert!(self.propagate().is_none());
        }
        let minimized = self.stats.minimized_literals;
        self.new_level();
        self.assign(decision, Reason::DECISION);
        let conflict = self.propagate().expect("root-dependent Boolean conflict");
        let level = self.decision_level();
        assert!(matches!(self.on_conflict(conflict, level), Ok(true)));
        assert!(self.stats.minimized_literals > minimized);
        let reason = self.reasons[decision.var().index()];
        let ReasonKind::Clause(old) = reason.kind() else {
            panic!("root-dependent learned long required");
        };
        let id = reason.artifact();
        let ancestry = self.artifacts.represented_ancestry(id);
        for parent in parents {
            assert!(
                ancestry.contains(parent),
                "lost root parent {parent:?}: {ancestry:?}"
            );
        }
        assert!(ancestry.contains(&root_artifact));
        assert!(self.is_locked(old));
        self.delete_clause(garbage);
        self.originals.retain(|&c| !self.arena.is_deleted(c));
        self.collect_garbage();
        let relocated = self.reasons[decision.var().index()];
        let ReasonKind::Clause(new) = relocated.kind() else {
            unreachable!()
        };
        assert_ne!(old, new);
        assert_eq!(relocated.artifact(), id);
        assert_eq!(self.arena.artifact(new), id);
        assert!(self.is_locked(new));
        self.consumers_for_test();
        self.backtrack(0);
        id
    }
}

#[derive(Debug, Default)]
pub(crate) struct Attribution {
    stages: std::collections::BTreeMap<&'static str, (usize, std::time::Duration)>,
    visits: std::collections::BTreeMap<&'static str, usize>,
    populations: std::collections::BTreeMap<&'static str, (usize, usize)>,
}

thread_local! {
    static ATTRIBUTION: RefCell<Option<Attribution>> = const { RefCell::new(None) };
}

pub(crate) fn start_attribution() {
    ATTRIBUTION.with(|value| *value.borrow_mut() = Some(Attribution::default()));
}

pub(crate) fn take_attribution() -> Attribution {
    ATTRIBUTION.with(|value| value.borrow_mut().take().unwrap_or_default())
}

pub(crate) fn attribution_visit(name: &'static str, count: usize) {
    ATTRIBUTION.with(|value| {
        if let Some(value) = value.borrow_mut().as_mut() {
            *value.visits.entry(name).or_default() += count;
        }
    });
}

pub(crate) fn attribution_population(name: &'static str, count: usize, inline_bytes: usize) {
    ATTRIBUTION.with(|value| {
        if let Some(value) = value.borrow_mut().as_mut() {
            value.populations.insert(name, (count, inline_bytes));
        }
    });
}

pub(crate) struct AttributionSpan {
    name: &'static str,
    start: Option<std::time::Instant>,
}

impl AttributionSpan {
    pub(crate) fn new(name: &'static str) -> Self {
        Self {
            name,
            start: ATTRIBUTION.with(|value| value.borrow().is_some().then(std::time::Instant::now)),
        }
    }
}

impl Drop for AttributionSpan {
    fn drop(&mut self) {
        if let Some(start) = self.start {
            let elapsed = start.elapsed();
            ATTRIBUTION.with(|value| {
                if let Some(value) = value.borrow_mut().as_mut() {
                    let stage = value.stages.entry(self.name).or_default();
                    stage.0 += 1;
                    stage.1 += elapsed;
                }
            });
        }
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(crate) fn observe_sizes_for_test(&self) {
        self.artifacts.observe_sizes_for_test();
    }
}

pub(crate) fn attribution_enabled() -> bool {
    ATTRIBUTION.with(|value| value.borrow().is_some())
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    pub(in crate::engine) fn reduction_interval_for_test(&mut self, interval: u64) {
        self.next_reduce = interval;
    }
}

thread_local! { pub(super) static DELETE_ALL_UNPROTECTED: Cell<bool> = const { Cell::new(false) }; }
/// A test theory reporting one configured conflict, lemma, or explanation.
#[derive(Default)]
pub(crate) struct WireTheory {
    pub(crate) explanation: Option<(Lit, Vec<Lit>)>,
    pub(crate) fire_conflict: Option<Vec<Lit>>,
    pub(crate) fire_lemma: Option<Vec<Lit>>,
}

impl Theory for WireTheory {
    type IncompleteReason = std::convert::Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, _lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if let Some(lemma) = self.fire_lemma.take() {
            ctx.add_lemma(&lemma);
        }
        if let Some(conflict) = self.fire_conflict.take() {
            ctx.conflict(&conflict);
        }
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        if let Some((trigger, explanation)) = &self.explanation {
            if *trigger == lit {
                out.extend_from_slice(explanation);
            }
        }
    }
}
