use super::certificate::ConsumptionError;
use super::*;
use crate::certify::TransientCertificateFailure;
use crate::certify::{CertificateError, TransientEvidence, TransientPayload, TransientSite};
use crate::engine::theory::{FinalCheck, NoTheory, TheoryCtx};

#[derive(Default)]
struct Probe {
    reject: Option<TransientSite>,
    require_payload: bool,
    events: Vec<TransientEvidence>,
    accepted: Option<crate::certify::AcceptedClauseId>,
}

impl Probe {
    fn rejecting(site: TransientSite) -> Self {
        Self {
            reject: Some(site),
            ..Self::default()
        }
    }

    fn last_clause(&self) -> Vec<Lit> {
        self.events
            .last()
            .unwrap()
            .clause
            .iter()
            .map(|lit| Var(lit.variable).lit(!lit.positive))
            .collect()
    }
}

impl super::certificate::ProofPolicy for Probe {
    type ProofClauses = super::lrat::ProofIds;
}

impl TransientCertificateSink for Probe {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;

    fn wants_rup(&self) -> bool {
        self.accepted.is_some()
    }

    fn accepted_clause(
        &self,
        _: &[crate::certify::SatLiteral],
    ) -> Option<crate::certify::AcceptedClauseId> {
        self.accepted
    }

    fn check_transient(
        &mut self,
        evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        let reject = self.reject == Some(evidence.site);
        let missing = self.require_payload
            && matches!(
                evidence.payload,
                TransientPayload::Theory(None) | TransientPayload::ExactChoice(None)
            );
        self.events.push(evidence);
        if reject {
            Err(TransientCertificateFailure::rejected(
                CertificateError::InvalidTheoryLemma,
            ))
        } else if missing {
            Err(TransientCertificateFailure::MISSING_PAYLOAD)
        } else {
            Ok(())
        }
    }
}

#[test]
fn proof_ids_survive_reduction_locked_deletion_and_compaction() {
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    let vars: Vec<_> = (0..9).map(|_| solver.new_var()).collect();
    let original = [vars[0].pos(), vars[1].pos(), vars[2].pos()];
    assert!(solver.add_clause(&original));
    let original_cref = solver.originals[0];
    let original_id = solver.proof_clauses.stored[&original_cref];
    let locked = solver.add_learnt_clause(
        &[vars[3].pos(), vars[4].pos(), vars[5].pos()],
        20,
        ArtifactId::LOCAL,
    );
    let ReasonKind::Clause(locked_cref) = locked.reason().kind() else {
        panic!("long clause")
    };
    let locked_id = solver.proof_clauses.stored[&locked_cref];
    let mut garbage = Vec::new();
    for glue in 21..25 {
        let added = solver.add_learnt_clause(
            &[vars[6].pos(), vars[7].pos(), vars[8].pos()],
            glue,
            ArtifactId::LOCAL,
        );
        let ReasonKind::Clause(cref) = added.reason().kind() else {
            panic!("long clause")
        };
        solver.arena.set_used(cref, 0);
        garbage.push(solver.proof_clauses.stored[&cref]);
    }
    solver.new_level();
    solver.assign(vars[4].neg(), Reason::DECISION);
    solver.assign(vars[5].neg(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    assert!(solver.is_locked(locked_cref));
    solver.reduce();
    assert_eq!(
        garbage
            .iter()
            .filter(|id| !solver.proof_clauses.clauses[id.index()].live)
            .count(),
        3
    );
    assert!(solver.proof_clauses.clauses[locked_id.index()].live);
    assert!(solver.proof_clauses.clauses[original_id.index()].live);
    let deleted = solver.proof_clauses.deleted.clone();
    solver.delete_clause(solver.originals[0]);
    solver.collect_garbage();
    assert!(!solver.proof_clauses.clauses[original_id.index()].live);
    let ReasonKind::Clause(moved) = solver.reasons[vars[3].index()].kind() else {
        panic!("live locked reason")
    };
    assert_eq!(solver.proof_clauses.stored[&moved], locked_id);
    assert_ne!(moved, locked_cref);
    assert_eq!(
        solver.proof_clauses.clauses[locked_id.index()].lits,
        [vars[3].pos(), vars[4].pos(), vars[5].pos()]
    );
    let fresh = solver.add_learnt_clause(&original, 20, ArtifactId::LOCAL);
    let ReasonKind::Clause(cref) = fresh.reason().kind() else {
        panic!("long clause")
    };
    let fresh_id = solver.proof_clauses.stored[&cref];
    assert!(fresh_id > *garbage.last().unwrap());
    assert!(!deleted.contains(&fresh_id));
    assert_eq!(
        solver.proof_clauses.clauses[fresh_id.index()].kind,
        clause::Kind::Learnt
    );
    assert_eq!(
        solver.proof_clauses.clauses[fresh_id.index()].artifact,
        ArtifactId::LOCAL
    );
}

#[test]
fn proof_binary_occurrences_and_root_units_keep_distinct_ids() {
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    let a = solver.new_var();
    let b = solver.new_var();
    for _ in 0..2 {
        assert!(solver.add_clause(&[a.neg(), b.pos()]));
    }
    let ids = &solver.proof_clauses.binaries;
    let first = ids[&(a.neg(), 0)];
    let second = ids[&(a.neg(), 1)];
    assert!(second > first);
    assert_eq!(ids[&(b.pos(), 0)], first);
    assert_eq!(ids[&(b.pos(), 1)], second);
    assert_eq!(
        solver.proof_clauses.clauses[first.index()].kind,
        clause::Kind::Original
    );
    assert!(solver.add_clause(&[a.pos()]));
    let a_id = solver.proof_clauses.roots[&a.pos()];
    let b_id = solver.proof_clauses.roots[&b.pos()];
    assert!(b_id > a_id && a_id > second);
    assert_eq!(solver.proof_clauses.clauses[b_id.index()].lits, [b.pos()]);
    assert_eq!(
        solver.proof_clauses.clauses[b_id.index()].kind,
        clause::Kind::Learnt
    );
    for _ in 0..2 {
        solver.reduce();
        solver.collect_garbage();
        assert_eq!(solver.proof_clauses.roots[&b.pos()], b_id);
        assert_eq!(solver.proof_clauses.binaries[&(b.pos(), 1)], second);
        assert!(solver.proof_clauses.clauses[first.index()].live);
        assert!(solver.proof_clauses.clauses[second.index()].live);
    }
}

#[test]
fn proof_normalization_replaces_ids_and_root_units_outlive_sources() {
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    assert!(solver.add_clause(&[a.pos(), b.pos(), c.pos()]));
    let source_id = solver.proof_clauses.stored[&solver.originals[0]];
    assert!(solver.add_clause(&[b.neg()]));
    assert!(solver.add_clause(&[c.neg()]));
    let unit_id = solver.proof_clauses.roots[&a.pos()];
    assert_ne!(source_id, unit_id);
    solver.reduce();
    solver.collect_garbage();
    assert!(solver.originals.is_empty());
    assert!(!solver.proof_clauses.clauses[source_id.index()].live);
    assert!(solver.proof_clauses.clauses[unit_id.index()].live);
    assert_eq!(solver.proof_clauses.roots[&a.pos()], unit_id);
    let b_id = solver.proof_clauses.roots[&b.neg()];
    let raw = solver.proof_clauses.clauses.len();
    assert!(solver.add_clause(&[a.neg(), b.neg()]));
    let removed = *solver.proof_clauses.deleted.last().unwrap();
    assert_eq!(removed.index(), raw);
    assert_eq!(solver.proof_clauses.clauses.len(), raw + 1);
    assert!(!solver.proof_clauses.clauses[removed.index()].live);
    assert_eq!(solver.proof_clauses.roots[&b.neg()], b_id);
    let d = solver.new_var();
    let raw = solver.proof_clauses.clauses.len();
    assert!(solver.add_clause(&[a.neg(), d.pos()]));
    let d_id = solver.proof_clauses.roots[&d.pos()];
    let raw_id = *solver.proof_clauses.deleted.last().unwrap();
    assert!(d_id > raw_id);
    assert_eq!(raw_id.index(), raw);
    assert!(!solver.proof_clauses.clauses[raw_id.index()].live);
    assert_eq!(solver.proof_clauses.clauses[d_id.index()].lits, [d.pos()]);
    assert!(!solver.add_clause(&[d.neg()]));
    let empty = solver.proof_clauses.clauses.last().unwrap();
    assert!(empty.lits.is_empty() && empty.live);
    assert!(solver.proof_clauses.clauses.len() > d_id.index() + 1);
}

#[test]
fn proof_explanation_deletion_tracks_uncached_clause_lifetime() {
    let mut solver = explanation_fixture(TransientSite::UncachedExplanation);
    solver.certificate.reject = None;
    solver.explain_var(Var(1), false).unwrap();
    let cref = solver.explanations[0];
    let id = solver.proof_clauses.stored[&cref];
    assert_eq!(
        solver.proof_clauses.clauses[id.index()].kind,
        clause::Kind::Explanation
    );
    solver.collect_garbage();
    assert_eq!(solver.proof_clauses.stored[&solver.explanations[0]], id);
    solver.reduce();
    assert!(solver.proof_clauses.clauses[id.index()].live);
    solver.backtrack(0);
    solver.reduce();
    assert!(solver.explanations.is_empty());
    assert!(!solver.proof_clauses.clauses[id.index()].live);
    assert!(solver.proof_clauses.deleted.contains(&id));
}

#[test]
fn proof_learned_unit_keeps_its_id_across_solves() {
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    let a = solver.new_var();
    solver.learnt.push(a.pos());
    solver.assert_learnt(0, ArtifactId::LOCAL);
    let id = solver.proof_clauses.roots[&a.pos()];
    assert_eq!(solver.proof_clauses.clauses.len(), 1);
    assert_eq!(
        solver.proof_clauses.clauses[id.index()].kind,
        clause::Kind::Learnt
    );
    assert_eq!(solver.proof_clauses.clauses[id.index()].lits, [a.pos()]);
    for _ in 0..2 {
        solver.reduce();
        solver.collect_garbage();
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(solver.proof_clauses.roots[&a.pos()], id);
        assert!(solver.proof_clauses.clauses[id.index()].live);
    }
    assert_eq!(solver.solve(&[a.neg()], &mut || false), SolveResult::Unsat);
    assert_eq!(solver.solve(&[a.pos()], &mut || false), SolveResult::Sat);
    assert_eq!(solver.proof_clauses.roots[&a.pos()], id);
}

#[derive(Clone, Default)]
enum Action {
    #[default]
    None,
    Conflict(Vec<Lit>),
    Propagate(Lit),
    Lemma(Vec<Lit>),
}

#[derive(Default)]
struct Mock {
    action: Action,
    explanation: Vec<Lit>,
}

impl Theory for Mock {
    type IncompleteReason = bool;

    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _: u32) {}
    fn assert_lits(&mut self, _: &[Lit], ctx: &mut TheoryCtx<'_>) {
        match std::mem::take(&mut self.action) {
            Action::None => {}
            Action::Conflict(antecedents) => ctx.conflict(&antecedents),
            Action::Propagate(lit) => ctx.propagate(lit),
            Action::Lemma(clause) => ctx.add_lemma(&clause),
        }
    }
    fn final_check(&mut self, _: &mut TheoryCtx<'_>) -> FinalCheck<bool> {
        FinalCheck::Done
    }
    fn explain(&mut self, _: Lit, out: &mut Vec<Lit>) {
        out.extend_from_slice(&self.explanation);
    }
}

fn fixture(site: TransientSite, vars: u32) -> Solver<Mock, Probe> {
    let mut solver = Solver::new_with_certificate(Mock::default(), Probe::rejecting(site));
    for _ in 0..vars {
        let var = solver.new_var();
        solver.set_theory_var(var);
    }
    solver
}

fn rejected(solver: &Solver<Mock, Probe>, site: TransientSite) {
    assert!(matches!(
        solver.unknown_reason(),
        Some(SolveUnknown::Certificate(_))
    ));
    assert!(solver
        .certificate
        .events
        .iter()
        .any(|event| event.site == site));
    assert!(solver.artifacts.failure().is_none());
    assert!(solver.ok);
    assert!(solver.model.is_empty());
}

#[test]
fn rejected_request_conflict_precedes_literal_assertions() {
    let mut solver = fixture(TransientSite::RequestConflict, 1);
    solver.add_clause(&[Var(0).pos()]);
    solver.theory.action = Action::Conflict(vec![Var(1000).pos()]);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::RequestConflict);
    assert_eq!(solver.stats.conflicts, 0);
}

// The conflict's only submission is its producer's: `theory_conflict` repeats no unchanged clause.
#[test]
fn rejected_transient_root_conflict_never_sets_unsat() {
    let mut solver = fixture(TransientSite::RequestConflict, 2);
    solver.add_clause(&[Var(0).pos()]);
    solver.add_clause(&[Var(1).pos()]);
    let unknown = solver.artifacts.len() as u32;
    solver.reasons[0] = Reason::unit(ArtifactId::from_raw(unknown));
    solver.reasons[1] = Reason::unit(ArtifactId::from_raw(unknown + 1));
    solver.theory.action = Action::Conflict(vec![Var(0).pos(), Var(1).pos()]);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::RequestConflict);
    assert!(solver
        .certificate
        .events
        .iter()
        .all(|event| event.site != TransientSite::TheoryConflict));
    assert_eq!(solver.stats.conflicts, 0);
}

/// Two decision levels under a theory conflict over `antecedents`: `Var(0)` decided at level 1,
/// `Var(1)` at level 2, and `Var(2)`, when the fixture has it, propagated by the theory from
/// `Var(1)` at level 2.
fn leveled_conflict(site: TransientSite, vars: u32, antecedents: &[u32]) -> Solver<Mock, Probe> {
    let mut solver = fixture(site, vars);
    solver.new_level();
    solver.assign(Var(0).pos(), Reason::DECISION);
    solver.new_level();
    solver.assign(Var(1).pos(), Reason::DECISION);
    if vars > 2 {
        solver.assign(Var(2).pos(), Reason::theory(ArtifactId::LOCAL));
        solver.theory.explanation = vec![Var(1).pos()];
    }
    solver.theory.action =
        Action::Conflict(antecedents.iter().map(|&var| Var(var).pos()).collect());
    solver
}

#[test]
fn theory_conflict_is_checked_again_only_after_deduplication() {
    // One literal on the conflict level, then two, which are swapped to the watches and learned.
    for (vars, antecedents) in [(2, &[0, 1][..]), (3, &[0, 1, 2][..])] {
        for repeated in [false, true] {
            let mut antecedents = antecedents.to_vec();
            if repeated {
                antecedents.push(antecedents[antecedents.len() - 1]);
            }
            let mut solver = leveled_conflict(TransientSite::TheoryConflict, vars, &antecedents);
            solver.certificate.reject = None;
            assert!(matches!(solver.theory_assert(), Step::Progress));
            let submissions: Vec<_> = solver
                .certificate
                .events
                .iter()
                .filter(|event| {
                    matches!(
                        event.site,
                        TransientSite::RequestConflict | TransientSite::TheoryConflict
                    )
                })
                .map(|event| (event.site, event.clause.to_vec()))
                .collect();
            let produced: Vec<_> = antecedents
                .iter()
                .map(|&var| crate::certify::SatLiteral::from(Var(var).neg()))
                .collect();
            if repeated {
                let mut unique = produced.clone();
                unique.sort_unstable_by_key(|lit| (lit.variable, lit.positive));
                unique.dedup();
                let [(TransientSite::RequestConflict, first), (TransientSite::TheoryConflict, second)] =
                    submissions.as_slice()
                else {
                    panic!("deduplication keeps the second check: {submissions:?}");
                };
                assert_eq!(*first, produced);
                let mut second = second.clone();
                second.sort_unstable_by_key(|lit| (lit.variable, lit.positive));
                assert_eq!(second, unique);
            } else {
                assert_eq!(
                    submissions,
                    [(TransientSite::RequestConflict, produced)],
                    "an unchanged conflict is submitted once"
                );
            }
        }
    }
}

#[test]
fn rejected_deduplicated_theory_conflict_never_learns() {
    let mut solver = leveled_conflict(TransientSite::TheoryConflict, 3, &[0, 1, 2, 2]);
    assert!(matches!(solver.theory_assert(), Step::Certificate(_)));
    assert_eq!(
        solver.certificate.events.last().unwrap().site,
        TransientSite::TheoryConflict
    );
    assert!(solver.ok);
    assert!(solver.artifacts.failure().is_none());
    assert_eq!(solver.stats.conflicts, 0);
    assert_eq!(solver.stats.learned_clauses, 0);
    assert!(solver.learnts.is_empty());
}

// The conflict's only submission is its producer's: `theory_conflict` repeats no unchanged clause.
#[test]
fn rejected_uncached_theory_conflict_never_learns() {
    let count = super::analyze::CACHE_THEORY_CLAUSE + 1;
    let mut solver = fixture(TransientSite::RequestConflict, count as u32);
    let mut antecedents = Vec::new();
    for v in 0..count as u32 {
        solver.new_level();
        let lit = Var(v).pos();
        solver.assign(lit, Reason::DECISION);
        antecedents.push(lit);
    }
    let unknown = solver.artifacts.len() as u32;
    solver.reasons[0] = Reason::decision(ArtifactId::from_raw(unknown));
    solver.reasons[1] = Reason::decision(ArtifactId::from_raw(unknown + 1));
    solver.theory.action = Action::Conflict(antecedents);
    assert!(matches!(solver.theory_assert(), Step::Certificate(_)));
    assert_eq!(
        solver.certificate.events.last().unwrap().site,
        TransientSite::RequestConflict
    );
    assert!(solver.ok);
    assert!(solver.artifacts.failure().is_none());
    assert_eq!(solver.stats.learned_clauses, 0);
    assert!(solver.learnts.is_empty());
    assert!(solver
        .bins
        .iter()
        .all(|edges| edges.iter().next().is_none()));
}

#[test]
fn rejected_false_propagation_is_not_analyzed() {
    let mut solver = fixture(TransientSite::FalsePropagation, 2);
    solver.add_clause(&[Var(0).pos()]);
    solver.add_clause(&[Var(1).neg()]);
    solver.theory.action = Action::Propagate(Var(1).pos());
    solver.theory.explanation = vec![Var(1000).pos()];
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::FalsePropagation);
    assert_eq!(solver.stats.conflicts, 0);
}

#[test]
fn rejected_root_explanation_precedes_assignment_and_artifact_accumulation() {
    let mut solver = fixture(TransientSite::RootExplanation, 2);
    solver.add_clause(&[Var(0).pos()]);
    solver.theory.action = Action::Propagate(Var(1).pos());
    solver.theory.explanation = vec![Var(1000).pos()];
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::RootExplanation);
    assert!(solver.value(Var(1).pos()).is_undef());
    assert_eq!(solver.stats.theory_propagations, 0);
}

fn explanation_fixture(site: TransientSite) -> Solver<Mock, Probe> {
    let mut solver = fixture(site, 2);
    solver.new_level();
    solver.assign(Var(0).pos(), Reason::DECISION);
    solver.assign(Var(1).pos(), Reason::theory(ArtifactId::LOCAL));
    solver.theory.explanation = vec![Var(0).pos()];
    solver
}

#[test]
fn rejected_cached_lazy_explanation_precedes_antecedent_assertions() {
    let mut solver = explanation_fixture(TransientSite::CachedExplanation);
    solver.theory.explanation = vec![Var(1000).pos()];
    assert!(matches!(
        solver.explain_var(Var(1), true),
        Err(ConsumptionError::Certificate(_))
    ));
    assert!(solver.reasons[1].is_theory());
    assert!(solver.learnts.is_empty());
    assert!(solver.explanations.is_empty());
    assert!(solver.artifacts.failure().is_none());
}

#[test]
fn rejected_uncached_lazy_explanation_precedes_antecedent_assertions() {
    let mut solver = explanation_fixture(TransientSite::UncachedExplanation);
    solver.theory.explanation = vec![Var(1000).pos()];
    assert!(matches!(
        solver.explain_var(Var(1), false),
        Err(ConsumptionError::Certificate(_))
    ));
    assert!(solver.reasons[1].is_theory());
    assert!(solver.explanations.is_empty());
    assert!(solver.artifacts.failure().is_none());
}

#[test]
fn a_refused_explanation_leaves_no_analysis_marks_for_the_next_conflict() {
    let mut solver = explanation_fixture(TransientSite::CachedExplanation);
    let conflict = Conflict::Binary(Var(0).neg(), Var(1).neg(), ArtifactId::LOCAL);
    assert!(matches!(
        solver.analyze(conflict),
        Err(ConsumptionError::Certificate(_))
    ));
    assert!(solver.seen.iter().all(|&mark| mark == 0));
    assert!(solver.analyzed.is_empty() && solver.minimized.is_empty());
    solver.certificate.reject = None;
    let (jump, _, _) = solver.analyze(conflict).unwrap();
    assert_eq!((jump, solver.learnt.as_slice()), (0, &[Var(0).neg()][..]));
}

#[test]
fn cached_and_uncached_theory_reasons_share_certificate_hook() {
    for cache in [false, true] {
        let site = if cache {
            TransientSite::CachedExplanation
        } else {
            TransientSite::UncachedExplanation
        };
        let mut solver = fixture(site, 3);
        solver.certificate.reject = None;
        solver.new_level();
        solver.assign(Var(0).pos(), Reason::DECISION);
        solver.new_level();
        solver.assign(Var(1).pos(), Reason::DECISION);
        solver.assign(Var(2).pos(), Reason::theory(ArtifactId::LOCAL));
        solver.theory.explanation = vec![Var(0).pos(), Var(1).pos()];
        solver.explain_var(Var(2), cache).unwrap();
        let mut consumed = match solver.reasons[2].kind() {
            ReasonKind::Binary(other) => vec![Var(2).pos(), other],
            ReasonKind::Clause(cref) => solver.arena.lits(cref).to_vec(),
            _ => panic!("unmaterialized reason"),
        };
        // The one submission has the consumed literals in the theory's order; the stored reason
        // has them reordered for its watches.
        let mut submitted = solver.certificate.last_clause();
        submitted.sort_unstable();
        consumed.sort_unstable();
        assert_eq!(submitted, consumed);
        assert_eq!(solver.certificate.events.len(), 1);
        assert!(solver
            .certificate
            .events
            .iter()
            .all(|event| event.site == site));
    }
}

#[test]
fn rejected_callback_lemma_never_enters_clause_storage() {
    let mut solver = fixture(TransientSite::CallbackLemma, 2);
    solver.add_clause(&[Var(0).pos()]);
    solver.theory.action = Action::Lemma(vec![Var(0).neg(), Var(1).pos()]);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::CallbackLemma);
    assert!(solver
        .bins
        .iter()
        .all(|edges| edges.iter().next().is_none()));
    assert!(solver.value(Var(1).pos()).is_undef());
}

#[test]
fn rejected_assumption_analysis_propagates_to_search() {
    let mut solver = fixture(TransientSite::AssumptionAnalysis, 1);
    solver.add_clause(&[Var(0).neg()]);
    assert_eq!(
        solver.solve(&[Var(0).pos()], &mut || false),
        SolveResult::Unknown
    );
    rejected(&solver, TransientSite::AssumptionAnalysis);
    assert!(solver.failed.is_empty());
}

#[test]
fn assumption_explanation_error_is_not_dropped() {
    let mut solver = fixture(TransientSite::UncachedExplanation, 2);
    solver.theory.action = Action::Propagate(Var(1).neg());
    solver.theory.explanation = vec![Var(0).pos()];
    assert_eq!(
        solver.solve(&[Var(0).pos(), Var(1).pos()], &mut || false),
        SolveResult::Unknown
    );
    rejected(&solver, TransientSite::UncachedExplanation);
    assert!(solver.seen.iter().all(|&mark| mark == 0));
    solver.certificate.reject = None;
    solver.theory.action = Action::Propagate(Var(1).neg());
    assert_eq!(
        solver.solve(&[Var(0).pos(), Var(1).pos()], &mut || false),
        SolveResult::Unsat
    );
}

fn boolean_formula<C: super::certificate::ConsumptionSink>(
    certificate: C,
    unsat: bool,
) -> Solver<NoTheory, C> {
    let mut solver = Solver::new_with_certificate(NoTheory, certificate);
    let a = solver.new_var().pos();
    let b = solver.new_var().pos();
    for clause in [[a, b], [a, !b], [!a, b], [!a, !b]]
        .into_iter()
        .take(if unsat { 4 } else { 3 })
    {
        assert!(solver.add_clause(&clause));
    }
    solver
}

#[test]
fn rejected_learned_clause_never_enters_learning() {
    let mut solver = boolean_formula(Probe::rejecting(TransientSite::LearnedClause), true);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert!(matches!(
        solver.unknown_reason(),
        Some(SolveUnknown::Certificate(_))
    ));
    assert_eq!(solver.stats.learned_clauses, 0);
    assert!(solver.ok);
    assert!(solver.artifacts.failure().is_none());
    assert_eq!(
        solver.certificate.events.last().unwrap().site,
        TransientSite::LearnedClause
    );
}

#[test]
fn rejected_terminal_conflict_never_sets_permanent_unsat() {
    let mut solver = boolean_formula(Probe::rejecting(TransientSite::TerminalConflict), true);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert!(matches!(
        solver.unknown_reason(),
        Some(SolveUnknown::Certificate(_))
    ));
    assert!(solver.ok);
    assert!(solver.artifacts.failure().is_none());
    assert_eq!(
        solver.certificate.events.last().unwrap().site,
        TransientSite::TerminalConflict
    );
}

#[test]
fn recording_sink_sees_the_exact_request_and_false_propagation_clauses() {
    for action in [
        Action::Conflict(vec![Var(0).pos(), Var(1).neg()]),
        Action::Propagate(Var(1).pos()),
    ] {
        let mut solver = fixture(TransientSite::RequestConflict, 2);
        solver.certificate.reject = None;
        solver.add_clause(&[Var(0).pos()]);
        solver.add_clause(&[Var(1).neg()]);
        solver.theory.explanation = vec![Var(0).pos()];
        solver.theory.action = action;
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
        let expected = if solver
            .certificate
            .events
            .iter()
            .any(|event| event.site == TransientSite::FalsePropagation)
        {
            vec![Var(1).pos(), Var(0).neg()]
        } else {
            vec![Var(0).neg(), Var(1).pos()]
        };
        assert_eq!(solver.conflict_lits, expected);
        assert_eq!(solver.certificate.last_clause(), solver.conflict_lits);
        assert!(solver.certificate.events.iter().any(|event| {
            event
                .clause
                .iter()
                .map(|lit| Var(lit.variable).lit(!lit.positive))
                .collect::<Vec<_>>()
                == expected
        }));
    }
}

#[test]
fn enabled_sink_rejects_empty_payload_slot() {
    let mut solver = fixture(TransientSite::RequestConflict, 1);
    solver.certificate.reject = None;
    solver.certificate.require_payload = true;
    solver.add_clause(&[Var(0).pos()]);
    solver.theory.action = Action::Conflict(vec![Var(0).pos()]);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Certificate(
            TransientCertificateFailure::MISSING_PAYLOAD
        ))
    );
    assert!(solver.ok);
    assert!(solver.artifacts.failure().is_none());
}

#[test]
fn accept_all_sink_matches_disabled_sat_and_unsat() {
    for unsat in [false, true] {
        let mut disabled = boolean_formula(DisabledCertificateSink, unsat);
        let mut accepted = boolean_formula(Probe::default(), unsat);
        assert_eq!(
            accepted.solve(&[], &mut || false),
            disabled.solve(&[], &mut || false)
        );
        assert_eq!(accepted.model, disabled.model);
        assert_eq!(accepted.failed_assumptions(), disabled.failed_assumptions());
        assert_eq!(accepted.stats.conflicts, disabled.stats.conflicts);
        assert_eq!(
            accepted.stats.learned_clauses,
            disabled.stats.learned_clauses
        );
    }
}

#[derive(Default)]
struct ChoiceMock {
    conflicted: bool,
    variable: Option<extension::ExtensionVar>,
    assignment: Option<extension::AssignmentId>,
    antecedents: Vec<Lit>,
}

impl Theory for ChoiceMock {
    type IncompleteReason = bool;
    const HAS_EXTENSIONS: bool = true;

    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _: u32) {}
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.antecedents.extend_from_slice(lits);
        if ctx.level() > 0 {
            self.assignment = Some(
                ctx.assign_real(
                    self.variable.unwrap(),
                    crate::exact::ExactRational::parse("1/2").unwrap(),
                    17,
                )
                .unwrap(),
            );
        }
    }
    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<bool> {
        if std::mem::replace(&mut self.conflicted, true) {
            return FinalCheck::Done;
        }
        let id = self.assignment.unwrap();
        let reason = ctx.extension_entry(id).unwrap().reason.clone();
        ctx.choice_conflict(id, &reason, &self.antecedents).unwrap();
        FinalCheck::Progress
    }
    fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {
        unreachable!()
    }
}

#[test]
fn rejected_choice_conflict_precedes_choice_backtracking() {
    use crate::engine::artifact::{PassDiscipline, ProvenanceSet, ScopeToken, ValidityContext};
    use crate::query::CheckLimits;
    use crate::session::Session;

    let mut session = Session::new();
    let real = session.declare_sort("real-fixture").unwrap();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let p = session.apply(p, &[]).unwrap();
    let assertion = session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new_with_certificate(
        ChoiceMock::default(),
        Probe::rejecting(TransientSite::ChoiceConflict),
    );
    let boolean = solver.new_var();
    solver.set_theory_var(boolean);
    solver.set_extension_scope(&snapshot, &[]).unwrap();
    let variable = solver.register_real_extension(real).unwrap();
    let artifact = solver
        .admit_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
                ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
            )
            .unwrap(),
        )
        .unwrap();
    solver
        .register_extension_reason(variable, 17, artifact)
        .unwrap();
    solver.theory.variable = Some(variable);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert!(matches!(
        solver.unknown_reason(),
        Some(SolveUnknown::Certificate(_))
    ));
    assert_eq!(solver.extensions.as_ref().unwrap().backjumps, 0);
    assert_eq!(solver.extensions.as_ref().unwrap().stack.len(), 0);
    assert!(solver.artifacts.failure().is_none());
    assert!(solver.ok);
    assert_eq!(solver.stats.learned_clauses, 0);
    assert!(matches!(
        solver.certificate.events.last().unwrap().payload,
        TransientPayload::ExactChoice(None)
    ));
    assert_eq!(
        solver.certificate.last_clause(),
        solver
            .theory
            .antecedents
            .iter()
            .map(|&lit| !lit)
            .collect::<Vec<_>>()
    );
}

#[test]
fn certificate_abort_replays_root_propagation_on_next_solve() {
    let mut solver = boolean_formula(Probe::rejecting(TransientSite::TerminalConflict), true);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    solver.certificate.reject = None;
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    assert!(solver.artifacts.failure().is_none());
}

#[test]
fn rejected_callback_root_lemma_never_sets_unsat() {
    let mut solver = fixture(TransientSite::TerminalConflict, 1);
    solver.add_clause(&[Var(0).pos()]);
    solver.theory.action = Action::Lemma(vec![]);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    rejected(&solver, TransientSite::TerminalConflict);
}

#[test]
fn rejected_assumption_terminal_conflict_is_unknown() {
    let mut solver = fixture(TransientSite::TerminalConflict, 1);
    solver.add_clause(&[Var(0).neg()]);
    assert_eq!(
        solver.solve(&[Var(0).pos()], &mut || false),
        SolveResult::Unknown
    );
    rejected(&solver, TransientSite::TerminalConflict);
    assert_eq!(solver.certificate.last_clause(), vec![Var(0).pos()]);
}

#[test]
fn rejected_admission_terminal_conflict_remains_incomplete() {
    let mut solver =
        Solver::new_with_certificate(NoTheory, Probe::rejecting(TransientSite::TerminalConflict));
    assert!(solver.add_clause(&[]));
    assert!(solver.ok);
    for _ in 0..2 {
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
        assert!(solver.artifacts.failure().is_none());
    }
}

#[test]
fn lemma_level_learning_and_terminal_sites_explicitly_trust_cdcl() {
    let mut solver = boolean_formula(Probe::default(), true);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    for site in [
        TransientSite::LearnedClause,
        TransientSite::TerminalConflict,
    ] {
        let events: Vec<_> = solver
            .certificate
            .events
            .iter()
            .filter(|event| event.site == site)
            .collect();
        assert!(!events.is_empty());
        assert!(events
            .iter()
            .all(|event| matches!(event.payload, TransientPayload::TrustedLearnedClause)));
    }
}

#[test]
fn disabled_sink_never_constructs_transient_clause_or_payload() {
    struct Unconstructed;
    impl IntoIterator for Unconstructed {
        type Item = Lit;
        type IntoIter = std::iter::Empty<Lit>;
        fn into_iter(self) -> Self::IntoIter {
            panic!("disabled clause construction")
        }
    }
    super::certificate::check_transient(
        &mut DisabledCertificateSink,
        TransientSite::TheoryConflict,
        Unconstructed,
        || panic!("disabled payload construction"),
    )
    .unwrap();
}

#[test]
fn accept_all_theory_sink_matches_disabled_outcomes() {
    for action in [
        Action::Conflict(vec![Var(0).pos()]),
        Action::Propagate(Var(1).pos()),
        Action::Lemma(vec![Var(1).pos()]),
    ] {
        for false_target in [false, true] {
            let mut disabled = Solver::new(Mock::default());
            let mut accepted = Solver::new_with_certificate(Mock::default(), Probe::default());
            for v in 0..2 {
                assert_eq!(disabled.new_var(), accepted.new_var());
                disabled.set_theory_var(Var(v));
                accepted.set_theory_var(Var(v));
            }
            disabled.add_clause(&[Var(0).pos()]);
            accepted.add_clause(&[Var(0).pos()]);
            if false_target {
                disabled.add_clause(&[Var(1).neg()]);
                accepted.add_clause(&[Var(1).neg()]);
            }
            disabled.theory.action = action.clone();
            accepted.theory.action = action.clone();
            disabled.theory.explanation = vec![Var(0).pos()];
            accepted.theory.explanation = vec![Var(0).pos()];
            assert_eq!(
                accepted.solve(&[], &mut || false),
                disabled.solve(&[], &mut || false)
            );
            assert_eq!(accepted.model, disabled.model);
            assert_eq!(accepted.stats.conflicts, disabled.stats.conflicts);
            assert_eq!(
                accepted.stats.learned_clauses,
                disabled.stats.learned_clauses
            );
            assert!(accepted.artifacts.failure().is_none());
        }
    }
}

#[test]
fn rejected_final_check_certificate_precedes_simultaneous_stop() {
    use std::cell::Cell;
    use std::rc::Rc;

    struct FinalConflict(Rc<Cell<bool>>);
    impl Theory for FinalConflict {
        type IncompleteReason = bool;
        fn push_level(&mut self) {}
        fn pop_levels(&mut self, _: u32) {}
        fn assert_lits(&mut self, _: &[Lit], _: &mut TheoryCtx<'_>) {}
        fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<bool> {
            ctx.conflict(&[]);
            self.0.set(true);
            FinalCheck::Done
        }
        fn explain(&mut self, _: Lit, _: &mut Vec<Lit>) {}
    }
    let stopped = Rc::new(Cell::new(false));
    let mut solver = Solver::new_with_certificate(
        FinalConflict(stopped.clone()),
        Probe::rejecting(TransientSite::RequestConflict),
    );
    assert_eq!(
        solver.solve(&[], &mut || stopped.get()),
        SolveResult::Unknown
    );
    assert!(stopped.get());
    assert!(
        matches!(solver.unknown_reason(), Some(SolveUnknown::Certificate(error)) if error.is_rejected())
    );
    assert!(solver.artifacts.failure().is_none());
    assert!(solver.ok);
}

#[test]
fn proof_ids_are_not_reused_when_rebuilding_with_same_certificate() {
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    assert!(solver.add_clause(&[a.pos(), b.pos(), c.pos()]));
    assert!(solver.add_clause(&[a.neg(), b.pos()]));
    assert!(solver.add_clause(&[c.neg()]));
    let mut high_water = solver.proof_clauses.clauses.len();
    for _ in 0..3 {
        let old_count = solver.proof_clauses.clauses.len();
        let (certificate, disposal) = solver.into_certificate_and_disposal(NoTheory);
        assert!(certificate.proof_clauses.stored.is_empty());
        assert!(certificate.proof_clauses.binaries.is_empty());
        assert!(certificate.proof_clauses.roots.is_empty());
        for index in 0..old_count {
            assert!(!certificate.proof_clauses.clauses[index].live);
            assert!(certificate
                .proof_clauses
                .deleted
                .iter()
                .any(|id| id.index() == index));
        }
        solver = Solver::new_with_certificate(NoTheory, certificate);
        let a = solver.new_var();
        let b = solver.new_var();
        let c = solver.new_var();
        assert!(solver.add_clause(&[a.neg(), b.neg(), c.neg()]));
        assert!(solver.add_clause(&[a.pos(), b.neg()]));
        assert!(solver.add_clause(&[c.pos()]));
        for (index, clause) in solver.proof_clauses.clauses.iter().enumerate() {
            if clause.live {
                assert!(index >= high_water);
            }
        }
        for clause in solver.proof_clauses.clauses.iter().take(old_count) {
            assert!(!clause.live);
        }
        let deleted: std::collections::BTreeSet<_> =
            solver.proof_clauses.deleted.iter().copied().collect();
        assert_eq!(deleted.len(), solver.proof_clauses.deleted.len());
        high_water = solver.proof_clauses.clauses.len();
        drop(disposal);
    }
}

#[test]
fn proof_root_explanation_clause_has_a_live_id_before_derived_unit() {
    let mut solver = fixture(TransientSite::RootExplanation, 2);
    solver.certificate.reject = None;
    assert!(solver.add_clause(&[Var(0).pos()]));
    solver.theory.action = Action::Propagate(Var(1).pos());
    solver.theory.explanation = vec![Var(0).pos()];
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let explanation = [Var(1).pos(), Var(0).neg()];
    assert!(solver
        .certificate
        .events
        .iter()
        .any(|event| event.site == TransientSite::RootExplanation));
    let ids: Vec<_> = solver
        .proof_clauses
        .clauses
        .iter()
        .enumerate()
        .filter(|(_, clause)| clause.live && clause.lits == explanation)
        .map(|(index, _)| index)
        .collect();
    assert_eq!(ids.len(), 1);
    let id = ids[0];
    let unit = solver.proof_clauses.roots[&Var(1).pos()];
    assert!(id < unit.index());
    assert_eq!(
        solver.proof_clauses.clauses[id].kind,
        clause::Kind::Explanation
    );
    for _ in 0..2 {
        solver.reduce();
        solver.collect_garbage();
        assert!(solver.proof_clauses.clauses[id].live);
        assert!(solver.proof_clauses.clauses[unit.index()].live);
    }
    let (certificate, disposal) = solver.into_certificate_and_disposal(Mock::default());
    assert!(!certificate.proof_clauses.clauses[id].live);
    assert!(!certificate.proof_clauses.clauses[unit.index()].live);
    assert!(certificate
        .proof_clauses
        .deleted
        .iter()
        .any(|deleted| deleted.index() == id));
    assert!(certificate.proof_clauses.deleted.contains(&unit));
    let rebuilt = Solver::new_with_certificate(Mock::default(), certificate);
    assert!(!rebuilt.proof_clauses.clauses[id].live);
    drop(disposal);
}

#[test]
fn proof_only_explanation_preserves_lazy_search_reason() {
    let mut solver = explanation_fixture(TransientSite::UncachedExplanation);
    solver.certificate.reject = None;
    let arena = solver.arena.data.clone();
    let artifact = solver.reasons[1].artifact();
    let clause = solver.proof_theory_reason(Var(1).pos()).unwrap();
    assert_eq!(clause, [Var(1).pos(), Var(0).neg()]);
    assert_eq!(solver.certificate.last_clause(), clause);
    assert!(solver.reasons[1].is_theory());
    assert_eq!(solver.reasons[1].artifact(), artifact);
    assert_eq!(solver.arena.data, arena);
    assert!(solver.explanations.is_empty());
    assert!(solver.learnts.is_empty());
    assert_eq!(solver.stats.explanations, 0);

    solver.certificate.reject = Some(TransientSite::UncachedExplanation);
    solver.theory.explanation = vec![Var(1000).pos()];
    assert!(matches!(
        solver.proof_theory_reason(Var(1).pos()),
        Err(ConsumptionError::Certificate(_))
    ));
    assert!(solver.reasons[1].is_theory());
    assert_eq!(solver.arena.data, arena);
}

#[test]
fn proof_only_explanation_is_checked_once_until_backtrack() {
    let mut solver = explanation_fixture(TransientSite::UncachedExplanation);
    solver.certificate.reject = None;
    solver.certificate.accepted = Some(super::lrat::tests::accepted_unit());
    let first = solver.proof_theory_reason(Var(1).pos()).unwrap();
    assert_eq!(solver.proof_theory_reason(Var(1).pos()).unwrap(), first);
    assert_eq!(solver.certificate.events.len(), 1);
    assert!(solver.reasons[1].is_theory());
    assert!(solver.explanations.is_empty());
    solver.backtrack(0);
    assert_eq!(solver.proof_clauses.deletions().len(), 1);
    solver.new_level();
    solver.assign(Var(0).pos(), Reason::DECISION);
    solver.assign(Var(1).pos(), Reason::theory(ArtifactId::LOCAL));
    solver.certificate.reject = Some(TransientSite::UncachedExplanation);
    assert!(solver.proof_theory_reason(Var(1).pos()).is_err());
    assert_eq!(solver.certificate.events.len(), 2);
}

#[test]
fn stored_proof_clauses_name_the_leaf_of_their_own_assertion() {
    use crate::engine::artifact::{
        ArtifactMeta, JoinShape, PassDiscipline, ProvenanceSet, ScopeToken, ValidityContext,
    };
    let mut session = crate::session::Session::new();
    let declaration = session
        .declare("stored-leaf", &[], session.bool_sort())
        .unwrap();
    let p = session
        .construct(crate::term::Operator::Apply(declaration), &[])
        .unwrap();
    let ids = [
        session.assert(p, None).unwrap(),
        session.assert(p, None).unwrap(),
    ];
    let snapshot = session
        .prepare_query(&[], crate::query::CheckLimits::default())
        .unwrap();
    let mut solver = Solver::new_with_certificate(NoTheory, Probe::default());
    // A sink that stores proof clauses composes pairs, so each clause keeps the leaf it was admitted under.
    assert_eq!(solver.artifact_join_shape(), JoinShape::Pairs);
    let vars: Vec<_> = (0..3).map(|_| solver.new_var()).collect();
    let leaves = ids.map(|id| {
        solver
            .admit_artifact(
                &snapshot,
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([id], &snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                )
                .unwrap(),
            )
            .unwrap()
    });
    assert_ne!(leaves[0], leaves[1]);
    for (sign, leaf) in [false, true].into_iter().zip(leaves) {
        let clause = [vars[0].lit(sign), vars[1].pos(), vars[2].pos()];
        assert!(solver.add_clause_with_artifact(&clause, leaf).unwrap());
    }
    for (cref, (id, leaf)) in solver
        .originals
        .clone()
        .into_iter()
        .zip(ids.into_iter().zip(leaves))
    {
        let stored = solver.proof_clauses.stored[&cref];
        assert_eq!(solver.proof_clauses.clauses[stored.index()].artifact, leaf);
        assert_eq!(
            solver
                .artifact_metadata(leaf)
                .unwrap()
                .provenance()
                .as_slice(),
            &[id]
        );
    }
}
