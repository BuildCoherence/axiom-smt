use super::*;
use crate::engine::sat::certificate::{NoLrat, ProofPolicy};
use crate::engine::theory::NoTheory;
use crate::query::CheckLimits;
use crate::session::Session;

#[derive(Default)]
struct QualitySink;

impl crate::certify::TransientCertificateSink for QualitySink {
    type Failure = crate::certify::TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;

    fn check_transient(
        &mut self,
        _: crate::certify::TransientEvidence,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl ProofPolicy for QualitySink {
    type ProofClauses = NoLrat;
    const CAPTURE_ROOTS: bool = true;
}

fn retained_solver() -> (Session, Solver<NoTheory, QualitySink>, Vec<Lit>) {
    let mut session = Session::new();
    session.push(1).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new_with_certificate(NoTheory, QualitySink);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    solver.assumptions = activation.clone();
    (session, solver, activation)
}

fn activate<C: ConsumptionSink>(solver: &mut Solver<NoTheory, C>, activation: &[Lit]) {
    for &lit in activation {
        solver.new_level();
        solver.assign(lit, Reason::DECISION);
    }
}

#[test]
fn retained_quality_preserves_semantic_assumptions_and_unassigned_frozen_atoms() {
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    let semantic_assumption = solver.new_var().pos();
    solver.freeze_var(semantic_assumption.var());
    solver.assumptions.push(semantic_assumption);
    solver.new_level();
    solver.assign(semantic_assumption, Reason::DECISION);
    let first = solver.new_var().pos();
    let duplicate_level = solver.new_var().pos();
    solver.new_level();
    solver.assign(first, Reason::DECISION);
    solver.assign(duplicate_level, Reason::DECISION);
    let unassigned = solver.new_var().pos();
    let frozen_unassigned = solver.new_var().pos();
    solver.freeze_var(frozen_unassigned.var());
    let clause = [
        activation[0],
        activation[1],
        activation[2],
        consequence,
        semantic_assumption,
        first,
        duplicate_level,
        unassigned,
        frozen_unassigned,
    ];
    assert_eq!(solver.clause_quality_glue(&clause), 3);
    assert_eq!(solver.clause_glue(&clause), 6);
    solver.learnt = clause.to_vec();
    assert_eq!(solver.glue_of_learnt(), 3);
    assert_eq!(solver.learnt, clause);
}

#[test]
fn retained_quality_counts_semantic_root_once_and_saturates_empty_quality() {
    let (_session, mut solver, activation) = retained_solver();
    assert_eq!(solver.clause_quality_glue(&activation), 0);
    activate(&mut solver, &activation);
    let root_a = solver.new_var().pos();
    let root_b = solver.new_var().pos();
    solver.assign(root_a, Reason::DECISION);
    solver.assign(root_b, Reason::DECISION);
    solver.levels[root_a.var().index()] = 0;
    solver.levels[root_b.var().index()] = 0;
    let unassigned = solver.new_var().pos();
    assert_eq!(solver.clause_quality_glue(&[root_a, root_b, unassigned]), 1);
    assert_eq!(solver.clause_quality_glue(&activation), 0);
    assert_eq!(solver.clause_quality_glue(&[]), 0);
}

#[test]
fn retained_quality_uses_assumption_identity_even_at_an_empty_level() {
    let (_session, mut solver, activation) = retained_solver();
    solver.new_level();
    solver.assign(activation[0], Reason::DECISION);
    solver.assign(activation[1], Reason::DECISION);
    solver.new_level();
    solver.new_level();
    solver.assign(activation[2], Reason::DECISION);
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    solver.new_level();
    let semantic = solver.new_var().pos();
    solver.assign(semantic, Reason::DECISION);
    assert_eq!(solver.clause_quality_glue(&[consequence, semantic]), 0);
    assert_eq!(solver.clause_glue(&[consequence, semantic]), 1);
}

#[test]
fn retained_quality_omits_consequences_at_each_administrative_level() {
    let (_session, mut solver, activation) = retained_solver();
    let mut consequences = Vec::new();
    for &literal in &activation {
        solver.new_level();
        solver.assign(literal, Reason::DECISION);
        let consequence = solver.new_var().pos();
        solver.assign(consequence, Reason::DECISION);
        consequences.push(consequence);
    }
    solver.new_level();
    let semantic = solver.new_var().pos();
    solver.assign(semantic, Reason::DECISION);
    for consequence in consequences {
        assert_eq!(solver.clause_quality_glue(&[consequence, semantic]), 0);
    }
}

#[test]
fn fresh_quality_with_assumptions_keeps_ordinary_glue() {
    let mut solver = Solver::new_with_certificate(NoTheory, QualitySink);
    let assumptions = [solver.new_var().pos(), solver.new_var().pos()];
    solver.assumptions = assumptions.to_vec();
    activate(&mut solver, &assumptions);
    assert_eq!(solver.clause_quality_glue(&assumptions), 1);
    let c = solver.arena.alloc(
        &assumptions,
        super::super::clause::Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(c);
    assert_eq!(solver.arena.glue(c), 1);
}

#[test]
fn disabled_quality_policy_keeps_ordinary_glue_with_retained_context() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    solver.assumptions = activation.clone();
    activate(&mut solver, &activation);
    assert_eq!(solver.clause_quality_glue(&activation), 1);
    let c = solver.arena.alloc(
        &activation,
        super::super::clause::Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(c);
    assert_eq!(solver.arena.glue(c), 1);
}

#[test]
fn retained_quality_lowers_learned_glue_without_changing_clause_storage() {
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let semantic = solver.new_var().pos();
    solver.new_level();
    solver.assign(semantic, Reason::DECISION);
    let mut clause = activation.clone();
    clause.push(semantic);
    let c = solver.arena.alloc(
        &clause,
        super::super::clause::Kind::Learnt,
        7,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(c);
    assert_eq!(solver.arena.glue(c), 0);
    assert_eq!(solver.arena.used(c), MAX_USED);
    assert_eq!(solver.arena.lits(c), clause);
    assert_eq!(solver.arena.artifact(c), ArtifactId::LOCAL);
    solver.arena.set_glue(c, 1);
    solver.arena.set_used(c, 0);
    solver.bump_clause_quality(c);
    assert_eq!(solver.arena.glue(c), 1);
    assert_eq!(solver.arena.used(c), MAX_USED);
}

#[test]
fn retained_quality_does_not_raise_glue_or_mark_original_clauses() {
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let mut clause = Vec::new();
    for _ in 0..5 {
        let lit = solver.new_var().pos();
        solver.new_level();
        solver.assign(lit, Reason::DECISION);
        clause.push(lit);
    }
    let learnt = solver.arena.alloc(
        &clause,
        super::super::clause::Kind::Learnt,
        3,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(learnt);
    assert_eq!(solver.arena.glue(learnt), 3);
    let original = solver.arena.alloc(
        &clause,
        super::super::clause::Kind::Original,
        6,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(original);
    assert_eq!(solver.arena.glue(original), 6);
    assert_eq!(solver.arena.used(original), 0);
}
// A retained solver carrying a configured test theory, so the explanation and theory-link
// paths can be driven under a live activation context.
fn retained_theory_solver() -> (
    Session,
    Solver<super::super::observe::WireTheory, QualitySink>,
    Vec<Lit>,
) {
    let mut session = Session::new();
    session.push(1).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver =
        Solver::new_with_certificate(super::super::observe::WireTheory::default(), QualitySink);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    solver.assumptions = activation.clone();
    (session, solver, activation)
}

// The stored learned clause whose body is exactly `lits`.
fn find_learnt<T: Theory, C: ConsumptionSink>(solver: &Solver<T, C>, lits: &[Lit]) -> CRef {
    for &c in &solver.learnts {
        let body = solver.arena.lits(c);
        if body.len() == lits.len() && lits.iter().all(|&want| body.contains(&want)) {
            return c;
        }
    }
    panic!("no stored clause matches {lits:?}");
}
fn activate_t<T: Theory, C: ConsumptionSink>(solver: &mut Solver<T, C>, activation: &[Lit]) {
    for &lit in activation {
        solver.new_level();
        solver.assign(lit, Reason::DECISION);
    }
}

#[test]
fn driven_conflict_clause_is_bumped_with_retained_quality() {
    // c spans an activation level and the current level: raw glue 1, quality 0.
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let a = activation[0];
    let p = solver.new_var();
    let q = solver.new_var();
    let c = solver.arena.alloc(
        &[!a, p.neg(), q.neg()],
        super::super::clause::Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.new_level();
    solver.assign(p.pos(), Reason::DECISION);
    solver.assign(q.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    solver
        .analyze(super::super::propagate::Conflict::Clause(
            c,
            ArtifactId::LOCAL,
        ))
        .unwrap();
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn driven_reason_clause_is_bumped_with_retained_quality() {
    // The reason clause c_r spans an activation level and the current level.
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let c = activation[2];
    let s = solver.new_var();
    let t = solver.new_var();
    let c_r = solver.arena.alloc(
        &[t.pos(), !c],
        super::super::clause::Kind::Learnt,
        4,
        ArtifactId::LOCAL,
    );
    solver.new_level();
    solver.assign(s.pos(), Reason::DECISION);
    solver.assign(t.pos(), Reason::clause(c_r, ArtifactId::LOCAL));
    solver.conflict_lits = vec![s.neg(), t.neg()];
    solver
        .analyze(super::super::propagate::Conflict::Lits(ArtifactId::LOCAL))
        .unwrap();
    assert_eq!(solver.arena.glue(c_r), 0);
}
#[test]
fn driven_learned_clause_is_stored_with_retained_quality() {
    // analyze learns a clause spanning activation levels and the current level; the stored
    // glue is the learned-clause measure (raw 2, quality 0).
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let a = activation[0];
    let p = solver.new_var();
    let q = solver.new_var();
    let c = solver.arena.alloc(
        &[!a, p.neg(), q.neg()],
        super::super::clause::Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.new_level();
    solver.assign(p.pos(), Reason::DECISION);
    solver.assign(q.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    solver
        .on_conflict(
            super::super::propagate::Conflict::Clause(c, ArtifactId::LOCAL),
            4,
        )
        .unwrap();
    assert_eq!(solver.learnts.len(), 1);
    let learnt = solver.learnts[0];
    assert_eq!(solver.arena.glue(learnt), 0);
}

#[test]
fn driven_theory_explanation_is_stored_with_retained_quality() {
    // The cached explanation spans an activation level and the current level.
    let (_session, mut solver, activation) = retained_theory_solver();
    activate_t(&mut solver, &activation);
    let b = activation[1];
    let target = solver.new_var();
    solver.set_theory_var(target);
    let x = solver.new_var();
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.assign(target.pos(), Reason::theory(solver.local_artifact));
    solver.theory_mut().explanation = Some((target.pos(), vec![b, x.pos()]));
    solver.explain_var(target, true).unwrap();
    let ReasonKind::Clause(c) = solver.reasons[target.index()].kind() else {
        panic!("explanation stored as a long clause")
    };
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn driven_theory_conflict_is_stored_with_retained_quality() {
    // The theory-conflict clause spans an activation level and the current level.
    let (_session, mut solver, activation) = retained_theory_solver();
    activate_t(&mut solver, &activation);
    let b = activation[1];
    let x = solver.new_var();
    let y = solver.new_var();
    solver.set_theory_var(x);
    solver.set_theory_var(y);
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.assign(y.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    solver.theory_mut().fire_conflict = Some(vec![x.pos(), y.pos(), b]);
    solver.theory_assert();
    let c = find_learnt(&solver, &[x.neg(), y.neg(), !b]);
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn driven_theory_lemma_is_stored_with_retained_quality() {
    // Two consequences at the level-3 activation level (quality 0) plus one at the current
    // level; three lits so the glue is kept (a 2-lit lemma stores as a binary). raw 1, quality 0.
    let (_session, mut solver, activation) = retained_theory_solver();
    activate_t(&mut solver, &activation);
    let w = solver.new_var();
    solver.assign(w.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    let v = solver.new_var();
    solver.assign(v.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    let x = solver.new_var();
    solver.set_theory_var(x);
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.theory_mut().fire_lemma = Some(vec![x.neg(), w.neg(), v.neg()]);
    solver.theory_assert();
    let c = find_learnt(&solver, &[x.neg(), w.neg(), v.neg()]);
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn fresh_conflict_clause_is_bumped_with_raw_glue() {
    // No retained context: the same conflict stores the raw measure, not quality.
    let mut solver = Solver::new_with_certificate(NoTheory, QualitySink);
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let p = solver.new_var();
    let q = solver.new_var();
    solver.new_level();
    solver.assign(a.pos(), Reason::DECISION);
    solver.new_level();
    solver.assign(b.pos(), Reason::DECISION);
    solver.new_level();
    solver.assign(c.pos(), Reason::DECISION);
    let clause = solver.arena.alloc(
        &[a.neg(), p.neg(), q.neg()],
        super::super::clause::Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.new_level();
    solver.assign(p.pos(), Reason::DECISION);
    solver.assign(q.pos(), Reason::binary(c.neg(), ArtifactId::LOCAL));
    solver
        .analyze(super::super::propagate::Conflict::Clause(
            clause,
            ArtifactId::LOCAL,
        ))
        .unwrap();
    assert_eq!(solver.arena.glue(clause), 1);
}

/// A root fact, two activation levels (the second with a consequence), then two search levels of
/// two literals each: the literals of all of them, in that order.
fn activation_levels<C: ConsumptionSink>(solver: &mut Solver<NoTheory, C>) -> Vec<Lit> {
    let root = solver.new_var().pos();
    solver.assign(root, Reason::DECISION);
    let activation = [solver.new_var().pos(), solver.new_var().pos()];
    solver.assumptions = activation.to_vec();
    activate(solver, &activation);
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    let mut clause = vec![root, activation[0], activation[1], consequence];
    for _ in 0..2 {
        solver.new_level();
        for _ in 0..2 {
            let lit = solver.new_var().pos();
            solver.assign(lit, Reason::DECISION);
            clause.push(lit);
        }
    }
    clause
}

#[test]
fn selector_quality_counts_activation_levels_as_base_facts() {
    let mut solver =
        Solver::new_with_certificate(NoTheory, crate::engine::unsat_core::SelectorSink::default());
    let mut clause = activation_levels(&mut solver);
    // The root level and the two search levels remain.
    let glue = solver.clause_quality_glue(&clause);
    assert_eq!(glue, 2);
    // A bump recounts raw levels and keeps the lower stored measure.
    let c = solver.arena.alloc(
        &clause,
        super::super::clause::Kind::Learnt,
        glue,
        ArtifactId::LOCAL,
    );
    solver.bump_clause_quality(c);
    assert_eq!(solver.arena.glue(c), 2);
    let unassigned = solver.new_var().pos();
    clause.push(unassigned);
    assert_eq!(solver.clause_quality_glue(&clause), 3);
}

#[test]
fn ordinary_quality_counts_activation_levels() {
    let mut solver = Solver::new_with_certificate(NoTheory, QualitySink);
    let clause = activation_levels(&mut solver);
    assert_eq!(solver.clause_quality_glue(&clause), 4);
}
