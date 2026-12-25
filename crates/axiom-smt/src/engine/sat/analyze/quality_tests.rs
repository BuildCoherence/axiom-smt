//! Clause quality and reason activity, with assumptions counted as ordinary levels and, for the
//! unsat-core selector sink, as base facts.

use super::super::clause::Kind;
use super::super::observe::WireTheory;
use super::super::propagate::Conflict;
use super::*;
use crate::engine::theory::NoTheory;
use crate::engine::unsat_core::SelectorSink;

fn activate<T: Theory, C: ConsumptionSink>(solver: &mut Solver<T, C>, activation: &[Lit]) {
    solver.assumptions = activation.to_vec();
    for &lit in activation {
        solver.new_level();
        solver.assign(lit, Reason::DECISION);
    }
}

/// A selector solver at three activation levels, one assumption each.
fn selector_solver<T: Theory>(theory: T) -> (Solver<T, SelectorSink>, [Lit; 3]) {
    let mut solver = Solver::new_with_certificate(theory, SelectorSink::default());
    let activation = [(); 3].map(|()| solver.new_var().pos());
    activate(&mut solver, &activation);
    (solver, activation)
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

#[test]
fn ordinary_quality_with_assumptions_keeps_raw_glue() {
    let mut solver = Solver::new(NoTheory);
    let assumptions = [solver.new_var().pos(), solver.new_var().pos()];
    activate(&mut solver, &assumptions);
    assert_eq!(solver.clause_quality_glue(&assumptions), 1);
    let c = solver
        .arena
        .alloc(&assumptions, Kind::Learnt, 5, ArtifactId::LOCAL);
    solver.bump_clause(c);
    assert_eq!(solver.arena.glue(c), 1);
}

#[test]
fn bumping_does_not_raise_glue_or_mark_original_clauses() {
    let mut solver = Solver::new(NoTheory);
    let clause = [(); 5].map(|()| solver.new_var().pos());
    activate(&mut solver, &clause);
    let learnt = solver
        .arena
        .alloc(&clause, Kind::Learnt, 3, ArtifactId::LOCAL);
    solver.bump_clause(learnt);
    assert_eq!(solver.arena.glue(learnt), 3);
    assert_eq!(solver.arena.used(learnt), MAX_USED);
    let original = solver
        .arena
        .alloc(&clause, Kind::Original, 6, ArtifactId::LOCAL);
    solver.bump_clause(original);
    assert_eq!(solver.arena.glue(original), 6);
    assert_eq!(solver.arena.used(original), 0);
}

#[test]
fn conflict_clause_is_bumped_with_raw_glue() {
    let mut solver = Solver::new(NoTheory);
    let [a, b, c] = [(); 3].map(|()| solver.new_var().pos());
    activate(&mut solver, &[a, b, c]);
    solver.assumptions.clear();
    let p = solver.new_var();
    let q = solver.new_var();
    let clause = solver
        .arena
        .alloc(&[!a, p.neg(), q.neg()], Kind::Learnt, 5, ArtifactId::LOCAL);
    solver.new_level();
    solver.assign(p.pos(), Reason::DECISION);
    solver.assign(q.pos(), Reason::binary(!c, ArtifactId::LOCAL));
    solver
        .analyze(Conflict::Clause(clause, ArtifactId::LOCAL))
        .unwrap();
    assert_eq!(solver.arena.glue(clause), 1);
}

#[test]
fn reason_activity_keeps_assumptions() {
    let mut solver = Solver::new(NoTheory);
    let assumption = solver.new_var().pos();
    activate(&mut solver, &[assumption]);
    solver.bump_reason_lit(assumption);
    assert_eq!(solver.analyzed, [assumption.var().0]);
}

#[test]
fn analysis_activity_keeps_assumptions_and_their_consequences() {
    let mut solver = Solver::new(NoTheory);
    let assumption = solver.new_var().pos();
    activate(&mut solver, &[assumption]);
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    solver.evsids = false;
    solver.analyzed = vec![assumption.var().0, consequence.var().0];
    let stamps = [assumption, consequence].map(|lit| solver.vmtf.stamp(lit.var().0));
    solver.bump_analyzed();
    for (lit, stamp) in [assumption, consequence].into_iter().zip(stamps) {
        assert!(solver.scores.score(lit.var().0) > 0.0);
        assert!(solver.vmtf.stamp(lit.var().0) > stamp);
    }
}

/// A root fact, two activation levels (the second with a consequence), then two search levels of
/// two literals each: the literals of all of them, in that order.
fn activation_levels<C: ConsumptionSink>(solver: &mut Solver<NoTheory, C>) -> Vec<Lit> {
    let root = solver.new_var().pos();
    solver.assign(root, Reason::DECISION);
    let activation = [solver.new_var().pos(), solver.new_var().pos()];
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
fn ordinary_quality_counts_activation_levels() {
    let mut solver = Solver::new(NoTheory);
    let clause = activation_levels(&mut solver);
    assert_eq!(solver.clause_quality_glue(&clause), 4);
}

#[test]
fn selector_quality_counts_activation_levels_as_base_facts() {
    let mut solver = Solver::new_with_certificate(NoTheory, SelectorSink::default());
    let mut clause = activation_levels(&mut solver);
    // The root level and the two search levels remain.
    let glue = solver.clause_quality_glue(&clause);
    assert_eq!(glue, 2);
    // A bump recounts raw levels and keeps the lower stored measure.
    let c = solver
        .arena
        .alloc(&clause, Kind::Learnt, glue, ArtifactId::LOCAL);
    solver.bump_clause(c);
    assert_eq!(solver.arena.glue(c), 2);
    let unassigned = solver.new_var().pos();
    clause.push(unassigned);
    assert_eq!(solver.clause_quality_glue(&clause), 3);
}

// Each clause below spans an activation level and the current level: raw glue at least 1, selector
// quality 0.

#[test]
fn learned_clause_is_stored_with_selector_quality() {
    let (mut solver, activation) = selector_solver(NoTheory);
    let p = solver.new_var();
    let q = solver.new_var();
    let c = solver.arena.alloc(
        &[!activation[0], p.neg(), q.neg()],
        Kind::Learnt,
        5,
        ArtifactId::LOCAL,
    );
    solver.new_level();
    solver.assign(p.pos(), Reason::DECISION);
    solver.assign(q.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    solver
        .on_conflict(Conflict::Clause(c, ArtifactId::LOCAL), 4)
        .unwrap();
    assert_eq!(solver.learnts.len(), 1);
    assert_eq!(solver.arena.glue(solver.learnts[0]), 0);
}

#[test]
fn theory_explanation_is_stored_with_selector_quality() {
    let (mut solver, activation) = selector_solver(WireTheory::default());
    let target = solver.new_var();
    solver.set_theory_var(target);
    let x = solver.new_var();
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.assign(target.pos(), Reason::theory(solver.local_artifact));
    solver.theory_mut().explanation = Some((target.pos(), vec![activation[1], x.pos()]));
    solver.explain_var(target, true).unwrap();
    let ReasonKind::Clause(c) = solver.reasons[target.index()].kind() else {
        panic!("explanation stored as a long clause")
    };
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn theory_conflict_is_stored_with_selector_quality() {
    let (mut solver, activation) = selector_solver(WireTheory::default());
    let x = solver.new_var();
    let y = solver.new_var();
    solver.set_theory_var(x);
    solver.set_theory_var(y);
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.assign(y.pos(), Reason::binary(!activation[2], ArtifactId::LOCAL));
    solver.theory_mut().fire_conflict = Some(vec![x.pos(), y.pos(), activation[1]]);
    solver.theory_assert();
    let c = find_learnt(&solver, &[x.neg(), y.neg(), !activation[1]]);
    assert_eq!(solver.arena.glue(c), 0);
}

#[test]
fn theory_lemma_is_stored_with_selector_quality() {
    let (mut solver, activation) = selector_solver(WireTheory::default());
    let [w, v] = [(); 2].map(|()| {
        let consequence = solver.new_var();
        solver.assign(
            consequence.pos(),
            Reason::binary(!activation[2], ArtifactId::LOCAL),
        );
        consequence
    });
    let x = solver.new_var();
    solver.set_theory_var(x);
    solver.new_level();
    solver.assign(x.pos(), Reason::DECISION);
    solver.theory_mut().fire_lemma = Some(vec![x.neg(), w.neg(), v.neg()]);
    solver.theory_assert();
    let c = find_learnt(&solver, &[x.neg(), w.neg(), v.neg()]);
    assert_eq!(solver.arena.glue(c), 0);
}
