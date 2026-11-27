use super::*;

fn ranked_solver() -> Solver<NoTheory> {
    let clauses = vec![vec![Var(0).neg(), Var(3).pos()]];
    let mut solver = solver_with(NoTheory, 6, &clauses);
    for (variable, bumps) in [(0, 4), (1, 3), (2, 1), (5, 2)] {
        for _ in 0..bumps {
            solver.scores.bump(variable);
        }
    }
    for variable in [0, 1, 2] {
        solver.new_level();
        solver.assign(Var(variable).pos(), Reason::DECISION);
        assert!(solver.propagate_to_unit_reasons().is_none());
    }
    assert_eq!(
        solver.trail,
        [Var(0).pos(), Var(3).pos(), Var(1).pos(), Var(2).pos()]
    );
    solver
}

#[test]
fn stable_restart_discards_ranked_prefix_and_its_propagations() {
    let mut solver = ranked_solver();
    solver.restart();
    assert_eq!(solver.decision_level(), 0);
    assert!(solver.trail.is_empty());
    assert_eq!(solver.stats.restarts, 1);
    assert!(solver.value(Var(2).pos()).is_undef());
    assert!(solver.propagate_to_unit_reasons().is_none());
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert!(
        solver.model_value(Var(0).neg()).is_true() || solver.model_value(Var(3).pos()).is_true()
    );
}

#[test]
fn stable_restart_keeps_assumption_policy_with_a_reusable_prefix() {
    for keep in [false, true] {
        let mut solver = ranked_solver();
        solver.assumptions = vec![Var(0).pos(), Var(0).pos()];
        solver.keep_assumption_levels(keep);
        solver.restart();
        assert_eq!(solver.decision_level(), if keep { 2 } else { 0 });
        assert_eq!(
            solver.solve(&[Var(0).neg()], &mut never()),
            SolveResult::Sat
        );
        assert!(solver.model_value(Var(0).neg()).is_true());
    }
}

#[test]
fn stable_restart_discards_decisions_above_kept_dummy_assumptions() {
    let mut solver = solver_with(NoTheory, 5, &vec![vec![Var(0).pos()]]);
    solver.assumptions = vec![Var(0).pos(), Var(0).pos()];
    solver.keep_assumption_levels(true);
    solver.new_level();
    solver.new_level();
    solver.scores.bump(1);
    solver.scores.bump(1);
    solver.scores.bump(4);
    solver.new_level();
    solver.assign(Var(1).pos(), Reason::DECISION);
    solver.new_level();
    solver.assign(Var(2).pos(), Reason::DECISION);
    solver.restart();
    assert_eq!(solver.decision_level(), 2);
    assert!(solver.value(Var(0).pos()).is_true());
    assert!(solver.value(Var(1).pos()).is_undef());
    assert!(solver.value(Var(2).pos()).is_undef());
}

#[test]
fn focused_restart_still_reuses_with_unkept_assumptions() {
    let mut solver = ranked_solver();
    solver.stable = false;
    solver.assumptions = vec![Var(0).pos()];
    solver.keep_assumption_levels(false);
    solver.restart();
    assert_eq!(solver.decision_level(), 2);
}

#[test]
fn retained_model_decisions_survive_restart_and_next_choice_reads_current_phase() {
    let mut solver = Solver::new(ModelPhase {
        phase: true,
        queried: Cell::new(None),
    });
    solver.stable = false;
    for _ in 0..6 {
        solver.new_var();
    }
    for (variable, bumps) in [(0, 4), (1, 3), (2, 1)] {
        for _ in 0..bumps {
            solver.scores.bump(variable);
        }
    }
    for variable in [0, 1, 2] {
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail.last(), Some(&Var(variable).pos()));
        assert_eq!(solver.theory().queried.get(), Some(Var(variable)));
        assert!(solver.propagate_to_unit_reasons().is_none());
    }
    solver.scores.bump(5);
    solver.scores.bump(5);
    solver.theory_mut().phase = false;
    solver.theory().queried.set(None);
    solver.restart();
    assert_eq!(solver.trail, [Var(0).pos(), Var(1).pos()]);
    assert_eq!(solver.decision_level(), 2);
    assert_eq!(solver.theory().queried.get(), None);
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert_eq!(solver.trail, [Var(0).pos(), Var(1).pos(), Var(5).neg()]);
    assert_eq!(solver.theory().queried.get(), Some(Var(5)));
}
