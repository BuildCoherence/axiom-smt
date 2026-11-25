use super::*;
use crate::check_control::{CheckControl, ResourceKind};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn bve_unused_variables_receive_no_decisions_and_keep_original_model_slots() {
    let clauses = vec![
        vec![Var(0).pos(), Var(1).pos()],
        vec![Var(0).neg(), Var(1).pos()],
    ];
    let mut solver = solver_with(NoTheory, 4, &clauses);
    let mut compact = solver_with(NoTheory, 2, &clauses);
    assert!(solver
        .exclude_eliminated_variables(&[Var(2), Var(3)], &control())
        .unwrap());
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(compact.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.stats().decisions, compact.stats().decisions);
    assert_eq!(solver.stats().conflicts, compact.stats().conflicts);
    assert_eq!(solver.stats().propagations, compact.stats().propagations);
    assert_eq!(solver.num_vars(), 4);
    for variable in [Var(2), Var(3)] {
        assert_eq!(solver.model_value(variable.pos()), LBool::Undef);
    }
    for variable in [Var(0), Var(1)] {
        assert_eq!(
            solver.model_value(variable.pos()),
            compact.model_value(variable.pos())
        );
    }
}

#[test]
fn bve_excluded_variables_survive_modes_restarts_and_backtracks() {
    let mut solver = solver_with(NoTheory, 4, &vec![]);
    assert!(solver
        .exclude_eliminated_variables(&[Var(0), Var(2)], &control())
        .unwrap());
    let mut seen_evsids = false;
    let mut seen_vmtf = false;
    for _ in 0..8 {
        seen_evsids |= solver.evsids;
        seen_vmtf |= !solver.evsids;
        for _ in 0..2 {
            assert!(matches!(solver.decide(), Decision::Assigned));
            let variable = solver.trail.last().unwrap().var();
            assert!(variable == Var(1) || variable == Var(3));
        }
        assert!(matches!(solver.decide(), Decision::Complete));
        assert!(solver.value(Var(0).pos()).is_undef());
        assert!(solver.value(Var(2).pos()).is_undef());
        solver.restart();
        solver.backtrack(0);
        solver.switch_mode();
    }
    assert!(seen_evsids && seen_vmtf);
    assert_eq!(solver.stats().decisions, 16);
}

#[test]
fn bve_vmtf_unlink_handles_first_middle_last_and_empty_queues() {
    for excluded in [vec![Var(0), Var(2), Var(3)], vec![Var(3), Var(0), Var(2)]] {
        let mut solver = solver_with(NoTheory, 4, &vec![]);
        assert!(solver
            .exclude_eliminated_variables(&excluded, &control())
            .unwrap());
        solver.switch_mode();
        assert!(!solver.evsids);
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail.last().unwrap().var(), Var(1));
        assert!(matches!(solver.decide(), Decision::Complete));
    }
    for focused in [false, true] {
        let mut solver = solver_with(NoTheory, 2, &vec![]);
        assert!(solver
            .exclude_eliminated_variables(&[Var(0), Var(1)], &control())
            .unwrap());
        if focused {
            solver.switch_mode();
        }
        assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
        assert_eq!(solver.stats().decisions, 0);
        assert_eq!(solver.model_value(Var(0).pos()), LBool::Undef);
        assert_eq!(solver.model_value(Var(1).pos()), LBool::Undef);
    }
}

#[test]
fn bve_exclusion_vetoes_frozen_theory_used_or_assigned_variables_atomically() {
    let control = control();
    let mut frozen = solver_with(NoTheory, 3, &vec![]);
    frozen.freeze_var(Var(1));
    assert!(!frozen
        .exclude_eliminated_variables(&[Var(0), Var(1)], &control)
        .unwrap());
    assert!(frozen.excluded_decisions.is_empty());
    assert_eq!(frozen.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(frozen.stats().decisions, 3);

    let mut theory = solver_with(NoTheory, 2, &vec![]);
    theory.set_theory_var(Var(0));
    assert!(!theory
        .exclude_eliminated_variables(&[Var(0)], &control)
        .unwrap());

    for clauses in [
        vec![vec![Var(0).pos(), Var(1).pos()]],
        vec![vec![Var(0).pos(), Var(1).pos(), Var(2).pos()]],
        vec![vec![Var(0).pos()]],
    ] {
        let mut solver = solver_with(NoTheory, 3, &clauses);
        assert!(!solver
            .exclude_eliminated_variables(&[Var(0)], &control)
            .unwrap());
        assert!(solver.excluded_decisions.is_empty());
    }

    let mut active = solver_with(NoTheory, 2, &vec![]);
    assert!(matches!(active.decide(), Decision::Assigned));
    assert!(!active
        .exclude_eliminated_variables(&[Var(1)], &control)
        .unwrap());
    assert!(active.excluded_decisions.is_empty());
}

#[test]
fn bve_exclusion_vetoes_invalid_repeated_and_reused_requests() {
    let control = control();
    for variables in [vec![Var(2)], vec![Var(0), Var(0)]] {
        let mut solver = solver_with(NoTheory, 2, &vec![]);
        assert!(!solver
            .exclude_eliminated_variables(&variables, &control)
            .unwrap());
        assert!(solver.excluded_decisions.is_empty());
    }
    let mut solver = solver_with(NoTheory, 2, &vec![]);
    assert!(solver
        .exclude_eliminated_variables(&[Var(0)], &control)
        .unwrap());
    assert!(!solver
        .exclude_eliminated_variables(&[Var(1)], &control)
        .unwrap());
    let mut reused = solver_with(NoTheory, 2, &vec![]);
    assert_eq!(reused.solve(&[], &mut never()), SolveResult::Sat);
    assert!(!reused
        .exclude_eliminated_variables(&[Var(0)], &control)
        .unwrap());
}

#[test]
fn bve_exclusion_preserves_bound_stops_without_publishing_a_mask() {
    let mut solver = solver_with(NoTheory, 2, &vec![]);
    let control = control();
    let expected = control.exhaust(ResourceKind::Steps).unwrap_err();
    assert_eq!(
        solver.exclude_eliminated_variables(&[Var(0)], &control),
        Err(expected)
    );
    assert!(solver.excluded_decisions.is_empty());
}
