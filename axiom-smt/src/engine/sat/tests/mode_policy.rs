use super::*;
use crate::check_control::CheckControl;

fn reduced_solver() -> Solver<NoTheory> {
    let mut solver = solver_with(NoTheory, 4, &vec![]);
    assert!(solver
        .exclude_eliminated_variables(&[Var(3)], &CheckControl::new(&CheckLimits::default()))
        .unwrap());
    solver
}

#[test]
fn reduced_search_selects_focused_vmtf_after_exclusion() {
    let mut solver = reduced_solver();
    assert!(solver.stable && solver.use_scores());
    solver.scores.bump(0);
    solver.focus_reduced_search();
    assert!(!solver.stable);
    assert!(!solver.use_scores());
    assert_eq!(solver.stats.mode_switches, 0);
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert_eq!(solver.trail.last().map(|lit| lit.var()), Some(Var(2)));
    assert!(solver.value(Var(3).pos()).is_undef());
}

#[test]
fn reduced_modes_use_vmtf_in_every_focused_phase() {
    let mut solver = reduced_solver();
    solver.scores.bump(0);
    solver.focus_reduced_search();
    for stable in [true, false, true, false] {
        solver.switch_mode();
        assert_eq!(solver.stable, stable);
        assert_eq!(solver.use_scores(), stable);
        let expected = if stable { Var(0) } else { Var(2) };
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail.last().map(|lit| lit.var()), Some(expected));
        assert!(solver.value(Var(3).pos()).is_undef());
    }
}

#[test]
fn unselected_search_retains_stable_start_and_alternating_focused_scores() {
    let mut solver = Solver::new(NoTheory);
    for _ in 0..3 {
        solver.new_var();
    }
    assert!(solver.stable && solver.use_scores());
    for (stable, scores) in [(false, false), (true, true), (false, true), (true, true)] {
        solver.switch_mode();
        assert_eq!(solver.stable, stable);
        assert_eq!(solver.use_scores(), scores);
    }
}
