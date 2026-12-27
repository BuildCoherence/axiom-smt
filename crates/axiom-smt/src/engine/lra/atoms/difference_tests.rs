use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::query::CheckLimits;

use super::super::tests::{control, q};
use super::solver::{AtomSolver, Check};
use super::tests::{accepts, expression, intern};
use super::{AtomTable, Relation};

fn graph(table: AtomTable) -> AtomSolver {
    let mut solver = AtomSolver::new(table);
    solver.enable_difference(&control()).unwrap();
    solver
}

#[test]
fn difference_chain_is_decided_without_simplex_pivots() {
    let mut table = AtomTable::new(3).unwrap();
    let a = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let b = intern(
        &mut table,
        &[(1, "1"), (2, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let c = intern(&mut table, &[(2, "1")], Relation::LessEqual, "0");
    let mut solver = graph(table);
    for literal in [a, b, c] {
        solver.assert(literal).unwrap();
    }
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    assert_eq!(solver.pivots(), 0);
    let point = solver.model().unwrap();
    assert!(point.values[0].sub(&point.values[1]) <= q("-1"));
    assert!(point.values[1].sub(&point.values[2]) <= q("-1"));
}

#[test]
fn difference_cycle_conflict_has_checked_leaf_support() {
    let mut table = AtomTable::new(3).unwrap();
    let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "2");
    let b = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::LessEqual, "3");
    let c = intern(
        &mut table,
        &[(2, "1"), (0, "-1")],
        Relation::LessEqual,
        "-6",
    );
    let mut solver = graph(table);
    for literal in [a, b, c] {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver.check(&control(), 1).unwrap() else {
        panic!("negative cycle must conflict");
    };
    assert!(accepts(&solver, &explanation));
    assert_eq!(explanation.conflict.premises.len(), 3);
}

#[test]
fn difference_zero_sum_strict_cycle_conflicts_but_nonstrict_cycle_is_sat() {
    for relation in [Relation::Less, Relation::LessEqual] {
        let mut table = AtomTable::new(2).unwrap();
        let a = intern(&mut table, &[(0, "1"), (1, "-1")], relation, "0");
        let b = intern(&mut table, &[(1, "1"), (0, "-1")], Relation::LessEqual, "0");
        let mut solver = graph(table);
        solver.assert(a).unwrap();
        solver.assert(b).unwrap();
        match solver.check(&control(), 1).unwrap() {
            Check::Conflict { explanation, .. } if relation == Relation::Less => {
                assert!(accepts(&solver, &explanation))
            }
            Check::Feasible if relation == Relation::LessEqual => {}
            result => panic!("{relation:?}: {result:?}"),
        }
    }
}

#[test]
fn difference_models_preserve_small_strict_gaps_and_large_anchors() {
    let mut table = AtomTable::new(3).unwrap();
    let lower = intern(
        &mut table,
        &[(0, "1")],
        Relation::Greater,
        "1000000000000000000000000000000",
    );
    let upper = intern(
        &mut table,
        &[(0, "1")],
        Relation::Less,
        "1000000000000000000000000000000000000000001/1000000000000",
    );
    let equal = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::Equal,
        "1/999999999999999999999999",
    );
    let mut solver = graph(table);
    for literal in [lower, upper, equal] {
        solver.assert(literal).unwrap();
    }
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    let model = solver.model().unwrap();
    assert!(model.values[0] > q("1000000000000000000000000000000"));
    assert!(model.values[0] < q("1000000000000000000000000000000000000000001/1000000000000"));
    assert_eq!(
        model.values[0].sub(&model.values[1]),
        q("1/999999999999999999999999")
    );
    assert_eq!(model.values.len(), 3);
}

#[test]
fn difference_wide_strict_path_and_fractional_cycle_survive_pop() {
    let mut table = AtomTable::new(3).unwrap();
    let xy = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::LessEqual,
        "-9223372036854775807",
    );
    let yz = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::Less, "-2");
    let zx = intern(
        &mut table,
        &[(2, "1"), (0, "-1")],
        Relation::LessEqual,
        "18446744073709551617/2",
    );
    let yx = intern(
        &mut table,
        &[(1, "1"), (0, "-1")],
        Relation::LessEqual,
        "9223372036854775807",
    );
    let mut solver = graph(table);
    solver.assert(xy).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    solver.push();
    solver.assert(yz).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    let model = solver.model().unwrap();
    assert!(model.values[0].sub(&model.values[2]) < q("-9223372036854775809"));
    solver.assert(zx).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 1).unwrap() else {
        panic!("the fractional return edge closes a negative cycle");
    };
    assert!(accepts(&solver, &explanation));
    solver.pop(1).unwrap();
    solver.assert(yx).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    let model = solver.model().unwrap();
    assert_eq!(
        model.values[0].sub(&model.values[1]),
        q("-9223372036854775807")
    );
}

#[test]
fn difference_pop_restores_stronger_parallel_edges_and_pending_root_facts() {
    let mut table = AtomTable::new(2).unwrap();
    let weak = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "1");
    let strong = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let reverse = intern(&mut table, &[(1, "1"), (0, "-1")], Relation::LessEqual, "0");
    let mut solver = graph(table);
    solver.assert(weak).unwrap();
    solver.push();
    solver.assert(strong).unwrap();
    solver.assert(reverse).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 1).unwrap() else {
        panic!("strong cycle");
    };
    assert!(accepts(&solver, &explanation));
    solver.pop(1).unwrap();
    solver.assert(reverse).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    solver.push();
    solver.assert(strong).unwrap();
    assert!(matches!(
        solver.check(&control(), 1).unwrap(),
        Check::Conflict { .. }
    ));
    solver.pop(1).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
}

#[test]
fn difference_conflict_uses_strongest_delivered_parallel_bound() {
    let mut table = AtomTable::new(2).unwrap();
    let weak = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "0");
    let reverse = intern(
        &mut table,
        &[(1, "1"), (0, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let strong = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::LessEqual,
        "-2",
    );
    let mut solver = graph(table);
    for literal in [weak, reverse, strong] {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver.check(&control(), 1).unwrap() else {
        panic!("cycle");
    };
    assert!(accepts(&solver, &explanation));
    assert!(!explanation.clause.contains(&weak.complement()));
    assert!(explanation.clause.contains(&strong.complement()));
}

#[test]
fn difference_disequality_needs_a_strict_split_branch() {
    let mut table = AtomTable::new(2).unwrap();
    let equal = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::Equal, "0");
    let mut solver = graph(table);
    solver.assert(equal.complement()).unwrap();
    let Check::SplitNeeded { clause } = solver.check(&control(), 1).unwrap() else {
        panic!("split");
    };
    solver.assert(clause[0]).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    let model = solver.model().unwrap();
    assert_ne!(model.values[0], model.values[1]);
}

#[test]
fn difference_general_row_keeps_the_simplex_backend() {
    let mut table = AtomTable::new(2).unwrap();
    let row = intern(&mut table, &[(0, "1"), (1, "1")], Relation::LessEqual, "-1");
    let mut solver = graph(table);
    solver.assert(row).unwrap();
    assert!(matches!(
        solver.check(&control(), 1).unwrap(),
        Check::Incomplete { .. }
    ));
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert!(
        solver
            .model()
            .unwrap()
            .evaluate(&expression(&[(0, "1"), (1, "1")], "0"))
            .unwrap()
            <= q("-1")
    );
}

#[test]
fn difference_eligibility_checks_unused_sealed_rows() {
    let mut table = AtomTable::new(2).unwrap();
    let general = super::normalize(
        &expression(&[(0, "1"), (1, "1")], "0"),
        Relation::LessEqual,
        &expression(&[], "0"),
        2,
    )
    .unwrap();
    table.row_for(&general).unwrap();
    assert!(!graph(table).uses_difference());
}

#[test]
fn difference_interrupted_repair_has_no_partial_potential_changes() {
    for stop_at in 1..18 {
        let mut table = AtomTable::new(3).unwrap();
        let a = intern(
            &mut table,
            &[(0, "1"), (1, "-1")],
            Relation::LessEqual,
            "-1",
        );
        let b = intern(
            &mut table,
            &[(1, "1"), (2, "-1")],
            Relation::LessEqual,
            "-2",
        );
        let mut solver = graph(table);
        solver.assert(a).unwrap();
        solver.push();
        solver.assert(b).unwrap();
        let polls = Rc::new(Cell::new(0));
        let clock = polls.clone();
        let stopping = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                clock.set(clock.get() + 1);
                if clock.get() >= stop_at {
                    Duration::from_secs(2)
                } else {
                    Duration::ZERO
                }
            },
        );
        let result = solver.check(&stopping, 1).unwrap();
        assert!(matches!(
            result,
            Check::Stopped(StopReason::TimedOut) | Check::Feasible
        ));
        solver.pop(1).unwrap();
        assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
        let point = solver.model().unwrap();
        assert!(point.values[0].sub(&point.values[1]) <= q("-1"));
    }
}

#[test]
fn difference_pending_cycle_survives_only_the_scopes_that_keep_its_edge() {
    let mut table = AtomTable::new(3).unwrap();
    let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "0");
    let b = intern(
        &mut table,
        &[(1, "1"), (0, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let extra = intern(&mut table, &[(2, "1")], Relation::LessEqual, "0");
    let mut solver = graph(table);
    solver.assert(a).unwrap();
    solver.push();
    solver.assert(b).unwrap();
    assert!(matches!(
        solver.check(&control(), 1).unwrap(),
        Check::Conflict { .. }
    ));
    solver.push();
    solver.assert(extra).unwrap();
    solver.pop(1).unwrap();
    assert!(matches!(
        solver.check(&control(), 1).unwrap(),
        Check::Conflict { .. }
    ));
    solver.push();
    solver.assert(extra).unwrap();
    solver.pop(2).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
}

#[test]
fn difference_disequality_checks_the_concrete_epsilon_assignment() {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::Greater, "0");
    let upper = intern(&mut table, &[(0, "1")], Relation::Less, "2");
    let neq = intern(&mut table, &[(0, "1")], Relation::Distinct, "1/2");
    let mut solver = graph(table);
    for literal in [lower, upper] {
        solver.assert(literal).unwrap();
    }
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    assert_eq!(solver.model().unwrap().values[0], q("1/2"));
    solver.assert(neq).unwrap();
    let Check::SplitNeeded { clause } = solver.check(&control(), 1).unwrap() else {
        panic!("split");
    };
    assert!(matches!(
        solver.check(&control(), 1).unwrap(),
        Check::SplitNeeded { .. }
    ));
    solver.assert(clause[0]).unwrap();
    assert_eq!(solver.check(&control(), 1).unwrap(), Check::Feasible);
    assert_ne!(solver.model().unwrap().values[0], q("1/2"));
}

#[test]
fn difference_work_exhaustion_is_local_and_a_pop_can_start_a_fresh_attempt() {
    for allowance in 0..20 {
        let mut table = AtomTable::new(3).unwrap();
        let a = intern(
            &mut table,
            &[(0, "1"), (1, "-1")],
            Relation::LessEqual,
            "-1",
        );
        let b = intern(
            &mut table,
            &[(1, "1"), (2, "-1")],
            Relation::LessEqual,
            "-1",
        );
        let mut solver = graph(table);
        let budget = solver.limit_difference_work(allowance).unwrap();
        solver.push();
        solver.assert(a).unwrap();
        solver.assert(b).unwrap();
        let caller = control();
        let result = solver.check(&caller, 100).unwrap();
        assert!(caller.poll().is_ok());
        if result == (Check::DifferenceIncomplete(super::solver::DifferenceIncomplete::WorkBudget))
        {
            assert!(budget.exhausted());
        } else {
            assert_eq!(result, Check::Feasible);
        }
        solver.pop(1).unwrap();
        solver.limit_difference_work(usize::MAX);
        solver.assert(a).unwrap();
        solver.assert(b).unwrap();
        assert_eq!(solver.check(&caller, 100).unwrap(), Check::Feasible);
        let point = solver.model().unwrap();
        assert!(point.values[0].sub(&point.values[1]) <= q("-1"));
        assert!(point.values[1].sub(&point.values[2]) <= q("-1"));
    }
}

#[test]
fn difference_private_clones_share_work_but_preserve_original_assertions() {
    let mut table = AtomTable::new(1).unwrap();
    let a = intern(&mut table, &[(0, "1")], Relation::LessEqual, "-1");
    let mut solver = graph(table);
    let budget = solver.limit_difference_work(0).unwrap();
    let mut copy = solver.clone();
    copy.assert(a).unwrap();
    assert_eq!(
        copy.check(&control(), 100).unwrap(),
        Check::DifferenceIncomplete(super::solver::DifferenceIncomplete::WorkBudget)
    );
    assert!(budget.exhausted());
    assert!(solver.assertion_order().is_empty());
}

#[test]
fn difference_caller_stop_wins_over_the_local_work_budget() {
    let table = AtomTable::new(1).unwrap();
    let mut solver = graph(table);
    let budget = solver.limit_difference_work(0).unwrap();
    let caller = CheckControl::new(&crate::query::CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..crate::query::CheckLimits::default()
    });
    assert!(matches!(
        solver.check(&caller, 100).unwrap(),
        Check::Stopped(_)
    ));
    assert!(!budget.exhausted());
}

#[test]
fn difference_model_is_unavailable_until_a_final_check_builds_it() {
    let mut table = AtomTable::new(2).unwrap();
    let bound = intern(
        &mut table,
        &[(0, "1"), (1, "-1")],
        Relation::LessEqual,
        "-1",
    );
    let mut solver = graph(table);
    solver.assert(bound).unwrap();
    assert_eq!(
        solver
            .check_with(&control(), 100, super::solver::DisequalityTest::SplitOnly)
            .unwrap(),
        Check::Feasible
    );
    assert_eq!(solver.model(), Err(super::solver::Error::ModelUnavailable));
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    let model = solver.model().unwrap();
    assert!(model.values[0].sub(&model.values[1]) <= q("-1"));
}
