use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::lit::LBool;
use crate::engine::lra::atoms::solver::{AtomSolver, Check};
use crate::engine::sat::{SolveResult, SolveUnknown};
use crate::engine::theory::plugin::{
    CheckEffort, ExplanationStore, HubIncompleteReason, IncompleteKind, PluginCtx,
};
use crate::engine::theory::{FinalCheck, Theory, TheoryCtx, TheoryRequests};
use crate::query::{CancellationToken, CheckLimits};

use crate::engine::theory::plugin::TheoryPlugin;

use super::table_tests::{control, hub_of, input, model_of, solver, ID, PIVOT_BUDGET};
use super::{parse_row, q, AtomTable, Expression, LiaStep, Relation};

const FRACTIONAL_ROW: &str = "fractional\tboxes\t4\tInt,Int,Int,Int\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat\t1,1,1,1";

fn budget_stop(branch_budget: usize) -> SolveUnknown<HubIncompleteReason> {
    SolveUnknown::Incomplete(HubIncompleteReason {
        plugin: ID,
        kind: IncompleteKind::LiaBranchBudget { branch_budget },
    })
}

#[test]
fn a_fresh_control_resets_the_branch_budget_and_interrupt_on_one_hub() {
    let row = parse_row(FRACTIONAL_ROW);
    let input = input(&row, 1);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(solver.unknown_reason(), Some(budget_stop(1)));
    assert_eq!(solver.theory().arithmetic(ID).lia_evidence().branches, 1);
    solver.theory_mut().bind_arithmetic(input, control());
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(evidence.branches, 2);
    assert_eq!(evidence.budget, 1);
    assert!(evidence.confirmed);
}

#[test]
fn the_same_control_preserves_its_stop_across_two_solves_of_one_hub() {
    let row = parse_row(FRACTIONAL_ROW);
    let input = input(&row, 0);
    let mut solver = solver(&row, input, control(), PIVOT_BUDGET);
    for _ in 0..2 {
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
        assert_eq!(solver.unknown_reason(), Some(budget_stop(0)));
    }
    assert_eq!(solver.theory().arithmetic(ID).lia_evidence().budget, 1);
}

#[test]
fn a_new_control_recovers_from_a_cancelled_solve_on_one_hub() {
    let row = parse_row(FRACTIONAL_ROW);
    let input = input(&row, 16);
    let token = CancellationToken::new();
    let cancelled = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        timeout: None,
    }));
    let mut solver = solver(&row, input.clone(), cancelled, PIVOT_BUDGET);
    token.cancel();
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LraStopped(StopReason::Cancelled)
        }))
    );
    solver.theory_mut().bind_arithmetic(input, control());
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    assert!(solver.theory().arithmetic(ID).lia_evidence().confirmed);
}

fn latch_hub() -> (
    super::super::hub::TheoryHub<super::super::hub::Combined>,
    Rc<super::super::lra::Input>,
) {
    let row =
        parse_row("latch\tboxes\t2\tInt,Int\tG:1,0:0:0,0:0;E:2,0:0:0,1:1\ta,0;a,1\t0\tsat\t0,0");
    let input = input(&row, 16);
    (hub_of(input.clone(), control(), PIVOT_BUDGET), input)
}

#[test]
fn asserting_a_later_fact_clears_the_confirmed_integer_model() {
    let (mut hub, input) = latch_hub();
    let mut values = vec![LBool::Undef; 2 * hub.arithmetic(ID).atom_count()];
    let first = hub.atom_view(input.atoms[0].0).unwrap().lit;
    values[first.index()] = LBool::True;
    values[(!first).index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    hub.assert_lits(&[first], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    assert!(hub.arithmetic(ID).lia_evidence().confirmed);
    let later = hub.atom_view(input.atoms[1].0).unwrap().lit;
    values[later.index()] = LBool::True;
    values[(!later).index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    hub.assert_lits(&[later], &mut cx);
    assert!(!hub.arithmetic(ID).lia_evidence().confirmed);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut cx),
        FinalCheck::Done
    );
    assert!(!hub.arithmetic(ID).lia_evidence().confirmed);
}

#[test]
fn a_later_standard_check_clears_the_confirmed_integer_model() {
    let (mut hub, _) = latch_hub();
    let values = vec![LBool::Undef; 2 * hub.arithmetic(ID).atom_count()];
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    assert!(hub.arithmetic(ID).lia_evidence().confirmed);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut cx),
        FinalCheck::Done
    );
    assert!(!hub.arithmetic(ID).lia_evidence().confirmed);
}

/// A hub over bounds alone, after a final check over its first fact x >= 2: every relaxation
/// it reaches is integral, so the integer lane confirms the solver's own model.
fn confirmed_bounds_hub() -> (
    super::super::hub::TheoryHub<super::super::hub::Combined>,
    Rc<super::super::lra::Input>,
    Vec<LBool>,
) {
    let row = parse_row(
        "bounds\tboxes\t2\tInt,Int\tG:1,0:0:0,0:2;G:0,1:0:0,0:3;G:1,0:0:0,0:4\ta,0;a,1;a,2\t0\tsat\t4,3",
    );
    let input = input(&row, 16);
    let mut hub = hub_of(input.clone(), control(), PIVOT_BUDGET);
    let mut values = vec![LBool::Undef; 2 * hub.arithmetic(ID).atom_count()];
    let first = hub.atom_view(input.atoms[0].0).unwrap().lit;
    values[first.index()] = LBool::True;
    values[(!first).index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    hub.assert_lits(&[first], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    (hub, input, values)
}

#[test]
fn value_readout_borrows_the_confirmed_integral_model_equal_to_a_rebuilt_one() {
    let (mut hub, input, _) = confirmed_bounds_hub();
    let evidence = hub.arithmetic(ID).lia_evidence();
    assert!(evidence.confirmed);
    assert_eq!(evidence.branches, 0);
    let rebuilt = hub.arithmetic(ID).rebuilt_point();
    assert!(rebuilt.is_some());
    assert_eq!(evidence.point, rebuilt);
    let published = model_of(&hub, &input);
    hub.push_level();
    assert!(hub.arithmetic(ID).lia_evidence().confirmed);
    assert_eq!(
        hub.arithmetic(ID).lia_evidence().point,
        hub.arithmetic(ID).rebuilt_point()
    );
    assert_eq!(model_of(&hub, &input), published);
    hub.pop_levels(1);
    assert!(!hub.arithmetic(ID).lia_evidence().confirmed);
    for &term in &input.variables {
        assert!(hub.arithmetic(ID).value(term).is_none());
    }
}

#[test]
fn a_later_fact_withdraws_the_cached_integral_model_until_the_next_check_replaces_it() {
    let (mut hub, input, mut values) = confirmed_bounds_hub();
    let first = hub.arithmetic(ID).lia_evidence().point;
    let later: Vec<_> = input.atoms[1..]
        .iter()
        .map(|(atom, _)| hub.atom_view(*atom).unwrap().lit)
        .collect();
    for lit in &later {
        values[lit.index()] = LBool::True;
        values[(!*lit).index()] = LBool::False;
    }
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    hub.assert_lits(&later, &mut cx);
    for &term in &input.variables {
        assert!(hub.arithmetic(ID).value(term).is_none());
    }
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Done);
    let evidence = hub.arithmetic(ID).lia_evidence();
    assert!(evidence.confirmed);
    assert_eq!(evidence.point, hub.arithmetic(ID).rebuilt_point());
    assert_eq!(evidence.branches, 0);
    assert_ne!(evidence.point, first);
    assert_eq!(model_of(&hub, &input), vec![q("4"), q("3")]);
}

#[test]
fn a_fact_delivered_before_any_check_withdraws_the_cached_integral_model() {
    let (mut hub, input, values) = confirmed_bounds_hub();
    assert!(hub.arithmetic(ID).lia_evidence().confirmed);
    let (later, _) = input.atoms[1];
    let positive = !hub.atom_view(later).unwrap().lit.is_negated();
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 64);
    let mut store = ExplanationStore::default();
    let mut plugin_cx = PluginCtx::new(ID, &mut cx, &mut store);
    hub.arithmetic_mut(ID)
        .assert_fact(later, positive, &mut plugin_cx);
    assert!(!hub.arithmetic(ID).lia_evidence().confirmed);
    for &term in &input.variables {
        assert!(hub.arithmetic(ID).value(term).is_none());
    }
}

fn stops_at_poll(threshold: usize) -> (CheckControl, Rc<Cell<usize>>) {
    let polls = Rc::new(Cell::new(0));
    let seen = polls.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            seen.set(seen.get() + 1);
            if seen.get() >= threshold {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    (control, polls)
}

#[test]
fn a_stop_inside_the_branch_bound_rescan_returns_the_caller_reason() {
    let mut table = AtomTable::new(1).unwrap();
    let variable = Expression {
        terms: vec![(0, q("1"))],
        constant: q("0"),
    };
    let lower = table
        .intern(
            &variable,
            Relation::GreaterEqual,
            &Expression {
                terms: Vec::new(),
                constant: q("1/2"),
            },
        )
        .unwrap();
    let mut assertions = vec![lower];
    for bound in 1..=128 {
        assertions.push(
            table
                .intern(
                    &variable,
                    Relation::LessEqual,
                    &Expression {
                        terms: Vec::new(),
                        constant: q(&bound.to_string()),
                    },
                )
                .unwrap(),
        );
    }
    let mut solver = AtomSolver::new(table);
    for literal in assertions {
        solver.assert(literal).unwrap();
    }
    assert!(matches!(
        solver.check(&control(), PIVOT_BUDGET).unwrap(),
        Check::Feasible
    ));
    let (control, polls) = stops_at_poll(2);
    assert!(matches!(
        super::step(&solver, &[true], 10, &control),
        LiaStep::Stopped(StopReason::TimedOut)
    ));
    assert_eq!(polls.get(), 2);
}

#[test]
fn coefficient_gcd_work_observes_counted_construction_polls() {
    let variables = 128;
    let integer: BTreeSet<_> = (0..variables).collect();
    let expression = Expression {
        terms: (0..variables).map(|variable| (variable, q("2"))).collect(),
        constant: q("0"),
    };
    let (control, polls) = stops_at_poll(8);
    assert_eq!(
        super::normalize_all_integer_atom_controlled(
            &expression,
            Relation::LessEqual,
            &Expression {
                terms: Vec::new(),
                constant: q("1")
            },
            variables,
            &integer,
            &control
        ),
        Err(StopReason::TimedOut)
    );
    assert_eq!(polls.get(), 8);
}

#[test]
fn incremental_bounds_preserve_branch_choices_across_backtracking() {
    let row = parse_row("cache\tboxes\t4\tInt,Int,Int,Int\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1;G:1,0,0,0:0:0,0,0,0:0;L:1,0,0,0:0:0,0,0,0:10;G:0,0,1,0:0:0,0,0,0:0;L:0,0,1,0:0:0,0,0,0:20;L:0,0,1,0:0:0,0,0,0:2\ta,0;a,1;a,2;a,3;a,4;a,5;a,6\t0,1,2,3,4,5\tsat\t1,1,1,1");
    let input = input(&row, 16);
    let mut hub = hub_of(input.clone(), control(), PIVOT_BUDGET);
    let mut values = vec![LBool::Undef; 2 * hub.arithmetic(ID).atom_count()];
    let literals: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| hub.atom_view(*atom).unwrap().lit)
        .collect();
    for &literal in &literals[..6] {
        values[literal.index()] = LBool::True;
        values[(!literal).index()] = LBool::False;
    }
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 128);
    hub.assert_lits(&literals[..6], &mut cx);
    hub.push_level();
    let later = literals[6];
    values[later.index()] = LBool::True;
    values[(!later).index()] = LBool::False;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 128);
    hub.assert_lits(&[later, literals[2]], &mut cx);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Progress);
    let first = hub.arithmetic(ID).lia_evidence();
    assert_eq!(first.admissions.len(), 1);
    let super::IntegerAtom::Atom { terms, .. } = &first.records[&first.admissions[0].0] else {
        panic!("branch atom")
    };
    assert_eq!(terms, &vec![(2, q("1"))]);
    hub.pop_levels(1);
    values[later.index()] = LBool::Undef;
    values[(!later).index()] = LBool::Undef;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 128);
    assert_eq!(hub.final_check(&mut cx), FinalCheck::Progress);
    let second = hub.arithmetic(ID).lia_evidence();
    assert_eq!(second.admissions.len(), 2);
    let super::IntegerAtom::Atom { terms, .. } = &second.records[&second.admissions[1].0] else {
        panic!("branch atom")
    };
    assert_eq!(terms, &vec![(0, q("1"))]);
}
