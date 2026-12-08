//! The by-hand tests the branch and bound slice proved on its test
//! driver: the all-integer normalization, the split rule, the clause
//! shape, and the hub-level budget and caller-stop answers.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::lra::atoms::solver::AtomSolver;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::{SolveResult, SolveUnknown};
use crate::engine::theory::plugin::{HubIncompleteReason, IncompleteKind};
use crate::exact::ExactInteger;
use crate::query::CheckLimits;

use super::table_tests::{control, input, model_of, solver, verify, ID, PIVOT_BUDGET};
use super::{
    choose_split_variable, companion_bound, normalize_all_integer_atom, one,
    original_assertions_hold, parse_row, q, split_clause_is_valid, two, AtomTable, CompanionBound,
    Expression as Expr, IntegerAtom, SplitDraws,
};

fn atom_form(terms: &[(u32, &str)], value: &str, relation: Relation) -> IntegerAtom {
    super::atom_form(terms, value, relation)
}

fn b1(relation: Relation, left: &[(u32, &str)], right: &str, sorts: &[bool]) -> IntegerAtom {
    let left_expression = Expression {
        terms: left
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        constant: q("0"),
    };
    let right_expression = Expression {
        terms: Vec::new(),
        constant: q(right),
    };
    let integer: BTreeSet<u32> = sorts
        .iter()
        .enumerate()
        .filter(|(_, is_integer)| **is_integer)
        .map(|(index, _)| u32::try_from(index).unwrap())
        .collect();
    normalize_all_integer_atom(
        &left_expression,
        relation,
        &right_expression,
        u32::try_from(sorts.len()).unwrap(),
        &integer,
    )
}

#[test]
fn less_equal_rounds_the_constant_down() {
    assert_eq!(
        b1(Relation::LessEqual, &[(0, "1")], "3/2", &[true]),
        atom_form(&[(0, "1")], "1", Relation::LessEqual)
    );
}

#[test]
fn greater_equal_rounds_the_constant_up() {
    assert_eq!(
        b1(Relation::GreaterEqual, &[(0, "1")], "3/2", &[true]),
        atom_form(&[(0, "1")], "2", Relation::GreaterEqual)
    );
}

#[test]
fn the_strict_upper_bound_loses_one() {
    assert_eq!(
        b1(Relation::Less, &[(0, "1")], "3/2", &[true]),
        atom_form(&[(0, "1")], "1", Relation::LessEqual)
    );
}

#[test]
fn the_strict_lower_bound_gains_one() {
    assert_eq!(
        b1(Relation::Greater, &[(0, "1")], "3/2", &[true]),
        atom_form(&[(0, "1")], "2", Relation::GreaterEqual)
    );
}

#[test]
fn a_strict_upper_bound_at_an_integer() {
    assert_eq!(
        b1(Relation::Less, &[(0, "1")], "3", &[true]),
        atom_form(&[(0, "1")], "2", Relation::LessEqual)
    );
}

#[test]
fn a_strict_lower_bound_at_an_integer() {
    assert_eq!(
        b1(Relation::Greater, &[(0, "1")], "3", &[true]),
        atom_form(&[(0, "1")], "4", Relation::GreaterEqual)
    );
}

#[test]
fn an_equality_missing_the_divisor_is_false() {
    assert_eq!(
        b1(Relation::Equal, &[(0, "2"), (1, "2")], "1", &[true, true]),
        IntegerAtom::False
    );
}

#[test]
fn an_equality_sharing_the_divisor_keeps_the_row() {
    assert_eq!(
        b1(Relation::Equal, &[(0, "2"), (1, "2")], "2", &[true, true]),
        atom_form(&[(0, "1"), (1, "1")], "1", Relation::Equal)
    );
}

#[test]
fn a_disequality_missing_the_divisor_is_true() {
    assert_eq!(
        b1(Relation::Distinct, &[(0, "1")], "3/2", &[true]),
        IntegerAtom::True
    );
}

#[test]
fn the_common_divisor_shrinks_the_row() {
    assert_eq!(
        b1(
            Relation::LessEqual,
            &[(0, "2"), (1, "4")],
            "6",
            &[true, true]
        ),
        atom_form(&[(0, "1"), (1, "2")], "3", Relation::LessEqual)
    );
}

#[test]
fn a_real_variable_is_left_to_the_solver() {
    assert_eq!(
        b1(
            Relation::LessEqual,
            &[(0, "1"), (1, "1")],
            "1",
            &[true, false]
        ),
        IntegerAtom::Mixed
    );
}

#[test]
fn a_constant_atom_is_decided() {
    assert_eq!(
        b1(Relation::LessEqual, &[], "1", &[true]),
        IntegerAtom::True
    );
    assert_eq!(
        b1(Relation::GreaterEqual, &[], "1", &[true]),
        IntegerAtom::False
    );
}

#[test]
fn the_split_prefers_the_smallest_span() {
    let model = vec![q("3/2"), q("5/2")];
    let lower = vec![Some(q("0")), Some(q("0"))];
    let upper = vec![Some(q("3")), Some(q("7"))];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        Some(0)
    );
}

#[test]
fn the_split_leaves_unbounded_variables_last() {
    let model = vec![q("3/2"), q("5/2")];
    let lower = vec![Some(q("0")), None];
    let upper = vec![Some(q("3")), None];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        Some(0)
    );
    let lower = vec![None, None];
    let upper = vec![None, None];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        Some(0)
    );
}

#[test]
fn unbounded_splits_take_the_most_fractional_then_draws_reach_every_candidate() {
    // Variable 1 is integral and variable 3 real: neither is ever split. Variables 0 and 4 lie at a half.
    let model = vec![q("1/2"), q("2"), q("7/3"), q("5/4"), q("-3/2")];
    let integer = [true, true, true, false, true];
    let unbounded = vec![None; model.len()];
    let picks = |draws: &mut SplitDraws, count: usize| -> Vec<usize> {
        (0..count)
            .map(|_| {
                choose_split_variable(&model, &integer, &unbounded, &unbounded, draws).unwrap()
            })
            .collect()
    };
    let mut draws = SplitDraws::new();
    assert!(picks(&mut draws, super::FRACTIONAL_SPLITS)
        .iter()
        .all(|&pick| pick == 0));
    let drawn = picks(&mut draws, 64);
    let mut again = SplitDraws::new();
    picks(&mut again, super::FRACTIONAL_SPLITS);
    assert_eq!(drawn, picks(&mut again, 64));
    let reached: BTreeSet<usize> = drawn.into_iter().collect();
    assert_eq!(reached, BTreeSet::from([0, 2, 4]));
}

#[test]
fn the_split_breaks_span_ties_by_variable_number() {
    let model = vec![q("3/2"), q("5/2")];
    let lower = vec![Some(q("0")), Some(q("1"))];
    let upper = vec![Some(q("4")), Some(q("5"))];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        Some(0)
    );
}

#[test]
fn the_split_ignores_integral_models() {
    let model = vec![q("2"), q("5/2")];
    let lower = vec![Some(q("1")), None];
    let upper = vec![Some(q("3")), None];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        Some(1)
    );
    let model = vec![q("2"), q("3")];
    assert_eq!(
        choose_split_variable(
            &model,
            &[true, true],
            &lower,
            &upper,
            &mut SplitDraws::new()
        ),
        None
    );
}

#[test]
fn the_trichotomy_skips_the_point_by_one_each_side() {
    let (upper, lower) = super::trichotomy(vec![(0, q("1"))], q("3"));
    assert_eq!(upper, atom_form(&[(0, "1")], "2", Relation::LessEqual));
    assert_eq!(lower, atom_form(&[(0, "1")], "4", Relation::GreaterEqual));
}

#[test]
fn the_branch_cut_is_the_bound_pair_at_the_floor() {
    let (upper, lower) = super::branch_cut(4, &q("11/4"));
    assert_eq!(upper, atom_form(&[(4, "1")], "2", Relation::LessEqual));
    assert_eq!(lower, atom_form(&[(4, "1")], "3", Relation::GreaterEqual));
}

#[test]
fn the_companion_of_a_bound_is_the_strict_next_one() {
    assert_eq!(
        companion_bound(&atom_form(&[(0, "1")], "3", Relation::LessEqual)),
        Some(CompanionBound {
            terms: vec![(0, q("1"))],
            value: q("4"),
            relation: Relation::GreaterEqual,
        }),
    );
    assert_eq!(
        companion_bound(&atom_form(&[(0, "1")], "3", Relation::GreaterEqual)),
        Some(CompanionBound {
            terms: vec![(0, q("1"))],
            value: q("2"),
            relation: Relation::LessEqual,
        }),
    );
}

#[test]
fn strict_relations_have_no_companion() {
    assert_eq!(
        companion_bound(&atom_form(&[(0, "1")], "3", Relation::Less)),
        None
    );
    assert_eq!(
        companion_bound(&atom_form(&[(0, "1")], "3", Relation::Greater)),
        None
    );
}

#[test]
fn the_branch_and_trichotomy_clauses_are_tautologies_over_the_integers() {
    let (upper, lower) = super::branch_cut(0, &q("11/4"));
    assert!(split_clause_is_valid(&upper, &lower, &one()));
    let (upper, lower) = super::trichotomy(vec![(0, q("1"))], q("3"));
    assert!(split_clause_is_valid(&upper, &lower, &two()));
}

#[test]
fn the_split_shape_pins_the_exact_gap() {
    // A bound pair at the point is the only one-point tautology.
    assert!(split_clause_is_valid(
        &b1(Relation::LessEqual, &[(0, "1")], "3", &[true]),
        &atom_form(&[(0, "1")], "4", Relation::GreaterEqual),
        &one(),
    ));
    // The trichotomy pair skips the point by exactly two.
    assert!(split_clause_is_valid(
        &atom_form(&[(0, "1")], "3", Relation::LessEqual),
        &atom_form(&[(0, "1")], "5", Relation::GreaterEqual),
        &two(),
    ));
    // One short of the point is not a tautology: the point itself holds
    // neither side.
    assert!(!split_clause_is_valid(
        &atom_form(&[(0, "1")], "3", Relation::LessEqual),
        &atom_form(&[(0, "1")], "4", Relation::GreaterEqual),
        &two(),
    ));
    // One past the point is not a tautology either: integer 4 holds
    // neither side.
    assert!(!split_clause_is_valid(
        &atom_form(&[(0, "1")], "3", Relation::LessEqual),
        &atom_form(&[(0, "1")], "6", Relation::GreaterEqual),
        &two(),
    ));
    // Equal bounds skip no point and close the gap at all.
    assert!(!split_clause_is_valid(
        &atom_form(&[(0, "1")], "3", Relation::LessEqual),
        &atom_form(&[(0, "1")], "3", Relation::GreaterEqual),
        &one(),
    ));
    // A pair over two terms is not a bound clause.
    assert!(!split_clause_is_valid(
        &atom_form(&[(0, "1"), (1, "1")], "3", Relation::LessEqual),
        &atom_form(&[(0, "1")], "4", Relation::GreaterEqual),
        &one(),
    ));
}

#[test]
fn the_solver_form_of_an_integer_atom_is_the_normalized_bound() {
    let (left, relation, right) =
        super::atom_solver_form(&atom_form(&[(0, "1")], "3", Relation::LessEqual));
    assert_eq!(
        left,
        Expr {
            terms: vec![(0, q("1"))],
            constant: q("0"),
        }
    );
    assert_eq!(relation, Relation::LessEqual);
    assert_eq!(
        right,
        Expr {
            terms: Vec::new(),
            constant: q("3"),
        }
    );
    let (left, relation, right) = super::atom_solver_form(&IntegerAtom::True);
    assert_eq!(left, Expr::zero());
    assert_eq!(relation, Relation::LessEqual);
    assert_eq!(
        right,
        Expr {
            terms: Vec::new(),
            constant: q("1"),
        }
    );
}

#[test]
fn current_bounds_read_the_asserted_literals() {
    let mut table = AtomTable::new(2).unwrap();
    let mut intern = |terms: &[(u32, &str)], relation: Relation, value: &str| {
        let left = Expression {
            terms: terms
                .iter()
                .map(|(variable, coefficient)| (*variable, q(coefficient)))
                .collect(),
            constant: q("0"),
        };
        let right = Expression {
            terms: Vec::new(),
            constant: q(value),
        };
        table.intern(&left, relation, &right).unwrap()
    };
    let literals = [
        intern(&[(0, "1")], Relation::LessEqual, "5"),
        intern(&[(0, "1")], Relation::GreaterEqual, "2"),
        intern(&[(1, "1")], Relation::LessEqual, "7"),
        intern(&[(1, "1")], Relation::GreaterEqual, "1"),
    ];
    let mut solver = AtomSolver::new(table);
    for literal in &literals {
        solver.assert(*literal).unwrap();
    }
    let (lower, upper) = super::current_bounds(&solver);
    assert_eq!(lower, [Some(q("2")), Some(q("1"))]);
    assert_eq!(upper, [Some(q("5")), Some(q("7"))]);
}

const B5_ROW: &str =
    "b5\tboxes\t4\tInt,Int,Int,Int\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat\t1,1,1,1";

#[test]
fn the_complement_of_an_asserted_row_is_recorded() {
    let row = parse_row("b1\tboxes\t1\tInt\tL:1:0:0:3\ta,0\t0\tsat\t3");
    let input = input(&row, 16);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(
        evidence.records.len(),
        2,
        "the asserted row and its complement"
    );
    let model = model_of(solver.theory(), &input);
    assert_eq!(model[0].denominator(), ExactInteger::from(1));
    assert!(original_assertions_hold(&row, &model));
    verify(solver.theory_mut());
}

#[test]
fn every_admitted_split_pair_keeps_its_exact_shape() {
    let row = parse_row(B5_ROW);
    let input = input(&row, 16);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert!(!evidence.admissions.is_empty(), "the row must branch");
    for (first, second, gap) in &evidence.admissions {
        let gap = if *gap == 1 { one() } else { two() };
        assert!(
            split_clause_is_valid(&evidence.records[first], &evidence.records[second], &gap),
            "admission {first} {second} left the split shape"
        );
    }
    assert_eq!(
        evidence.bound_clauses + evidence.disequality,
        evidence.checked_clauses
    );
    let model = model_of(solver.theory(), &input);
    for value in &model {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    assert!(original_assertions_hold(&row, &model));
    verify(solver.theory_mut());
}

#[test]
fn the_branch_budget_at_zero_returns_unknown() {
    let row = parse_row(B5_ROW);
    let input = input(&row, 0);
    let mut solver = solver(&row, input, control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LiaBranchBudget { branch_budget: 0 },
        })),
    );
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(evidence.branches, 0);
    assert_eq!(evidence.budget, 1);
}

#[test]
fn the_branch_budget_mid_problem_returns_unknown() {
    let row = parse_row(B5_ROW);
    let input = input(&row, 1);
    let mut solver = solver(&row, input, control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: ID,
            kind: IncompleteKind::LiaBranchBudget { branch_budget: 1 },
        })),
    );
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(evidence.branches, 1);
    assert_eq!(evidence.budget, 1);
}

#[test]
fn the_branch_budget_at_two_returns_sat_with_an_integer_model() {
    let row = parse_row(B5_ROW);
    let input = input(&row, 2);
    let mut solver = solver(&row, input.clone(), control(), PIVOT_BUDGET);
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
    let model = model_of(solver.theory(), &input);
    for value in &model {
        assert_eq!(value.denominator(), ExactInteger::from(1));
    }
    assert!(original_assertions_hold(&row, &model));
    let evidence = solver.theory().arithmetic(ID).lia_evidence();
    assert_eq!(evidence.branches, 2);
    assert_eq!(evidence.budget, 0);
    verify(solver.theory_mut());
}

#[test]
fn a_caller_stop_at_each_poll_returns_nothing_partial() {
    let row = parse_row(B5_ROW);
    let total = {
        let polls = Rc::new(Cell::new(0usize));
        let seen = polls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1_000)),
                cancellation: None,
            },
            move || {
                seen.set(seen.get() + 1);
                Duration::ZERO
            },
        ));
        let input = input(&row, 16);
        let mut solver = solver(&row, input, control, PIVOT_BUDGET);
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        polls.get()
    };
    assert!(total >= 2, "the search must poll the caller");
    for threshold in [1usize, total / 2, total] {
        let polls = Rc::new(Cell::new(0usize));
        let seen = polls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let poll = seen.get() + 1;
                seen.set(poll);
                if poll >= threshold {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ));
        let input = input(&row, 16);
        let mut solver = solver(&row, input, control, PIVOT_BUDGET);
        let answer = solver.solve(&[], &mut || false);
        assert_eq!(
            answer,
            SolveResult::Unknown,
            "stop at poll {threshold} of {total}"
        );
        assert_eq!(
            solver.unknown_reason(),
            Some(SolveUnknown::Incomplete(HubIncompleteReason {
                plugin: ID,
                kind: IncompleteKind::LraStopped(StopReason::TimedOut),
            })),
        );
        let evidence = solver.theory().arithmetic(ID).lia_evidence();
        assert!(
            !evidence.confirmed,
            "the stop is the caller's, not the theory's"
        );
    }
}

#[test]
fn negative_constants_round_toward_the_correct_integer_side() {
    assert_eq!(
        b1(Relation::LessEqual, &[(0, "1")], "-5/2", &[true]),
        atom_form(&[(0, "1")], "-3", Relation::LessEqual)
    );
    assert_eq!(
        b1(Relation::GreaterEqual, &[(0, "1")], "-5/2", &[true]),
        atom_form(&[(0, "1")], "-2", Relation::GreaterEqual)
    );
}

#[test]
fn negative_leading_coefficients_reverse_the_integer_bound() {
    assert_eq!(
        b1(Relation::LessEqual, &[(0, "-2")], "3", &[true]),
        atom_form(&[(0, "1")], "-1", Relation::GreaterEqual)
    );
}

#[test]
fn a_multiterm_inequality_rounds_a_constant_not_divisible_by_the_gcd() {
    assert_eq!(
        b1(
            Relation::LessEqual,
            &[(0, "2"), (1, "4")],
            "5",
            &[true, true]
        ),
        atom_form(&[(0, "1"), (1, "2")], "2", Relation::LessEqual)
    );
}

#[test]
fn negative_branch_cuts_use_the_mathematical_floor() {
    let (upper, lower) = super::branch_cut(4, &q("-7/2"));
    assert_eq!(upper, atom_form(&[(4, "1")], "-4", Relation::LessEqual));
    assert_eq!(lower, atom_form(&[(4, "1")], "-3", Relation::GreaterEqual));
    assert!(split_clause_is_valid(&upper, &lower, &one()));
}

#[test]
fn inline_floor_and_ceiling_match_the_exact_rounding() {
    use crate::exact::ExactRational;
    let numerators = [
        i64::MIN,
        i64::MIN + 1,
        -9,
        -7,
        -6,
        -1,
        0,
        1,
        6,
        7,
        9,
        i64::MAX - 1,
        i64::MAX,
    ];
    let denominators = [1, 2, 3, 7, i64::MAX];
    for &numerator in &numerators {
        for &denominator in &denominators {
            let value = ExactRational::new(
                ExactInteger::from(numerator),
                ExactInteger::from(denominator),
            )
            .unwrap();
            let exact = value.to_rug();
            let floor = ExactRational::from_rug(exact.clone().floor()).numerator();
            let ceiling = ExactRational::from_rug(exact.ceil()).numerator();
            assert_eq!(
                super::floor_of(&value),
                floor,
                "floor {numerator}/{denominator}"
            );
            assert_eq!(
                super::ceil_of(&value),
                ceiling,
                "ceiling {numerator}/{denominator}"
            );
        }
    }
}
