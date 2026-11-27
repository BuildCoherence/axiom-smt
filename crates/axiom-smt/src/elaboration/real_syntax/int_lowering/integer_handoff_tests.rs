use super::tests::decide;
use super::{run, Limits, Outcome};
use crate::check_control::CheckControl;
use crate::engine::lra::atoms::loop_tests::{InputAtom, Node, Problem};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::engine::theory::lra::integer_join::{check, check_integer, JoinAnswer, JoinBudget};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::CheckLimits;
use std::rc::Rc;
const PIVOT_BUDGET: usize = 100_000;

fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

fn constant(text: &str) -> Expression {
    Expression {
        terms: Vec::new(),
        constant: q(text),
    }
}

fn variable(index: u32) -> Expression {
    Expression {
        terms: vec![(index, q("1"))],
        constant: q("0"),
    }
}

fn problem(
    variables: u32,
    atoms: Vec<InputAtom>,
    nodes: Vec<Node>,
    assertions: Vec<usize>,
) -> Problem {
    Problem {
        identity: "source".into(),
        group: "native".into(),
        variables,
        atoms,
        nodes,
        assertions,
        expected: SolveResult::Unknown,
    }
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn exact_problem() -> Problem {
    problem(
        1,
        vec![InputAtom {
            left: variable(0),
            relation: Relation::Equal,
            right: constant("1/3"),
        }],
        vec![Node::Atom(0)],
        vec![0],
    )
}

fn integer_interval(left: &str, right: &str) -> Problem {
    problem(
        1,
        vec![
            InputAtom {
                left: variable(0),
                relation: Relation::Greater,
                right: constant(left),
            },
            InputAtom {
                left: variable(0),
                relation: Relation::Less,
                right: constant(right),
            },
        ],
        vec![Node::Atom(0), Node::Atom(1)],
        vec![0, 1],
    )
}

fn integer_branch_problem() -> Problem {
    problem(
        4,
        [0, 2]
            .into_iter()
            .map(|index| InputAtom {
                left: Expression {
                    terms: vec![(index, q("2"))],
                    constant: q("0"),
                },
                relation: Relation::Equal,
                right: Expression {
                    terms: vec![(index + 1, q("1"))],
                    constant: q("1"),
                },
            })
            .collect(),
        vec![Node::Atom(0), Node::Atom(1)],
        vec![0, 1],
    )
}

#[test]
fn zero_variable_constant_atom_is_checked() {
    for (left, right, expected) in [("0", "0", SolveResult::Sat), ("0", "1", SolveResult::Unsat)] {
        let problem = problem(
            0,
            vec![InputAtom {
                left: constant(left),
                relation: Relation::Equal,
                right: constant(right),
            }],
            vec![Node::Atom(0)],
            vec![0],
        );
        let result = check(&problem, control(), PIVOT_BUDGET);
        assert_eq!(result.raw, expected);
        match result.answer {
            JoinAnswer::CheckedSat { values } if expected == SolveResult::Sat => {
                assert!(values.is_empty())
            }
            JoinAnswer::CheckedUnsat if expected == SolveResult::Unsat => {}
            other => panic!("unexpected checked result {other:?}"),
        }
    }
}

#[test]
fn native_integer_normalization_refutes_fractional_equality() {
    let result = check_integer(&exact_problem(), control(), 100, PIVOT_BUDGET);
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedUnsat),
        "{result:?}"
    );
}

#[test]
fn native_integer_branch_model_is_integral_on_both_signs() {
    for (lower, upper, expected) in [("1/2", "3/2", "1"), ("-3/2", "-1/2", "-1")] {
        let result = check_integer(
            &integer_interval(lower, upper),
            control(),
            100,
            PIVOT_BUDGET,
        );
        match result.answer {
            JoinAnswer::CheckedSat { values } => assert_eq!(values, [q(expected)]),
            other => panic!("expected checked integer model, got {other:?}"),
        }
    }
}

#[test]
fn native_integer_branch_budget_preserves_actual_bound() {
    let source = integer_branch_problem();
    for bound in [0, 1] {
        let result = check_integer(&source, control(), bound, PIVOT_BUDGET);
        if bound == 1 {
            assert_eq!(result.raw, SolveResult::Sat);
            assert_eq!(result.budget, None);
            assert_eq!(result.costs[3], 0);
            match result.answer {
                JoinAnswer::CheckedSat { values } => {
                    assert_eq!(values.len(), 4);
                    for value in &values {
                        assert_eq!(value.denominator(), ExactInteger::from(1));
                    }
                    for index in [0, 2] {
                        assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
                    }
                }
                other => panic!("expected checked integer model, got {other:?}"),
            }
            continue;
        }
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Branches(bound)));
        match result.answer {
            JoinAnswer::Incomplete { detail } => assert!(detail.contains("LiaBranchBudget")),
            other => panic!("expected branch incomplete, got {other:?}"),
        }
    }
}

#[test]
fn native_integer_pivot_budget_preserves_actual_bound() {
    let source = integer_interval("1/2", "3/2");
    let result = check_integer(&source, control(), 11, 0);
    assert_eq!(result.raw, SolveResult::Unknown);
    assert_eq!(result.budget, Some(JoinBudget::Pivots(0)));
    match result.answer {
        JoinAnswer::Incomplete { detail } => assert!(detail.contains("LraPivotBudget")),
        other => panic!("expected pivot incomplete, got {other:?}"),
    }
}

#[test]
fn native_integer_branching_preserves_all_auxiliary_integer_values() {
    let result = check_integer(&integer_branch_problem(), control(), 2, PIVOT_BUDGET);
    match result.answer {
        JoinAnswer::CheckedSat { values } => {
            assert_eq!(values.len(), 4);
            for value in &values {
                assert_eq!(value.denominator(), ExactInteger::from(1));
            }
            for index in [0, 2] {
                assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
            }
        }
        other => panic!("expected checked branched integer model, got {other:?}"),
    }
}

#[test]
fn checked_model_bridge_assigns_cancelled_integer_variables() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= (- x x) 0))(check-sat)";
    let row = run(
        &mut source.as_bytes(),
        "input.smt2",
        super::super::model::RealSyntaxLogic::QfLia,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
        Limits::corpus(),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
}

#[test]
fn checked_model_bridge_assigns_unused_integer_macro_arguments() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(define-fun f ((p Int)) Int 3)(assert (= (f x) 3))(check-sat)";
    let row = run(
        &mut source.as_bytes(),
        "input.smt2",
        super::super::model::RealSyntaxLogic::QfLia,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
        Limits::corpus(),
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
}

#[test]
fn checked_model_bridge_accepts_empty_and_constant_integer_scripts() {
    for body in ["", "(assert true)", "(assert (and true true))"] {
        let source = format!("(set-logic QF_LIA){body}(check-sat)");
        let row = run(
            &mut source.as_bytes(),
            "input.smt2",
            super::super::model::RealSyntaxLogic::QfLia,
            std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
            Limits::corpus(),
        );
        assert_eq!(row.outcome, Outcome::CheckedSat);
    }
}

#[test]
fn checked_integer_gate_equality_gcd_and_integrality() {
    assert_eq!(decide("(assert (= (* 2 x) 1))"), Outcome::Unsat);
}

#[test]
fn checked_integer_gate_piecewise_and_boolean_model() {
    assert_eq!(
        decide("(assert b)(assert (not c))(assert (= x (- 5)))(assert (= (ite b (abs x) y) 5))"),
        Outcome::CheckedSat
    );
}

#[test]
fn checked_integer_gate_late_chain_distinct_and_implication() {
    assert_eq!(
        decide("(assert (= x 1))(assert (= y 2))(assert (= z 1))(assert (distinct x y z))"),
        Outcome::Unsat
    );
    assert_eq!(
        decide("(assert b)(assert c)(assert (not d))(assert (=> b c d))"),
        Outcome::Unsat
    );
}

#[test]
fn checked_integer_gate_negated_divisible() {
    assert_eq!(
        decide("(assert (= x 6))(assert (not ((_ divisible 3) x)))"),
        Outcome::Unsat
    );
}
