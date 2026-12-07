use std::cell::Cell;
use std::time::Duration;

use crate::engine::lra::atoms::loop_tests::InputAtom;
use crate::query::{CancellationToken, CheckLimits};

use super::super::pipeline::{self, Answer};
use super::integer_join_checked::{join_answer, model};
use super::*;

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

#[test]
fn one_variable_exact_real_model_uses_native_checked_path() {
    let result = check(&exact_problem(), control(), PIVOT_BUDGET);
    assert_eq!(result.raw, SolveResult::Sat);
    match result.answer {
        JoinAnswer::CheckedSat { values } => assert_eq!(values, [q("1/3")]),
        other => panic!("expected checked Real model, got {other:?}"),
    }
}

#[test]
fn native_model_preserves_declaration_order_and_unused_variables() {
    let problem = problem(
        3,
        vec![
            InputAtom {
                left: variable(2),
                relation: Relation::Equal,
                right: constant("-7/5"),
            },
            InputAtom {
                left: variable(0),
                relation: Relation::Equal,
                right: constant("11/3"),
            },
        ],
        vec![Node::Atom(0), Node::Atom(1)],
        vec![0, 1],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    match result.answer {
        JoinAnswer::CheckedSat { values } => {
            assert_eq!(values.len(), 3);
            assert_eq!(values[0], q("11/3"));
            assert_eq!(values[2], q("-7/5"));
        }
        other => panic!("expected exact model, got {other:?}"),
    }
}

#[test]
fn native_arithmetic_unsat_is_certificate_checked() {
    let problem = problem(
        1,
        vec![
            InputAtom {
                left: variable(0),
                relation: Relation::LessEqual,
                right: constant("0"),
            },
            InputAtom {
                left: variable(0),
                relation: Relation::GreaterEqual,
                right: constant("1"),
            },
        ],
        vec![Node::Atom(0), Node::Atom(1)],
        vec![0, 1],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(matches!(result.answer, JoinAnswer::CheckedUnsat));
    assert!(result.costs[2] > 0);
}

#[test]
fn native_boolean_contradiction_reaches_checked_terminal() {
    let problem = problem(
        1,
        vec![InputAtom {
            left: variable(0),
            relation: Relation::LessEqual,
            right: constant("0"),
        }],
        vec![Node::Atom(0), Node::Not(0)],
        vec![0, 1],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(matches!(result.answer, JoinAnswer::CheckedUnsat));
}

#[test]
fn native_disjunction_keeps_original_assertion_occurrences() {
    let problem = problem(
        1,
        vec![
            InputAtom {
                left: variable(0),
                relation: Relation::Equal,
                right: constant("1/3"),
            },
            InputAtom {
                left: variable(0),
                relation: Relation::Equal,
                right: constant("2/3"),
            },
        ],
        vec![Node::Atom(0), Node::Atom(1), Node::Or(0, 1)],
        vec![2, 2],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    match result.answer {
        JoinAnswer::CheckedSat { values } => assert!(values == [q("1/3")] || values == [q("2/3")]),
        other => panic!("expected checked disjunction, got {other:?}"),
    }
}

#[test]
fn native_disequality_split_is_checked() {
    let problem = problem(
        1,
        vec![InputAtom {
            left: variable(0),
            relation: Relation::Distinct,
            right: constant("0"),
        }],
        vec![Node::Atom(0)],
        vec![0],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    match result.answer {
        JoinAnswer::CheckedSat { values } => assert_ne!(values[0], q("0")),
        other => panic!("expected checked disequality, got {other:?}"),
    }
    assert!(result.costs[3] > 0);
}

/// `low <= x`, `x <= high` and `x != 5` over one integer.
fn bounded_disequality(low: &str, high: &str) -> Problem {
    let atom = |relation, value: &str| InputAtom {
        left: variable(0),
        relation,
        right: constant(value),
    };
    problem(
        1,
        vec![
            atom(Relation::GreaterEqual, low),
            atom(Relation::LessEqual, high),
            atom(Relation::Distinct, "5"),
        ],
        vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
        vec![0, 1, 2],
    )
}

#[test]
fn lazy_integer_search_splits_only_disequalities_its_model_violates() {
    let model = |run: JoinRun| match run.answer {
        JoinAnswer::CheckedSat { values } => (values[0].clone(), run.costs[3]),
        other => panic!("expected a checked integer model, got {other:?}"),
    };
    let far = bounded_disequality("1", "3");
    let (_, eager_splits) = model(check_integer(&far, control(), 16, PIVOT_BUDGET));
    assert!(eager_splits > 0);
    let (value, lazy_splits) = model(check_integer_lazily(&far, control(), 16, PIVOT_BUDGET));
    assert_ne!(value, q("5"));
    assert_eq!(lazy_splits, 0);
    let (value, lazy_splits) = model(check_integer_lazily(
        &bounded_disequality("5", "6"),
        control(),
        16,
        PIVOT_BUDGET,
    ));
    assert_eq!(value, q("6"));
    assert!(lazy_splits > 0);
}

#[test]
fn original_control_cancellation_is_preserved() {
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    let result = check(&exact_problem(), control, PIVOT_BUDGET);
    assert!(matches!(
        result.answer,
        JoinAnswer::Stopped(StopReason::Cancelled)
    ));
}

#[test]
fn original_control_deadline_is_not_restarted() {
    let elapsed = Rc::new(Cell::new(Duration::ZERO));
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(2)),
            ..CheckLimits::default()
        },
        {
            let elapsed = elapsed.clone();
            move || elapsed.get()
        },
    ));
    elapsed.set(Duration::from_secs(2));
    let result = check(&exact_problem(), control, PIVOT_BUDGET);
    assert!(matches!(
        result.answer,
        JoinAnswer::Stopped(StopReason::TimedOut)
    ));
}

#[test]
fn native_pivot_budget_detail_is_retained() {
    let result = check(&exact_problem(), control(), 0);
    assert_eq!(result.raw, SolveResult::Unknown);
    match result.answer {
        JoinAnswer::Incomplete { detail } => {
            assert!(detail.contains("LraPivotBudget") && detail.contains("0"))
        }
        other => panic!("expected typed incomplete budget, got {other:?}"),
    }
}

#[test]
fn malformed_source_operand_is_defect_before_native_interning() {
    let mut source = exact_problem();
    source.nodes.push(Node::Not(1));
    let result = check(&source, control(), PIVOT_BUDGET);
    assert!(matches!(result.answer, JoinAnswer::Defect(_)));
}

#[test]
fn source_status_metadata_does_not_select_answer() {
    let mut source = exact_problem();
    source.expected = SolveResult::Unsat;
    let result = check(&source, control(), PIVOT_BUDGET);
    assert_eq!(result.raw, SolveResult::Sat);
    assert!(matches!(result.answer, JoinAnswer::CheckedSat { .. }));
}

#[test]
fn stop_at_every_executed_poll_withholds_checked_answer() {
    let count = |deadline: Duration| {
        let calls = Rc::new(Cell::new(0_u64));
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(deadline),
                ..CheckLimits::default()
            },
            {
                let calls = calls.clone();
                move || {
                    let elapsed = calls.get();
                    calls.set(elapsed + 1);
                    Duration::from_secs(elapsed)
                }
            },
        ));
        (check(&exact_problem(), control, PIVOT_BUDGET), calls.get())
    };
    let (result, polls) = count(Duration::MAX);
    assert!(matches!(result.answer, JoinAnswer::CheckedSat { .. }));
    for deadline in 0..polls {
        let (result, _) = count(Duration::from_secs(deadline));
        assert!(
            matches!(result.answer, JoinAnswer::Stopped(StopReason::TimedOut)),
            "deadline {deadline}: {result:?}"
        );
    }
}

#[test]
fn native_negated_equality_with_reused_zero_has_checked_split() {
    let problem = problem(
        1,
        vec![InputAtom {
            left: variable(0),
            relation: Relation::Equal,
            right: constant("0"),
        }],
        vec![Node::Atom(0), Node::Not(0)],
        vec![1],
    );
    let result = check(&problem, control(), PIVOT_BUDGET);
    match result.answer {
        JoinAnswer::CheckedSat { values } => assert_ne!(values[0], q("0")),
        other => panic!("expected checked negated equality, got {other:?}"),
    }
    assert!(result.costs[3] > 0);
}

#[test]
fn native_negated_equality_strict_splits_accept_both_source_orientations() {
    for reversed in [false, true] {
        let (left, right) = if reversed {
            (constant("0"), variable(0))
        } else {
            (variable(0), constant("0"))
        };
        let problem = problem(
            1,
            vec![InputAtom {
                left,
                relation: Relation::Equal,
                right,
            }],
            vec![Node::Atom(0), Node::Not(0)],
            vec![1],
        );
        let result = check(&problem, control(), PIVOT_BUDGET);
        match result.answer {
            JoinAnswer::CheckedSat { values } => assert_ne!(values[0], q("0")),
            other => panic!("orientation {reversed}: expected checked strict split, got {other:?}"),
        }
        assert!(result.costs[3] > 0);
    }
}

#[test]
fn integer_constructor_marks_every_dense_variable_and_preserves_branch_budget() {
    let source = problem(4, Vec::new(), Vec::new(), Vec::new());
    let integer = input(&source, &control(), true, 19).unwrap_or_else(|_| panic!("integer input"));
    assert_eq!(
        integer.integer_vars.iter().copied().collect::<Vec<_>>(),
        [0, 1, 2, 3]
    );
    assert_eq!(integer.branch_budget, 19);
    let real = input(&source, &control(), false, 19).unwrap_or_else(|_| panic!("real input"));
    assert!(real.integer_vars.is_empty());
    assert_eq!(real.branch_budget, 0);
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

#[test]
fn integer_model_export_independently_rejects_fractional_value() {
    let input =
        input(&exact_problem(), &control(), false, 0).unwrap_or_else(|_| panic!("real input"));
    let native = pipeline::check_terms(&exact_problem(), input, control(), PIVOT_BUDGET).unwrap();
    let Answer::CheckedSat(candidate) = native.answer else {
        panic!("expected checked Real candidate");
    };
    assert!(matches!(
        model(&candidate, 1, &control(), true),
        Err(BuildFailure::Defect(_))
    ));
}

#[test]
fn integer_control_cancellation_prevents_native_publication() {
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    token.cancel();
    let result = check_integer(&integer_interval("1/2", "3/2"), control, 100, PIVOT_BUDGET);
    assert!(matches!(
        result.answer,
        JoinAnswer::Stopped(StopReason::Cancelled)
    ));
}

/// A model the original evaluation rejected and evidence the certifier refused end the check as a
/// defect, never as an answer.
#[test]
fn a_rejected_model_or_refused_evidence_is_a_defect() {
    use crate::certify::real_arithmetic::RealArithmeticRefusal;
    use crate::certify::real_eval::{RealArtifactError, RealEvaluation};
    let control = CheckControl::new(&CheckLimits::default());
    let rejected = Answer::Rejected(RealEvaluation::Rejected(
        RealArtifactError::ArgumentNotEarlier {
            node: 1,
            argument: 2,
        },
    ));
    assert!(
        matches!(join_answer(rejected, 0, &control, true), JoinAnswer::Defect(reason)
            if reason.starts_with("rejected model")),
    );
    let refused = Answer::Refused(RealArithmeticRefusal::SourceTable);
    assert!(
        matches!(join_answer(refused, 0, &control, true), JoinAnswer::Defect(reason)
            if reason == "refused evidence SourceTable"),
    );
}
