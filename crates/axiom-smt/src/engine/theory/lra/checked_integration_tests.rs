use super::super::integer_join::{check_integer, check_integer_default, JoinAnswer};
use super::*;
use crate::engine::lra::atoms::loop_tests::{InputAtom, Node, Problem};
use crate::engine::sat::SolveResult;
use crate::query::CheckLimits;

fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

fn expression(terms: &[(u32, &str)], constant: &str) -> Expression {
    Expression {
        terms: terms
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        constant: q(constant),
    }
}

fn atom(terms: &[(u32, &str)], relation: Relation, value: &str) -> InputAtom {
    InputAtom {
        left: expression(terms, "0"),
        relation,
        right: expression(&[], value),
    }
}

fn problem(variables: u32, atoms: Vec<InputAtom>, negated: Option<usize>) -> Problem {
    let mut nodes: Vec<_> = (0..atoms.len()).map(Node::Atom).collect();
    let mut assertions: Vec<_> = (0..atoms.len()).collect();
    if let Some(index) = negated {
        nodes.push(Node::Not(index));
        assertions[index] = nodes.len() - 1;
    }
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

fn control() -> Rc<crate::check_control::CheckControl> {
    Rc::new(crate::check_control::CheckControl::new(
        &CheckLimits::default(),
    ))
}

#[test]
fn integer_identity_strict_bound_and_negated_equality_never_abort() {
    let source = problem(
        1,
        vec![
            atom(&[(0, "1")], Relation::Less, "0"),
            atom(&[(0, "1")], Relation::Equal, "0"),
        ],
        Some(1),
    );
    let checked = check_integer(&source, control(), 1000, 100_000);
    let default = check_integer_default(&source, control(), 1000, 100_000);
    assert!(
        matches!(checked.answer, JoinAnswer::CheckedSat { .. }),
        "{checked:?}"
    );
    assert!(
        matches!(default.answer, JoinAnswer::DefaultSat { .. }),
        "{default:?}"
    );
    assert_eq!(checked.raw, SolveResult::Sat);
    assert_eq!(default.raw, SolveResult::Sat);
}

#[test]
fn integer_rounded_source_bounds_feed_checked_farkas_leaf() {
    let source = problem(
        2,
        vec![
            atom(&[(0, "2"), (1, "4")], Relation::LessEqual, "5"),
            atom(&[(0, "2"), (1, "4")], Relation::GreaterEqual, "5"),
        ],
        None,
    );
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedUnsat),
        "{result:?}"
    );
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(result.costs[2] > 0);
}

#[test]
fn integer_fractional_relaxation_emits_checked_branch_record() {
    let _patching = crate::engine::theory::lia::patch_test::without_patching();
    let source = problem(
        2,
        vec![atom(&[(0, "2"), (1, "-1")], Relation::Equal, "1")],
        None,
    );
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedSat { .. }),
        "{result:?}"
    );
    assert!(result.costs[3] > 0);
}

#[test]
fn integer_disequality_emits_checked_trichotomy_record() {
    let source = problem(
        1,
        vec![
            atom(&[(0, "1")], Relation::Distinct, "0"),
            atom(&[(0, "1")], Relation::GreaterEqual, "0"),
            atom(&[(0, "1")], Relation::LessEqual, "1"),
        ],
        None,
    );
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedSat { .. }),
        "{result:?}"
    );
    assert!(result.costs[3] > 0);
}

#[test]
fn integer_nonintegral_equal_source_has_checked_constant_conflict() {
    let source = problem(1, vec![atom(&[(0, "2")], Relation::Equal, "1")], None);
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedUnsat),
        "{result:?}"
    );
}

#[test]
fn integer_branch_refutation_checks_both_synthetic_bound_farkas_leaves() {
    // Inequality pairs, not equalities: equality elimination would refute the point without a branch.
    let source = problem(
        2,
        vec![
            atom(&[(0, "2"), (1, "-1")], Relation::LessEqual, "0"),
            atom(&[(0, "2"), (1, "-1")], Relation::GreaterEqual, "0"),
            atom(&[(1, "1")], Relation::LessEqual, "1"),
            atom(&[(1, "1")], Relation::GreaterEqual, "1"),
        ],
        None,
    );
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedUnsat),
        "{result:?}"
    );
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(result.costs[3] > 0);
    assert!(result.costs[2] >= 2);
}

#[test]
fn integer_trichotomy_refutation_checks_both_rounded_bound_farkas_leaves() {
    let source = problem(
        1,
        vec![
            atom(&[(0, "1")], Relation::Distinct, "0"),
            atom(&[(0, "1")], Relation::Greater, "-1"),
            atom(&[(0, "1")], Relation::Less, "1"),
        ],
        None,
    );
    let result = check_integer(&source, control(), 1000, 100_000);
    assert!(
        matches!(result.answer, JoinAnswer::CheckedUnsat),
        "{result:?}"
    );
    assert_eq!(result.raw, SolveResult::Unsat);
    assert!(result.costs[3] > 0);
    assert!(result.costs[2] >= 2);
}
