use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::exact::ExactRational;

use super::super::integer_join::{check_integer, check_integer_default};
use super::super::problem::{InputAtom, Node, Problem};

fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap()
}

fn control() -> std::rc::Rc<crate::check_control::CheckControl> {
    std::rc::Rc::new(crate::check_control::CheckControl::new(
        &crate::query::CheckLimits::default(),
    ))
}

/// `x0 = 2 x1 + 1` and `x0 = 2 x2` over unbounded integers: every branch leaves a fractional
/// relaxation point, and the equality combination `2 x1 - 2 x2 = -1` refutes it.
fn parity_problem() -> Problem {
    let equality = |terms: &[(u32, &str)], value: &str| InputAtom {
        left: Expression {
            terms: terms
                .iter()
                .map(|(variable, coefficient)| (*variable, q(coefficient)))
                .collect(),
            constant: q("0"),
        },
        relation: Relation::Equal,
        right: Expression {
            terms: Vec::new(),
            constant: q(value),
        },
    };
    Problem {
        identity: "parity".into(),
        group: "integer".into(),
        variables: 3,
        atoms: vec![
            equality(&[(0, "1"), (1, "-2")], "1"),
            equality(&[(0, "1"), (2, "-2")], "0"),
        ],
        nodes: vec![Node::Atom(0), Node::Atom(1)],
        assertions: vec![0, 1],
        expected: SolveResult::Unsat,
    }
}

#[test]
fn equality_combination_cuts_refute_unbounded_parity_without_branches() {
    let problem = parity_problem();
    for run in [
        check_integer(&problem, control(), 8, 100_000),
        check_integer_default(&problem, control(), 8, 100_000),
    ] {
        assert_eq!(run.raw, SolveResult::Unsat, "{:?}", run.answer);
    }
}
