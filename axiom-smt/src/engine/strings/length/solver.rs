//! The integer step: the length formula solved over the integers by the
//! Hub's arithmetic plugin in its integer mode. This is the slice's one
//! entry to the integer solver.

use std::rc::Rc;

use super::formula::{BoolNode, LengthFormula};
use super::IntRelation;
use crate::check_control::CheckControl;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::theory::lia::integer_problem::{
    solve_integer_problem, IntegerNode, IntegerOutcome, IntegerPolicy, IntegerProblem,
};
use crate::exact::{ExactInteger, ExactRational};

pub(crate) use crate::engine::theory::lia::integer_problem::IntegerIncomplete;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum IntegerAnswer {
    /// One integer per formula variable, every assertion true.
    Model(Vec<ExactInteger>),
    Unsat,
    Incomplete(IntegerIncomplete),
}

#[derive(Default)]
pub(super) struct ModelCache {
    least_fill: Option<Vec<ExactInteger>>,
    first_eligible: Option<Vec<ExactInteger>>,
}

impl ModelCache {
    fn slot(&mut self, policy: IntegerPolicy) -> &mut Option<Vec<ExactInteger>> {
        match policy {
            IntegerPolicy::LeastFill => &mut self.least_fill,
            IntegerPolicy::FirstEligible => &mut self.first_eligible,
        }
    }
}

pub(super) fn solve_length_formula_cached(
    formula: &LengthFormula,
    branches: usize,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
    cache: &mut ModelCache,
) -> IntegerAnswer {
    let slot = cache.slot(policy);
    if let Some(values) = slot.as_ref() {
        match formula.accepts(values, &control) {
            Ok(true) => return IntegerAnswer::Model(values.clone()),
            Ok(false) => {}
            Err(_) => return IntegerAnswer::Incomplete(IntegerIncomplete::Stopped),
        }
    }
    let answer = solve_length_formula(formula, branches, policy, control);
    if let IntegerAnswer::Model(values) = &answer {
        *slot = Some(values.clone());
    }
    answer
}

/// Solves the length formula over the integers, at most `branches`
/// branches; a model value that is not an integer is no model.
pub(super) fn solve_length_formula(
    formula: &LengthFormula,
    branches: usize,
    policy: IntegerPolicy,
    control: Rc<CheckControl>,
) -> IntegerAnswer {
    let branches = if branches == usize::MAX {
        const MINIMUM_BRANCHES: usize = 100_000;
        formula
            .nodes
            .len()
            .saturating_add(formula.atoms.len())
            .saturating_add(formula.variables as usize)
            .max(MINIMUM_BRANCHES)
    } else {
        branches
    };
    let rational = |c: &ExactInteger| ExactRational::from_integer(c.clone());
    let problem = IntegerProblem {
        variables: formula.variables,
        atoms: formula
            .atoms
            .iter()
            .map(|atom| {
                let left = Expression {
                    terms: atom.terms.iter().map(|(v, c)| (*v, rational(c))).collect(),
                    constant: rational(&ExactInteger::from(0)),
                };
                let right = Expression {
                    terms: Vec::new(),
                    constant: rational(&atom.constant),
                };
                let relation = match atom.relation {
                    IntRelation::Le => Relation::LessEqual,
                    IntRelation::Lt => Relation::Less,
                    IntRelation::Ge => Relation::GreaterEqual,
                    IntRelation::Gt => Relation::Greater,
                    IntRelation::Eq => Relation::Equal,
                    IntRelation::Distinct => Relation::Distinct,
                };
                (left, relation, right)
            })
            .collect(),
        nodes: formula
            .nodes
            .iter()
            .map(|node| match *node {
                BoolNode::Atom(a) => IntegerNode::Atom(a),
                BoolNode::Not(a) => IntegerNode::Not(a),
                BoolNode::And(a, b) => IntegerNode::And(a, b),
                BoolNode::Or(a, b) => IntegerNode::Or(a, b),
            })
            .collect(),
        assertions: formula.assertions.clone(),
    };
    match solve_integer_problem(&problem, branches, policy, control) {
        IntegerOutcome::Model(values) => {
            let mut model = Vec::with_capacity(values.len());
            for value in values {
                if value.denominator() != ExactInteger::from(1) {
                    return IntegerAnswer::Incomplete(IntegerIncomplete::Other);
                }
                model.push(value.numerator());
            }
            IntegerAnswer::Model(model)
        }
        IntegerOutcome::Unsat => IntegerAnswer::Unsat,
        IntegerOutcome::Incomplete(reason) => IntegerAnswer::Incomplete(reason),
    }
}

#[cfg(test)]
#[path = "model_cache_tests.rs"]
mod model_cache_tests;
