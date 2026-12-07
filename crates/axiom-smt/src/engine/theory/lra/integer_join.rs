use std::cell::RefCell;
use std::rc::Rc;

use crate::certify::integer_refutation::IntegerReceipt;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{IrArena, IrId, RealComparison};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::engine::theory::lra::problem::{Node, Problem};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::{Context, Operator, Sort};

use super::Input;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Branching {
    Variables,
    Combinations,
}

#[derive(Debug)]
pub(crate) enum JoinAnswer {
    /// Constructed by the certified route only.
    #[cfg_attr(not(feature = "certify"), allow(dead_code))]
    CheckedSat {
        values: Vec<ExactRational>,
    },
    DefaultSat {
        values: Vec<ExactRational>,
    },
    DefaultUnsat,
    /// Constructed by the certified route only.
    #[cfg_attr(not(feature = "certify"), allow(dead_code))]
    CheckedUnsat,
    FullUnsat {
        receipt: IntegerReceipt,
    },
    Incomplete {
        detail: String,
    },
    Stopped(StopReason),
    Defect(String),
}

#[derive(Debug)]
pub(crate) struct JoinRun {
    pub(crate) answer: JoinAnswer,
    pub(crate) raw: SolveResult,
    pub(crate) costs: [usize; 4],
    pub(crate) budget: Option<JoinBudget>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum JoinBudget {
    Branches(usize),
    Pivots(usize),
}

pub(super) enum BuildFailure {
    Stopped(StopReason),
    Defect(String),
}

impl From<StopReason> for BuildFailure {
    fn from(reason: StopReason) -> Self {
        Self::Stopped(reason)
    }
}

fn defect(error: impl std::fmt::Debug) -> BuildFailure {
    BuildFailure::Defect(format!("{error:?}"))
}

fn validate(problem: &Problem, control: &CheckControl) -> Result<(), BuildFailure> {
    for atom in &problem.atoms {
        control.poll()?;
        for (variable, _) in atom.left.terms.iter().chain(&atom.right.terms) {
            control.poll()?;
            if *variable >= problem.variables {
                return Err(defect(("affine variable", variable)));
            }
        }
    }
    for (index, node) in problem.nodes.iter().enumerate() {
        control.poll()?;
        match node {
            Node::Atom(atom) if *atom >= problem.atoms.len() => {
                return Err(defect(("atom", atom)));
            }
            Node::Atom(_) => {}
            Node::Not(a) => {
                if *a >= index {
                    return Err(defect(("operand", index, a)));
                }
            }
            Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) | Node::Xor(a, b) => {
                if *a >= index || *b >= index {
                    return Err(defect(("operands", index, a, b)));
                }
            }
        }
    }
    for root in &problem.assertions {
        control.poll()?;
        if *root >= problem.nodes.len() {
            return Err(defect(("assertion", root)));
        }
    }
    Ok(())
}

fn expression(
    arena: &mut IrArena,
    real: Sort,
    variables: &[IrId],
    value: &Expression,
    control: &CheckControl,
) -> Result<IrId, BuildFailure> {
    control.poll()?;
    let mut terms = vec![arena
        .intern_real_constant(real, value.constant.clone())
        .map_err(defect)?];
    for (variable, coefficient) in &value.terms {
        control.poll()?;
        let index = usize::try_from(*variable).map_err(defect)?;
        terms.push(
            arena
                .intern_real_scale(variables[index], coefficient.clone())
                .map_err(defect)?,
        );
    }
    if terms.len() == 1 {
        Ok(terms[0])
    } else {
        arena.intern_real_add(&terms).map_err(defect)
    }
}

fn comparison(
    arena: &mut IrArena,
    left: IrId,
    relation: Relation,
    right: IrId,
) -> Result<IrId, BuildFailure> {
    match relation {
        Relation::LessEqual => arena.intern_real_compare(RealComparison::Le, left, right),
        Relation::Less => arena.intern_real_compare(RealComparison::Lt, left, right),
        Relation::GreaterEqual => arena.intern_real_compare(RealComparison::Ge, left, right),
        Relation::Greater => arena.intern_real_compare(RealComparison::Gt, left, right),
        Relation::Equal => arena.intern_real_equal(left.min(right), left.max(right)),
        Relation::Distinct => arena.intern_real_distinct(&[left, right]),
    }
    .map_err(defect)
}

pub(super) fn input(
    problem: &Problem,
    control: &CheckControl,
    integer: bool,
    branch_budget: usize,
) -> Result<Rc<Input>, BuildFailure> {
    control.poll()?;
    integer_join_preparation::ArenaPreparation::new()?.prepare(
        problem,
        control,
        integer,
        branch_budget,
    )
}

pub(super) fn input_with_context(
    problem: &Problem,
    control: &CheckControl,
    integer: bool,
    branch_budget: usize,
) -> Result<(Rc<Input>, Context), BuildFailure> {
    control.poll()?;
    let mut preparation = integer_join_preparation::ArenaPreparation::new()?;
    let input = preparation.prepare(problem, control, integer, branch_budget)?;
    Ok((input, preparation.into_context()))
}

fn failure(error: BuildFailure) -> JoinAnswer {
    match error {
        BuildFailure::Stopped(reason) => JoinAnswer::Stopped(reason),
        BuildFailure::Defect(reason) => JoinAnswer::Defect(reason),
    }
}

#[cfg(test)]
#[cfg(feature = "certify")]
#[path = "integer_join_tests.rs"]
mod tests;

#[path = "integer_join_default.rs"]
mod integer_join_default;
pub(crate) use integer_join_default::{
    check_integer_default, check_integer_default_lazily, NativeIntegerSearch,
};

#[path = "integer_join_checked.rs"]
mod integer_join_checked;
#[cfg(test)]
#[cfg(feature = "certify")]
pub(crate) use integer_join_checked::check;
pub(crate) use integer_join_checked::{
    check_integer, check_integer_for_core, check_integer_full, check_integer_full_with_branching,
    check_integer_lazily, check_integer_saved_phases, CheckedIntegerSearch,
};

#[path = "integer_join_preparation.rs"]
mod integer_join_preparation;
pub(crate) use integer_join_preparation::IntegerPreparation;
