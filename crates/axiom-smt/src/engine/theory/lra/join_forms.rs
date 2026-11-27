//! The linear forms of a lowered problem's real nodes, in one forward pass:
//! the join's first half.

use std::collections::BTreeMap;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{IrId, IrKind, RealComparison, RealKind, RealProblem, RealSourceNode};
use crate::engine::lra::atoms::normalize::{Expression, Relation};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::{Operator, Sort};

use super::JoinRefusal;

pub(super) const POLL_INTERVAL: usize = 256;

pub(super) fn rational(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

pub(super) fn relation(comparison: RealComparison) -> Relation {
    match comparison {
        RealComparison::Le => Relation::LessEqual,
        RealComparison::Lt => Relation::Less,
        RealComparison::Ge => Relation::GreaterEqual,
        RealComparison::Gt => Relation::Greater,
    }
}

fn sum(expressions: &[&Expression]) -> Expression {
    let mut terms = BTreeMap::<u32, ExactRational>::new();
    let mut constant = rational(0);
    for expression in expressions {
        for (index, coefficient) in &expression.terms {
            let total = terms
                .get(index)
                .map_or_else(|| coefficient.clone(), |current| current.add(coefficient));
            if total == rational(0) {
                terms.remove(index);
            } else {
                terms.insert(*index, total);
            }
        }
        constant = constant.add(&expression.constant);
    }
    Expression {
        terms: terms.into_iter().collect(),
        constant,
    }
}

fn scale(expression: &Expression, factor: &ExactRational) -> Expression {
    Expression {
        terms: expression
            .terms
            .iter()
            .filter_map(|(index, coefficient)| {
                let product = coefficient.mul(factor);
                (product != rational(0)).then_some((*index, product))
            })
            .collect(),
        constant: expression.constant.mul(factor),
    }
}

pub(super) type Forms = FxHashMap<IrId, Result<Expression, JoinRefusal>>;

/// A real `ite` the certifier reads as an opaque column: a condition that is
/// not a Boolean literal and two different branches, as its form rule says.
fn definitional(node: &RealSourceNode, real: Sort, literals: &FxHashMap<IrId, bool>) -> bool {
    node.kind == IrKind::Ground(Operator::Ite)
        && node.sort == real
        && node.arguments.len() == 3
        && node.arguments[1] != node.arguments[2]
        && !literals.contains_key(&node.arguments[0])
}

/// The linear form of every real node, in one forward pass over the frozen
/// nodes (arguments first). A node whose form is not linear holds the
/// refusal that names its first non-linear subterm. Each `ite` the
/// certifier reads as a column is one, past the declared variables in node
/// order, as the certifier numbers them.
pub(super) fn real_forms(
    frozen: &RealProblem,
    real: Sort,
    variables: &FxHashMap<IrId, u32>,
    control: &CheckControl,
) -> Result<(Forms, Vec<IrId>), StopReason> {
    let declared = u32::try_from(variables.len()).expect("variable capacity");
    let mut forms: Forms = FxHashMap::default();
    let mut ites = Vec::new();
    let mut literals = FxHashMap::default();
    for (position, node) in frozen.nodes().iter().enumerate() {
        if position.is_multiple_of(POLL_INTERVAL) {
            control.poll()?;
        }
        if let IrKind::Ground(Operator::BoolConst(value)) = node.kind {
            literals.insert(node.id, value);
        }
        if node.sort != real {
            continue;
        }
        let form = if definitional(node, real, &literals) {
            let column = declared + u32::try_from(ites.len()).expect("variable capacity");
            ites.push(node.id);
            Ok(Expression {
                terms: vec![(column, rational(1))],
                constant: rational(0),
            })
        } else {
            real_form(node, real, variables, &forms, &literals)
        };
        forms.insert(node.id, form);
    }
    Ok((forms, ites))
}

fn real_form(
    node: &RealSourceNode,
    real: Sort,
    variables: &FxHashMap<IrId, u32>,
    forms: &FxHashMap<IrId, Result<Expression, JoinRefusal>>,
    literals: &FxHashMap<IrId, bool>,
) -> Result<Expression, JoinRefusal> {
    let argument = |index: usize| -> Result<&Expression, JoinRefusal> {
        let id = node.arguments[index];
        match forms.get(&id) {
            Some(Ok(form)) => Ok(form),
            Some(Err(refusal)) => Err(match refusal {
                JoinRefusal::RealIte(at) => JoinRefusal::RealIte(*at),
                JoinRefusal::UnknownVariable(at) => JoinRefusal::UnknownVariable(*at),
                _ => JoinRefusal::Malformed(id),
            }),
            None => Err(JoinRefusal::Unknown(id)),
        }
    };
    Ok(match node.kind {
        IrKind::Real(RealKind::Constant(_)) => Expression {
            terms: Vec::new(),
            constant: node
                .constant
                .clone()
                .ok_or(JoinRefusal::Malformed(node.id))?,
        },
        IrKind::Ground(Operator::Apply(_)) if node.arguments.is_empty() => Expression {
            terms: vec![(
                *variables
                    .get(&node.id)
                    .ok_or(JoinRefusal::UnknownVariable(node.id))?,
                rational(1),
            )],
            constant: rational(0),
        },
        IrKind::Real(RealKind::Add) => {
            let parts = (0..node.arguments.len())
                .map(argument)
                .collect::<Result<Vec<_>, _>>()?;
            sum(&parts)
        }
        IrKind::Real(RealKind::Subtract) => {
            let right = scale(argument(1)?, &rational(-1));
            sum(&[argument(0)?, &right])
        }
        IrKind::Real(RealKind::Negate) => scale(argument(0)?, &rational(-1)),
        IrKind::Real(RealKind::Scale(_)) => scale(
            argument(0)?,
            node.factor
                .as_ref()
                .ok_or(JoinRefusal::Malformed(node.id))?,
        ),
        // As the certifier reads a real `ite`: equal branches, or the branch
        // a Boolean literal condition selects.
        IrKind::Ground(Operator::Ite) if node.sort == real => {
            if node.arguments[1] == node.arguments[2] {
                argument(1)?.clone()
            } else if let Some(&value) = literals.get(&node.arguments[0]) {
                argument(if value { 1 } else { 2 })?.clone()
            } else {
                return Err(JoinRefusal::RealIte(node.id));
            }
        }
        _ => return Err(JoinRefusal::Malformed(node.id)),
    })
}
