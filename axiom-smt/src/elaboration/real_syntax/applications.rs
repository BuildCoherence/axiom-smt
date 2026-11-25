use super::model::*;
use super::prepare::{error, operator_arity};
use crate::exact::{ExactInteger, ExactRational};
use crate::reader::Syntax;
use std::sync::Arc;

pub(super) fn combine(
    syntax: &Syntax,
    form: usize,
    operator: RealSyntaxOperator,
    children: Vec<usize>,
    env: &RealSyntaxEnvironment,
    nodes: &mut Vec<PreparedRealSyntaxNode>,
    template: bool,
) -> Result<usize, RealSyntaxOutcome> {
    let at = syntax.node(form);
    let actual = children.len();
    let (mut min, mut max) = operator_arity(operator);
    match operator {
        RealSyntaxOperator::Symbol(id) => {
            min = env.symbols[id].arg_sorts.len();
            max = Some(min);
        }
        RealSyntaxOperator::DefinedFunction(id) => {
            min = env.definitions[id].params.len();
            max = Some(min);
        }
        _ => {}
    }
    let arity_ok = match operator {
        RealSyntaxOperator::Symbol(id) => actual == env.symbols[id].arg_sorts.len(),
        RealSyntaxOperator::DefinedFunction(id) => actual == env.definitions[id].params.len(),
        _ => actual >= min && max.is_none_or(|n| actual <= n),
    };
    if !arity_ok {
        return Err(error(
            at,
            RealSyntaxErrorKind::Arity {
                expected_min: min,
                expected_max: max,
                actual,
            },
        ));
    }
    let numeric = env.logic.numeric_sort();
    use RealSyntaxOperator::*;
    let (expected, sort) = match operator {
        Add | Sub | Mul | Div | IntegerDiv | Mod | Abs => (vec![numeric; actual], numeric),
        Lt | Leq | Gt | Geq | Divisible => (vec![numeric; actual], RealSyntaxSort::Boolean),
        Not | And | Or | Xor | Implies => (
            vec![RealSyntaxSort::Boolean; actual],
            RealSyntaxSort::Boolean,
        ),
        Equal | Distinct => (
            vec![nodes[children[0]].sort(); actual],
            RealSyntaxSort::Boolean,
        ),
        Ite => {
            let branch = nodes[children[1]].sort();
            (vec![RealSyntaxSort::Boolean, branch, branch], branch)
        }
        Symbol(id) => (
            env.symbols[id].arg_sorts.clone(),
            env.symbols[id].result_sort,
        ),
        DefinedFunction(id) => (
            env.definitions[id].params.iter().map(|(_, s)| *s).collect(),
            env.definitions[id].result_sort,
        ),
        True | False => unreachable!("bare Boolean constants"),
    };
    for (&child, expected) in children.iter().zip(expected) {
        let found = nodes[child].sort();
        if found != expected {
            return Err(error(
                at,
                RealSyntaxErrorKind::SortMismatch { expected, found },
            ));
        }
    }
    let values: Vec<_> = children.iter().map(|&id| nodes[id].constant()).collect();
    if !template && !env.validation_only {
        validate(operator, &values, env.logic).map_err(|kind| error(at, kind))?;
    }
    let constant = if env.validation_only {
        None
    } else {
        bounded_fold(operator, &values, env.logic.is_integer())?
    };
    let id = nodes.len();
    if operator == Divisible {
        let (index, spelling) = super::heads::divisibility_index(at)?;
        nodes.push(PreparedRealSyntaxNode::IndexedApplication {
            operator,
            index,
            spelling,
            children,
            sort,
        });
    } else {
        nodes.push(PreparedRealSyntaxNode::Application {
            operator,
            children,
            sort,
            constant,
        });
    }
    Ok(id)
}

pub(super) fn validate(
    op: RealSyntaxOperator,
    values: &[Option<ExactRational>],
    logic: RealSyntaxLogic,
) -> Result<(), RealSyntaxErrorKind> {
    use RealSyntaxOperator::*;
    if op == Mul && !logic.is_nonlinear() {
        let mut variable = false;
        for (operand, value) in values.iter().enumerate() {
            if value.is_none() {
                if variable {
                    return Err(RealSyntaxErrorKind::NotLinearProduct { operand });
                }
                variable = true;
            }
        }
    }
    if matches!(op, Div | IntegerDiv | Mod) {
        for value in &values[1..] {
            let Some(value) = value.as_ref() else {
                if logic.is_nonlinear() {
                    continue;
                }
                return Err(RealSyntaxErrorKind::NotLinearDivisor);
            };
            if value.numerator().is_zero() && !logic.is_nonlinear() {
                return Err(RealSyntaxErrorKind::ZeroDivisor);
            }
        }
    }
    Ok(())
}

/// Constant summaries never replace the prepared operator or its operands.
pub(super) fn fold_integer(
    op: RealSyntaxOperator,
    values: &[Option<ExactRational>],
) -> Option<ExactRational> {
    use RealSyntaxOperator::*;
    if !matches!(op, Add | Sub | Mul | IntegerDiv | Mod | Abs) {
        return None;
    }
    let values: Vec<_> = values.iter().cloned().collect::<Option<_>>()?;
    if values.is_empty() {
        return None;
    }
    match op {
        Sub if values.len() == 1 => Some(values[0].neg()),
        Abs => Some(values[0].abs()),
        IntegerDiv | Mod => {
            let mut total = values[0].numerator().to_rug();
            for divisor in &values[1..] {
                let divisor = divisor.numerator().to_rug();
                if divisor == 0 {
                    return None;
                }
                let (quotient, remainder) = total.div_rem_euc(divisor);
                total = if op == Mod { remainder } else { quotient };
            }
            Some(ExactRational::from_integer(ExactInteger::from_rug(total)))
        }
        _ => Some(fold(op, values)),
    }
}

pub(super) fn form_name(op: RealSyntaxOperator) -> Arc<str> {
    Arc::from(match op {
        RealSyntaxOperator::Add => "+",
        RealSyntaxOperator::Sub => "-",
        RealSyntaxOperator::Mul => "*",
        RealSyntaxOperator::IntegerDiv => "div",
        RealSyntaxOperator::Mod => "mod",
        RealSyntaxOperator::Abs => "abs",
        _ => "arithmetic",
    })
}

// Exact operations receive operands no larger than this bit bound.
pub(super) const CONSTANT_BITS: usize = 65_536;

pub(super) fn check_constant(value: &ExactRational) -> Result<(), RealSyntaxOutcome> {
    if value.significant_bits() > u64::try_from(CONSTANT_BITS).expect("bit bound fits u64") {
        return Err(RealSyntaxOutcome::Incomplete {
            bound: CONSTANT_BITS,
        });
    }
    Ok(())
}

pub(super) fn check_reference(
    id: usize,
    nodes: &[PreparedRealSyntaxNode],
    limit: usize,
    at: crate::reader::Node<'_>,
) -> Result<(), RealSyntaxOutcome> {
    if matches!(&nodes[id], PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::DefinedFunction(id), ..
    } if *id >= limit)
    {
        return Err(error(at, RealSyntaxErrorKind::UnknownSymbol));
    }
    if let Some(value) = nodes[id].constant() {
        check_constant(&value)?;
    }
    Ok(())
}

pub(super) fn bounded_fold(
    op: RealSyntaxOperator,
    values: &[Option<ExactRational>],
    integer: bool,
) -> Result<Option<ExactRational>, RealSyntaxOutcome> {
    use RealSyntaxOperator::*;
    if !matches!(op, Add | Sub | Mul | Div | IntegerDiv | Mod | Abs) {
        return Ok(None);
    }
    for value in values.iter().flatten() {
        check_constant(value)?;
    }
    let Some(values) = values.iter().cloned().collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    if op == Div && values[1..].iter().any(|value| value.numerator().is_zero()) {
        return Ok(None);
    }
    let Some(head) = values.first() else {
        return Ok(None);
    };
    let mut total = if values.len() == 1 && op == Sub {
        fold(op, vec![head.clone()])
    } else if op == Abs {
        head.abs()
    } else {
        head.clone()
    };
    for value in &values[1..] {
        total = if integer {
            let Some(result) = fold_integer(op, &[Some(total), Some(value.clone())]) else {
                return Ok(None);
            };
            result
        } else {
            fold(op, vec![total, value.clone()])
        };
        check_constant(&total)?;
    }
    check_constant(&total)?;
    Ok(Some(total))
}

pub(super) fn fold(operator: RealSyntaxOperator, values: Vec<ExactRational>) -> ExactRational {
    let mut values = values;
    let head = values.remove(0);
    match operator {
        RealSyntaxOperator::Add => {
            let mut total = head;
            for value in values {
                total = total.add(&value);
            }
            total
        }
        RealSyntaxOperator::Sub => {
            if values.is_empty() {
                return head.neg();
            }
            let mut total = head;
            for value in values {
                total = total.sub(&value);
            }
            total
        }
        RealSyntaxOperator::Mul => {
            let mut total = head;
            for value in values {
                total = total.mul(&value);
            }
            total
        }
        RealSyntaxOperator::Div => {
            let mut total = head;
            for value in values {
                total = total.div(&value).expect("divisor is a nonzero constant");
            }
            total
        }
        _ => unreachable!("only arithmetic operators reach the fold"),
    }
}
