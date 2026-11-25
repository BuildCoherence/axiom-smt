//! Capability classification and value computation.
//!
//! The unsupported kinds are named before any arithmetic, then every
//! value is computed once in the table's post-order. Shared subterms
//! are unique nodes, so no evaluation recurses on the table's depth.

use super::*;

pub(super) fn first_unsupported(
    nodes: &[RealNode],
    poller: &mut Poller<'_>,
) -> Result<Option<usize>, StopReason> {
    for (index, node) in nodes.iter().enumerate() {
        poller.visit()?;
        let kind = node.kind;
        if matches!(
            kind,
            RealNodeKind::Power
                | RealNodeKind::AbsoluteValue
                | RealNodeKind::Floor
                | RealNodeKind::Ceiling
                | RealNodeKind::Round
        ) {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

pub(super) fn evaluate_values(
    nodes: &[RealNode],
    roots: &RealRoots,
    model: &RealModel,
    limits: &RealLimits,
    poller: &mut Poller<'_>,
) -> RealEvaluation {
    let mut values: Vec<Option<RealEvalValue>> = vec![None; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        if let Err(reason) = poller.visit() {
            return RealEvaluation::Stopped(reason);
        }
        if index >= limits.unique_nodes {
            return RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
                bound: RealBound::UniqueNodes(limits.unique_nodes),
                operation: node.kind,
                node: index as u32,
            });
        }
        match compute_value(node, index as u32, &values, model, limits, poller) {
            Ok(value) => values[index] = Some(value),
            Err(outcome) => return outcome,
        }
    }
    if let Err(reason) = poller.visit() {
        return RealEvaluation::Stopped(reason);
    }
    evaluate_roots(roots, &values, poller)
}

fn evaluate_roots(
    roots: &RealRoots,
    values: &[Option<RealEvalValue>],
    poller: &mut Poller<'_>,
) -> RealEvaluation {
    let root_value = |root: &RealRoot| -> bool {
        match &values[table_index(root.node)] {
            Some(RealEvalValue::Boolean(value)) => *value,
            _ => unreachable!("roots are checked Boolean before evaluation"),
        }
    };
    let collect = |roots: &[RealRoot], poller: &mut Poller<'_>| {
        roots
            .iter()
            .map(|root| {
                poller.visit().map_err(RealEvaluation::Stopped)?;
                Ok(root_value(root))
            })
            .collect::<Result<Vec<bool>, RealEvaluation>>()
    };
    let assertions = match collect(&roots.assertions, poller) {
        Ok(values) => values,
        Err(outcome) => return outcome,
    };
    let assumptions = match collect(&roots.assumptions, poller) {
        Ok(values) => values,
        Err(outcome) => return outcome,
    };
    let mut first_false = None;
    for (root, value) in roots.assertions.iter().zip(&assertions) {
        if let Err(reason) = poller.visit() {
            return RealEvaluation::Stopped(reason);
        }
        if !*value {
            first_false = Some(RealFalseRoot::Assertion {
                position: root.position,
            });
            break;
        }
    }
    if first_false.is_none() {
        for (root, value) in roots.assumptions.iter().zip(&assumptions) {
            if let Err(reason) = poller.visit() {
                return RealEvaluation::Stopped(reason);
            }
            if !*value {
                first_false = Some(RealFalseRoot::Assumption {
                    position: root.position,
                });
                break;
            }
        }
    }
    RealEvaluation::Decided(RealVerdict {
        assertions: assertions.into_boxed_slice(),
        assumptions: assumptions.into_boxed_slice(),
        first_false,
    })
}

/// Computes one node's value from its earlier nodes' values.
fn compute_value(
    node: &RealNode,
    index: u32,
    values: &[Option<RealEvalValue>],
    model: &RealModel,
    limits: &RealLimits,
    poller: &mut Poller<'_>,
) -> Result<RealEvalValue, RealEvaluation> {
    let value = |slot: usize| -> &RealEvalValue {
        values[table_index(node.args[slot])]
            .as_ref()
            .expect("arguments are earlier nodes, computed in order")
    };
    match node.kind {
        RealNodeKind::Variable(symbol) => {
            let index = model.symbol_values[table_index(symbol)].ok_or(
                RealEvaluation::Rejected(RealArtifactError::SymbolValueMissing { symbol }),
            )?;
            Ok(model.values[table_index(index)].clone())
        }
        RealNodeKind::RealNumeral => Ok(node
            .constant
            .clone()
            .expect("numeral constants are checked before evaluation")
            .into_value()),
        RealNodeKind::IntNumeral => Ok(node
            .constant
            .clone()
            .expect("numeral constants are checked before evaluation")
            .into_int_value()),
        RealNodeKind::BoolLiteral(value) => Ok(RealEvalValue::Boolean(value)),
        RealNodeKind::UnaryMinus => match value(0) {
            RealEvalValue::Real(rational) => Ok(RealEvalValue::Real(rational.negated())),
            RealEvalValue::Int(integer) => Ok(RealEvalValue::Int(-integer.clone())),
            _ => unreachable!("unary minus arguments are checked numeric"),
        },
        RealNodeKind::Add | RealNodeKind::Mul | RealNodeKind::Sub => match value(0) {
            RealEvalValue::Real(first) => {
                let mut result = first.clone();
                for slot in 1..node.args.len() {
                    poller.visit().map_err(RealEvaluation::Stopped)?;
                    let argument = value(slot).as_rational();
                    let operation = node.kind;
                    result = match operation {
                        RealNodeKind::Add => result.add(argument),
                        RealNodeKind::Mul => result.mul(argument),
                        RealNodeKind::Sub => result.sub(argument),
                        _ => unreachable!("fold is one of add, mul, sub"),
                    };
                    check_bits(&result, operation, index, limits)?;
                }
                Ok(RealEvalValue::Real(result))
            }
            RealEvalValue::Int(first) => {
                let mut result = first.clone();
                for slot in 1..node.args.len() {
                    poller.visit().map_err(RealEvaluation::Stopped)?;
                    let argument = value(slot).as_int();
                    result = match node.kind {
                        RealNodeKind::Add => result + argument,
                        RealNodeKind::Mul => result * argument,
                        RealNodeKind::Sub => result - argument,
                        _ => unreachable!("fold is one of add, mul, sub"),
                    };
                    check_int_bits(&result, node.kind, index, limits)?;
                }
                Ok(RealEvalValue::Int(result))
            }
            _ => unreachable!("fold arguments are checked numeric"),
        },
        RealNodeKind::Div => {
            let numerator = value(0).as_rational();
            let denominator = value(1).as_rational();
            if denominator.is_zero() {
                exceptional_zero(
                    RealExceptionalOperator::Division,
                    index,
                    model,
                    value(0),
                    poller,
                )
            } else {
                let result = numerator.divide(denominator);
                check_bits(&result, RealNodeKind::Div, index, limits)?;
                Ok(RealEvalValue::Real(result))
            }
        }
        RealNodeKind::IntDiv => {
            let divisor = value(1).as_int();
            if divisor.is_zero() {
                return exceptional_zero(
                    RealExceptionalOperator::IntegerDivision,
                    index,
                    model,
                    value(0),
                    poller,
                );
            }
            let (quotient, _) = euclidean_division(value(0).as_int(), value(1).as_int());
            check_int_bits(&quotient, RealNodeKind::IntDiv, index, limits)?;
            Ok(RealEvalValue::Int(quotient))
        }
        RealNodeKind::IntMod => {
            let divisor = value(1).as_int();
            if divisor.is_zero() {
                return exceptional_zero(
                    RealExceptionalOperator::IntegerModulus,
                    index,
                    model,
                    value(0),
                    poller,
                );
            }
            let (_, remainder) = euclidean_division(value(0).as_int(), value(1).as_int());
            check_int_bits(&remainder, RealNodeKind::IntMod, index, limits)?;
            Ok(RealEvalValue::Int(remainder))
        }
        RealNodeKind::IntAbs => Ok(RealEvalValue::Int(value(0).as_int().clone().abs())),
        RealNodeKind::ToReal => {
            let integer = value(0).as_int().clone();
            let result = RealRational::from_parts(integer, Integer::from(1));
            check_bits(&result, RealNodeKind::ToReal, index, limits)?;
            Ok(RealEvalValue::Real(result))
        }
        RealNodeKind::ToInt => {
            let rational = value(0).as_rational();
            let (numerator, denominator) = rational.normalized();
            let (quotient, _) = numerator.div_rem_floor(denominator);
            check_int_bits(&quotient, RealNodeKind::ToInt, index, limits)?;
            Ok(RealEvalValue::Int(quotient))
        }
        RealNodeKind::IsInt => {
            let rational = value(0).as_rational();
            let (_, denominator) = rational.normalized();
            Ok(RealEvalValue::Boolean(denominator.eq(&Integer::from(1))))
        }
        RealNodeKind::LessThan
        | RealNodeKind::LessEqual
        | RealNodeKind::GreaterThan
        | RealNodeKind::GreaterEqual => {
            let strict = matches!(
                node.kind,
                RealNodeKind::LessThan | RealNodeKind::GreaterThan
            );
            let flip = matches!(
                node.kind,
                RealNodeKind::GreaterThan | RealNodeKind::GreaterEqual
            );
            let mut result = true;
            for (left, right) in node.args.iter().zip(node.args.iter().skip(1)) {
                poller.visit().map_err(RealEvaluation::Stopped)?;
                let left = values[table_index(*left)]
                    .as_ref()
                    .expect("earlier nodes computed");
                let right = values[table_index(*right)]
                    .as_ref()
                    .expect("earlier nodes computed");
                let (first, second) = if flip { (right, left) } else { (left, right) };
                let ordered = match (first, second) {
                    (RealEvalValue::Real(l), RealEvalValue::Real(r)) => l.cmp(r),
                    (RealEvalValue::Int(l), RealEvalValue::Int(r)) => l.cmp(r),
                    _ => unreachable!("comparison arguments are checked numeric"),
                };
                result &= match ordered {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Equal => !strict,
                    std::cmp::Ordering::Greater => false,
                };
            }
            Ok(RealEvalValue::Boolean(result))
        }
        RealNodeKind::Equal => {
            let first = value(0);
            let mut result = true;
            for argument in &node.args[1..] {
                poller.visit().map_err(RealEvaluation::Stopped)?;
                if values[table_index(*argument)].as_ref() != Some(first) {
                    result = false;
                    break;
                }
            }
            Ok(RealEvalValue::Boolean(result))
        }
        RealNodeKind::Distinct => {
            let mut result = true;
            for (i, left) in node.args.iter().enumerate() {
                for right in &node.args[i + 1..] {
                    poller.visit().map_err(RealEvaluation::Stopped)?;
                    if values[table_index(*left)].as_ref() == values[table_index(*right)].as_ref() {
                        result = false;
                    }
                }
            }
            Ok(RealEvalValue::Boolean(result))
        }
        RealNodeKind::Itte => {
            let condition = match value(0) {
                RealEvalValue::Boolean(value) => *value,
                _ => unreachable!("the condition is checked Boolean"),
            };
            let slot = table_index(if condition {
                node.args[1]
            } else {
                node.args[2]
            });
            Ok(values[slot].clone().expect("earlier nodes computed"))
        }
        RealNodeKind::Not => {
            let argument = match value(0) {
                RealEvalValue::Boolean(value) => *value,
                _ => unreachable!("the argument is checked Boolean"),
            };
            Ok(RealEvalValue::Boolean(!argument))
        }
        RealNodeKind::And | RealNodeKind::Or | RealNodeKind::Xor | RealNodeKind::Implies => {
            let booleans: Vec<bool> = node
                .args
                .iter()
                .map(|argument| {
                    poller.visit().map_err(RealEvaluation::Stopped)?;
                    Ok(
                        match values[table_index(*argument)]
                            .as_ref()
                            .expect("checked Boolean")
                        {
                            RealEvalValue::Boolean(value) => *value,
                            _ => unreachable!("arguments are checked Boolean"),
                        },
                    )
                })
                .collect::<Result<_, RealEvaluation>>()?;
            let result = match node.kind {
                RealNodeKind::And | RealNodeKind::Or => {
                    let conjunction = node.kind == RealNodeKind::And;
                    let mut result = conjunction;
                    for value in &booleans {
                        poller.visit().map_err(RealEvaluation::Stopped)?;
                        if *value != conjunction {
                            result = *value;
                            break;
                        }
                    }
                    result
                }
                RealNodeKind::Xor => {
                    let mut result = false;
                    for value in &booleans {
                        poller.visit().map_err(RealEvaluation::Stopped)?;
                        result ^= *value;
                    }
                    result
                }
                // Right associative: a => b => c is a => (b => c).
                RealNodeKind::Implies => {
                    let mut result = *booleans.last().expect("checked at least two arguments");
                    for value in booleans[..booleans.len() - 1].iter().rev() {
                        poller.visit().map_err(RealEvaluation::Stopped)?;
                        result = !value || result;
                    }
                    result
                }
                _ => unreachable!("boolean connective"),
            };
            Ok(RealEvalValue::Boolean(result))
        }
        RealNodeKind::Function(symbol) => {
            let interpretation = &model.interpretations[table_index(symbol)]
                .as_ref()
                .expect("function interpretations are checked before evaluation");
            let arguments: Vec<&RealEvalValue> = node
                .args
                .iter()
                .map(|argument| {
                    poller.visit().map_err(RealEvaluation::Stopped)?;
                    Ok(values[table_index(*argument)]
                        .as_ref()
                        .expect("earlier nodes computed"))
                })
                .collect::<Result<_, RealEvaluation>>()?;
            function_result(
                &interpretation.rows,
                interpretation.default,
                &arguments,
                model,
                poller,
            )
        }
        // The capability scan precedes evaluation; the arm stays so an
        // unsupported kind is incomplete, never a value.
        kind => Err(RealEvaluation::Incomplete(RealIncomplete::NotSupported {
            node: index,
            kind,
        })),
    }
}
fn euclidean_division(m: &Integer, n: &Integer) -> (Integer, Integer) {
    let abs_divisor = n.clone().abs();
    let (mut quotient, mut remainder) = m.clone().div_rem(n.clone());
    if remainder.is_negative() {
        remainder += &abs_divisor;
        if n.is_negative() {
            quotient += 1;
        } else {
            quotient -= 1;
        }
    }
    (quotient, remainder)
}

/// The model's interpretation for one total operator at a zero
/// divisor, looked up by the numerator's value. A model that lacks the
/// interpretation when a zero divisor is reached is malformed, never a
/// value.
fn exceptional_zero(
    operator: RealExceptionalOperator,
    index: u32,
    model: &RealModel,
    numerator: &RealEvalValue,
    poller: &mut Poller<'_>,
) -> Result<RealEvalValue, RealEvaluation> {
    let mut exceptional = None;
    for interpretation in &model.exceptional {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        if interpretation.operator == operator {
            exceptional = Some(interpretation);
            break;
        }
    }
    let exceptional = exceptional.ok_or(RealEvaluation::Rejected(
        RealArtifactError::ExceptionalInterpretationMissing {
            node: index,
            operator,
        },
    ))?;
    exceptional_result(
        &exceptional.rows,
        exceptional.default,
        &[numerator],
        model,
        poller,
    )
}

/// The bit bound measures a result before it is kept; an overbound
/// intermediate is incomplete with its bound, nothing partial.
fn check_bits(
    value: &RealRational,
    operation: RealNodeKind,
    node: u32,
    limits: &RealLimits,
) -> Result<(), RealEvaluation> {
    if value.significant_bits() > limits.rational_bits {
        return Err(RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound: RealBound::RationalBits(limits.rational_bits),
            operation,
            node,
        }));
    }
    Ok(())
}

/// The bit bound measures an integer result before it is kept; an
/// overbound intermediate is incomplete with its bound, nothing partial.
fn check_int_bits(
    value: &Integer,
    operation: RealNodeKind,
    node: u32,
    limits: &RealLimits,
) -> Result<(), RealEvaluation> {
    if value.significant_bits() as usize > limits.rational_bits {
        return Err(RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound: RealBound::RationalBits(limits.rational_bits),
            operation,
            node,
        }));
    }
    Ok(())
}

/// The row whose argument values equal the computed arguments; the
/// default otherwise. Rows are matched by value, so two argument terms
/// with one value read one row.
fn function_result(
    rows: &[RealFunctionRow],
    default: u32,
    arguments: &[&RealEvalValue],
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> Result<RealEvalValue, RealEvaluation> {
    exceptional_result(rows, default, arguments, model, poller)
}

fn exceptional_result(
    rows: &[RealFunctionRow],
    default: u32,
    arguments: &[&RealEvalValue],
    model: &RealModel,
    poller: &mut Poller<'_>,
) -> Result<RealEvalValue, RealEvaluation> {
    for row in rows {
        poller.visit().map_err(RealEvaluation::Stopped)?;
        let mut matches = row.arguments.len() == arguments.len();
        if matches {
            for (argument, want) in row.arguments.iter().zip(arguments.iter()) {
                poller.visit().map_err(RealEvaluation::Stopped)?;
                if model.values[table_index(*argument)] != **want {
                    matches = false;
                    break;
                }
            }
        }
        if matches {
            return Ok(model.values[table_index(row.result)].clone());
        }
    }
    Ok(model.values[table_index(default)].clone())
}

#[cfg(test)]
#[path = "real_eval_compute_poll_tests.rs"]
mod poll_tests;
