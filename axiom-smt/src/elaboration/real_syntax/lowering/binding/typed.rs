use super::super::pipe::Parsed;
use super::{apply, declared, Form, Id, Store, Unbound, Value};
use crate::certify::real_eval::{RealNode, RealNodeKind as K, RealSort};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::int_lowering::original::Originals;
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::exact::{ExactInteger, ExactRational};

fn outside(what: impl std::fmt::Debug) -> Unbound {
    Unbound::Lowered(format!("typed search view: {what:?}"))
}

fn symbol(
    parsed: &Parsed,
    originals: &Originals,
    index: u32,
    sort: RealSort,
    store: &mut Store,
) -> Result<Value, Unbound> {
    let symbol = originals
        .symbols
        .get(usize::try_from(index).map_err(|_| outside(("symbol capacity", index)))?)
        .ok_or_else(|| outside(("symbol", index)))?;
    if symbol.result_sort != sort || !symbol.argument_sorts.is_empty() {
        return Err(outside(("symbol signature", index)));
    }
    let expected = match sort {
        RealSort::Int => RealSyntaxSort::Integer,
        RealSort::Boolean => RealSyntaxSort::Boolean,
        _ => return Err(outside(("symbol sort", index))),
    };
    let environment = &parsed.environment;
    let id = *environment
        .symbol_by_name
        .get(symbol.name.as_str())
        .ok_or_else(|| outside(("undeclared symbol", index)))?;
    let declaration = environment
        .symbols
        .get(id)
        .ok_or_else(|| outside(("declaration", index)))?;
    if declaration.result_sort != expected || !declaration.arg_sorts.is_empty() {
        return Err(outside(("declaration signature", index)));
    }
    declared(store, id, expected)?.ok_or_else(|| outside(("declaration sort", index)))
}

fn operator(
    node: &RealNode,
    operands: &[Value],
    control: &CheckControl,
) -> Result<&'static str, Unbound> {
    let count = operands.len();
    let (mut integers, mut booleans) = (true, true);
    for value in operands {
        control.poll().map_err(|_| Unbound::Stopped)?;
        integers &= matches!(value, Value::Sum(_));
        booleans &= matches!(value, Value::Form(_));
    }
    let int = node.sort == RealSort::Int && integers;
    let boolean = node.sort == RealSort::Boolean;
    match node.kind {
        K::UnaryMinus if int && count == 1 => Ok("-"),
        K::Add if int && count >= 1 => Ok("+"),
        K::Sub if int && count >= 2 => Ok("-"),
        K::Mul if int && count >= 2 => Ok("*"),
        K::IntDiv if int && count == 2 => Ok("div"),
        K::IntMod if int && count == 2 => Ok("mod"),
        K::IntAbs if int && count == 1 => Ok("abs"),
        K::Not if boolean && booleans && count == 1 => Ok("not"),
        K::And if boolean && booleans && count >= 1 => Ok("and"),
        K::Or if boolean && booleans && count >= 1 => Ok("or"),
        K::Xor if boolean && booleans && count >= 2 => Ok("xor"),
        K::Implies if boolean && booleans && count >= 2 => Ok("=>"),
        K::Equal if boolean && (integers || booleans) && count >= 2 => Ok("="),
        K::Distinct if boolean && (integers || booleans) && count >= 2 => Ok("distinct"),
        K::LessThan if boolean && integers && count >= 2 => Ok("<"),
        K::LessEqual if boolean && integers && count >= 2 => Ok("<="),
        K::GreaterThan if boolean && integers && count >= 2 => Ok(">"),
        K::GreaterEqual if boolean && integers && count >= 2 => Ok(">="),
        K::Itte => match (node.sort, operands) {
            (RealSort::Int, [Value::Form(_), Value::Sum(_), Value::Sum(_)])
            | (RealSort::Boolean, [Value::Form(_), Value::Form(_), Value::Form(_)]) => Ok("ite"),
            _ => Err(outside(("ite signature", node.kind))),
        },
        _ => Err(outside(("operator signature", node.kind))),
    }
}

/// Imports typed integer terms independently of their producer and lowering.
pub(super) fn roots(
    parsed: &Parsed,
    originals: &Originals,
    store: &mut Store,
    control: &CheckControl,
) -> Result<Vec<Id>, Unbound> {
    let mut values = Vec::new();
    values
        .try_reserve(originals.nodes.len())
        .map_err(|_| Unbound::Budget)?;
    let mut operands = Vec::new();
    for (position, node) in originals.nodes.iter().enumerate() {
        control.poll().map_err(|_| Unbound::Stopped)?;
        store.charge(1)?;
        store.charge(node.args.len())?;
        operands.clear();
        operands
            .try_reserve(node.args.len())
            .map_err(|_| Unbound::Budget)?;
        for &argument in &node.args {
            control.poll().map_err(|_| Unbound::Stopped)?;
            let offset = usize::try_from(argument)
                .map_err(|_| outside(("operand capacity", position, argument)))?;
            if offset >= position {
                return Err(outside(("non-postorder operand", position, argument)));
            }
            operands.push(
                values
                    .get(offset)
                    .copied()
                    .ok_or_else(|| outside(("missing operand", position, argument)))?,
            );
        }
        if node.kind != K::IntNumeral && node.constant.is_some() {
            return Err(outside(("unexpected constant", position)));
        }
        let value =
            match node.kind {
                K::Variable(index) if node.args.is_empty() => {
                    symbol(parsed, originals, index, node.sort, store)?
                }
                K::IntNumeral if node.args.is_empty() && node.sort == RealSort::Int => {
                    let constant = node
                        .constant
                        .as_ref()
                        .ok_or_else(|| outside(("missing integer", position)))?;
                    if constant.denominator() != &rug::Integer::from(1) {
                        return Err(outside(("nonintegral integer", position)));
                    }
                    Value::Sum(store.constant(ExactRational::from_integer(
                        ExactInteger::from_rug(constant.numerator().clone()),
                    ))?)
                }
                K::BoolLiteral(value) if node.args.is_empty() && node.sort == RealSort::Boolean => {
                    Value::Form(store.form(Form::Const(value))?)
                }
                _ => apply(store, operator(node, &operands, control)?, &operands)?
                    .ok_or_else(|| outside(("unsupported operation", position)))?,
            };
        values.push(value);
    }
    let mut result = Vec::new();
    result
        .try_reserve(originals.roots.len())
        .map_err(|_| Unbound::Budget)?;
    for (position, root) in originals.roots.iter().enumerate() {
        control.poll().map_err(|_| Unbound::Stopped)?;
        store.charge(1)?;
        if root.position != position {
            return Err(outside(("root position", position, root.position)));
        }
        let offset = usize::try_from(root.node)
            .map_err(|_| outside(("root capacity", position, root.node)))?;
        let Some(Value::Form(value)) = values.get(offset) else {
            return Err(outside(("non-Boolean root", position, root.node)));
        };
        result.push(*value);
    }
    Ok(result)
}

#[cfg(test)]
mod tests;
