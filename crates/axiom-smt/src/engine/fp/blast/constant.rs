use rug::Integer;

use super::{Blast, Id, Kind, Op};
use crate::elaboration::bv_syntax::Sort;

// Bound unpolled primitive work; larger applications retain normal lowering.
const MAX_CONSTANT_ARGUMENTS: usize = 8;

enum Constant {
    Boolean(bool),
    Bits(u32, Integer),
}

impl Constant {
    fn sort(&self) -> Sort {
        match self {
            Self::Boolean(_) => Sort::Bool,
            Self::Bits(width, _) => Sort::bits(*width).expect("positive literal width"),
        }
    }
}

impl Blast {
    pub(super) fn fold_constant(&self, op: Op, args: &[Id]) -> Option<Id> {
        if args.len() > MAX_CONSTANT_ARGUMENTS {
            return None;
        }
        let (minimum, maximum) = op.arity();
        if args.len() < minimum || maximum.is_some_and(|max| args.len() > max) {
            return None;
        }
        if op == Op::Equal && args.iter().all(|id| *id == args[0]) {
            return Some(self.boolean(true));
        }
        if matches!(op, Op::And | Op::Or) {
            let shortcut = {
                let nodes = self.nodes.borrow();
                let boolean = |id: &Id| {
                    matches!(
                        &nodes[id.index],
                        Kind::Boolean(_)
                            | Kind::Variable(_, None)
                            | Kind::Apply(
                                Op::Not
                                    | Op::And
                                    | Op::Or
                                    | Op::Xor
                                    | Op::Implies
                                    | Op::Equal
                                    | Op::Distinct
                                    | Op::Ult
                                    | Op::Ule
                                    | Op::Ugt
                                    | Op::Uge
                                    | Op::Slt
                                    | Op::Sle
                                    | Op::Sgt
                                    | Op::Sge,
                                _
                            )
                    )
                };
                if args.iter().all(boolean) {
                    let absorbing = op == Op::Or;
                    if args.iter().any(
                        |id| matches!(nodes[id.index], Kind::Boolean(value) if value == absorbing),
                    ) {
                        Some(Err(absorbing))
                    } else if args.len() == 2 {
                        args.iter()
                            .position(|id| matches!(nodes[id.index], Kind::Boolean(_)))
                            .map(|index| Ok(args[1 - index]))
                    } else {
                        None
                    }
                } else {
                    None
                }
            };
            if let Some(shortcut) = shortcut {
                return Some(match shortcut {
                    Ok(id) => id,
                    Err(value) => self.boolean(value),
                });
            }
        }
        if op == Op::Ite && args[1].width.is_some() && args[1].width == args[2].width {
            if let Kind::Boolean(condition) = self.nodes.borrow()[args[0].index] {
                return Some(args[if condition { 1 } else { 2 }]);
            }
        }
        let values = {
            let nodes = self.nodes.borrow();
            args.iter()
                .map(|id| match &nodes[id.index] {
                    Kind::Boolean(value) => Some(Constant::Boolean(*value)),
                    Kind::Literal(text, width)
                        if (1..=super::real::MAX_REAL_BITS).contains(width) =>
                    {
                        let value = Integer::from_str_radix(text, 10).ok()?;
                        (value >= 0 && value.significant_bits() <= *width)
                            .then_some(Constant::Bits(*width, value))
                    }
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?
        };
        let sorts = values.iter().map(Constant::sort).collect::<Vec<_>>();
        let result_sort = op.result(&sorts).ok()?;
        if op == Op::Concat && args.len() != 2 {
            return None;
        }
        if matches!(op, Op::Equal | Op::Distinct) {
            let equal = |a: &Constant, b: &Constant| match (a, b) {
                (Constant::Boolean(a), Constant::Boolean(b)) => a == b,
                (Constant::Bits(_, a), Constant::Bits(_, b)) => a == b,
                _ => false,
            };
            let result = if op == Op::Equal {
                values[1..].iter().all(|value| equal(&values[0], value))
            } else {
                values.iter().enumerate().all(|(index, value)| {
                    values[..index].iter().all(|earlier| !equal(value, earlier))
                })
            };
            return Some(self.boolean(result));
        }
        if let Constant::Boolean(first) = values[0] {
            if op == Op::Ite {
                return Some(args[if first { 1 } else { 2 }]);
            }
            let booleans = values
                .iter()
                .map(|value| match value {
                    Constant::Boolean(value) => Some(*value),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            let value = match op {
                Op::Not => !first,
                Op::And => booleans.iter().all(|value| *value),
                Op::Or => booleans.iter().any(|value| *value),
                Op::Xor => booleans.iter().fold(false, |a, b| a ^ b),
                Op::Implies => {
                    booleans[..booleans.len() - 1].iter().any(|value| !value)
                        || booleans[booleans.len() - 1]
                }
                _ => return None,
            };
            return Some(self.boolean(value));
        }
        let Constant::Bits(width, first) = &values[0] else {
            return None;
        };
        let width = *width;
        let signed = |value: &Integer| {
            if value.get_bit(width - 1) {
                value.clone() - (Integer::from(1) << width)
            } else {
                value.clone()
            }
        };
        let numbers = values
            .iter()
            .map(|value| match value {
                Constant::Bits(_, value) => Some(value),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let second = numbers.get(1).copied();
        if matches!(
            op,
            Op::Ult | Op::Ule | Op::Ugt | Op::Uge | Op::Slt | Op::Sle | Op::Sgt | Op::Sge
        ) {
            let second = second?;
            let cmp = if matches!(op, Op::Slt | Op::Sle | Op::Sgt | Op::Sge) {
                signed(first).cmp(&signed(second))
            } else {
                first.cmp(second)
            };
            return Some(self.boolean(match op {
                Op::Ult | Op::Slt => cmp.is_lt(),
                Op::Ule | Op::Sle => !cmp.is_gt(),
                Op::Ugt | Op::Sgt => cmp.is_gt(),
                Op::Uge | Op::Sge => !cmp.is_lt(),
                _ => unreachable!(),
            }));
        }
        let Sort::BitVector(result_width) = result_sort else {
            return None;
        };
        let result_width = result_width.get();
        if result_width > super::real::MAX_REAL_BITS {
            return None;
        }
        let mask: Integer = (Integer::from(1) << result_width) - 1;
        let value = match op {
            Op::NotBits => !first.clone(),
            Op::Negate => -first.clone(),
            Op::Extract(_, low) => first.clone() >> low,
            Op::ZeroExtend(_) => first.clone(),
            Op::SignExtend(_) => signed(first),
            Op::Concat => (first.clone() << args[1].width?) | second?,
            Op::Add | Op::Multiply | Op::AndBits | Op::OrBits | Op::XorBits => {
                let mut accumulator = first.clone();
                for &number in &numbers[1..] {
                    match op {
                        Op::Add => accumulator += number,
                        Op::Multiply => accumulator *= number,
                        Op::AndBits => accumulator &= number,
                        Op::OrBits => accumulator |= number,
                        Op::XorBits => accumulator ^= number,
                        _ => unreachable!(),
                    }
                    accumulator &= &mask;
                }
                accumulator
            }
            Op::Subtract => Integer::from(first - second?),
            Op::Udiv => {
                if second? == &0 {
                    mask.clone()
                } else {
                    Integer::from(first / second?)
                }
            }
            Op::Urem => {
                if second? == &0 {
                    first.clone()
                } else {
                    Integer::from(first % second?)
                }
            }
            Op::Sdiv | Op::Srem | Op::Smod => {
                let a = signed(first);
                let b = signed(second?);
                if b == 0 {
                    if op != Op::Sdiv {
                        a
                    } else if a < 0 {
                        1.into()
                    } else {
                        mask.clone()
                    }
                } else {
                    match op {
                        Op::Sdiv => a / b,
                        Op::Srem => a % b,
                        Op::Smod => a.div_rem_floor(b).1,
                        _ => unreachable!(),
                    }
                }
            }
            Op::Shl | Op::Lshr | Op::Ashr => {
                let amount = second?.to_u32().unwrap_or(width).min(width);
                match op {
                    Op::Shl => first.clone() << amount,
                    Op::Lshr => first.clone() >> amount,
                    Op::Ashr => signed(first) >> amount,
                    _ => unreachable!(),
                }
            }
            Op::Comp => Integer::from(first == second?),
            _ => return None,
        };
        Some(self.decimal((value & mask).to_string(), result_width))
    }
}
