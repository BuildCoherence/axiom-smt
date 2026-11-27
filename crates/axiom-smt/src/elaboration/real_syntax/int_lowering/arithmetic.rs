use std::collections::BTreeMap;

use super::Boolean;
use super::{constant, q, Chain, Claim, Failure, Lowered, Meter, Value};
use crate::certify::real_eval::{RealNode, RealNodeKind, RealSort};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::exact::ExactRational;

fn sum(
    operands: &[Expression],
    signs: &[ExactRational],
    meter: &mut Meter<'_>,
) -> Result<Expression, Failure> {
    let mut terms = BTreeMap::<u32, ExactRational>::new();
    let mut value = q(0);
    for (operand, sign) in operands.iter().zip(signs) {
        meter.take(1)?;
        value = value.add(&operand.constant.mul(sign));
        meter.value(&value)?;
        for (id, coefficient) in &operand.terms {
            meter.take(1)?;
            let coefficient = coefficient.mul(sign);
            let current = terms.entry(*id).or_insert_with(|| q(0));
            *current = current.add(&coefficient);
            meter.value(current)?;
        }
    }
    Ok(Expression {
        terms: terms.into_iter().filter(|(_, c)| *c != q(0)).collect(),
        constant: value,
    })
}

impl Lowered {
    fn fold_boolean(
        &mut self,
        args: &[usize],
        op: RealNodeKind,
        meter: &mut Meter<'_>,
    ) -> Result<usize, Failure> {
        let (&first, rest) = args
            .split_first()
            .ok_or_else(|| Failure::Defect("empty Boolean connective".into()))?;
        if op == RealNodeKind::Implies {
            let mut value = *args.last().unwrap();
            for &arg in args[..args.len() - 1].iter().rev() {
                value = self.boolean(Boolean::Implies(arg, value), meter)?;
            }
            return Ok(value);
        }
        let mut value = first;
        for &arg in rest {
            value = self.boolean(
                match op {
                    RealNodeKind::And => Boolean::And(value, arg),
                    RealNodeKind::Or => Boolean::Or(value, arg),
                    RealNodeKind::Xor => Boolean::Xor(value, arg),
                    _ => return Err(Failure::Defect("Boolean fold kind".into())),
                },
                meter,
            )?;
        }
        if !rest.is_empty() && matches!(op, RealNodeKind::And | RealNodeKind::Or) {
            self.chains.push(Chain {
                conjunction: op == RealNodeKind::And,
                head: value,
                members: args.to_vec(),
            });
        }
        Ok(value)
    }

    /// The conjunction of a chain's pairs: ((p0 and p1) and p2) ..., no chain claimed.
    fn conjunction(&mut self, args: &[usize], meter: &mut Meter<'_>) -> Result<usize, Failure> {
        let Some((&first, rest)) = args.split_first() else {
            return self.boolean(Boolean::Constant(true), meter);
        };
        let mut value = first;
        for &arg in rest {
            value = self.boolean(Boolean::And(value, arg), meter)?;
        }
        Ok(value)
    }

    fn quotient(
        &mut self,
        numerator: Expression,
        divisor: Expression,
        meter: &mut Meter<'_>,
    ) -> Result<(Expression, Expression), Failure> {
        if !divisor.terms.is_empty()
            || divisor.constant == q(0)
            || divisor.constant.denominator() != crate::exact::ExactInteger::from(1)
        {
            return Err(Failure::Defect(
                "nonconstant or zero Integer divisor".into(),
            ));
        }
        if numerator.terms.is_empty() {
            meter.take(1)?;
            let (quotient, remainder) = numerator
                .constant
                .numerator()
                .to_rug()
                .div_rem_euc(divisor.constant.numerator().to_rug());
            return Ok((
                constant(ExactRational::from_integer(
                    crate::exact::ExactInteger::from_rug(quotient),
                )),
                constant(ExactRational::from_integer(
                    crate::exact::ExactInteger::from_rug(remainder),
                )),
            ));
        }
        let quotient = self.fresh(
            Claim::Quotient(numerator.clone(), divisor.constant.clone()),
            meter,
        )?;
        let remainder = self.fresh(
            Claim::Remainder(numerator.clone(), divisor.constant.clone()),
            meter,
        )?;
        let combined = sum(
            &[quotient.clone(), remainder.clone()],
            &[divisor.constant.clone(), q(1)],
            meter,
        )?;
        let equation = self.atom(numerator, Relation::Equal, combined, meter)?;
        self.assert(equation, meter)?;
        let lower = self.atom(
            remainder.clone(),
            Relation::GreaterEqual,
            constant(q(0)),
            meter,
        )?;
        self.assert(lower, meter)?;
        let upper = self.atom(
            remainder.clone(),
            Relation::LessEqual,
            constant(divisor.constant.abs().sub(&q(1))),
            meter,
        )?;
        self.assert(upper, meter)?;
        Ok((quotient, remainder))
    }

    fn conditional(
        &mut self,
        condition: usize,
        then_value: Expression,
        else_value: Expression,
        meter: &mut Meter<'_>,
    ) -> Result<Expression, Failure> {
        let value = self.fresh(
            Claim::Ite(condition, then_value.clone(), else_value.clone()),
            meter,
        )?;
        let left = self.atom(value.clone(), Relation::Equal, then_value, meter)?;
        let right = self.atom(value.clone(), Relation::Equal, else_value, meter)?;
        let positive = self.boolean(Boolean::Implies(condition, left), meter)?;
        let negative = self.boolean(Boolean::Not(condition), meter)?;
        let negative = self.boolean(Boolean::Implies(negative, right), meter)?;
        self.assert(positive, meter)?;
        self.assert(negative, meter)?;
        Ok(value)
    }

    pub(super) fn operation(
        &mut self,
        node: &RealNode,
        meter: &mut Meter<'_>,
    ) -> Result<Value, Failure> {
        use RealNodeKind as K;
        let ids = &node.args;
        if let K::Variable(symbol) = node.kind {
            if node.sort == RealSort::Int {
                let variable = if let Some(&variable) = self.integer_symbols.get(&symbol) {
                    variable
                } else {
                    let value = self.fresh(Claim::Symbol(symbol), meter)?;
                    let variable = value.terms[0].0;
                    self.integer_symbols.insert(symbol, variable);
                    variable
                };
                return Ok(Value::Integer(Expression {
                    terms: vec![(variable, q(1))],
                    constant: q(0),
                }));
            }
            let variable = if let Some(&variable) = self.boolean_symbols.get(&symbol) {
                variable
            } else {
                let variable = self.input.boolean_variables;
                self.input.boolean_variables = variable
                    .checked_add(1)
                    .ok_or_else(|| Failure::Defect("Boolean variable capacity".into()))?;
                self.boolean_symbols.insert(symbol, variable);
                variable
            };
            return self
                .boolean(Boolean::Variable(variable), meter)
                .map(Value::Boolean);
        }
        if node.kind == K::IntNumeral {
            let number = node
                .constant
                .as_ref()
                .ok_or_else(|| Failure::Defect("missing original numeral".into()))?;
            return Ok(Value::Integer(constant(ExactRational::from_integer(
                crate::exact::ExactInteger::from_rug(number.numerator().clone()),
            ))));
        }
        if node.sort == RealSort::Int && node.kind == K::Itte {
            let condition = self.bool(ids[0])?;
            let value = self.conditional(condition, self.int(ids[1])?, self.int(ids[2])?, meter)?;
            return Ok(Value::Integer(value));
        }
        if node.sort == RealSort::Int {
            let mut operands = Vec::with_capacity(ids.len());
            for &id in ids {
                meter.take(1)?;
                operands.push(self.int(id)?);
            }
            let expression = match node.kind {
                K::UnaryMinus => sum(&operands, &[q(-1)], meter)?,
                K::Add => sum(&operands, &vec![q(1); operands.len()], meter)?,
                K::Sub => {
                    let mut signs = vec![q(-1); operands.len()];
                    signs[0] = q(1);
                    sum(&operands, &signs, meter)?
                }
                K::Mul => {
                    let mut factor = q(1);
                    let mut term = None;
                    for operand in operands {
                        meter.take(1)?;
                        if operand.terms.is_empty() {
                            factor = factor.mul(&operand.constant);
                            meter.value(&factor)?;
                        } else if term.is_none() {
                            term = Some(operand);
                        } else {
                            return Err(Failure::Defect("nonlinear prepared product".into()));
                        }
                    }
                    sum(&[term.unwrap_or_else(|| constant(q(1)))], &[factor], meter)?
                }
                K::IntDiv | K::IntMod => {
                    let (quotient, remainder) =
                        self.quotient(operands[0].clone(), operands[1].clone(), meter)?;
                    if node.kind == K::IntDiv {
                        quotient
                    } else {
                        remainder
                    }
                }
                K::IntAbs if operands[0].terms.is_empty() => constant(operands[0].constant.abs()),
                K::IntAbs => {
                    let condition = self.atom(
                        operands[0].clone(),
                        Relation::GreaterEqual,
                        constant(q(0)),
                        meter,
                    )?;
                    let negative = sum(&[operands[0].clone()], &[q(-1)], meter)?;
                    self.conditional(condition, operands[0].clone(), negative, meter)?
                }
                K::Itte => unreachable!("Integer ite is handled before arithmetic operands"),
                _ => {
                    return Err(Failure::Defect(format!(
                        "Integer operation {:?}",
                        node.kind
                    )))
                }
            };
            return Ok(Value::Integer(expression));
        }
        let value = match node.kind {
            K::BoolLiteral(value) => self.boolean(Boolean::Constant(value), meter)?,
            K::Not => self.boolean(Boolean::Not(self.bool(ids[0])?), meter)?,
            K::And | K::Or | K::Xor | K::Implies => {
                let mut args = Vec::with_capacity(ids.len());
                for &id in ids {
                    meter.take(1)?;
                    args.push(self.bool(id)?);
                }
                self.fold_boolean(&args, node.kind, meter)?
            }
            K::Itte => {
                let condition = self.bool(ids[0])?;
                let then_value = self.bool(ids[1])?;
                let else_value = self.bool(ids[2])?;
                let first = self.boolean(Boolean::And(condition, then_value), meter)?;
                let negative = self.boolean(Boolean::Not(condition), meter)?;
                let second = self.boolean(Boolean::And(negative, else_value), meter)?;
                self.boolean(Boolean::Or(first, second), meter)?
            }
            K::Equal
            | K::Distinct
            | K::LessThan
            | K::LessEqual
            | K::GreaterThan
            | K::GreaterEqual => {
                let mut pairs = Vec::new();
                for left in 0..ids.len().saturating_sub(1) {
                    let end = if node.kind == K::Distinct {
                        ids.len()
                    } else {
                        left + 2
                    };
                    for right in left + 1..end {
                        meter.take(1)?;
                        let pair = match self.values.get(usize::try_from(ids[left]).unwrap()) {
                            Some(Value::Integer(_)) => self.atom(
                                self.int(ids[left])?,
                                match node.kind {
                                    K::Equal => Relation::Equal,
                                    K::Distinct => Relation::Distinct,
                                    K::LessThan => Relation::Less,
                                    K::LessEqual => Relation::LessEqual,
                                    K::GreaterThan => Relation::Greater,
                                    K::GreaterEqual => Relation::GreaterEqual,
                                    _ => unreachable!(),
                                },
                                self.int(ids[right])?,
                                meter,
                            )?,
                            Some(Value::Boolean(_)) => {
                                let xor = self.boolean(
                                    Boolean::Xor(self.bool(ids[left])?, self.bool(ids[right])?),
                                    meter,
                                )?;
                                if node.kind == K::Equal {
                                    self.boolean(Boolean::Not(xor), meter)?
                                } else {
                                    xor
                                }
                            }
                            None => return Err(Failure::Defect("comparison operand".into())),
                        };
                        pairs.push(pair);
                    }
                }
                self.conjunction(&pairs, meter)?
            }
            _ => {
                return Err(Failure::Defect(format!(
                    "Boolean operation {:?}",
                    node.kind
                )))
            }
        };
        Ok(Value::Boolean(value))
    }
}
