use super::{source, tick, Expression, Op, ScriptModel, Ty, NODE_BUDGET};
use crate::certify::real_eval::{
    evaluate_originals, RealEvaluation, RealLimits, RealModel, RealRoots,
};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::int_lowering::Limits;
use crate::elaboration::real_syntax::lowering::pipe;
use crate::elaboration::real_syntax::{nonlinear_bounded, RealSyntaxLogic};

pub(in crate::elaboration::real_syntax::quantified) fn judge(
    source: &str,
    logic: RealSyntaxLogic,
    model: &ScriptModel,
    control: &CheckControl,
) -> bool {
    checked(source, logic, model, control).is_some()
}

fn checked(
    source: &str,
    logic: RealSyntaxLogic,
    model: &ScriptModel,
    control: &CheckControl,
) -> Option<()> {
    let parsed = pipe::read_integer(&mut source.as_bytes(), control, logic).ok()?;
    let mut values = Values {
        model,
        control,
        witnesses: 0,
        work: 0,
        bodies: Vec::new(),
    };
    let mut ground = String::new();
    for form in parsed.forms() {
        let expression = source::read(
            form,
            parsed.environment(),
            &|id| Ok(format!("v{id}")),
            control,
        )
        .ok()?;
        let assertion = values.term(&expression, &[], Some(true), 0)?;
        ground.push_str(&format!("(assert {assertion})\n"));
    }
    if values.witnesses == 0 {
        return None;
    }
    for body in &values.bodies {
        ground.push_str(&format!("(assert {body})\n"));
    }
    let originals = nonlinear_bounded::read_originals(&ground, logic, control)?;
    let empty = RealModel {
        symbols: Box::new([]),
        symbol_values: Box::new([]),
        values: Box::new([]),
        interpretations: Box::new([]),
        exceptional: Box::new([]),
    };
    let roots = RealRoots {
        assertions: originals.roots.into(),
        assumptions: Box::new([]),
    };
    let limits = Limits::corpus();
    match evaluate_originals(
        &originals.nodes,
        &roots,
        &empty,
        &RealLimits {
            unique_nodes: limits.work,
            rational_bits: limits.bits,
        },
        control,
    ) {
        RealEvaluation::Decided(verdict)
            if verdict.first_false.is_none()
                && verdict.assertions.len() == parsed.forms().len() + values.bodies.len()
                && verdict.assertions.iter().all(|truth| *truth) =>
        {
            Some(())
        }
        _ => None,
    }
}

struct Values<'a> {
    model: &'a ScriptModel,
    control: &'a CheckControl,
    witnesses: usize,
    work: usize,
    bodies: Vec<String>,
}

fn value_expression(
    model: &ScriptModel,
    name: &str,
    sort: Ty,
    control: &CheckControl,
) -> Option<Expression> {
    let logic = match sort {
        Ty::Integer | Ty::Boolean => RealSyntaxLogic::QfLia,
        Ty::Real => RealSyntaxLogic::QfLra,
        _ => return None,
    };
    let text = format!("(assert {})", model.value(name)?);
    let parsed = pipe::read_integer(&mut text.as_bytes(), control, logic).ok()?;
    let [form] = parsed.forms() else {
        return None;
    };
    let value = source::read(
        form,
        parsed.environment(),
        &|_| Err("open model value".into()),
        control,
    )
    .ok()?;
    (value.sort() == sort).then_some(value)
}

pub(super) fn literal_value(
    model: &ScriptModel,
    name: &str,
    sort: Ty,
    control: &CheckControl,
) -> Option<Expression> {
    use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
    fn unsigned(form: &SExpr) -> bool {
        matches!(&form.kind, SExprKind::Atom(token) if matches!(token.kind, TokenKind::Numeral | TokenKind::Decimal))
    }
    fn operation<'a>(form: &'a SExpr, name: &str) -> Option<&'a [SExpr]> {
        let SExprKind::List(children) = &form.kind else {
            return None;
        };
        let (head, args) = children.split_first()?;
        matches!(&head.kind, SExprKind::Atom(token) if token.text == name && token.kind != TokenKind::QuotedSymbol).then_some(args)
    }
    fn magnitude_syntax(form: &SExpr) -> bool {
        unsigned(form)
            || operation(form, "/").is_some_and(|args| args.len() == 2 && args.iter().all(unsigned))
    }
    let mut reader = SExprReader::new("model literal");
    reader.feed(model.value(name)?.as_bytes()).ok()?;
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().ok()? else {
        return None;
    };
    if !matches!(reader.next_form().ok()?, ReadOutcome::Eof) {
        return None;
    }
    let boolean = matches!(&form.kind, SExprKind::Atom(token) if token.kind != TokenKind::QuotedSymbol && matches!(token.text.as_str(), "true" | "false"));
    if !boolean
        && !magnitude_syntax(&form)
        && !operation(&form, "-").is_some_and(|args| args.len() == 1 && magnitude_syntax(&args[0]))
    {
        return None;
    }
    fn magnitude(value: &Expression) -> Option<rug::Rational> {
        match value {
            Expression::Number(value, _) if *value >= 0 => Some(value.clone()),
            Expression::Application(Op::Div, Ty::Real, args) => {
                let [Expression::Number(numerator, _), Expression::Number(denominator, _)] =
                    args.as_slice()
                else {
                    return None;
                };
                (*numerator >= 0 && *denominator > 0)
                    .then(|| rug::Rational::from(numerator / denominator))
            }
            _ => None,
        }
    }
    let value = value_expression(model, name, sort, control)?;
    match &value {
        Expression::Application(Op::True | Op::False, Ty::Boolean, args) if args.is_empty() => {
            Some(value)
        }
        Expression::Application(Op::Sub, _, args) if args.len() == 1 => {
            super::number(-magnitude(&args[0])?, sort).ok()
        }
        _ => super::number(magnitude(&value)?, sort).ok(),
    }
}

impl Values<'_> {
    fn value(&self, name: &str, sort: Ty) -> Option<String> {
        value_expression(self.model, name, sort, self.control)?
            .print()
            .ok()
    }

    fn term(
        &mut self,
        expression: &Expression,
        bound: &[String],
        polarity: Option<bool>,
        depth: usize,
    ) -> Option<String> {
        tick(self.control, depth).ok()?;
        self.work = self.work.checked_add(1)?;
        if self.work > NODE_BUDGET {
            return None;
        }
        let text = match expression {
            Expression::Number(value, sort) => super::numeral(value, *sort).ok()?,
            Expression::Variable(name, sort) => self.value(name, *sort)?,
            Expression::Bound(index, _) => bound.get(bound.len().checked_sub(index + 1)?)?.clone(),
            Expression::Function(..) => return None,
            Expression::Quantifier(universal, sort, body) => {
                let positive = polarity?;
                if *universal == positive {
                    return None;
                }
                let witness = self.value(&format!("k{}", self.witnesses), *sort)?;
                self.witnesses += 1;
                let mut scope = bound.to_vec();
                scope.push(witness);
                let body = self.term(body, &scope, polarity, depth + 1)?;
                self.bodies.push(if positive {
                    body.clone()
                } else {
                    format!("(not {body})")
                });
                body
            }
            Expression::Application(operator, _, children) => {
                let mut arguments = Vec::new();
                for (index, child) in children.iter().enumerate() {
                    let child_polarity = match operator {
                        Op::Not => polarity.map(|positive| !positive),
                        Op::And | Op::Or => polarity,
                        Op::Implies => polarity.map(|positive| {
                            if index + 1 == children.len() {
                                positive
                            } else {
                                !positive
                            }
                        }),
                        Op::Ite => {
                            if index == 0 {
                                None
                            } else {
                                polarity
                            }
                        }
                        _ => None,
                    };
                    arguments.push(self.term(child, bound, child_polarity, depth + 1)?);
                }
                let head = super::spelling(*operator).ok()?;
                if arguments.is_empty() {
                    head.to_string()
                } else {
                    format!("({head} {})", arguments.join(" "))
                }
            }
        };
        self.work = self.work.checked_add(text.len())?;
        (self.work <= NODE_BUDGET).then_some(text)
    }
}

#[cfg(test)]
mod tests;
