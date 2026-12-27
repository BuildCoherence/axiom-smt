//! Necessary scalar comparisons from assertions that also use foreign theories.
//! Both source readers expanded definitions and assigned unique binder IDs.
//! Walk only forced branches, so all selected witnesses can be chosen together.
//! Every original model gives one value to each selected scalar node under these
//! choices. Forgetting how those values were computed weakens the query.

use super::*;
use crate::certify::fp;

fn float_literal(source: &Snapshot, id: usize) -> Option<String> {
    let term = &source.terms[id];
    let Operator::Theory(op, indices) = &term.operator else {
        return None;
    };
    if let [e, s] = indices.as_slice() {
        if matches!(op.as_str(), "+zero" | "-zero" | "+oo" | "-oo" | "NaN") {
            return Some(format!("(_ {op} {e} {s})"));
        }
    }
    if op != "fp" {
        return None;
    }
    let [a, b, c] = term.arguments.as_slice() else {
        return None;
    };
    let field = |i: usize| match &source.terms[i].operator {
        Operator::Literal(bits) if bits.starts_with("#b") || bits.starts_with("#x") => {
            Some(bits.as_str())
        }
        _ => None,
    };
    Some(format!("(fp {} {} {})", field(*a)?, field(*b)?, field(*c)?))
}

fn word_literal(source: &Snapshot, id: usize) -> Option<String> {
    let field = |i: usize| {
        let term = &source.terms[i];
        let (Operator::Literal(text), Sort::BitVec(width)) = (&term.operator, &term.sort) else {
            return None;
        };
        Some(if text.starts_with("bv") {
            format!("(_ {text} {width})")
        } else {
            text.clone()
        })
    };
    let term = &source.terms[id];
    if let (Operator::Theory(op, indices), &[arg]) = (&term.operator, term.arguments.as_slice()) {
        if let [amount] = indices.as_slice() {
            if matches!(op.as_str(), "zero_extend" | "sign_extend") {
                return Some(format!("((_ {op} {amount}) {})", field(arg)?));
            }
        }
    }
    field(id)
}

impl Family {
    pub(in crate::script_route::equality) fn refute_comparisons(
        self,
        source: &Snapshot,
        control: &CheckControl,
    ) -> Result<bool> {
        let eligible = self.classify(source, control)?;
        let mut stack = Vec::new();
        for assertion in &source.assertions {
            poll(control)?;
            stack.push((assertion.root, true, eligible[assertion.root].is_none()));
        }
        let mut seen = HashSet::new();
        let mut symbols = HashSet::new();
        let mut text = String::new();
        let mut mixed = false;
        let mut count = 0;
        while let Some((id, positive, foreign)) = stack.pop() {
            poll(control)?;
            if !seen.insert((id, positive, foreign)) {
                continue;
            }
            let term = &source.terms[id];
            let args = term.arguments.as_slice();
            let op = match (&term.operator, args) {
                (Operator::Core(op), &[child]) if op == "not" => {
                    stack.push((child, !positive, foreign));
                    continue;
                }
                (Operator::Core(op), _)
                    if (op == "and" && positive) || (op == "or" && !positive) =>
                {
                    for &child in args {
                        poll(control)?;
                        stack.push((child, positive, foreign));
                    }
                    continue;
                }
                (Operator::Core(op), &[left, right]) if op == "=>" && !positive => {
                    stack.push((left, true, foreign));
                    stack.push((right, false, foreign));
                    continue;
                }
                (Operator::Quantifier(universal, _), &[body]) if *universal != positive => {
                    stack.push((body, positive, foreign));
                    continue;
                }
                (Operator::Core(op), [_, _]) if matches!(op.as_str(), "=" | "distinct") => op,
                (Operator::Theory(op, _), [_, _])
                    if matches!(
                        op.as_str(),
                        "bvult"
                            | "bvule"
                            | "bvugt"
                            | "bvuge"
                            | "bvslt"
                            | "bvsle"
                            | "bvsgt"
                            | "bvsge"
                    ) =>
                {
                    op
                }
                (Operator::Theory(op, _), [_, _])
                    if matches!(
                        op.as_str(),
                        "fp.lt" | "fp.leq" | "fp.gt" | "fp.geq" | "fp.eq"
                    ) =>
                {
                    op
                }
                (Operator::Theory(op, _), [_])
                    if matches!(
                        op.as_str(),
                        "fp.isZero"
                            | "fp.isNaN"
                            | "fp.isInfinite"
                            | "fp.isNormal"
                            | "fp.isSubnormal"
                            | "fp.isNegative"
                            | "fp.isPositive"
                    ) =>
                {
                    op
                }
                _ => continue,
            };
            let sort = match (self, &source.terms[args[0]].sort) {
                (Self::Float, Sort::Float(e, s)) if *e <= 15 && *s <= 128 - *e => {
                    format!("(_ FloatingPoint {e} {s})")
                }
                (Self::Word, Sort::BitVec(width)) if *width <= 256 => format!("(_ BitVec {width})"),
                _ => continue,
            };
            count += 1;
            if count > 64 {
                return Ok(false);
            }
            mixed |= foreign;
            let mut body = format!("({op}");
            for &arg in args {
                if source.terms[arg].sort != source.terms[args[0]].sort {
                    return Ok(false);
                }
                body.push(' ');
                let literal = if matches!(self, Self::Word) {
                    word_literal(source, arg)
                } else {
                    float_literal(source, arg)
                };
                if let Some(value) = literal {
                    body.push_str(&value);
                } else {
                    let name = format!("v{arg}");
                    if symbols.insert(arg) {
                        text.push_str(&format!("(declare-const {name} {sort})"));
                    }
                    body.push_str(&name);
                }
            }
            body.push(')');
            if !positive {
                body = format!("(not {body})");
            }
            text.push_str(&format!("(assert {body})"));
        }
        if !mixed {
            return Ok(false);
        }
        let commands = fp::parse(&text)?;
        let refs = commands.iter().collect::<Vec<_>>();
        if matches!(self, Self::Word) {
            use crate::query::Logic;
            use crate::script_route::{ufla, Decision};
            return Ok(matches!(
                ufla::native_ground(&refs, Logic::QfBv, control)?,
                Decision::Unsat
            ));
        }
        fp::finite::abstraction::refute(&refs, control)
    }
}
