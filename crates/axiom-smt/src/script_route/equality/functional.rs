//! Polynomial identities for a single unary real function. Only the
//! independently bound source is evaluated. No finite sample establishes
//! an identity or decides a universal assertion.

use super::source::{Operator, Snapshot, Sort};
use super::{CheckControl, SExpr, SExprKind, TokenKind};
use crate::exact::polynomial::{PolyBudget, Polynomial};
use crate::exact::ExactRational;

// Declaration indices and binder indices are separate namespaces.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Variable {
    Bound(usize),
    Parameter(usize),
}
type Poly = Polynomial<Variable>;
const LIMITS: PolyBudget = PolyBudget::new(256, 32, 1024, 16384);

#[derive(Clone, Copy)]
struct Power {
    factor: i32,
    degree: u32,
}

impl Power {
    fn model(self, name: &str) -> String {
        let mut body = match self.degree {
            0 => "1.0",
            1 => "x",
            2 => "(* x x)",
            3 => "(* x x x)",
            _ => unreachable!(),
        }
        .to_owned();
        body = match self.factor {
            0 => "0.0".into(),
            1 => body,
            -1 => format!("(- {body})"),
            n => format!("(* {n}.0 {body})"),
        };
        format!("((define-fun {name} ((x Real)) Real {body}))")
    }
}

fn constant(value: &str) -> Option<ExactRational> {
    let text = value.strip_suffix(".0").unwrap_or(value);
    ExactRational::parse(text).ok()
}

struct Evaluation {
    valid: bool,
    forced: bool,
    contradicted_identity: bool,
    definition: Option<Vec<(u32, Poly)>>,
}

fn evaluate(
    source: &Snapshot,
    function_id: usize,
    interpretation: &[(u32, Poly)],
    control: &CheckControl,
) -> Option<Evaluation> {
    let mut values: Vec<Option<Poly>> = Vec::new();
    let mut uses_function = Vec::new();
    for term in &source.terms {
        control.poll().ok()?;
        let args = &term.arguments;
        let function = term.operator == Operator::Declared(function_id);
        uses_function.push(function || args.iter().any(|&i| uses_function[i]));
        if term.sort == Sort::Bool {
            values.push(None);
            continue;
        }
        let get = |i: usize| values.get(i)?.as_ref();
        let value = match (&term.operator, args.as_slice()) {
            (Operator::Literal(value), []) => {
                Poly::from_terms(&[(constant(value)?, vec![])], &LIMITS, control).ok()?
            }
            (Operator::Bound(id), []) if term.sort == Sort::Real => Poly::from_terms(
                &[(constant("1")?, vec![(Variable::Bound(*id), 1)])],
                &LIMITS,
                control,
            )
            .ok()?,
            (Operator::Declared(id), []) if term.sort == Sort::Real => Poly::from_terms(
                &[(constant("1")?, vec![(Variable::Parameter(*id), 1)])],
                &LIMITS,
                control,
            )
            .ok()?,
            (Operator::Declared(id), [arg]) if *id == function_id => {
                let mut result = Poly::from_terms(&[], &LIMITS, control).ok()?;
                for (degree, coefficient) in interpretation {
                    let raised = get(*arg)?.power(*degree, &LIMITS, control).ok()?;
                    let part = raised.multiply(coefficient, &LIMITS, control).ok()?;
                    result = result.add(&part, &LIMITS, control).ok()?;
                }
                result
            }
            (Operator::Theory(op, indices), [first, rest @ ..]) if indices.is_empty() => {
                let mut value = get(*first)?.clone();
                if rest.is_empty() {
                    match op.as_str() {
                        "-" => value = value.negate(),
                        "to_real" => {}
                        _ => return None,
                    }
                }
                for &i in rest {
                    value = match op.as_str() {
                        "+" => value.add(get(i)?, &LIMITS, control),
                        "-" => value.subtract(get(i)?, &LIMITS, control),
                        "*" => value.multiply(get(i)?, &LIMITS, control),
                        "/" => {
                            let reciprocal = constant("1")?.div(&get(i)?.constant_value()?).ok()?;
                            value.scale(&reciprocal, &LIMITS, control)
                        }
                        _ => return None,
                    }
                    .ok()?;
                }
                value
            }
            _ => return None,
        };
        values.push(Some(value));
    }
    let mut valid = true;
    let mut forced = false;
    let mut contradicted_identity = false;
    let mut definition = None;
    for assertion in &source.assertions {
        control.poll().ok()?;
        let mut root = &source.terms[assertion.root];
        let negated = matches!(&root.operator, Operator::Core(op) if op == "not");
        if negated {
            root = &source.terms[*root.arguments.first()?];
        }
        let Operator::Quantifier(true, binders) = &root.operator else {
            return None;
        };
        if binders.iter().any(|(_, sort)| *sort != Sort::Real) {
            return None;
        }
        let body = &source.terms[*root.arguments.first()?];
        if !matches!(&body.operator, Operator::Core(op) if op == "=") {
            return None;
        }
        let &[lhs, rhs] = body.arguments.as_slice() else {
            return None;
        };
        // A nonzero polynomial over the reals cannot vanish everywhere.
        let identity = values[lhs].as_ref()? == values[rhs].as_ref()?;
        valid &= identity != negated;
        contradicted_identity |= identity && negated;
        if !negated {
            for (call, other) in [(lhs, rhs), (rhs, lhs)] {
                let term = &source.terms[call];
                if term.operator == Operator::Declared(function_id) && !uses_function[other] {
                    let argument = &source.terms[*term.arguments.first()?];
                    // The original equation fixes f on its entire domain.
                    if let Operator::Bound(id) = argument.operator {
                        if binders.iter().any(|(b, _)| *b == id) {
                            forced |= identity;
                            if binders.len() == 1 {
                                let view = values[other]
                                    .as_ref()?
                                    .view(Variable::Bound(id), &LIMITS, control)
                                    .ok()?;
                                definition = Some(view.coefficients().to_vec());
                            }
                        }
                    }
                }
            }
        }
    }
    Some(Evaluation {
        valid,
        forced,
        contradicted_identity,
        definition,
    })
}

pub(super) fn decide(
    source: &Snapshot,
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Option<Option<String>> {
    if source.assertions.is_empty()
        || source
            .declarations
            .iter()
            .any(|sig| sig.result != Sort::Real)
    {
        return None;
    }
    let mut functions = source
        .declarations
        .iter()
        .enumerate()
        .filter(|(_, sig)| !sig.arguments.is_empty());
    let (function_id, signature) = functions.next()?;
    if signature.arguments != [Sort::Real] || functions.next().is_some() {
        return None;
    }
    let bounded = control.within_work(1 << 16);
    if source.declarations.len() > 1 {
        // A universally quantified definition fixes f for each parameter
        // assignment. Refute only a negated identity valid symbolically for
        // every assignment. A nonidentity could vanish for some parameters.
        let definition = evaluate(source, function_id, &[], &bounded)?.definition?;
        let result = evaluate(source, function_id, &definition, &bounded)?;
        return (result.forced && result.contradicted_identity).then_some(None);
    }
    let mut name = None;
    for command in levels.iter().flatten() {
        control.poll().ok()?;
        let SExprKind::List(parts) = &command.kind else {
            return None;
        };
        let SExprKind::Atom(head) = &parts.first()?.kind else {
            return None;
        };
        match head.text.as_str() {
            "declare-fun" if name.is_none() => {
                let SExprKind::Atom(symbol) = &parts.get(1)?.kind else {
                    return None;
                };
                if symbol.kind != TokenKind::SimpleSymbol {
                    return None;
                }
                name = Some(symbol.text.as_str());
            }
            "assert" => {}
            _ => return None,
        }
    }
    let name = name?;
    for (factor, degree) in [
        (0, 0),
        (1, 1),
        (1, 2),
        (2, 2),
        (-1, 1),
        (1, 0),
        (-1, 0),
        (1, 3),
    ] {
        let power = Power { factor, degree };
        let coefficient = Poly::from_terms(
            &[(constant(&factor.to_string())?, vec![])],
            &LIMITS,
            &bounded,
        )
        .ok()?;
        let evaluation = evaluate(source, function_id, &[(degree, coefficient)], &bounded)?;
        if evaluation.valid {
            return Some(Some(power.model(name)));
        }
        if evaluation.forced {
            return Some(None);
        }
    }
    None
}
