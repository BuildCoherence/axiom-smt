use std::collections::{BTreeMap, HashMap};
use std::hash::Hash;
use std::rc::Rc;

use rug::Rational;

use super::super::arithmetic::IntegerSearchLimits;
use super::model::{Model, Value};
use super::refine::{self, Outcome};
use super::term::{Arena, Head, Id, Node, Script, Sort};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::lra::atoms::{normalize, Expression, Relation};
use crate::exact::ExactRational as Q;
use crate::reader::SExpr;

type Applications = HashMap<(String, Vec<Value>), Value>;

#[derive(Default)]
struct Pins {
    constants: HashMap<String, Value>,
    applications: Applications,
}

pub(super) fn arithmetic_fits(left: &Q, right: &Q) -> Option<()> {
    let bits = left
        .significant_bits()
        .checked_add(right.significant_bits())?
        .checked_add(1)?;
    let limit = IntegerSearchLimits::corpus().bits;
    (bits <= u64::try_from(limit).ok()?).then_some(())
}

fn affine(
    script: &Script,
    id: Id,
    prior: &[Option<Expression>],
    control: &CheckControl,
) -> Option<Expression> {
    let one = || Q::from_rug(Rational::from(1));
    let arena = &script.arena;
    let variable = || Expression {
        terms: vec![(id, one())],
        ..Expression::zero()
    };
    match arena.node(id) {
        Node::Number(value) if matches!(arena.sort(id), Sort::Int | Sort::Real) => {
            Some(Expression {
                terms: Vec::new(),
                constant: Q::from_rug(value.clone()),
            })
        }
        Node::Var(_) if matches!(arena.sort(id), Sort::Int | Sort::Real) => Some(variable()),
        Node::App(head, args)
            if script.functions.contains_key(head.as_str())
                && matches!(arena.sort(id), Sort::Int | Sort::Real)
                && args.iter().all(|&arg| {
                    control.poll().is_ok()
                        && matches!(arena.node(arg), Node::Number(_) | Node::Bool(_))
                }) =>
        {
            Some(variable())
        }
        Node::App(head, args) if !script.functions.contains_key(head.as_str()) => {
            let inputs = args
                .iter()
                .map(|&a| {
                    control.poll().ok()?;
                    prior[a as usize].as_ref()
                })
                .collect::<Option<Vec<_>>>()?;
            match head.as_str() {
                "+" | "-" => {
                    let mut result = Expression::zero();
                    let mut terms = BTreeMap::<Id, Q>::new();
                    for (index, input) in inputs.iter().enumerate() {
                        control.poll().ok()?;
                        let negate = head == "-" && (inputs.len() == 1 || index != 0);
                        arithmetic_fits(&result.constant, &input.constant)?;
                        result.constant = if negate {
                            result.constant.sub(&input.constant)
                        } else {
                            result.constant.add(&input.constant)
                        };
                        for (id, coefficient) in &input.terms {
                            control.poll().ok()?;
                            let coefficient = if negate {
                                coefficient.neg()
                            } else {
                                coefficient.clone()
                            };
                            let previous = terms
                                .entry(*id)
                                .or_insert_with(|| Q::from_rug(Rational::new()));
                            arithmetic_fits(previous, &coefficient)?;
                            *previous = previous.add(&coefficient);
                            if *previous == Q::from_rug(Rational::new()) {
                                terms.remove(id);
                            }
                        }
                    }
                    result.terms = terms.into_iter().collect();
                    Some(result)
                }
                "*" => {
                    let mut factor = one();
                    let mut variable = None;
                    for input in inputs {
                        control.poll().ok()?;
                        if input.terms.is_empty() {
                            arithmetic_fits(&factor, &input.constant)?;
                            factor = factor.mul(&input.constant);
                        } else if variable.replace(input).is_some() {
                            return None;
                        }
                    }
                    let mut result = variable.cloned().unwrap_or_else(|| Expression {
                        terms: Vec::new(),
                        constant: one(),
                    });
                    arithmetic_fits(&result.constant, &factor)?;
                    result.constant = result.constant.mul(&factor);
                    for (_, coefficient) in &mut result.terms {
                        control.poll().ok()?;
                        arithmetic_fits(coefficient, &factor)?;
                        *coefficient = coefficient.mul(&factor);
                    }
                    result
                        .terms
                        .retain(|(_, coefficient)| *coefficient != Q::from_rug(Rational::new()));
                    Some(result)
                }
                "/" if inputs.len() >= 2 => {
                    let mut result = inputs[0].clone();
                    for divisor in &inputs[1..] {
                        control.poll().ok()?;
                        if !divisor.terms.is_empty() {
                            return None;
                        }
                        arithmetic_fits(&result.constant, &divisor.constant)?;
                        result.constant = result.constant.div(&divisor.constant).ok()?;
                        for (_, coefficient) in &mut result.terms {
                            control.poll().ok()?;
                            arithmetic_fits(coefficient, &divisor.constant)?;
                            *coefficient = coefficient.div(&divisor.constant).ok()?;
                        }
                    }
                    Some(result)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn pin<Key: Eq + Hash>(fixed: &mut HashMap<Key, Value>, key: Key, value: Value) -> Option<()> {
    match fixed.get(&key) {
        Some(previous) if previous != &value => None,
        Some(_) => Some(()),
        None => {
            fixed.insert(key, value);
            Some(())
        }
    }
}

fn pin_term(
    script: &Script,
    fixed: &mut Pins,
    id: Id,
    value: Value,
    control: &CheckControl,
) -> Option<()> {
    match script.arena.node(id) {
        Node::Var(name) => pin(&mut fixed.constants, name.clone(), value),
        Node::App(head, args) if script.functions.contains_key(head.as_str()) => {
            let Some(arguments) = literal_values(&script.arena, args) else {
                return Some(());
            };
            values_fit(&arguments, control)?;
            pin(
                &mut fixed.applications,
                (head.to_string(), arguments),
                value,
            )
        }
        _ => Some(()),
    }
}

fn discover(script: &Script, fixed: &mut Pins, control: &CheckControl) -> Option<()> {
    let mut expressions = Vec::with_capacity(script.arena.len());
    for index in 0..script.arena.len() {
        control.poll().ok()?;
        expressions.push(affine(
            script,
            Id::try_from(index).ok()?,
            &expressions,
            control,
        ));
    }
    let mut pending = script.roots.clone();
    let mut seen = vec![false; script.arena.len()];
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        if std::mem::replace(&mut seen[id as usize], true) {
            continue;
        }
        match script.arena.node(id) {
            Node::Bool(false) => return None,
            Node::Var(_) if *script.arena.sort(id) == Sort::Bool => {
                pin_term(script, fixed, id, Value::Bool(true), control)?
            }
            Node::App(head, _)
                if script.functions.contains_key(head.as_str())
                    && *script.arena.sort(id) == Sort::Bool =>
            {
                pin_term(script, fixed, id, Value::Bool(true), control)?
            }
            Node::App(head, args) if !script.functions.contains_key(head.as_str()) => {
                match head.as_str() {
                    "and" => pending.extend(args),
                    "not" if args.len() == 1 => {
                        if *script.arena.sort(args[0]) == Sort::Bool {
                            pin_term(script, fixed, args[0], Value::Bool(false), control)?;
                        }
                    }
                    "=" => {
                        for pair in args.windows(2) {
                            for (variable, value) in [(pair[0], pair[1]), (pair[1], pair[0])] {
                                if let Node::Bool(value) = script.arena.node(value) {
                                    if *script.arena.sort(variable) == Sort::Bool {
                                        pin_term(
                                            script,
                                            fixed,
                                            variable,
                                            Value::Bool(*value),
                                            control,
                                        )?;
                                    }
                                }
                            }
                            let (Some(left), Some(right)) = (
                                &expressions[pair[0] as usize],
                                &expressions[pair[1] as usize],
                            ) else {
                                continue;
                            };
                            let equation = normalize(
                                left,
                                Relation::Equal,
                                right,
                                u32::try_from(script.arena.len()).ok()?,
                            )
                            .ok()?;
                            let [(variable, _)] = equation.terms.as_slice() else {
                                continue;
                            };
                            let value = equation.value.to_rug();
                            if *script.arena.sort(*variable) == Sort::Int && *value.denom() != 1 {
                                return None;
                            }
                            pin_term(script, fixed, *variable, Value::Number(value), control)?;
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    Some(())
}

fn literal(arena: &mut Arena, value: Value, sort: &Sort) -> Option<Id> {
    let node = match value {
        Value::Number(value)
            if *sort == Sort::Real || (*sort == Sort::Int && *value.denom() == 1) =>
        {
            Node::Number(value)
        }
        Value::Bool(value) if *sort == Sort::Bool => Node::Bool(value),
        _ => return None,
    };
    Some(arena.intern(node, sort.clone()))
}

fn literal_values(arena: &Arena, args: &[Id]) -> Option<Vec<Value>> {
    args.iter()
        .map(|&id| match arena.node(id) {
            Node::Number(value) => Some(Value::Number(value.clone())),
            Node::Bool(value) => Some(Value::Bool(*value)),
            _ => None,
        })
        .collect()
}

fn values_fit(values: &[Value], control: &CheckControl) -> Option<()> {
    let mut bits = 0u64;
    for value in values {
        control.poll().ok()?;
        if let Value::Number(value) = value {
            bits = bits.checked_add(
                u64::from(
                    value
                        .numer()
                        .significant_bits()
                        .max(value.denom().significant_bits()),
                )
                .checked_add(1)?,
            )?;
        }
    }
    (bits <= u64::try_from(IntegerSearchLimits::corpus().bits).ok()?).then_some(())
}

fn fold(
    script: &mut Script,
    head: &Head,
    args: &[Id],
    sort: &Sort,
    applications: &Applications,
    control: &CheckControl,
) -> Option<Id> {
    let name = head.as_str();
    if script.functions.contains_key(name) {
        if !applications.is_empty() {
            if let Some(arguments) = literal_values(&script.arena, args) {
                values_fit(&arguments, control)?;
                if let Some(value) = applications.get(&(name.to_owned(), arguments)) {
                    return literal(&mut script.arena, value.clone(), sort);
                }
            }
        }
    } else {
        if name == "ite" && args.len() == 3 {
            if let Node::Bool(condition) = script.arena.node(args[0]) {
                return Some(args[if *condition { 1 } else { 2 }]);
            }
            if args[1] == args[2] {
                return Some(args[1]);
            }
        }
        if matches!(name, "and" | "or") {
            let conjunction = name == "and";
            let mut retained = Vec::new();
            for &id in args {
                control.poll().ok()?;
                match script.arena.node(id) {
                    Node::Bool(value) if *value != conjunction => {
                        return Some(script.arena.intern(Node::Bool(*value), Sort::Bool))
                    }
                    Node::Bool(_) => {}
                    _ => retained.push(id),
                }
            }
            return Some(match retained.as_slice() {
                [] => script.arena.intern(Node::Bool(conjunction), Sort::Bool),
                [only] => *only,
                _ => script
                    .arena
                    .intern(Node::App(head.clone(), retained), sort.clone()),
            });
        }
        if name == "=" && args.len() == 2 && *script.arena.sort(args[0]) == Sort::Bool {
            for (value, other) in [(args[0], args[1]), (args[1], args[0])] {
                if let Node::Bool(true) = script.arena.node(value) {
                    return Some(other);
                }
            }
        }
        if let Some(values) = literal_values(&script.arena, args) {
            values_fit(&values, control)?;
            if let Ok(value) = refine::builtin(name, &values.iter().collect::<Vec<_>>()) {
                if let Some(id) = literal(&mut script.arena, value, sort) {
                    return Some(id);
                }
            }
        }
    }
    Some(
        script
            .arena
            .intern(Node::App(head.clone(), args.to_vec()), sort.clone()),
    )
}

fn rewrite(script: &mut Script, fixed: &Pins, control: &CheckControl) -> Option<()> {
    let mut mapped = Vec::with_capacity(script.arena.len());
    for index in 0..script.arena.len() {
        control.poll().ok()?;
        let id = Id::try_from(index).ok()?;
        let next = match script.arena.node(id).clone() {
            Node::Var(name) => match fixed.constants.get(&name) {
                Some(value) => {
                    let sort = script.arena.sort(id).clone();
                    literal(&mut script.arena, value.clone(), &sort)?
                }
                None => id,
            },
            Node::App(head, args) => {
                let args = args.iter().map(|&a| mapped[a as usize]).collect::<Vec<_>>();
                let sort = script.arena.sort(id).clone();
                fold(script, &head, &args, &sort, &fixed.applications, control)?
            }
            _ => id,
        };
        mapped.push(next);
    }
    for root in &mut script.roots {
        *root = mapped[*root as usize];
    }
    Some(())
}

fn retain_applications(
    script: &mut Script,
    applications: &Applications,
    control: &CheckControl,
) -> Option<()> {
    let mut points = applications.iter().collect::<Vec<_>>();
    points.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
    for ((name, values), value) in points {
        control.poll().ok()?;
        let signature = script.functions.get(name)?.clone();
        let mut arguments = Vec::with_capacity(values.len());
        for (value, sort) in values.iter().zip(&signature.arguments) {
            control.poll().ok()?;
            arguments.push(literal(&mut script.arena, value.clone(), sort)?);
        }
        let application = script.arena.app(name, arguments, signature.result.clone());
        let value = literal(&mut script.arena, value.clone(), &signature.result)?;
        let root = script.arena.equal(application, value);
        script.roots.push(root);
    }
    Some(())
}

fn normalized(script: &Script, control: &CheckControl) -> Option<(Script, HashMap<String, Value>)> {
    let mut fixed = Pins::default();
    loop {
        let mut trial = script.clone();
        rewrite(&mut trial, &fixed, control)?;
        let previous = (fixed.constants.len(), fixed.applications.len());
        discover(&trial, &mut fixed, control)?;
        if (fixed.constants.len(), fixed.applications.len()) == previous {
            if !fixed
                .constants
                .values()
                .chain(fixed.applications.values())
                .any(|value| matches!(value, Value::Number(_)))
            {
                return None;
            }
            // These points keep congruence and function rows after their uses were substituted.
            retain_applications(&mut trial, &fixed.applications, control)?;
            return Some((trial, fixed.constants));
        }
    }
}

pub(super) fn source_size(script: &Script, control: &CheckControl) -> Option<(usize, usize)> {
    let mut size = script
        .arena
        .len()
        .checked_add(script.roots.len())?
        .checked_add(1)?;
    let mut pins = script.constants.len();
    for index in 0..script.arena.len() {
        control.poll().ok()?;
        match script.arena.node(Id::try_from(index).ok()?) {
            Node::App(head, args) => {
                size = size.checked_add(args.len())?;
                if script.functions.contains_key(head.as_str()) {
                    pins = pins.checked_add(1)?;
                }
            }
            Node::Number(value) => {
                let bits = value
                    .numer()
                    .significant_bits()
                    .max(value.denom().significant_bits());
                size = size.checked_add(
                    usize::try_from(bits)
                        .ok()?
                        .checked_div(usize::BITS as usize)?
                        .checked_add(1)?,
                )?;
            }
            _ => {}
        }
    }
    Some((size, pins))
}

pub(super) fn candidate(
    commands: &[&SExpr],
    script: &Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Option<Model> {
    if !nonlinear && (real || !script.constants.iter().any(|(_, sort)| sort.is_array())) {
        return None;
    }
    let (size, pins) = source_size(script, control)?;
    let work = size.checked_mul(size)?.checked_mul(pins.checked_add(1)?)?;
    let analysis = control.within_work(work);
    let (mut trial, fixed) = normalized(script, &analysis)?;
    let bounded = Rc::new(super::head_control(control, size.saturating_pow(3)));
    let Outcome::Sat(mut model) = refine::solve(&mut trial, real, nonlinear, required, &bounded)
    else {
        return None;
    };
    // Substituted equalities no longer constrain these declarations in the trial.
    model.constants.extend(fixed);
    let printed = super::model::print(script, &model).ok()?;
    super::judge::judge(commands, &printed).ok()?;
    Some(model)
}

#[cfg(test)]
mod tests;
