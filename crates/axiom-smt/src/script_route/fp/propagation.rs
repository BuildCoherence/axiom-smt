//! Seed free FP inputs with small values, then propagate defining
//! equalities through a straight-line sequence of nullary definitions.
//! The model checker repeats evaluation independently in source order.

use super::{fp, CheckControl, Environment, HashMap, SExpr, SExprKind, Value};
use crate::term::floating_point::{Format, Sort};
use std::collections::HashSet;

fn number(f: Format, x: f64) -> Option<Value> {
    let bits = match (f.exponent, f.precision) {
        (8, 24) => u128::from((x as f32).to_bits()),
        (11, 53) => u128::from(x.to_bits()),
        _ => return None,
    };
    Some(Value::Float(f, bits))
}

pub(super) fn propose(commands: &[&SExpr], parent: &CheckControl) -> Option<(String, Environment)> {
    if commands.len() > 4096 {
        return None;
    }
    let control = parent.within_work(1 << 16);
    let env = Environment::default();
    let mut variables = Vec::new();
    let mut aliases = HashMap::new();
    let mut definitions = Vec::new();
    let mut bodies = HashMap::new();
    let mut pending = Vec::new();
    let mut conversions = false;
    for command in commands {
        control.poll().ok()?;
        let (head, args) = fp::items(command).ok()?.split_first()?;
        match (fp::atom(head)?, args) {
            ("declare-const", [name, sort]) | ("declare-fun", [name, _, sort]) => {
                if variables.len() == 512
                    || (args.len() == 3 && !fp::items(&args[1]).ok()?.is_empty())
                {
                    return None;
                }
                let Sort::Float(f) = env.read_sort(sort).ok()? else {
                    return None;
                };
                let name = fp::symbol(name).ok()?;
                variables.push((name, f));
                aliases.insert(name, name);
            }
            ("define-fun", [name, params, _, body]) if fp::items(params).ok()?.is_empty() => {
                let name = fp::symbol(name).ok()?;
                if let Ok(parts) = fp::items(body) {
                    let (op, operands) = parts.split_first()?;
                    if parts.len() > 32
                        || operands
                            .iter()
                            .any(|p| !matches!(p.kind, SExprKind::Atom(_)))
                    {
                        return None;
                    }
                    if let Ok(index) = fp::items(op) {
                        let [under, cast, e, p] = index else {
                            return None;
                        };
                        if !fp::reserved(under, "_")
                            || fp::atom(cast)? != "to_fp"
                            || !matches!(e.kind, SExprKind::Atom(_))
                            || !matches!(p.kind, SExprKind::Atom(_))
                        {
                            return None;
                        }
                        conversions = true;
                    }
                } else if let Some(&var) = fp::atom(body).and_then(|n| aliases.get(n)) {
                    aliases.insert(name, var);
                }
                definitions.push((name, body));
                bodies.insert(name, body);
            }
            ("assert", [term]) => pending.push((fp::atom(term)?, true)),
            _ => return None,
        }
    }
    if variables.len() < 2 {
        return None;
    }
    let mut same = HashSet::new();
    let mut unordered = HashSet::new();
    let mut equations = Vec::new();
    while let Some((name, positive)) = pending.pop() {
        control.poll().ok()?;
        let (op, args) = fp::items(bodies.get(name)?).ok()?.split_first()?;
        match (fp::atom(op)?, args, positive) {
            ("and", children, true) => {
                for child in children {
                    pending.push((fp::atom(child)?, true));
                }
            }
            ("not", [x], _) => pending.push((fp::atom(x)?, !positive)),
            ("=" | "fp.eq", [a, b], true) => {
                let (a, b) = (fp::atom(a)?, fp::atom(b)?);
                match (aliases.get(a), aliases.get(b)) {
                    (Some(&x), Some(&y)) => {
                        same.extend([x, y]);
                    }
                    (Some(&x), None) => equations.push((x, b)),
                    (None, Some(&y)) => equations.push((y, a)),
                    _ => {}
                }
            }
            ("fp.gt" | "fp.lt" | "fp.geq" | "fp.leq", [a, b], false) => {
                if conversions {
                    unordered.extend(
                        [a, b]
                            .into_iter()
                            .filter_map(|arg| aliases.get(fp::atom(arg)?).copied()),
                    );
                    continue;
                }
                if let Some(&x) = aliases
                    .get(fp::atom(a)?)
                    .or_else(|| fp::atom(b).and_then(|n| aliases.get(n)))
                {
                    unordered.insert(x);
                }
            }
            _ => {}
        }
    }
    if equations.is_empty() || unordered.is_empty() {
        return None;
    }

    // Seed equal outputs alike. For mixed precisions, use units for
    // all arithmetic inputs to limit overflow and underflow.
    let mut cone = Vec::new();
    for &(name, rhs) in &equations {
        if conversions || same.contains(name) {
            cone.push(rhs);
        }
    }
    let mut seen = HashSet::new();
    while let Some(name) = cone.pop() {
        control.poll().ok()?;
        if !seen.insert(name) {
            continue;
        }
        if let Some(&variable) = aliases.get(name) {
            same.insert(variable);
        } else if let Some(args) = bodies.get(name).and_then(|b| fp::items(b).ok()) {
            cone.extend(args.iter().skip(1).filter_map(fp::atom));
        }
    }
    let mut values = HashMap::new();
    for (i, (name, f)) in variables.into_iter().enumerate() {
        // NaN makes ordered predicates false. The original assertions
        // determine whether using it for these variables was permissible.
        let seed = if unordered.contains(name) && !(conversions && same.contains(name)) {
            f64::NAN
        } else if conversions || same.contains(name) {
            1.0
        } else {
            (i + 1) as f64
        };
        values.insert(name.to_owned(), number(f, seed)?);
    }
    // The mixed-precision walk covered every right-hand side. Repeat
    // only if one uses another declared output, possibly via an alias.
    // The independent assertion check catches unresolved dependencies.
    let dependent = conversions && {
        let outputs: HashSet<_> = equations.iter().map(|&(name, _)| name).collect();
        seen.iter()
            .filter_map(|n| aliases.get(n))
            .any(|name| outputs.contains(name))
    };
    for _ in 0..=usize::from(dependent) {
        let mut computed = values.clone();
        for &(name, body) in &definitions {
            let value = env.eval(body, &computed, &control).ok()?;
            computed.insert(name.to_owned(), value);
        }
        for &(name, rhs) in &equations {
            control.poll().ok()?;
            *values.get_mut(name)? = computed.get(rhs)?.clone();
        }
    }
    let text = fp::printed_model(values);
    let checked = fp::judge_flat(commands, &text, &control).ok()?;
    parent.poll().ok()?;
    Some((text, checked))
}
