use std::collections::{BTreeMap, HashMap, HashSet};

use super::super::judge;
use super::super::{
    atom, finite, items, judge_with_samples, model_values, parse, printed_model, reserved, symbol,
    Environment, Value,
};
use super::refutation::{
    call, generated_name, has_quantifier, list, literal_choices, node, prepare,
    prepare_with_carriers, substitute,
};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, TokenKind};
use crate::term::floating_point::Sort;

const MAX_ASSIGNMENTS: usize = 4096;
const MAX_SAMPLES: usize = 32;
const MAX_BINDERS: usize = 32;
const MAX_PREPARATION: usize = 131072;

mod rows;
mod sparse;
mod uniform;
mod unit;

fn validate_environment(env: &Environment, control: &CheckControl) -> Result<(), String> {
    for name in env.values.keys().chain(env.functions.keys()) {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if generated_name(name) {
            return Err("quantified FP model builtin shadowing".into());
        }
    }
    for (name, function) in &env.functions {
        if env.values.contains_key(name) || has_quantifier(&function.body, control)? {
            return Err("quantified FP model definition is unavailable".into());
        }
        let names = function
            .parameters
            .iter()
            .map(|(name, _)| name)
            .collect::<HashSet<_>>();
        if names.len() != function.parameters.len() {
            return Err("repeated quantified FP function parameter".into());
        }
        substitute(
            env,
            &function.body,
            &HashMap::new(),
            &function.parameters,
            control,
        )?;
    }
    Ok(())
}

fn count(sort: Sort) -> Option<usize> {
    match sort {
        Sort::Bool => Some(2),
        Sort::Rounding => Some(5),
        Sort::Bits(width) if width <= 12 => Some(1usize << width),
        Sort::Float(f) if f.width() <= 12 => Some(1usize << f.width()),
        _ => None,
    }
}

fn domain(sort: Sort, count: usize) -> Vec<Value> {
    (0..count)
        .map(|value| match sort {
            Sort::Bool => Value::Boolean(value != 0),
            Sort::Rounding => Value::Rounding(value as u8),
            Sort::Bits(width) => Value::Bits(width, value.into()),
            Sort::Float(f) => Value::Float(f, value as u128),
            _ => unreachable!("finite scalar domain"),
        })
        .collect()
}

/// Exhaust a small free float using the original quantified evaluator.
/// Every encoding, including both zeroes and every NaN payload, must
/// give a definite false. An evaluation error cannot close the search.
pub(super) fn refute_small(commands: &[&SExpr], control: &CheckControl) -> Result<bool, String> {
    let mut definitions = Vec::new();
    let mut variable = None;
    let mut assertion = None;
    for &command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        match (xs.first().and_then(atom), xs.len()) {
            (Some("define-sort" | "define-fun"), _) => definitions.push(command),
            (Some("declare-const"), 3) | (Some("declare-fun"), 4)
                if variable.is_none() && (xs.len() == 3 || items(&xs[2])?.is_empty()) =>
            {
                variable = Some((symbol(&xs[1])?, &xs[xs.len() - 1]));
            }
            (Some("assert"), 2) if assertion.is_none() => assertion = Some(&xs[1]),
            _ => return Ok(false),
        }
    }
    let (Some((name, ty)), Some(body)) = (variable, assertion) else {
        return Ok(false);
    };
    let mut env = judge(&definitions, "()", control)?;
    let sort = env.read_sort(ty)?;
    let Some(size) = count(sort) else {
        return Ok(false);
    };
    if !matches!(sort, Sort::Float(_)) || size > 256 || !has_quantifier(body, control)? {
        return Ok(false);
    }
    let locals = HashMap::new();
    for value in domain(sort, size) {
        env.values.insert(name.to_owned(), value);
        if env.eval(body, &locals, control)? != Value::Boolean(false) {
            return Ok(false);
        }
    }
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    Ok(true)
}

fn samples(
    sort: Sort,
    env: &Environment,
    locals: &HashMap<String, Value>,
) -> Result<Vec<Value>, String> {
    let mut model = env.values.iter().chain(locals).collect::<Vec<_>>();
    model.sort_by(|a, b| a.0.cmp(b.0));
    let mut result = Vec::new();
    for value in &env.quantified_samples {
        if value.sort() == sort && !result.contains(value) {
            result.push(value.clone());
        }
        if result.len() >= MAX_SAMPLES {
            break;
        }
    }
    for (_, value) in model {
        if result.len() >= MAX_SAMPLES {
            break;
        }
        if value.sort() == sort && !result.contains(value) {
            result.push(value.clone());
        }
        if let (Sort::Bits(width), Value::Float(f, bits)) = (sort, value) {
            if width == f.width() {
                let value = Value::Bits(width, (*bits).into());
                if !result.contains(&value) {
                    result.push(value);
                }
            }
        }
        if result.len() >= MAX_SAMPLES {
            break;
        }
    }
    for value in literal_choices(sort)? {
        if result.len() >= MAX_SAMPLES {
            break;
        }
        if !result.contains(&value) {
            result.push(value);
        }
    }
    Ok(result)
}

fn fixed_commands(
    env: &Environment,
    template: &SExpr,
    control: &CheckControl,
) -> Result<Vec<SExpr>, String> {
    let mut result = Vec::new();
    let mut aliases = env.aliases.iter().collect::<Vec<_>>();
    aliases.sort_by(|a, b| a.0.cmp(b.0));
    for (name, sort) in aliases {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        result.push(call(
            template,
            "define-sort",
            vec![
                node(template, name, TokenKind::QuotedSymbol),
                list(template, Vec::new()),
                parse(&sort.text())?.remove(0),
            ],
        ));
    }
    let mut values = env.values.iter().collect::<Vec<_>>();
    values.sort_by(|a, b| a.0.cmp(b.0));
    // An unrelated array need not be expressible in the scalar checker.
    // Only prune with no model functions that could refer to it indirectly.
    let skip_arrays = env.functions.is_empty()
        && env
            .values
            .values()
            .any(|v| matches!(v, Value::Array(_) | Value::Nested(_)))
        && uniform::mentions_array(&[template], &env.values, control) == Some(false);
    for (name, value) in values {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if skip_arrays && matches!(value, Value::Array(_) | Value::Nested(_)) {
            continue;
        }
        if value.sort().array_parts().is_some() {
            return Err("quantified FP array model closure is unavailable".into());
        }
        result.push(call(
            template,
            "define-fun",
            vec![
                node(template, name, TokenKind::QuotedSymbol),
                list(template, Vec::new()),
                parse(&value.sort().text())?.remove(0),
                parse(&value.text())?.remove(0),
            ],
        ));
    }
    let mut functions = env.functions.iter().collect::<Vec<_>>();
    functions.sort_by(|a, b| a.0.cmp(b.0));
    for (name, function) in functions {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let parameters = function
            .parameters
            .iter()
            .map(|(name, sort)| {
                Ok(list(
                    template,
                    vec![
                        node(template, name, TokenKind::QuotedSymbol),
                        parse(&sort.text())?.remove(0),
                    ],
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        result.push(call(
            template,
            "define-fun",
            vec![
                node(template, name, TokenKind::QuotedSymbol),
                list(template, parameters),
                parse(&function.result.text())?.remove(0),
                function.body.clone(),
            ],
        ));
    }
    Ok(result)
}

pub(crate) fn evaluate(
    env: &Environment,
    expr: &SExpr,
    locals: &HashMap<String, Value>,
    control: &CheckControl,
) -> Result<bool, String> {
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    validate_environment(env, control)?;
    let xs = items(expr)?;
    if xs.len() != 3 || !(reserved(&xs[0], "exists") || reserved(&xs[0], "forall")) {
        return Err("invalid quantified FP model expression".into());
    }
    let existential = reserved(&xs[0], "exists");
    let mut binders = Vec::new();
    let mut names = HashSet::new();
    for binder in items(&xs[1])? {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let pair = items(binder)?;
        if pair.len() != 2
            || !names.insert(symbol(&pair[0])?.to_owned())
            || binders.len() >= MAX_BINDERS
        {
            return Err("invalid quantified FP model binder".into());
        }
        let sort = env.read_sort(&pair[1])?;
        binders.push((symbol(&pair[0])?.to_owned(), sort));
    }
    if binders.is_empty() {
        return Err("empty quantified FP model block".into());
    }
    if existential && locals.is_empty() && binders.iter().all(|(_, s)| s.array_parts().is_some()) {
        return rows::evaluate(env, &binders, &xs[2], control)
            .ok_or_else(|| "unproved quantified array update".into());
    }
    for (_, sort) in &binders {
        literal_choices(*sort)?;
    }
    if has_quantifier(&xs[2], control)? {
        if locals.is_empty() && uniform::nested_witness(env, &binders, &xs[2], existential, control)
        {
            return Ok(existential);
        }
        let preparation = control.within_work(MAX_PREPARATION);
        let (mut declarations, body) = substitute(env, expr, locals, &[], &preparation)?;
        let mut commands = fixed_commands(env, expr, &preparation)?;
        commands.append(&mut declarations);
        for truth in [true, false] {
            let counterexample = if truth {
                call(expr, "not", vec![body.clone()])
            } else {
                body.clone()
            };
            commands.push(call(expr, "assert", vec![counterexample]));
            let refs = commands.iter().collect::<Vec<_>>();
            let refuted = matches!(
                finite::abstraction::check_complete(&refs, control)?,
                Some(finite::Outcome::Unsat)
            );
            commands.pop();
            if refuted {
                return Ok(truth);
            }
        }
        return Err("nested quantified FP model truth is unproved".into());
    }
    let preparation = control.within_work(MAX_PREPARATION);
    let (mut declarations, body) = substitute(env, &xs[2], locals, &binders, &preparation)?;
    let exhaustive = binders.iter().try_fold(1usize, |total, (_, sort)| {
        total
            .checked_mul(count(*sort)?)
            .filter(|n| *n <= MAX_ASSIGNMENTS)
    });
    let domains = binders
        .iter()
        .map(|(_, sort)| {
            if exhaustive.is_some() {
                Ok(domain(*sort, count(*sort).unwrap()))
            } else {
                samples(*sort, env, locals)
            }
        })
        .collect::<Result<Vec<_>, String>>()?;
    // A lexicographic prefix can leave the first variables fixed throughout
    // the trial. Visit the small Cartesian product first when it fits.
    // Exhaustive enumeration always uses the full domains in order.
    let staged = exhaustive.is_none()
        && (2..=5).contains(&domains.len())
        && binders.iter().all(|(_, s)| matches!(s, Sort::Float(_)));
    let mut small = staged;
    let limit = exhaustive.unwrap_or(MAX_SAMPLES);
    let mut indices = vec![0; binders.len()];
    let mut complete = true;
    'samples: for _ in 0..limit {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let mut inner = locals.clone();
        for (((name, _), values), index) in binders.iter().zip(&domains).zip(&indices) {
            inner.insert(name.clone(), values[*index].clone());
        }
        match env.eval(&xs[2], &inner, control) {
            Ok(Value::Boolean(value)) if value == existential => return Ok(existential),
            Ok(Value::Boolean(_)) => {}
            Ok(_) => return Err("non-Boolean quantified FP model body".into()),
            Err(_) => {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                complete = false;
            }
        }
        loop {
            for position in (0..indices.len()).rev() {
                indices[position] += 1;
                if indices[position] < domains[position].len() && (!small || indices[position] < 2)
                {
                    break;
                }
                indices[position] = 0;
            }
            if indices.iter().all(|&i| i == 0) {
                if !small {
                    break 'samples;
                }
                small = false;
            } else if small || !staged || indices.iter().any(|&i| i >= 2) {
                break;
            }
        }
    }
    if exhaustive.is_some() && complete {
        return Ok(!existential);
    }
    // Substitution above closes the captured locals and freshens every
    // remaining binder before checking independence of the selected term.
    if complete {
        if let Some(truth) = uniform::guard(env, &declarations, &body, existential, control) {
            return Ok(truth);
        }
        if locals.is_empty()
            && unit::refutes_counterexample(env, &xs[2], &binders, existential, control).is_some()
        {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            return Ok(!existential);
        }
    }
    let mut commands = fixed_commands(env, expr, &preparation)?;
    commands.append(&mut declarations);
    let counterexample = if existential {
        body
    } else {
        call(expr, "not", vec![body])
    };
    commands.push(call(expr, "assert", vec![counterexample]));
    let refs = commands.iter().collect::<Vec<_>>();
    match finite::abstraction::check_complete(&refs, control)? {
        Some(finite::Outcome::Unsat) => {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            return Ok(!existential);
        }
        Some(finite::Outcome::Sat(_, _)) => {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            return Ok(existential);
        }
        None => {}
    }
    Err("quantified FP model truth is unproved".into())
}

struct GroundBounds<'a> {
    env: Environment,
    comparisons: Vec<&'a SExpr>,
}

// A false necessary bound only prioritizes refinement. Original assertions
// remain the authority for every accepted model.
fn violated_bounds<'a>(
    commands: &[&'a SExpr],
    printed: &str,
    control: &CheckControl,
) -> Result<Option<GroundBounds<'a>>, String> {
    let bounded = control.within_work(MAX_PREPARATION);
    let mut declarations = Vec::new();
    let mut names = HashSet::new();
    let mut pending = Vec::new();
    for command in commands {
        bounded.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        let head = xs.first().and_then(atom);
        if head == Some("assert") && xs.len() == 2 {
            pending.push(&xs[1]);
        } else {
            declarations.push(*command);
            if matches!(head, Some("declare-const" | "declare-fun" | "define-fun"))
                && xs.get(1).is_some_and(|n| symbol(n).ok() == Some("and"))
            {
                return Ok(None);
            }
            if matches!(head, Some("declare-const" | "declare-fun")) {
                names.insert(symbol(&xs[1])?.to_owned());
            }
        }
    }
    let mut bounds = Vec::new();
    while let Some(body) = pending.pop() {
        bounded.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(body) else { continue };
        if xs.first().and_then(atom) == Some("and") {
            pending.extend(xs.iter().skip(1));
        } else if xs.len() == 3
            && matches!(
                xs.first().and_then(atom),
                Some("fp.lt" | "fp.leq" | "fp.gt" | "fp.geq")
            )
            && xs[1..]
                .iter()
                .any(|arg| atom(arg).is_some_and(|name| names.contains(name)))
            && !has_quantifier(body, &bounded)?
        {
            bounds.push(body);
        }
    }
    if bounds.is_empty() {
        return Ok(None);
    }
    let values = model_values(printed, &bounded)?
        .into_iter()
        .filter(|(name, _)| names.contains(name))
        .collect();
    let env = super::super::judge(&declarations, &printed_model(values), &bounded)?;
    for bound in &bounds {
        if matches!(
            env.eval(bound, &HashMap::new(), &bounded),
            Ok(Value::Boolean(false))
        ) {
            return Ok(Some(GroundBounds {
                env,
                comparisons: bounds,
            }));
        }
    }
    Ok(None)
}

fn apply_nan_repair(values: &mut HashMap<String, Value>, keep: impl Fn(&str) -> bool) -> bool {
    let mut changed = false;
    for (name, value) in values {
        if keep(name) {
            continue;
        }
        if let Value::Float(f, bits) = value {
            let nan = (((1u128 << f.exponent) - 1) << (f.precision - 1)) | 1;
            changed |= *bits != nan;
            *bits = nan;
        }
    }
    changed
}

// Try one NaN repair before refining every instance of the quantified body.
// Direct operands of true ordered comparisons cannot be NaN. Keep their
// coarse values when possible and try the existing scalar samples otherwise.
fn try_bounded_nan(
    GroundBounds {
        mut env,
        comparisons,
    }: GroundBounds<'_>,
    commands: &[&SExpr],
    prepared: &[&SExpr],
    control: &CheckControl,
) -> Option<(String, Environment)> {
    let bounded = control.within_work(MAX_PREPARATION);
    let mut by_name = BTreeMap::new();
    for comparison in &comparisons {
        bounded.poll().ok()?;
        for name in items(comparison).ok()?[1..].iter().filter_map(atom) {
            by_name
                .entry(name)
                .or_insert_with(Vec::new)
                .push(*comparison);
        }
    }
    let protected = protected_globals(prepared, &env.values, &bounded).ok()?;
    if !apply_nan_repair(&mut env.values, |name| {
        by_name.contains_key(name) || protected.contains(name)
    }) {
        return None;
    }
    let empty = HashMap::new();
    let holds = |env: &Environment, b: &SExpr| {
        matches!(env.eval(b, &empty, &bounded), Ok(Value::Boolean(true)))
    };
    for (name, bounds) in by_name {
        let Some(value @ Value::Float(_, _)) = env.values.get(name) else {
            continue;
        };
        if protected.contains(name) || bounds.iter().all(|b| holds(&env, b)) {
            continue;
        }
        for choice in literal_choices(value.sort()).ok()? {
            bounded.poll().ok()?;
            env.values.insert(name.to_owned(), choice);
            if bounds.iter().all(|b| holds(&env, b)) {
                break;
            }
        }
    }
    // A later assignment can invalidate a comparison between two globals.
    if !comparisons.iter().all(|b| holds(&env, b)) {
        return None;
    }
    // Keep time for the full projection if the originals reject this proposal.
    let trial = control.remaining().map(|time| control.within(time / 2));
    let printed = printed_model(env.values);
    let checked =
        super::super::judge(commands, &printed, trial.as_ref().unwrap_or(control)).ok()?;
    Some((printed, checked))
}

pub(crate) fn check_model(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<(String, Environment)>, String> {
    if let Some(model) =
        uniform::propose(commands, control).or_else(|| unit::propose(commands, control))
    {
        return Ok(Some(model));
    }
    let preparation = control.within_work(MAX_PREPARATION);
    let mut refined_tried = [false; 2];
    for (carriers, refined_only) in [(false, false), (true, false), (false, true), (true, true)] {
        let mode = usize::from(carriers);
        if refined_only && refined_tried[mode] {
            continue;
        }
        let prepared = if carriers {
            let Some(prepared) = prepare_with_carriers(commands, &preparation)? else {
                continue;
            };
            prepared
        } else {
            prepare(commands, &preparation)?
        };
        let refs = prepared.iter().collect::<Vec<_>>();
        for printed in finite::abstraction::propose(&refs, control, refined_only)? {
            let violated = if refined_only {
                None
            } else {
                violated_bounds(commands, &printed, control).unwrap_or(None)
            };
            if let Some(bounds) = violated {
                if let Some(model) = try_bounded_nan(bounds, commands, &refs, control) {
                    return Ok(Some(model));
                }
                if let Ok(candidates) = finite::abstraction::propose(&refs, control, true) {
                    refined_tried[mode] = true;
                    for refined in candidates {
                        if let Ok(Some(model)) = judge_candidate(commands, &refs, &refined, control)
                        {
                            return Ok(Some(model));
                        }
                    }
                }
            }
            if let Some(model) = judge_candidate(commands, &refs, &printed, control)? {
                return Ok(Some(model));
            }
        }
    }
    Ok(None)
}

fn representation(expr: &SExpr, bound: &HashSet<String>) -> bool {
    let Ok(xs) = items(expr) else {
        return false;
    };
    if xs.len() == 4 && xs.first().and_then(atom) == Some("fp") && !bound.contains("fp") {
        return true;
    }
    if xs.len() != 2 {
        return false;
    }
    let Ok(indexed) = items(&xs[0]) else {
        return false;
    };
    indexed.len() == 4 && reserved(&indexed[0], "_") && atom(&indexed[1]) == Some("to_fp")
}

fn protected_globals(
    commands: &[&SExpr],
    originals: &HashMap<String, Value>,
    control: &CheckControl,
) -> Result<HashSet<String>, String> {
    let mut protected = HashSet::new();
    let mut aliases: HashMap<String, Vec<String>> = HashMap::new();
    let mut pending = Vec::new();
    for command in commands {
        let xs = items(command)?;
        if xs.len() == 2 && xs.first().and_then(atom) == Some("assert") {
            pending.push((&xs[1], HashSet::<String>::new()));
        }
    }
    while let Some((expr, bound)) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(expr) else {
            continue;
        };
        let Some(head) = xs.first() else {
            continue;
        };
        if reserved(head, "let") && xs.len() == 3 {
            let mut inner = bound.clone();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid FP model protection binding".into());
                }
                pending.push((&pair[1], bound.clone()));
                inner.insert(symbol(&pair[0])?.to_owned());
            }
            pending.push((&xs[2], inner));
            continue;
        }
        if (reserved(head, "forall") || reserved(head, "exists")) && xs.len() == 3 {
            let mut inner = bound;
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid FP model protection binder".into());
                }
                inner.insert(symbol(&pair[0])?.to_owned());
            }
            pending.push((&xs[2], inner));
            continue;
        }
        if reserved(head, "!") && xs.len() >= 2 {
            pending.push((&xs[1], bound));
            continue;
        }
        if atom(head) == Some("=") && xs.len() >= 3 && !bound.contains("=") {
            let names = xs[1..]
                .iter()
                .filter_map(|term| {
                    let name = atom(term)?;
                    if bound.contains(name) {
                        return None;
                    }
                    let Value::Float(format, _) = originals.get(name)? else {
                        return None;
                    };
                    Some((name, *format))
                })
                .collect::<Vec<_>>();
            if xs[1..].iter().any(|term| representation(term, &bound)) {
                protected.extend(names.iter().map(|(name, _)| (*name).to_owned()));
            }
            for (left, left_format) in &names {
                for (right, right_format) in &names {
                    if left != right && left_format == right_format {
                        aliases
                            .entry((*left).to_owned())
                            .or_default()
                            .push((*right).to_owned());
                    }
                }
            }
        }
        pending.extend(xs.iter().skip(1).map(|child| (child, bound.clone())));
    }
    let mut pending = protected.iter().cloned().collect::<Vec<_>>();
    while let Some(name) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let Some(related) = aliases.get(&name) {
            for related in related {
                if protected.insert(related.clone()) {
                    pending.push(related.clone());
                }
            }
        }
    }
    Ok(protected)
}

pub(crate) fn repair_candidate(
    commands: &[&SExpr],
    printed: &str,
    control: &CheckControl,
) -> Result<Option<(String, Environment)>, String> {
    judge_candidate(commands, commands, printed, control)
}

fn judge_candidate(
    commands: &[&SExpr],
    prepared: &[&SExpr],
    printed: &str,
    control: &CheckControl,
) -> Result<Option<(String, Environment)>, String> {
    let mut values = model_values(printed, control)?;
    let mut originals = HashMap::new();
    for command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        if matches!(
            (xs.first().and_then(atom), xs.len()),
            (Some("declare-const"), 3) | (Some("declare-fun"), 4)
        ) {
            if xs.len() == 4 && !items(&xs[2])?.is_empty() {
                return Err("quantified FP model function declaration is unavailable".into());
            }
            let name = symbol(&xs[1])?;
            let value = values
                .remove(name)
                .ok_or("missing original FP model constant")?;
            if originals.insert(name.to_owned(), value).is_some() {
                return Err("repeated original FP model constant".into());
            }
        }
    }
    let auxiliaries = values;
    let mut proposals = auxiliaries.iter().collect::<Vec<_>>();
    proposals.sort_by(|a, b| a.0.cmp(b.0));
    let proposals = proposals
        .into_iter()
        .map(|(_, value)| value.clone())
        .collect::<Vec<_>>();
    let protection_control = control.within_work(MAX_PREPARATION);
    let protected = protected_globals(prepared, &originals, &protection_control)?;
    if let Some(model) = unit::operands(
        commands, prepared, &originals, &protected, &proposals, control,
    ) {
        return Ok(Some(model));
    }
    let mut repaired = originals.clone();
    let mut candidates = Vec::new();
    // A finite projection can leave a rounding mode unconstrained even
    // when a universal compares the result to a nearest-even operation.
    if originals
        .values()
        .any(|v| matches!(v, Value::Rounding(m) if *m != 0))
    {
        let mut nearest = originals.clone();
        for value in nearest.values_mut() {
            if let Value::Rounding(mode) = value {
                *mode = 0;
            }
        }
        candidates.push(nearest);
    }
    if apply_nan_repair(&mut repaired, |name| protected.contains(name)) {
        candidates.push(repaired);
    }
    // Only a projected search needs this extra trial. A common nonzero
    // subnormal preserves aliases and can be missing from a rounded image.
    if !auxiliaries.is_empty() && originals.values().any(|v| matches!(v, Value::Float(..))) {
        let mut tiny = originals.clone();
        for value in tiny.values_mut() {
            if let Value::Float(_, bits) = value {
                *bits = 1;
            }
        }
        candidates.push(tiny);
    }
    let mut individual = originals
        .iter()
        .filter_map(|(name, value)| {
            let Value::Float(f, bits) = value else {
                return None;
            };
            let nan = (((1u128 << f.exponent) - 1) << (f.precision - 1)) | 1;
            (!protected.contains(name) && *bits != nan)
                .then(|| (name.clone(), Value::Float(*f, nan)))
        })
        .collect::<Vec<_>>();
    individual.sort_by(|a, b| a.0.cmp(&b.0));
    let mut reflected: Option<HashMap<String, Value>> = None;
    for name in &protected {
        if matches!(originals.get(name), Some(Value::Float(_, _))) {
            let values = reflected.get_or_insert_with(|| originals.clone());
            if let Some(Value::Float(f, bits)) = values.get_mut(name) {
                *bits ^= 1u128 << (f.width() - 1);
            }
        }
    }
    let mut zero = originals
        .iter()
        .filter_map(|(name, value)| {
            let Value::Float(f, bits) = value else {
                return None;
            };
            let sign = 1u128 << (f.width() - 1);
            let magnitude = bits & !sign;
            (!protected.contains(name)
                && magnitude != 0
                && magnitude < (1u128 << (f.precision - 1)))
                .then(|| (name.clone(), Value::Float(*f, bits & sign)))
        })
        .collect::<Vec<_>>();
    zero.sort_by(|a, b| a.0.cmp(&b.0));
    let zero = zero.into_iter().take(MAX_SAMPLES).map(|(name, value)| {
        let mut candidate = originals.clone();
        candidate.insert(name, value);
        candidate
    });
    let original = std::iter::once(originals.clone()).chain(reflected);
    let individual = individual
        .into_iter()
        .take(MAX_SAMPLES)
        .map(|(name, value)| {
            let mut candidate = originals.clone();
            candidate.insert(name, value);
            candidate
        });
    let mut infinity = Vec::new();
    for (name, value) in &originals {
        let Value::Float(f, bits) = value else {
            continue;
        };
        let pos_inf = ((1u128 << f.exponent) - 1) << (f.precision - 1);
        let neg_inf = pos_inf | (1u128 << (f.width() - 1));
        if *bits != pos_inf {
            infinity.push((name.clone(), Value::Float(*f, pos_inf)));
        }
        if *bits != neg_inf {
            infinity.push((name.clone(), Value::Float(*f, neg_inf)));
        }
    }
    infinity.sort_by(|a, b| a.0.cmp(&b.0));
    let infinity = infinity.into_iter().take(MAX_SAMPLES).map(|(name, value)| {
        let mut candidate = originals.clone();
        candidate.insert(name, value);
        candidate
    });
    for candidate in candidates
        .into_iter()
        .chain(zero)
        .chain(original)
        .chain(individual)
        .chain(infinity)
    {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let printed = printed_model(candidate.clone());
        if let Ok(env) = judge_with_samples(commands, &printed, &proposals, control) {
            return Ok(Some((printed, env)));
        }
        let Some(repaired) = repair_equalities(commands, prepared, candidate, &protected, control)?
        else {
            continue;
        };
        let printed = printed_model(repaired);
        if let Ok(env) = judge_with_samples(commands, &printed, &proposals, control) {
            return Ok(Some((printed, env)));
        }
    }
    // Private witness values guide this last proposal only. Acceptance still
    // checks every original assertion without any private model symbols.
    if !auxiliaries.is_empty() {
        if let Some(repaired) = repair_equalities_with_witnesses(
            commands,
            prepared,
            originals,
            &protected,
            Some(&auxiliaries),
            control,
        )? {
            let printed = printed_model(repaired);
            if let Ok(env) = judge_with_samples(commands, &printed, &proposals, control) {
                return Ok(Some((printed, env)));
            }
        }
    }
    Ok(None)
}

fn repair_equalities(
    commands: &[&SExpr],
    prepared: &[&SExpr],
    values: HashMap<String, Value>,
    protected: &HashSet<String>,
    control: &CheckControl,
) -> Result<Option<HashMap<String, Value>>, String> {
    repair_equalities_with_witnesses(commands, prepared, values, protected, None, control)
}

fn repair_equalities_with_witnesses(
    commands: &[&SExpr],
    prepared: &[&SExpr],
    values: HashMap<String, Value>,
    protected: &HashSet<String>,
    witnesses: Option<&HashMap<String, Value>>,
    control: &CheckControl,
) -> Result<Option<HashMap<String, Value>>, String> {
    let preparation = control.within_work(MAX_PREPARATION);
    let control = &preparation;
    let declarations = commands
        .iter()
        .copied()
        .filter(|command| {
            items(command).ok().and_then(|xs| xs.first()).and_then(atom) != Some("assert")
        })
        .collect::<Vec<_>>();
    let mut env = super::super::judge(&declarations, &printed_model(values), control)?;
    let originals = witnesses.map(|_| env.values.keys().cloned().collect::<HashSet<_>>());
    if let Some(witnesses) = witnesses {
        env.values.extend(witnesses.clone());
    }
    let bodies = prepared
        .iter()
        .filter_map(|command| {
            let xs = items(command).ok()?;
            (xs.len() == 2 && atom(&xs[0]) == Some("assert")).then_some(&xs[1])
        })
        .map(|body| super::ground_body(&env, body, control))
        .collect::<Result<Vec<_>, _>>()?;
    let mut pending = bodies.iter().collect::<Vec<_>>();
    let mut bindings = Vec::new();
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let Some(function) = atom(expr).and_then(|name| env.functions.get(name)) {
            if function.parameters.is_empty() && function.result == Sort::Bool {
                pending.push(&function.body);
                continue;
            }
        }
        let Ok(xs) = items(expr) else { continue };
        match xs.first().and_then(atom) {
            Some("and") if !env.functions.contains_key("and") => {
                pending.extend(xs.iter().skip(1).rev())
            }
            Some("=>")
                if witnesses.is_some() && xs.len() == 3 && !env.functions.contains_key("=>") =>
            {
                if matches!(
                    env.eval(&xs[1], &HashMap::new(), control),
                    Ok(Value::Boolean(true))
                ) {
                    pending.push(&xs[2]);
                }
            }
            Some("=") if xs.len() == 3 && !env.functions.contains_key("=") => {
                for (variable, expression) in [(&xs[1], &xs[2]), (&xs[2], &xs[1])] {
                    let Some(name) = atom(variable) else { continue };
                    if originals
                        .as_ref()
                        .is_some_and(|originals| !originals.contains(name))
                        || !matches!(env.values.get(name), Some(Value::Float(_, _)))
                        || protected.contains(name)
                    {
                        continue;
                    }
                    bindings.push((name.to_owned(), expression));
                    break;
                }
            }
            _ => {}
        }
    }
    let mut repaired = false;
    for _ in 0..bindings.len() {
        let mut changed = false;
        for (name, expression) in &bindings {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if let Ok(value) = env.eval(expression, &HashMap::new(), control) {
                if value.sort() == env.values[name].sort() && value != env.values[name] {
                    env.values.insert(name.clone(), value);
                    changed = true;
                    repaired = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    if let Some(originals) = &originals {
        env.values.retain(|name, _| originals.contains(name));
    }
    Ok(repaired.then_some(env.values))
}

#[cfg(test)]
mod tests;
