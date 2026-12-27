//! A quantified guard can read the same value at every index.
//! Work on the let-expanded body with fresh binder names. A false conjunct
//! refutes an existential and a true disjunct establishes a universal.

use super::{atom, items, symbol, CheckControl, Environment, HashMap, SExpr, Sort, Value};

fn invariant(
    env: &Environment,
    term: &SExpr,
    indices: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<bool> {
    let mut pending = vec![term];
    while let Some(expr) = pending.pop() {
        control.poll().ok()?;
        if atom(expr).is_some_and(|name| indices.contains_key(name)) {
            return Some(false);
        }
        let Ok(xs) = items(expr) else { continue };
        if let [op, array, index] = xs {
            if atom(op) == Some("select") && atom(index).is_some_and(|i| indices.contains_key(i)) {
                // No index is distinguished. A nested array may have
                // exceptions within its default row, but no other rows.
                match atom(array).and_then(|name| env.values.get(name)) {
                    Some(Value::Array(a)) if a.rows.is_empty() => continue,
                    Some(Value::Nested(a)) if a.rows.is_empty() => continue,
                    _ => {}
                }
            }
        }
        pending.extend(xs);
    }
    Some(true)
}

// Even if the write and all exceptional rows hit different indices, an
// untouched index still observes both defaults. Compare inner rows by
// their values, including the case where exceptions cover the whole row.
fn misses_default(env: &Environment, term: &SExpr) -> bool {
    let Ok([eq, left, right]) = items(term) else {
        return false;
    };
    if atom(eq) != Some("=") {
        return false;
    }
    for (write, other) in [(left, right), (right, left)] {
        let Ok([store, base, _, _]) = items(write) else {
            continue;
        };
        if atom(store) != Some("store") {
            continue;
        }
        let global = |expr| symbol(expr).ok().and_then(|name| env.values.get(name));
        let (Some(a), Some(b)) = (global(base), global(other)) else {
            continue;
        };
        if a.sort() != b.sort() {
            continue;
        }
        let (width, written) = match (a, b) {
            (Value::Nested(x), Value::Nested(y)) if !x.default.equal(&y.default) => {
                (x.index, x.rows.len() as u128 + y.rows.len() as u128 + 1)
            }
            (Value::Array(x), Value::Array(y)) if x.default != y.default => {
                (x.index, x.rows.len() as u128 + y.rows.len() as u128 + 1)
            }
            _ => continue,
        };
        return 1u128
            .checked_shl(width)
            .is_none_or(|domain| written < domain);
    }
    false
}

pub(super) fn guard(
    env: &Environment,
    declarations: &[SExpr],
    body: &SExpr,
    existential: bool,
    control: &CheckControl,
) -> Option<bool> {
    if !env.functions.is_empty()
        || !env
            .values
            .values()
            .any(|v| matches!(v, Value::Array(_) | Value::Nested(_)))
    {
        return None;
    }
    let (op, terms) = items(body).ok()?.split_first()?;
    if atom(op)? != if existential { "and" } else { "or" } {
        return None;
    }
    let mut indices = HashMap::new();
    for decl in declarations {
        let [_, name, sort] = items(decl).ok()? else {
            return None;
        };
        let Sort::Bits(width) = env.read_sort(sort).ok()? else {
            return None;
        };
        indices.insert(symbol(name).ok()?.to_owned(), Value::Bits(width, 0.into()));
    }
    let decisive = Value::Boolean(!existential);
    // A sample checks that all arguments evaluate but cannot establish
    // coverage. Refute a conjunction using forced binder values, or find
    // a decisive term independent of every remaining binder.
    if env.eval(body, &indices, control).ok()? != decisive {
        return None;
    }
    if existential && super::sparse::inconsistent(env, terms, &indices, control).is_some() {
        return Some(false);
    }
    for term in terms {
        if ((existential && misses_default(env, term)) || invariant(env, term, &indices, control)?)
            && env.eval(term, &indices, control).ok()? == decisive
        {
            return Some(!existential);
        }
    }
    None
}

// A single assignment suffices for a true existential or false universal.
// Only try the outermost block. Each inner block must establish its own
// truth under the chosen values through the original evaluator.
pub(super) fn nested_witness(
    env: &Environment,
    binders: &[(String, Sort)],
    body: &SExpr,
    existential: bool,
    control: &CheckControl,
) -> bool {
    if !env.functions.is_empty()
        || !env.values.values().any(|v| matches!(v, Value::Nested(_)))
        || !binders.iter().all(|(_, s)| matches!(s, Sort::Bits(_)))
    {
        return false;
    }
    // Split the block on each bit of a binder's position. Every pair
    // then gets both orders of distinct values in logarithmically many trials.
    let sparse = env
        .values
        .values()
        .any(|v| matches!(v, Value::Array(a) if !a.rows.is_empty()));
    let splits = (0..usize::BITS)
        .take_while(|i| (1usize << i) < binders.len() && sparse)
        .flat_map(|i| [(1usize << i, 0u8), (1usize << i, 1u8)]);
    for (mask, base) in [(0, 1), (0, 0)].into_iter().chain(splits) {
        let mut locals = HashMap::new();
        for (i, (name, sort)) in binders.iter().enumerate() {
            let point = base ^ u8::from(i & mask != 0);
            let Sort::Bits(width) = sort else {
                return false;
            };
            locals.insert(name.clone(), Value::Bits(*width, point.into()));
        }
        if matches!(env.eval(body, &locals, control), Ok(Value::Boolean(value)) if value == existential)
        {
            return true;
        }
    }
    false
}

pub(super) fn mentions_array(
    commands: &[&SExpr],
    defaults: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<bool> {
    let mut pending = commands.to_vec();
    while let Some(term) = pending.pop() {
        control.poll().ok()?;
        if let Ok(xs) = items(term) {
            pending.extend(xs);
        } else if matches!(
            atom(term).and_then(|n| defaults.get(n)),
            Some(Value::Array(_) | Value::Nested(_))
        ) {
            return Some(true);
        }
    }
    Some(false)
}

// Propose scalar values from assertions without quantifiers. Arrays that
// occur only under quantifiers can then be filled uniformly. The original
// evaluator has to confirm every assertion, including the omitted ones.
pub(super) fn propose(commands: &[&SExpr], parent: &CheckControl) -> Option<(String, Environment)> {
    use super::{finite, has_quantifier, judge, model_values, printed_model};
    let control = &parent.within_work(1 << 20);
    let reader = Environment::default();
    let mut scalar = Vec::new();
    let mut arrays = Vec::new();
    let mut defaults = HashMap::new();
    let mut quantified = false;
    let mut scalar_guard = false;
    for &command in commands {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        match (atom(head)?, args) {
            ("declare-const", [name, sort]) | ("declare-fun", [name, _, sort]) => {
                let sort = reader.read_sort(sort).ok()?;
                defaults.insert(symbol(name).ok()?.to_owned(), finite::default_value(sort));
                if sort.array_parts().is_some() || sort.nested_parts().is_some() {
                    arrays.push((symbol(name).ok()?, sort));
                    continue;
                }
            }
            ("assert", [body]) => {
                if has_quantifier(body, control).ok()? {
                    quantified = true;
                    if !scalar_guard {
                        scalar_guard = !mentions_array(&[body], &defaults, control)?;
                    }
                    continue;
                }
            }
            _ => return None,
        }
        scalar.push(command);
    }
    if !quantified || arrays.is_empty() {
        return None;
    }
    // A single different default can witness disequality through a write.
    // Retain all ground assertions for the original model judge.
    for &(name, sort) in arrays.iter().take(16) {
        control.poll().ok()?;
        if !arrays
            .iter()
            .any(|&(other, ty)| other != name && sort == ty)
        {
            continue;
        }
        let Some(unit) = unit_array(sort) else {
            continue;
        };
        let mut values = defaults.clone();
        values.insert(name.to_owned(), unit);
        let printed = printed_model(values);
        if let Ok(env) = judge(commands, &printed, control) {
            return Some((printed, env));
        }
    }
    // Ground equalities may read arrays missing from the scalar projection.
    // Try signed zero encodings and small subnormals one input at a time,
    // then recompute floating-point outputs before judging the full model.
    if mentions_array(&scalar, &defaults, control)? {
        let mut inputs = defaults.iter().collect::<Vec<_>>();
        inputs.sort_by_key(|(name, _)| *name);
        let trial = &control.within_work(1 << 18);
        for (name, value) in inputs.into_iter().take(super::MAX_SAMPLES) {
            if trial.poll().is_err() {
                break;
            }
            let point = match value {
                Value::Bits(width, _) => Value::Bits(*width, rug::Integer::from(1) << (*width - 1)),
                Value::Float(f, _) => Value::Float(*f, 1),
                _ => continue,
            };
            let mut values = defaults.clone();
            values.insert(name.clone(), point);
            if let Ok(Some(repaired)) = super::repair_equalities(
                commands,
                &scalar,
                values.clone(),
                &Default::default(),
                trial,
            ) {
                values = repaired;
            }
            let printed = printed_model(values);
            if let Ok(env) = judge(commands, &printed, trial) {
                return Some((printed, env));
            }
        }
        if let Some(model) = super::rows::propose(commands, &control.within_work(1 << 18)) {
            return Some(model);
        }
    } else if scalar_guard {
        if let Some(model) = try_words(commands, &defaults, &control.within_work(1 << 18)) {
            return Some(model);
        }
    }
    if defaults.values().any(|v| matches!(v, Value::Nested(_))) {
        if let Some(model) = binary_defaults(commands, &defaults, &control.within_work(1 << 18)) {
            return Some(model);
        }
        if let Some(model) =
            super::sparse::propose(commands, &defaults, &control.within_work(1 << 19))
        {
            return Some(model);
        }
    }
    for printed in finite::abstraction::propose(&scalar, control, false).ok()? {
        let mut values = model_values(&printed, control).ok()?;
        for &(name, sort) in &arrays {
            control.poll().ok()?;
            values.insert(name.to_owned(), unit_array(sort)?);
        }
        let projected = printed_model(values);
        if let Ok(env) = judge(commands, &projected, control) {
            return Some((projected, env));
        }
    }
    None
}

// A flag array can constrain the same quantified branch as a scalar word.
// Distinguish at most one flag array and vary the scalar words jointly.
fn binary_defaults(
    commands: &[&SExpr],
    defaults: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<(String, Environment)> {
    let mut choices = Vec::new();
    let mut flags = Vec::new();
    for (name, value) in defaults {
        control.poll().ok()?;
        let unit = match value {
            Value::Bits(width, _) => Value::Bits(*width, 1.into()),
            Value::Array(a) if a.element == Sort::Bool => {
                flags.push((name, unit_array(value.sort())?));
                continue;
            }
            _ => continue,
        };
        choices.push((name, unit));
        if (1usize << choices.len()) > super::MAX_SAMPLES {
            return None;
        }
    }
    choices.sort_by_key(|(name, _)| *name);
    flags.sort_by_key(|(name, _)| *name);
    let masks = 1usize << choices.len();
    if choices.is_empty() || flags.is_empty() || flags.len() >= super::MAX_SAMPLES / masks {
        return None;
    }
    for flag in flags.iter().map(Some).chain([None]) {
        for mask in (0..masks).rev() {
            control.poll().ok()?;
            let mut values = defaults.clone();
            if let Some((name, value)) = flag {
                values.insert((*name).clone(), value.clone());
            }
            for (i, (name, unit)) in choices.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    values.insert((*name).clone(), unit.clone());
                }
            }
            let printed = super::printed_model(values);
            if let Ok(env) = super::judge(commands, &printed, control) {
                return Some((printed, env));
            }
        }
    }
    None
}

// A scalar quantifier can constrain a free word to a boundary absent
// from the ground projection. Try closed terms of the same sort.
fn try_words(
    commands: &[&SExpr],
    defaults: &HashMap<String, Value>,
    trial: &CheckControl,
) -> Option<(String, Environment)> {
    let mut words = defaults
        .iter()
        .filter(|(_, value)| matches!(value, Value::Bits(..)))
        .collect::<Vec<_>>();
    if words.is_empty() {
        return None;
    }
    words.sort_by_key(|(name, _)| *name);
    let terms = super::super::refutation::instance_terms(commands, trial).ok()?;
    let reader = Environment::default();
    let mut attempts = 0;
    for (name, value) in words {
        for expr in terms.get(&value.sort()).into_iter().flatten().rev() {
            trial.poll().ok()?;
            let Ok(point) = reader.eval(expr, &HashMap::new(), trial) else {
                continue;
            };
            if &point == value {
                continue;
            }
            let mut values = defaults.clone();
            values.insert(name.clone(), point);
            let printed = super::printed_model(values);
            if let Ok(env) = super::judge(commands, &printed, trial) {
                return Some((printed, env));
            }
            attempts += 1;
            if attempts == super::MAX_SAMPLES {
                return None;
            }
        }
    }
    None
}

fn unit_array(sort: Sort) -> Option<Value> {
    use crate::certify::fp::{Array, Nested};
    let flat = |sort: Sort| {
        let (index, element) = sort.array_parts()?;
        matches!(element, Sort::Bool | Sort::Bits(_)).then(|| Array {
            index,
            element,
            default: 1.into(),
            rows: Default::default(),
        })
    };
    if let Some((index, inner)) = sort.nested_parts() {
        Some(Value::Nested(Box::new(Nested {
            index,
            default: flat(inner)?,
            rows: Default::default(),
        })))
    } else {
        Some(Value::Array(flat(sort)?))
    }
}
