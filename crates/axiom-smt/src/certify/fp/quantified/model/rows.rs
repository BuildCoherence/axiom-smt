//! Existential rows of an array update under a concrete model.
use super::*;

// In a store chain equal to a known array, assign each row variable
// the target row at its write index. This is forced for the last write
// to each index. An overwritten row is irrelevant only when the equality
// is the whole body and every variable occurs once, as a stored value.
pub(super) fn evaluate(
    env: &Environment,
    binders: &[(String, Sort)],
    body: &SExpr,
    control: &CheckControl,
) -> Option<bool> {
    if !env.functions.is_empty() || has_quantifier(body, control).ok()? {
        return None;
    }
    let conjuncts = match items(body).ok()? {
        [op, terms @ ..] if atom(op) == Some("and") && binders.len() == 1 => terms,
        _ => std::slice::from_ref(body),
    };
    let global = |term: &SExpr| {
        let name = symbol(term).ok()?;
        if binders.iter().any(|(n, _)| n == name) {
            return None;
        }
        env.values.get(name)
    };
    for term in conjuncts {
        let Ok([op, a, b]) = items(term) else {
            continue;
        };
        if atom(op) != Some("=") {
            continue;
        }
        for (target, mut writes) in [(a, b), (b, a)] {
            let Some(Value::Nested(array)) = global(target) else {
                continue;
            };
            let mut rows = HashMap::new();
            while let Ok([store, base, index, row]) = items(writes) {
                control.poll().ok()?;
                if atom(store) != Some("store") {
                    return None;
                }
                let Value::Bits(width, key) = global(index)? else {
                    return None;
                };
                let name = symbol(row).ok()?;
                let value = Value::Array(array.select(key).clone());
                if *width != array.index
                    || !binders.iter().any(|(n, s)| n == name && *s == value.sort())
                    || rows.insert(name.to_owned(), value).is_some()
                {
                    return None;
                }
                writes = base;
            }
            if rows.len() == binders.len() && global(writes)?.sort() == array.sort() {
                let Value::Boolean(result) = env.eval(body, &rows, control).ok()? else {
                    return None;
                };
                return Some(result);
            }
        }
    }
    None
}

// Search the ground assertions with flattened arrays. Vary one word
// at a time to exercise constraints present only under a quantifier.
// Only a replay of the complete original script can accept a proposal.
pub(super) fn propose(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Option<(String, Environment)> {
    use crate::certify::fp::{nested, unflatten_model};
    let mut ground = Vec::new();
    for &command in commands {
        if !has_quantifier(command, control).ok()? {
            ground.push(command);
        }
    }
    let flat = nested::flatten(&ground, control).ok()??;
    let refs = flat.commands.iter().collect::<Vec<_>>();
    // A ground projection may contain only words and arrays.
    let finite::Outcome::Sat(candidate, _) =
        finite::abstraction::check_complete(&refs, control).ok()??
    else {
        return None;
    };
    let printed = unflatten_model(&candidate, &flat.nested, control).ok()?;
    if let Ok(env) = judge(commands, &printed, control) {
        return Some((printed, env));
    }
    let values = model_values(&printed, control).ok()?;
    let mut words = values
        .iter()
        .filter_map(|(n, v)| match v {
            Value::Bits(w, b) if b == &0 => Some((n, *w)),
            _ => None,
        })
        .collect::<Vec<_>>();
    words.sort_unstable();
    for (name, width) in words.into_iter().take(MAX_SAMPLES) {
        control.poll().ok()?;
        let mut trial = values.clone();
        trial.insert(name.clone(), Value::Bits(width, 1.into()));
        let printed = printed_model(trial);
        if let Ok(env) = judge(commands, &printed, control) {
            return Some((printed, env));
        }
    }
    None
}
