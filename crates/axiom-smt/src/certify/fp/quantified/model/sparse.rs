//! Forced indices and scalar values in a conjunction over sparse arrays.
//! The caller has expanded lets, freshened binders and checked the sorts
//! by evaluating a sample. Model functions are absent.
use super::*;

// Return a binding only if every satisfying assignment must use it.
fn required<'a>(
    env: &Environment,
    term: &'a SExpr,
    known: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<(&'a str, Value)> {
    let eval = |e| env.eval(e, known, control).ok();
    match items(term).ok()? {
        [op, guard] if atom(op) == Some("not") => {
            let [read, flag, key] = items(guard).ok()? else {
                return None;
            };
            let Value::Array(array) = env.values.get(symbol(flag).ok()?)? else {
                return None;
            };
            if atom(read) != Some("select") || array.element != Sort::Bool || array.default == 0 {
                return None;
            }
            let mut keys = array.rows.iter().filter(|(_, v)| *v == &0);
            let (index, _) = keys.next()?;
            let name = symbol(key).ok()?;
            keys.next()
                .is_none()
                .then(|| (name, Value::Bits(array.index, index.clone())))
        }
        [op, a, b] if atom(op) == Some("=") => {
            for (lhs, rhs) in [(a, b), (b, a)] {
                if let Some(name) = atom(lhs) {
                    if let Some(value) = eval(rhs).or_else(|| untouched(env, rhs, known, control)) {
                        return Some((name, value));
                    }
                }
                let Ok([select, row, column]) = items(lhs) else {
                    continue;
                };
                let Ok([read, grid, key]) = items(row) else {
                    continue;
                };
                if atom(select) != Some("select") || atom(read) != Some("select") {
                    continue;
                }
                let Value::Nested(array) = env.values.get(symbol(grid).ok()?)? else {
                    continue;
                };
                let Value::Bits(_, column) = eval(column)? else {
                    continue;
                };
                let Value::Bits(width, value) = eval(rhs)? else {
                    continue;
                };
                if array.default.element != Sort::Bits(width)
                    || array.default.select(&column) == &value
                {
                    continue;
                }
                let mut keys = array
                    .rows
                    .iter()
                    .filter(|(_, r)| r.select(&column) == &value);
                let (index, _) = keys.next()?;
                if keys.next().is_none() {
                    return Some((symbol(key).ok()?, Value::Bits(array.index, index.clone())));
                }
            }
            None
        }
        _ => None,
    }
}

// The stored row may still depend on other binders. It is irrelevant
// to a read at a distinct, already determined index.
fn untouched(
    env: &Environment,
    expr: &SExpr,
    known: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<Value> {
    let [select, row, column] = items(expr).ok()? else {
        return None;
    };
    let [read, write, key] = items(row).ok()? else {
        return None;
    };
    let [store, base, index, _] = items(write).ok()? else {
        return None;
    };
    if atom(select) != Some("select")
        || atom(read) != Some("select")
        || atom(store) != Some("store")
    {
        return None;
    }
    let eval = |e| env.eval(e, known, control).ok();
    let Value::Bits(_, key) = eval(key)? else {
        return None;
    };
    let Value::Bits(_, index) = eval(index)? else {
        return None;
    };
    if key == index {
        return None;
    }
    let Value::Nested(grid) = eval(base)? else {
        return None;
    };
    let Value::Bits(_, col) = eval(column)? else {
        return None;
    };
    let row = grid.select(&key);
    Some(row.value(row.select(&col)))
}

pub(super) fn inconsistent(
    env: &Environment,
    terms: &[SExpr],
    indices: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<()> {
    let mut known = HashMap::new();
    loop {
        let before = known.len();
        for term in terms {
            control.poll().ok()?;
            if matches!(env.eval(term, &known, control), Ok(Value::Boolean(false))) {
                return Some(());
            }
            if let Some((name, value)) = required(env, term, &known, control) {
                if indices.get(name).is_some_and(|v| v.sort() == value.sort()) {
                    known.entry(name.to_owned()).or_insert(value);
                }
            }
        }
        if known.len() == before {
            return None;
        }
    }
}

// Propose a one-cell update at zero. A changed row can be the sole
// exception, or can match the default while another row stays blank.
// Try one nonzero index and vary which flag array singles out zero.
pub(super) fn propose(
    commands: &[&SExpr],
    defaults: &HashMap<String, Value>,
    control: &CheckControl,
) -> Option<(String, Environment)> {
    let mut grids = Vec::new();
    let mut flags = Vec::new();
    let mut words = Vec::new();
    let mut bit_flags = false;
    for (name, value) in defaults {
        control.poll().ok()?;
        match value {
            Value::Nested(a) if matches!(a.default.element, Sort::Bits(_)) => grids.push(name),
            Value::Array(a) if a.element == Sort::Bool => flags.push(name.as_str()),
            Value::Array(a) if a.element == Sort::Bits(1) => bit_flags = true,
            Value::Bits(..) => words.push(name),
            _ => {}
        }
    }
    if grids.len() < 2 || (flags.is_empty() && !bit_flags) || words.is_empty() {
        return None;
    }
    grids.sort();
    flags.sort();
    words.sort();
    let mut attempts = 0;
    for dense in [false, true] {
        for flag in flags
            .iter()
            .copied()
            .map(Some)
            .chain(bit_flags.then_some(None))
        {
            for &update in &grids {
                let Value::Nested(grid) = &defaults[update] else {
                    return None;
                };
                for index in &words {
                    control.poll().ok()?;
                    if defaults[*index].sort() != Sort::Bits(grid.index) {
                        continue;
                    }
                    let printed = candidate(defaults, update, index, flag, dense)?;
                    let trial = control.within_work(MAX_PREPARATION);
                    if let Ok(env) = judge(commands, &printed, &trial) {
                        return Some((printed, env));
                    }
                    attempts += 1;
                    if attempts == MAX_SAMPLES {
                        return None;
                    }
                }
            }
        }
    }
    None
}

fn candidate(
    defaults: &HashMap<String, Value>,
    update: &str,
    index: &str,
    flag: Option<&str>,
    dense: bool,
) -> Option<String> {
    let Value::Nested(grid) = &defaults[update] else {
        return None;
    };
    let mut values = defaults.clone();
    for (name, value) in &mut values {
        match value {
            Value::Bits(width, bits) if *width != grid.index || name == index => *bits = 1.into(),
            Value::Float(_, bits) => *bits = 1,
            Value::Array(a)
                if a.element == Sort::Bits(1)
                    || (a.element == Sort::Bool && flag == Some(name.as_str())) =>
            {
                a.default = 1.into();
                a.rows.insert(0.into(), 0.into());
            }
            Value::Nested(a) if a.sort() == grid.sort() => {
                let blank = a.default.clone();
                let mut marked = blank.clone();
                marked.rows.insert(0.into(), 1.into());
                if dense {
                    a.default = marked;
                    a.rows.insert(1.into(), blank.clone());
                    if name != update {
                        a.rows.insert(0.into(), blank);
                    }
                } else if name == update {
                    a.rows.insert(0.into(), marked);
                }
            }
            _ => {}
        }
    }
    Some(printed_model(values))
}
