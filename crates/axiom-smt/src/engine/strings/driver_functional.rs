use std::collections::BTreeSet;

use super::*;
use crate::certify::strings::{self as words, Word, WordBudget};

#[path = "driver_arrangement.rs"]
mod arrangement;
#[path = "driver_equation.rs"]
mod equation;
#[path = "driver_proposal.rs"]
mod proposal;

pub(super) fn propose(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    equation::propose(lowered, control)
        .or_else(|| {
            lowered
                .declarations
                .iter()
                .any(|d| d.sort.sym_text() == Some("Bool"))
                .then(|| recover(lowered, control))
                .flatten()
        })
        .or_else(|| arrangement::recover(lowered, control))
        .or_else(|| proposal::recover(lowered, control))
}

const VARIABLES: usize = 128;
const NODES: usize = 16_384;
const DEPTH: usize = 512;
const SEEDS: usize = 64;
const MODELS: usize = 128;
const WORK: usize = 262_144;
const WORD_LENGTH: usize = 4096;
const WORD: WordBudget = WordBudget::new(WORD_LENGTH);
const NUMERAL_DIGITS: usize = 64;
const SEED_LENGTH: usize = 16;

fn as_word(value: ConstantValue) -> Option<Word> {
    let ConstantValue::Word(value) = value else {
        return None;
    };
    Word::try_from_codepoints(value.iter().map(|c| c.as_u32())).ok()
}

fn as_int(value: ConstantValue) -> Option<ExactInteger> {
    let ConstantValue::Int(value) = value else {
        return None;
    };
    Some(value)
}

fn from_word(word: Word) -> Option<ConstantValue> {
    Some(ConstantValue::Word(
        word.points()
            .iter()
            .map(|&c| CodePoint::new(c))
            .collect::<Option<_>>()?,
    ))
}

fn value(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    known: &[Option<ConstantValue>],
    control: &CheckControl,
    depth: usize,
) -> Option<ConstantValue> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    match form {
        Form::Str(word) if word.len() <= WORD_LENGTH => {
            return Some(ConstantValue::Word(word.clone()));
        }
        Form::Num(text) if text.len() <= NUMERAL_DIGITS => {
            return ExactInteger::parse(text).ok().map(ConstantValue::Int);
        }
        Form::Sym(name) => {
            if let Some(&index) = names.get(name.as_str()) {
                return known.get(index)?.clone();
            }
            return match name.as_str() {
                "true" => Some(ConstantValue::Bool(true)),
                "false" => Some(ConstantValue::Bool(false)),
                _ => None,
            };
        }
        _ => {}
    }
    let args = form.args()?;
    let head = form.head()?;
    let eval = |f| value(f, names, known, control, depth + 1);
    if matches!(head, "and" | "or") {
        let decisive = head == "or";
        let mut complete = true;
        for arg in args {
            match eval(arg) {
                Some(ConstantValue::Bool(b)) if b == decisive => {
                    return Some(ConstantValue::Bool(b));
                }
                Some(ConstantValue::Bool(_)) => {}
                _ => complete = false,
            }
        }
        return complete.then_some(ConstantValue::Bool(!decisive));
    }
    match (head, args) {
        ("not", [arg]) => match eval(arg)? {
            ConstantValue::Bool(b) => Some(ConstantValue::Bool(!b)),
            _ => None,
        },
        ("=", [a, b]) => Some(ConstantValue::Bool(eval(a)? == eval(b)?)),
        ("distinct", [a, b]) => Some(ConstantValue::Bool(eval(a)? != eval(b)?)),
        ("-", [arg]) => Some(ConstantValue::Int(as_int(eval(arg)?)?.neg())),
        ("ite", [condition, yes, no]) => match eval(condition)? {
            ConstantValue::Bool(value) => eval(if value { yes } else { no }),
            _ => None,
        },
        ("+" | "-" | "*", [first, rest @ ..]) => {
            let mut number = as_int(eval(first)?)?;
            if head == "-" && rest.is_empty() {
                number = number.neg();
            }
            for arg in rest {
                let next = as_int(eval(arg)?)?;
                number = match head {
                    "+" => number.add(&next),
                    "-" => number.sub(&next),
                    _ => number.mul(&next),
                };
            }
            Some(ConstantValue::Int(number))
        }
        ("<" | "<=" | ">" | ">=", [a, b]) => {
            let (a, b) = (as_int(eval(a)?)?, as_int(eval(b)?)?);
            Some(ConstantValue::Bool(match head {
                "<" => a < b,
                "<=" => a <= b,
                ">" => a > b,
                _ => a >= b,
            }))
        }
        ("str.substr", [subject, from, count]) => from_word(
            words::substr(
                &as_word(eval(subject)?)?,
                &as_int(eval(from)?)?,
                &as_int(eval(count)?)?,
                &WORD,
                control,
            )
            .ok()?,
        ),
        ("str.indexof", [subject, pattern, from]) => Some(ConstantValue::Int(
            words::indexof(
                &as_word(eval(subject)?)?,
                &as_word(eval(pattern)?)?,
                &as_int(eval(from)?)?,
                control,
            )
            .ok()?,
        )),
        ("str.to_int", [subject]) => Some(ConstantValue::Int(
            words::to_int(&as_word(eval(subject)?)?, control).ok()?,
        )),
        ("str.len", [arg]) => Some(ConstantValue::Int(
            words::length(&as_word(eval(arg)?)?, control).ok()?,
        )),
        ("str.from_code", [arg]) => {
            from_word(words::from_code(&as_int(eval(arg)?)?, &WORD, control).ok()?)
        }
        ("str.at", [s, i]) => {
            from_word(words::at(&as_word(eval(s)?)?, &as_int(eval(i)?)?, &WORD, control).ok()?)
        }
        (head @ ("str.replace" | "str.replace_all"), [s, pattern, replacement]) => from_word(
            (if head == "str.replace" {
                words::replace
            } else {
                words::replace_all
            })(
                &as_word(eval(s)?)?,
                &as_word(eval(pattern)?)?,
                &as_word(eval(replacement)?)?,
                &WORD,
                control,
            )
            .ok()?,
        ),
        ("str.++", _) => {
            let mut result = Word::empty();
            for arg in args {
                result = words::concat(&result, &as_word(eval(arg)?)?, &WORD, control).ok()?;
            }
            from_word(result)
        }
        _ => None,
    }
}

fn split_word(
    term: &Form,
    target: &[CodePoint],
    names: &FxHashMap<&str, usize>,
    known: &[Option<ConstantValue>],
    control: &CheckControl,
) -> Option<Vec<(usize, Vec<CodePoint>)>> {
    let mut parts = Vec::new();
    let mut pending = vec![term];
    while let Some(part) = pending.pop() {
        control.poll().ok()?;
        if part.head() == Some("str.++") {
            pending.extend(part.args()?.iter().rev());
        } else if let Some(ConstantValue::Word(word)) = value(part, names, known, control, 0) {
            parts.push(Ok(word));
        } else if let Form::Sym(name) = part {
            parts.push(Err(*names.get(name.as_str())?));
        } else {
            return None;
        }
    }
    let unknown: Vec<_> = parts
        .iter()
        .enumerate()
        .filter_map(|(index, part)| part.as_ref().err().map(|&variable| (index, variable)))
        .collect();
    if unknown.is_empty() || unknown.len() > 2 {
        return None;
    }
    let gather = |start: usize, end: usize| {
        parts[start..end]
            .iter()
            .map(|part| part.as_ref().ok().cloned())
            .collect::<Option<Vec<_>>>()
            .map(|words| words.concat())
    };
    let prefix = gather(0, unknown[0].0)?;
    let suffix = gather(unknown.last()?.0 + 1, parts.len())?;
    if !target.starts_with(&prefix)
        || !target.ends_with(&suffix)
        || prefix.len() + suffix.len() > target.len()
    {
        return None;
    }
    let middle = &target[prefix.len()..target.len() - suffix.len()];
    if unknown.len() == 1 {
        return Some(vec![(unknown[0].1, middle.to_vec())]);
    }
    if unknown[0].1 == unknown[1].1 {
        return None;
    }
    let separator = gather(unknown[0].0 + 1, unknown[1].0)?;
    if separator.is_empty() {
        return None;
    }
    let at = middle
        .windows(separator.len())
        .position(|word| word == separator)?;
    Some(vec![
        (unknown[0].1, middle[..at].to_vec()),
        (unknown[1].1, middle[at + separator.len()..].to_vec()),
    ])
}

fn assign(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    known: &mut [Option<ConstantValue>],
    control: &CheckControl,
    depth: usize,
) -> Option<bool> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    let mut changed = false;
    if let Form::Sym(name) = form {
        if let Some(&index) = names.get(name.as_str()) {
            if known[index].is_none() {
                known[index] = Some(ConstantValue::Bool(true));
                return Some(true);
            }
        }
    }
    match (form.head(), form.args()) {
        (Some("not"), Some([Form::Sym(name)])) => {
            if let Some(&index) = names.get(name.as_str()) {
                if known[index].is_none() {
                    known[index] = Some(ConstantValue::Bool(false));
                    changed = true;
                }
            }
        }
        (Some("ite"), Some([condition, yes, no])) => {
            if let Some(ConstantValue::Bool(condition)) = value(condition, names, known, control, 0)
            {
                changed |= assign(
                    if condition { yes } else { no },
                    names,
                    known,
                    control,
                    depth + 1,
                )?;
            }
        }
        (Some("str.in_re"), Some([Form::Sym(name), regex])) => {
            if let (Some(index), Some("str.to_re"), Some([Form::Str(word)])) =
                (names.get(name.as_str()), regex.head(), regex.args())
            {
                if known[*index].is_none() {
                    known[*index] = Some(ConstantValue::Word(word.clone()));
                    changed = true;
                }
            }
        }
        (Some("and"), Some(args)) => {
            for arg in args {
                changed |= assign(arg, names, known, control, depth + 1)?;
            }
        }
        (Some("or"), Some(args)) => {
            let mut viable = args.iter().filter(|arg| {
                value(arg, names, known, control, 0) != Some(ConstantValue::Bool(false))
            });
            if let Some(only) = viable.next() {
                if viable.next().is_none() {
                    changed |= assign(only, names, known, control, depth + 1)?;
                }
            }
        }
        (Some("="), Some([a, b])) => {
            for (fixed, term) in [(a, b), (b, a)] {
                if let Some(ConstantValue::Word(word)) = value(fixed, names, known, control, 0) {
                    if let Some(values) = split_word(term, &word, names, known, control) {
                        for (index, word) in values {
                            if known[index].is_none() {
                                known[index] = Some(ConstantValue::Word(word));
                                changed = true;
                            }
                        }
                    }
                }
            }
            for (condition, term) in [(a, b), (b, a)] {
                if value(condition, names, known, control, 0) == Some(ConstantValue::Bool(true)) {
                    changed |= assign(term, names, known, control, depth + 1)?;
                }
            }
            for (name, term) in [(a, b), (b, a)] {
                let Some(index) = name.sym_text().and_then(|name| names.get(name)).copied() else {
                    continue;
                };
                if known[index].is_none() {
                    if let Some(value) = value(term, names, known, control, 0) {
                        known[index] = Some(value);
                        changed = true;
                    }
                }
            }
        }
        _ => {}
    }
    Some(changed)
}

fn propagate(
    forms: &[Form],
    names: &FxHashMap<&str, usize>,
    known: &mut [Option<ConstantValue>],
    control: &CheckControl,
) -> Option<()> {
    for _ in 0..=known.len() {
        let mut changed = false;
        for form in forms {
            changed |= assign(form, names, known, control, 0)?;
        }
        if !changed {
            return Some(());
        }
    }
    None
}

fn defaults(sort: &Form) -> Option<ConstantValue> {
    match sort.sym_text()? {
        "String" => Some(ConstantValue::Word(Vec::new())),
        "Int" => Some(ConstantValue::Int(ExactInteger::from(0))),
        "Bool" => Some(ConstantValue::Bool(false)),
        _ => None,
    }
}

fn attempt(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    if lowered.declarations.len() > VARIABLES {
        return None;
    }
    let defaults = lowered
        .declarations
        .iter()
        .map(|d| defaults(&d.sort))
        .collect::<Option<Vec<_>>>()?;
    let names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let mut seeds = BTreeSet::from([Vec::new()]);
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    let mut nodes = 0;
    let mut has_replacement = false;
    let mut inputs = BTreeSet::new();
    let guarded = lowered
        .declarations
        .iter()
        .any(|d| d.sort.sym_text() == Some("Bool"));
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        nodes += 1;
        if nodes > NODES {
            return None;
        }
        if matches!(
            form.head(),
            Some("str.replace" | "str.replace_all" | "str.substr" | "str.at" | "str.indexof")
        ) {
            if let Some(Form::Sym(name)) = form.args().and_then(|args| args.first()) {
                if let Some(&index) = names.get(name.as_str()) {
                    inputs.insert(index);
                }
            }
        }
        has_replacement |= matches!(form.head(), Some("str.replace" | "str.replace_all"))
            || (guarded && form.head() == Some("str.++"));
        if let Form::Str(word) = form {
            for &c in word {
                control.poll().ok()?;
                seeds.insert(vec![c]);
                if seeds.len() > SEEDS {
                    seeds.pop_last();
                }
            }
            if word.len() <= SEED_LENGTH {
                seeds.insert(word.clone());
                if word.len().saturating_mul(2) <= WORD_LENGTH {
                    seeds.insert(word.repeat(2));
                }
            }
        } else if form.head() == Some("str.from_code") {
            if let Some(ConstantValue::Word(word)) =
                value(form, &names, &vec![None; names.len()], control, 0)
            {
                seeds.insert(word);
            }
        }
        while seeds.len() > SEEDS {
            seeds.pop_last();
        }
        if let Form::List(parts) = form {
            pending.extend(parts);
        }
    }
    if !has_replacement {
        return None;
    }
    let mut derived = vec![false; names.len()];
    let mut pending: Vec<_> = lowered.assertions.iter().map(|f| (f, true)).collect();
    while let Some((form, unconditional)) = pending.pop() {
        control.poll().ok()?;
        match (form.head(), form.args()) {
            (Some(head @ ("and" | "or")), Some(args)) => {
                pending.extend(args.iter().map(|f| (f, unconditional && head == "and")));
            }
            (Some("="), Some([a, b])) => {
                for (name, term) in [(a, b), (b, a)] {
                    if let Some(&index) = name.sym_text().and_then(|name| names.get(name)) {
                        if unconditional || matches!(term, Form::List(_) | Form::Sym(_)) {
                            derived[index] = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut base = vec![None; names.len()];
    propagate(&lowered.assertions, &names, &mut base, control)?;
    let mut roots: Vec<_> = (0..base.len())
        .filter(|&i| !derived[i] && base[i].is_none())
        .collect();
    roots.sort_by_key(|index| (!inputs.contains(index), *index));
    let seeds: Vec<_> = seeds.into_iter().collect();
    for model in 0..MODELS {
        control.poll().ok()?;
        let seed = seeds.get(model % seeds.len())?;
        let variant = model / seeds.len();
        if variant > roots.len() || (model > 0 && roots.is_empty()) {
            break;
        }
        let mut known = base.clone();
        for (position, &index) in roots.iter().enumerate() {
            if variant > 0 && variant != position + 1 {
                continue;
            }
            known[index] = Some(match &defaults[index] {
                ConstantValue::Word(_) if variant == 0 || variant == position + 1 => {
                    ConstantValue::Word(seed.clone())
                }
                ConstantValue::Bool(_) => ConstantValue::Bool(variant == 0),
                value => value.clone(),
            });
        }
        propagate(&lowered.assertions, &names, &mut known, control)?;
        #[allow(unused_mut, reason = "Only a planted-model build changes the values.")]
        let mut values: Vec<_> = known
            .into_iter()
            .zip(&defaults)
            .map(|(value, default)| value.unwrap_or_else(|| default.clone()))
            .collect();
        #[cfg(any(test, feature = "test-panic-injection"))]
        plant_values(&mut values);
        match publish_sat(lowered, &values, control) {
            ScriptAnswer::Sat => return Some(Recovery::Sat),
            ScriptAnswer::Stopped(reason) => return Some(Recovery::Stopped(reason)),
            _ => {}
        }
    }
    None
}

pub(super) fn recover(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    let local = Rc::new(control.within_work(WORK));
    let answer = attempt(lowered, &local);
    if let Err(reason) = control.propagate_stop(&local) {
        return Some(Recovery::Stopped(reason));
    }
    if local.work_exhausted() {
        return None;
    }
    answer
}

#[cfg(test)]
#[path = "driver_functional_tests.rs"]
mod tests;
