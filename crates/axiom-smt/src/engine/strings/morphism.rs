use super::super::binding;
use super::super::form::Form;
use super::super::script::Lowered;
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::regular_language::CodePoint;

#[path = "morphism_cert.rs"]
mod cert;

const WORK: usize = 262_144;
const VARIABLES: usize = 128;
const WORD_LENGTH: usize = 4096;
const DEPTH: usize = 64;

#[derive(Clone)]
enum Value {
    Constant(Vec<CodePoint>),
    Images(Vec<Vec<CodePoint>>),
}

fn value(
    form: &Form,
    known: &FxHashMap<&str, Value>,
    control: &CheckControl,
    depth: usize,
) -> Option<Value> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    match form {
        Form::Str(word) if word.len() <= WORD_LENGTH => return Some(Value::Constant(word.clone())),
        Form::Sym(name) => return known.get(name.as_str()).cloned(),
        _ => {}
    }
    let (Some("str.replace_all"), Some([input, pattern, replacement])) = (form.head(), form.args())
    else {
        return None;
    };
    let eval = |term| value(term, known, control, depth + 1);
    let (Value::Constant(pattern), Value::Constant(replacement)) =
        (eval(pattern)?, eval(replacement)?)
    else {
        return None;
    };
    let [pattern] = pattern.as_slice() else {
        return None;
    };
    let replace = |word: Vec<CodePoint>| -> Option<Vec<CodePoint>> {
        let mut result = Vec::new();
        for point in word {
            control.poll().ok()?;
            let points = if point == *pattern {
                replacement.as_slice()
            } else {
                std::slice::from_ref(&point)
            };
            if result.len().checked_add(points.len())? > WORD_LENGTH {
                return None;
            }
            result.extend_from_slice(points);
        }
        Some(result)
    };
    match eval(input)? {
        Value::Constant(word) => replace(word).map(Value::Constant),
        Value::Images(images) => images
            .into_iter()
            .map(replace)
            .collect::<Option<_>>()
            .map(Value::Images),
    }
}

fn alphabet(regex: &Form, control: &CheckControl) -> Option<Vec<CodePoint>> {
    let (Some("re.+"), Some([base])) = (regex.head(), regex.args()) else {
        return None;
    };
    let mut points = Vec::new();
    let mut pending = vec![base];
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match (form.head(), form.args()) {
            (Some("re.union"), Some(args)) if args.len() >= 2 => pending.extend(args),
            (Some("str.to_re"), Some([Form::Str(word)])) if word.len() == 1 => points.push(word[0]),
            _ => return None,
        }
    }
    points.sort_unstable();
    points.dedup();
    (!points.is_empty()).then_some(points)
}

fn discover(lowered: &Lowered, control: &CheckControl) -> Option<cert::Checked> {
    if lowered.declarations.len() > VARIABLES {
        return None;
    }
    let names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .filter(|d| d.sort.sym_text() == Some("String"))
        .map(|d| (d.name.as_str(), ()))
        .collect();
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        binding::conjuncts(assertion, &mut atoms, control).ok()?;
    }
    for (source, member) in atoms.iter().enumerate() {
        control.poll().ok()?;
        let (Some("str.in_re"), Some([Form::Sym(name), regex])) = (member.head(), member.args())
        else {
            continue;
        };
        if !names.contains_key(name.as_str()) {
            continue;
        }
        let Some(alphabet) = alphabet(regex, control) else {
            continue;
        };
        let mut known = FxHashMap::from_iter([(
            name.as_str(),
            Value::Images(alphabet.into_iter().map(|c| vec![c]).collect()),
        )]);
        let mut steps = Vec::new();
        for _ in 0..lowered.declarations.len() {
            let mut changed = false;
            for (index, atom) in atoms.iter().enumerate() {
                control.poll().ok()?;
                let (Some("="), Some([a, b])) = (atom.head(), atom.args()) else {
                    continue;
                };
                for (reverse, target, term) in [(false, a, b), (true, b, a)] {
                    let Some(name) = target
                        .sym_text()
                        .filter(|name| names.contains_key(name) && !known.contains_key(name))
                    else {
                        continue;
                    };
                    if let Some(value) = value(term, &known, control, 0) {
                        known.insert(name, value);
                        steps.push((index, reverse));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (conflict, atom) in atoms.iter().enumerate() {
            let (Some("="), Some([a, b])) = (atom.head(), atom.args()) else {
                continue;
            };
            let (Some(Value::Images(a)), Some(Value::Images(b))) =
                (value(a, &known, control, 0), value(b, &known, control, 0))
            else {
                continue;
            };
            if a.iter()
                .zip(&b)
                .all(|(a, b)| a.iter().zip(b).any(|(a, b)| a != b))
            {
                let proof = cert::Proof {
                    source,
                    steps: steps.clone(),
                    conflict,
                };
                if let Some(checked) = cert::check(lowered, &proof, control) {
                    return Some(checked);
                }
            }
        }
    }
    None
}

pub(super) fn refute(lowered: &Lowered, control: &CheckControl) -> Option<cert::Checked> {
    let local = control.within_work(WORK);
    let result = discover(lowered, &local);
    control.propagate_stop(&local).ok()?;
    result
}

#[cfg(test)]
#[path = "morphism_tests.rs"]
mod tests;
