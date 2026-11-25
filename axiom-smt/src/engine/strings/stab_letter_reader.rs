//! Reads a guarded letter-replacement chain without forgetting its original assertions.
//! A pinned final image and one source substring constraint define an exact inverse language.

use super::form::Form;
use super::script::Lowered;
use super::stab_letter::{LetterSystem, Step};
use super::stab_letter_cert::LetterRewrite;
use crate::engine::hash::{FxHashMap, FxHashSet};

/// Resolves a declared String variable, refusing every compound or undeclared operand.
fn variable(form: &Form, names: &FxHashMap<&str, usize>) -> Result<usize, String> {
    let name = form.sym_text().ok_or("a compound replacement variable")?;
    names
        .get(name)
        .copied()
        .ok_or_else(|| format!("undeclared variable {name}"))
}

/// Flattens conjunctions while retaining every expanded atom for witness validation.
fn atoms(form: Form, out: &mut Vec<Form>, depth: u32) -> Result<(), String> {
    if depth > 2048 {
        return Err("a replacement conjunction past the depth bound".into());
    }
    match form {
        Form::List(items) if items.first().and_then(Form::atom_text) == Some("and") => {
            if items.len() < 2 {
                return Err("a conjunction without arguments".into());
            }
            for arg in items.into_iter().skip(1) {
                atoms(arg, out, depth + 1)?;
            }
        }
        other => out.push(other),
    }
    Ok(())
}

/// Reads only a single-use chain with literal character substitutions, a pinned endpoint,
/// and one positive source containment. Extra relations remain refused, never discarded.
/// Over a whole script text it also keeps the reader's command order: one
/// query, no declaration after an assertion or the query, no assertion
/// after the query, no model request before it, nothing after `exit`.
#[cfg(test)]
pub(super) fn read(text: &str) -> Result<LetterSystem, String> {
    let forms = super::script::read_forms(text).map_err(|e| format!("{e:?}"))?;
    let (mut asserting, mut queried, mut exited) = (false, false, false);
    for expr in &forms {
        let form = super::script::to_form(expr, text).map_err(|e| format!("{e:?}"))?;
        if exited {
            return Err("a command after replacement script termination".into());
        }
        match form.head() {
            Some("declare-const" | "declare-fun") if asserting || queried => {
                return Err("a replacement declaration after an assertion or query".into());
            }
            Some("declare-const" | "declare-fun") => {}
            Some("assert") if queried => {
                return Err("a replacement assertion after the query".into());
            }
            Some("assert") => asserting = true,
            Some("check-sat") if queried => return Err("multiple replacement queries".into()),
            Some("check-sat") => queried = true,
            Some("get-model" | "get-value") if !queried => {
                return Err("a replacement model request before the query".into());
            }
            Some("get-model" | "get-value") => {}
            Some("exit") => exited = true,
            Some("set-logic" | "set-info" | "set-option") => {}
            _ => return Err("an unsupported replacement script command".into()),
        }
    }
    letters_of(&super::stab_reader::lowered_text(text)?)
}

/// The letter system of a lowered script.
pub(super) fn letters_of(lowered: &Lowered) -> Result<LetterSystem, String> {
    let mut names = Vec::new();
    for declaration in &lowered.declarations {
        if declaration.sort.sym_text() != Some("String") {
            return Err("a replacement declaration outside String".into());
        }
        names.push(declaration.name.clone());
    }
    let mut assertions = Vec::new();
    for assertion in &lowered.assertions {
        atoms(assertion.clone(), &mut assertions, 0)?;
    }
    u32::try_from(names.len()).map_err(|_| "too many replacement variables")?;
    let index: FxHashMap<&str, usize> = names
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    u32::try_from(assertions.len()).map_err(|_| "too many replacement assertions")?;
    let mut steps = Vec::new();
    let mut outputs = FxHashMap::default();
    let mut pins = Vec::new();
    let mut pinned = FxHashMap::default();
    let mut containment = None;
    for (position, atom) in (0u32..).zip(&assertions) {
        let args = atom.args().ok_or("an unsupported replacement atom")?;
        if atom.head() == Some("str.contains") && args.len() == 2 {
            if containment.is_some() {
                return Err("multiple replacement containment constraints".into());
            }
            containment = Some((variable(&args[0], &index)?, args[1].clone(), position));
            continue;
        }
        if atom.head() != Some("=") || args.len() != 2 {
            return Err("an unsupported replacement assertion".into());
        }
        let (left, right) = if args[0].sym_text().is_some() {
            (&args[0], &args[1])
        } else {
            (&args[1], &args[0])
        };
        let output = variable(left, &index)?;
        if let Some(word) = right.str_chars() {
            if pinned.insert(output, position).is_some() {
                return Err("multiple pins on a replacement variable".into());
            }
            pins.push((output, word.to_vec()));
            continue;
        }
        let rargs = right.args().ok_or("a non-replacement equation")?;
        if right.head() != Some("str.replace_all") || rargs.len() != 3 {
            return Err("a non-replacement equation".into());
        }
        let input = variable(&rargs[0], &index)?;
        let from = rargs[1]
            .str_chars()
            .ok_or("a non-literal replacement pattern")?;
        let to = rargs[2]
            .str_chars()
            .ok_or("a non-literal replacement word")?;
        if from.len() != 1 || to.len() != 1 {
            return Err("a replacement outside character-to-character maps".into());
        }
        if outputs.insert(output, position).is_some() {
            return Err("multiple definitions of a replacement output".into());
        }
        steps.push(Step {
            input,
            output,
            from: from[0],
            to: to[0],
        });
    }
    let (source, needle_form, containment) =
        containment.ok_or("no replacement containment constraint")?;
    if steps.is_empty() {
        return Err("no replacement chain".into());
    }
    let needle_var = if needle_form.str_chars().is_some() {
        None
    } else {
        Some(variable(&needle_form, &index)?)
    };
    let needle = match needle_form.str_chars() {
        Some(word) => word.to_vec(),
        None => pins
            .iter()
            .find(|(v, _)| Some(*v) == needle_var)
            .map(|(_, w)| w.clone())
            .ok_or("an unpinned replacement needle")?,
    };
    let mut by_input: FxHashMap<usize, Vec<Step>> = FxHashMap::default();
    for step in &steps {
        by_input.entry(step.input).or_default().push(*step);
    }
    let mut chain = Vec::new();
    let mut visited = FxHashSet::default();
    visited.insert(source);
    let mut current = source;
    while let Some(next) = by_input.get(&current) {
        let [step] = next[..] else {
            return Err("a fork in the replacement chain".into());
        };
        if !visited.insert(step.output) {
            return Err("a cycle in the replacement chain".into());
        }
        current = step.output;
        chain.push(step);
    }
    if chain.len() != steps.len() {
        return Err("a disconnected replacement chain".into());
    }
    if needle_var.is_some_and(|v| visited.contains(&v)) {
        return Err("a replacement needle shared with the chain".into());
    }
    if pins
        .iter()
        .any(|(v, _)| *v != current && Some(*v) != needle_var)
    {
        return Err("an additional pin on the replacement chain".into());
    }
    let target = pins
        .iter()
        .find(|(v, _)| *v == current)
        .map(|(_, w)| w.clone())
        .ok_or("an unpinned replacement endpoint")?;
    let rewrite = LetterRewrite {
        source: u32::try_from(source).map_err(|_| "too many replacement variables")?,
        chain: chain
            .iter()
            .map(|step| outputs.get(&step.output).copied())
            .collect::<Option<_>>()
            .ok_or("a replacement step without its atom")?,
        pin: pinned
            .get(&current)
            .copied()
            .ok_or("an unpinned replacement endpoint")?,
        containment,
        needle_pin: needle_var.and_then(|v| pinned.get(&v).copied()),
    };
    Ok(LetterSystem {
        names,
        declarations: lowered.declarations.clone(),
        assertions,
        source,
        chain,
        target,
        needle,
        pins,
        rewrite,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conjunction_depth_is_bounded_before_recursing() {
        assert!(atoms(Form::Sym("true".into()), &mut Vec::new(), 2049).is_err());
    }

    #[test]
    fn flattening_moves_leaf_payloads_in_source_order() {
        let leaves: Vec<Form> = ["first", "second", "third"]
            .into_iter()
            .map(|name| Form::Sym(name.into()))
            .collect();
        let payloads: Vec<_> = leaves
            .iter()
            .map(|leaf| leaf.sym_text().unwrap().as_ptr())
            .collect();
        let mut form = Form::List(
            std::iter::once(Form::Sym("and".into()))
                .chain(leaves)
                .collect(),
        );
        for _ in 0..128 {
            form = Form::List(vec![Form::Sym("and".into()), form]);
        }
        let mut flattened = Vec::new();
        atoms(form, &mut flattened, 0).unwrap();
        assert_eq!(
            flattened
                .iter()
                .map(|leaf| leaf.sym_text().unwrap())
                .collect::<Vec<_>>(),
            ["first", "second", "third"]
        );
        assert_eq!(
            flattened
                .iter()
                .map(|leaf| leaf.sym_text().unwrap().as_ptr())
                .collect::<Vec<_>>(),
            payloads
        );
    }

    #[test]
    fn flattening_preserves_empty_and_depth_refusals() {
        let mut flattened = Vec::new();
        assert_eq!(
            atoms(
                Form::List(vec![
                    Form::Sym("and".into()),
                    Form::Sym("first".into()),
                    Form::List(vec![Form::Sym("and".into())]),
                    Form::Sym("last".into()),
                ]),
                &mut flattened,
                0,
            ),
            Err("a conjunction without arguments".into())
        );
        assert_eq!(flattened, [Form::Sym("first".into())]);
        assert_eq!(
            atoms(Form::Sym("last".into()), &mut flattened, 2048),
            Ok(())
        );
        assert_eq!(
            atoms(
                Form::List(vec![Form::Sym("and".into()), Form::Sym("past".into())]),
                &mut flattened,
                2048,
            ),
            Err("a replacement conjunction past the depth bound".into())
        );
        assert_eq!(
            flattened,
            [Form::Sym("first".into()), Form::Sym("last".into())]
        );
    }
}
