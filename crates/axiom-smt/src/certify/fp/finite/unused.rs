use std::collections::{HashMap, HashSet};

use super::super::{atom, items, numeral, symbol};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind};

fn parameters(expr: &SExpr, sorted: bool, control: &CheckControl) -> Result<(), String> {
    let mut names = HashSet::new();
    for parameter in items(expr)? {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let name = if sorted {
            let pair = items(parameter)?;
            if pair.len() != 2 {
                return Err("unused FP parameter".into());
            }
            symbol(&pair[0])?
        } else {
            symbol(parameter)?
        };
        if !names.insert(name) {
            return Err("duplicate unused FP parameter".into());
        }
    }
    Ok(())
}

fn constructors<'a>(
    body: &'a SExpr,
    names: &mut Vec<&'a str>,
    control: &CheckControl,
) -> Result<(), String> {
    let body = items(body)?;
    let body = if body.first().and_then(atom) == Some("par") {
        if body.len() != 3 {
            return Err("unused FP datatype parameters".into());
        }
        parameters(&body[1], false, control)?;
        items(&body[2])?
    } else {
        body
    };
    if body.is_empty() {
        return Err("empty unused FP datatype".into());
    }
    for constructor in body {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let constructor = items(constructor)?;
        names.push(symbol(constructor.first().ok_or("unused FP constructor")?)?);
        for selector in &constructor[1..] {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let pair = items(selector)?;
            if pair.len() != 2 {
                return Err("unused FP selector".into());
            }
            names.push(symbol(&pair[0])?);
        }
    }
    Ok(())
}

fn declared_names<'a>(
    command: &'a SExpr,
    control: &CheckControl,
) -> Result<Option<Vec<&'a str>>, String> {
    let xs = items(command)?;
    let head = xs.first().and_then(atom).ok_or("unused FP command")?;
    let mut names = Vec::new();
    match (head, xs.len()) {
        ("declare-const", 3) => names.push(symbol(&xs[1])?),
        ("declare-fun", 4) => {
            items(&xs[2])?;
            names.push(symbol(&xs[1])?);
        }
        ("define-fun", 5) => {
            parameters(&xs[2], true, control)?;
            names.push(symbol(&xs[1])?);
        }
        ("define-sort", 4) => {
            parameters(&xs[2], false, control)?;
            names.push(symbol(&xs[1])?);
        }
        ("declare-sort", 3) => {
            numeral(&xs[2])?;
            names.push(symbol(&xs[1])?);
        }
        ("declare-datatype", 3) => {
            names.push(symbol(&xs[1])?);
            constructors(&xs[2], &mut names, control)?;
        }
        ("declare-datatypes", 3) => {
            let sorts = items(&xs[1])?;
            let bodies = items(&xs[2])?;
            if sorts.len() != bodies.len() || sorts.is_empty() {
                return Err("unused FP datatype sorts".into());
            }
            for (sort, body) in sorts.iter().zip(bodies) {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                let pair = items(sort)?;
                if pair.len() != 2 {
                    return Err("unused FP datatype sort".into());
                }
                names.push(symbol(&pair[0])?);
                numeral(&pair[1])?;
                constructors(body, &mut names, control)?;
            }
        }
        (
            "declare-const" | "declare-fun" | "define-fun" | "define-sort" | "declare-sort"
            | "declare-datatype" | "declare-datatypes",
            _,
        ) => {
            return Err("invalid unused FP declaration".into());
        }
        _ => return Ok(None),
    }
    Ok(Some(names))
}

/// Keep every assertion and its conservative declaration dependencies. This
/// restriction is only suitable for refutation; it cannot authorize a model.
pub(crate) fn refutation_commands<'a>(
    commands: &[&'a SExpr],
    control: &CheckControl,
) -> Result<Option<Vec<&'a SExpr>>, String> {
    let control = control.within_work(super::MAX_ANALYSIS_WORK);
    let mut owners: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut pending = Vec::new();
    let mut queued = vec![false; commands.len()];
    for (index, command) in commands.iter().enumerate() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if let Some(names) = declared_names(command, &control)? {
            for name in names {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                owners.entry(name).or_default().push(index);
            }
        } else {
            queued[index] = true;
            pending.push(index);
        }
    }
    let mut kept = vec![false; commands.len()];
    while let Some(index) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if std::mem::replace(&mut kept[index], true) {
            continue;
        }
        let mut expressions = vec![commands[index]];
        while let Some(expr) = expressions.pop() {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if let Some(name) = atom(expr) {
                // Include heads, sorts and local binders too: extra dependencies
                // only reduce pruning, including when spellings are shadowed.
                if let Some(indices) = owners.get(name) {
                    for &owner in indices {
                        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                        if !std::mem::replace(&mut queued[owner], true) {
                            pending.push(owner);
                        }
                    }
                }
            } else if let SExprKind::List(xs) = &expr.kind {
                expressions.extend(xs);
            }
        }
    }
    let mut result = Vec::new();
    for (command, keep) in commands.iter().zip(kept) {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if keep {
            result.push(*command);
        }
    }
    Ok((result.len() != commands.len()).then_some(result))
}

pub(crate) fn refute(commands: &[&SExpr], control: &CheckControl) -> Result<bool, String> {
    let Some(needed) = refutation_commands(commands, control)? else {
        return Ok(false);
    };
    if super::has_fp(&needed, control)? {
        // Keep the FP admission guard while trying inexpensive bounds before
        // exact circuits. A checked model of the smaller signature is ignored.
        return Ok(matches!(
            super::abstraction::check_complete(&needed, control)?,
            Some(super::Outcome::Unsat)
        ));
    }
    super::abstraction::refute_exact(&needed, control)
}
