use std::collections::{HashMap, HashSet};

use super::{items, symbol, Store};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};

fn syntax(expression: &SExpr, text: &str) -> bool {
    matches!(&expression.kind, SExprKind::Atom(token)
        if matches!(token.kind, TokenKind::SimpleSymbol | TokenKind::Reserved)
            && token.text == text)
}

fn identical(
    left: &SExpr,
    right: &SExpr,
    work: &mut Store,
    control: &CheckControl,
) -> Result<bool, String> {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        work.poll(control)?;
        if left.span != right.span {
            return Ok(false);
        }
        match (&left.kind, &right.kind) {
            (SExprKind::Atom(left), SExprKind::Atom(right)) if left == right => {}
            (SExprKind::List(left), SExprKind::List(right)) if left.len() == right.len() => {
                pending.extend(left.iter().zip(right));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[derive(Default)]
struct References<'a> {
    free: HashSet<&'a str>,
    labels: HashSet<&'a str>,
}

// Read lexical bindings independently of the ground-command producer.
fn references<'a>(
    expression: &'a SExpr,
    parameters: Vec<&'a str>,
    allow_empty_lists: bool,
    work: &mut Store,
    control: &CheckControl,
) -> Result<References<'a>, String> {
    enum Task<'a> {
        Read(&'a SExpr),
        Bind(Vec<&'a str>),
        Leave(Vec<&'a str>),
    }
    let mut result = References::default();
    let mut bound: HashMap<&str, usize> = HashMap::new();
    let mut pending = vec![Task::Read(expression), Task::Bind(parameters)];
    while let Some(task) = pending.pop() {
        work.poll(control)?;
        match task {
            Task::Bind(names) => {
                for name in names {
                    *bound.entry(name).or_default() += 1;
                }
            }
            Task::Leave(names) => {
                for name in names {
                    let count = bound
                        .get_mut(name)
                        .ok_or("source binding lost lexical scope")?;
                    *count -= 1;
                }
            }
            Task::Read(expression) => match &expression.kind {
                SExprKind::Atom(token) => {
                    if matches!(
                        token.kind,
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ) && bound.get(token.text.as_str()).copied().unwrap_or(0) == 0
                    {
                        result.free.insert(&token.text);
                    }
                }
                SExprKind::List(parts) => {
                    let Some(head) = parts.first() else {
                        if allow_empty_lists {
                            continue;
                        }
                        return Err("source binding empty term".into());
                    };
                    if syntax(head, "let") || syntax(head, "forall") || syntax(head, "exists") {
                        if parts.len() != 3 {
                            return Err("source binding malformed binder".into());
                        }
                        let mut names = Vec::new();
                        let mut values = Vec::new();
                        for binding in items(&parts[1])? {
                            let pair = items(binding)?;
                            if pair.len() != 2 {
                                return Err("source binding malformed binding".into());
                            }
                            let name = symbol(&pair[0])?;
                            if names.contains(&name) {
                                return Err("source binding duplicate bound name".into());
                            }
                            names.push(name);
                            if syntax(head, "let") {
                                values.push(&pair[1]);
                            }
                        }
                        pending.push(Task::Leave(names.clone()));
                        pending.push(Task::Read(&parts[2]));
                        pending.push(Task::Bind(names));
                        pending.extend(values.into_iter().map(Task::Read));
                    } else if syntax(head, "!") {
                        if parts.len() < 3 {
                            return Err("source binding malformed annotation".into());
                        }
                        let mut position = 2;
                        while position < parts.len() {
                            let SExprKind::Atom(key) = &parts[position].kind else {
                                return Err("source binding malformed attribute".into());
                            };
                            if key.kind != TokenKind::Keyword {
                                return Err("source binding expected attribute keyword".into());
                            }
                            position += 1;
                            if key.text == ":named" {
                                let name = symbol(parts.get(position).ok_or("source binding missing label")?)?;
                                if !result.labels.insert(name) {
                                    return Err("source binding duplicate label".into());
                                }
                                position += 1;
                            } else if parts.get(position).is_some_and(|value| !matches!(&value.kind, SExprKind::Atom(token) if token.kind == TokenKind::Keyword)) {
                                position += 1;
                            }
                        }
                        pending.push(Task::Read(&parts[1]));
                    } else {
                        pending.extend(parts.iter().map(Task::Read));
                    }
                }
            },
        }
    }
    Ok(result)
}

/// Returns original occurrences after independently proving each omission harmless.
pub(in super::super) fn verify<'a>(
    original: &'a [Vec<SExpr>],
    projected: &[Vec<SExpr>],
    global_names: &HashSet<usize>,
    control: &CheckControl,
) -> Result<Vec<&'a SExpr>, String> {
    if original.len() != projected.len()
        || global_names
            .iter()
            .any(|&index| original.first().is_none_or(|level| index >= level.len()))
    {
        return Err("source binding projection levels".into());
    }
    let mut work = Store::default();
    let commands: Vec<_> = original.iter().flatten().collect();
    let mut retained = vec![false; commands.len()];
    let mut offset = 0;
    for (source, candidate) in original.iter().zip(projected) {
        let mut next = candidate.iter().peekable();
        for (index, command) in source.iter().enumerate() {
            if let Some(projected) = next.peek() {
                if identical(command, projected, &mut work, control)? {
                    retained[offset + index] = true;
                    next.next();
                }
            }
        }
        if next.next().is_some() {
            return Err("source binding changed projected command".into());
        }
        offset += source.len();
    }
    let mut owners = HashMap::new();
    let mut declared = HashSet::new();
    let mut references_by_command = Vec::new();
    let mut removable = vec![false; commands.len()];
    for (index, command) in commands.iter().enumerate() {
        work.poll(control)?;
        let parts = items(command)?;
        let head = parts.first().ok_or("source binding empty command")?;
        let references;
        if syntax(head, "define-fun") {
            if parts.len() != 5 {
                return Err("source binding malformed definition".into());
            }
            let name = symbol(&parts[1])?;
            if owners.insert(name, index).is_some() || !declared.insert(name) {
                return Err("source binding ambiguous definition".into());
            }
            let mut parameters = Vec::new();
            for parameter in items(&parts[2])? {
                let pair = items(parameter)?;
                if pair.len() != 2 {
                    return Err("source binding malformed parameter".into());
                }
                let name = symbol(&pair[0])?;
                if parameters.contains(&name) {
                    return Err("source binding duplicate parameter".into());
                }
                parameters.push(name);
            }
            references = self::references(&parts[4], parameters, false, &mut work, control)?;
            removable[index] = true;
        } else if syntax(head, "assert") {
            if parts.len() != 2 {
                return Err("source binding malformed assertion".into());
            }
            references = self::references(&parts[1], Vec::new(), false, &mut work, control)?;
        } else if syntax(head, "declare-const") || syntax(head, "declare-fun") {
            references = self::references(command, Vec::new(), true, &mut work, control)?;
            let name = symbol(
                parts
                    .get(1)
                    .ok_or("source binding missing declaration name")?,
            )?;
            if owners.insert(name, index).is_some() || !declared.insert(name) {
                return Err("source binding ambiguous declaration".into());
            }
            let builtin_sort =
                |sort: &SExpr| syntax(sort, "Bool") || syntax(sort, "Int") || syntax(sort, "Real");
            if syntax(head, "declare-fun") && parts.len() == 4 {
                let arguments = items(&parts[2])?;
                removable[index] = arguments.iter().all(builtin_sort)
                    && arguments.iter().any(|sort| syntax(sort, "Bool"))
                    && builtin_sort(&parts[3]);
            }
        } else {
            references = self::references(command, Vec::new(), true, &mut work, control)?;
        }
        for &name in &references.labels {
            if owners.insert(name, index).is_some() || declared.contains(name) {
                return Err("source binding ambiguous label owner".into());
            }
        }
        if global_names.contains(&index) {
            let body = parts.get(1).and_then(|body| items(body).ok());
            let tautology = body.is_some_and(|body| body.len() == 3 && syntax(&body[0], "or") && matches!(&body[1].kind, SExprKind::Atom(token) if token.kind == TokenKind::SimpleSymbol && token.text == "true"));
            if !syntax(head, "assert") || !tautology || references.labels.is_empty() {
                return Err("source binding nonliteral global carrier".into());
            }
            removable[index] = true;
        }
        references_by_command.push(references);
    }
    // The translator resolves global names before Boolean literals.
    if !global_names.is_empty() && (declared.contains("true") || owners.contains_key("true")) {
        return Err("source binding shadowed global carrier literal".into());
    }
    let mut needed = vec![false; commands.len()];
    let mut pending: Vec<_> = retained
        .iter()
        .enumerate()
        .filter_map(|(index, &keep)| keep.then_some(index))
        .collect();
    while let Some(index) = pending.pop() {
        work.poll(control)?;
        if needed[index] {
            continue;
        }
        needed[index] = true;
        for name in &references_by_command[index].free {
            if let Some(&owner) = owners.get(name) {
                pending.push(owner);
            }
        }
    }
    let mut source = Vec::new();
    for (index, &command) in commands.iter().enumerate() {
        if retained[index] {
            source.push(command);
        } else if !removable[index] || needed[index] {
            return Err("source binding removed live command".into());
        }
    }
    Ok(source)
}

#[cfg(test)]
pub(in super::super) mod tamper {
    use crate::reader::SExpr;
    use std::cell::Cell;

    type Edit = fn(&mut [Vec<SExpr>]);
    thread_local! {
        static EDIT: Cell<Option<Edit>> = const { Cell::new(None) };
    }

    pub(in super::super::super) fn set(edit: Option<Edit>) {
        EDIT.with(|cell| cell.set(edit));
    }

    pub(in super::super::super) fn apply(levels: &mut [Vec<SExpr>]) {
        EDIT.with(|cell| {
            if let Some(edit) = cell.get() {
                edit(levels);
            }
        });
    }
}

#[cfg(test)]
#[path = "projection_tests.rs"]
mod tests;
