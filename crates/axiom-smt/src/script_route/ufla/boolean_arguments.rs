use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::model::{Model, Value};
use super::refine;
use super::term::{self, Script, Sort};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Token, TokenKind};

mod binding;
#[cfg(test)]
mod tests;

const MAX_DEPTH: usize = 256;
const MAX_NODES: usize = 1_000_000;

struct Work<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> Work<'a> {
    fn new(control: &'a CheckControl) -> Self {
        Self {
            control,
            remaining: MAX_NODES,
        }
    }

    fn visit(&mut self, depth: usize) -> Result<(), String> {
        if depth > MAX_DEPTH || self.remaining == 0 {
            return Err("Boolean argument binding work limit".into());
        }
        self.remaining -= 1;
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))
    }
}

fn reserved(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Reserved => Some(&token.text),
        _ => None,
    }
}

pub(super) fn theory_function(name: &str, real: bool) -> bool {
    matches!(
        name,
        "true"
            | "false"
            | "not"
            | "and"
            | "or"
            | "xor"
            | "=>"
            | "="
            | "distinct"
            | "ite"
            | "+"
            | "-"
            | "*"
            | "<"
            | "<="
            | ">"
            | ">="
    ) || if real {
        name == "/"
    } else {
        matches!(name, "div" | "mod" | "abs")
    }
}

fn parts(form: &SExpr) -> Result<&[SExpr], String> {
    term::list(form).ok_or_else(|| "Boolean argument source shape".into())
}

fn located(form: &SExpr, kind: SExprKind) -> SExpr {
    SExpr {
        span: form.span.clone(),
        kind,
    }
}

fn token(form: &SExpr, kind: TokenKind, text: &str) -> SExpr {
    located(
        form,
        SExprKind::Atom(Token {
            kind,
            text: text.into(),
            span: form.span.clone(),
        }),
    )
}

fn number(form: &SExpr, real: bool, one: bool) -> SExpr {
    let text = match (real, one) {
        (false, false) => "0",
        (false, true) => "1",
        (true, false) => "0.0",
        (true, true) => "1.0",
    };
    token(
        form,
        if real {
            TokenKind::Decimal
        } else {
            TokenKind::Numeral
        },
        text,
    )
}

pub(super) fn needed(script: &Script) -> bool {
    script
        .functions
        .values()
        .any(|signature| signature.arguments.contains(&Sort::Bool))
}

fn lower_term(
    form: &SExpr,
    script: &Script,
    names: &HashMap<String, String>,
    real: bool,
    bound: &HashSet<String>,
    work: &mut Work<'_>,
    depth: usize,
) -> Result<SExpr, String> {
    work.visit(depth)?;
    let SExprKind::List(items) = &form.kind else {
        return Ok(form.clone());
    };
    let head = items.first().ok_or("empty Boolean argument term")?;
    if reserved(head) == Some("let") {
        let [_, bindings, body] = items.as_slice() else {
            return Err("malformed let".into());
        };
        let SExprKind::List(bindings) = &bindings.kind else {
            return Err("malformed let bindings".into());
        };
        let mut scope = bound.clone();
        let mut lowered = Vec::new();
        for binding in bindings {
            let [name, value] = parts(binding)? else {
                return Err("malformed let binding".into());
            };
            scope.insert(term::atom(name).ok_or("let without a name")?.to_owned());
            lowered.push(located(
                binding,
                SExprKind::List(vec![
                    name.clone(),
                    lower_term(value, script, names, real, bound, work, depth + 1)?,
                ]),
            ));
        }
        return Ok(located(
            form,
            SExprKind::List(vec![
                head.clone(),
                located(&items[1], SExprKind::List(lowered)),
                lower_term(body, script, names, real, &scope, work, depth + 1)?,
            ]),
        ));
    }
    if reserved(head) == Some("!") {
        let mut result = items.clone();
        result[1] = lower_term(
            items.get(1).ok_or("annotation without a term")?,
            script,
            names,
            real,
            bound,
            work,
            depth + 1,
        )?;
        return Ok(located(form, SExprKind::List(result)));
    }
    if reserved(head).is_some_and(|head| matches!(head, "forall" | "exists" | "match" | "par")) {
        return Err("unsupported Boolean argument binding form".into());
    }
    let signature = term::atom(head).and_then(|name| script.functions.get(name));
    if signature.is_some() && term::atom(head).is_some_and(|name| bound.contains(name)) {
        return Err("shadowed function application".into());
    }
    if signature.is_some_and(|signature| signature.arguments.len() != items.len() - 1) {
        return Err("Boolean argument application arity".into());
    }
    let lowered_head = term::atom(head)
        .and_then(|name| names.get(name))
        .map_or_else(
            || head.clone(),
            |name| token(head, TokenKind::QuotedSymbol, name),
        );
    let mut result = vec![lowered_head];
    for (position, argument) in items[1..].iter().enumerate() {
        let argument = lower_term(argument, script, names, real, bound, work, depth + 1)?;
        if signature.is_some_and(|signature| signature.arguments[position] == Sort::Bool) {
            if bound.contains("ite") {
                return Err("a bound ite prevents Boolean argument encoding".into());
            }
            let head = token(&argument, TokenKind::SimpleSymbol, "ite");
            let one = number(&argument, real, true);
            let zero = number(&argument, real, false);
            result.push(SExpr {
                span: argument.span.clone(),
                kind: SExprKind::List(vec![head, argument, one, zero]),
            });
        } else {
            result.push(argument);
        }
    }
    Ok(located(form, SExprKind::List(result)))
}

fn lower(
    commands: &[&SExpr],
    script: &Script,
    real: bool,
    control: &CheckControl,
) -> Result<(Vec<SExpr>, HashMap<String, String>), String> {
    let mut work = Work::new(control);
    let mut occupied = HashSet::new();
    let mut pending = commands.to_vec();
    while let Some(form) = pending.pop() {
        work.visit(0)?;
        match &form.kind {
            SExprKind::Atom(token) => {
                occupied.insert(token.text.clone());
            }
            SExprKind::List(items) => pending.extend(items),
        }
    }
    let mut names = HashMap::new();
    let mut next = 0usize;
    for name in &script.function_order {
        if script.functions[name].arguments.contains(&Sort::Bool) {
            loop {
                work.visit(0)?;
                let fresh = format!("@bool!{next}");
                next += 1;
                if occupied.insert(fresh.clone()) {
                    names.insert(name.clone(), fresh);
                    break;
                }
            }
        }
    }
    let mut result = Vec::new();
    for command in commands {
        work.visit(0)?;
        let items = parts(command)?;
        let mut lowered = items.to_vec();
        if matches!(
            reserved(&items[0]),
            Some("declare-fun" | "declare-const" | "define-fun")
        ) && items
            .get(1)
            .and_then(term::atom)
            .is_some_and(|name| theory_function(name, real))
        {
            return Err("a declaration shadows a theory function".into());
        }
        match reserved(&items[0]) {
            Some("declare-fun") => {
                let [_, name, arguments, _] = items else {
                    return Err("malformed declaration".into());
                };
                if let Some(signature) =
                    term::atom(name).and_then(|name| script.functions.get(name))
                {
                    if let Some(name) = term::atom(name).and_then(|name| names.get(name)) {
                        lowered[1] = token(&items[1], TokenKind::QuotedSymbol, name);
                    }
                    let SExprKind::List(arguments) = &arguments.kind else {
                        return Err("malformed arguments".into());
                    };
                    if arguments.len() != signature.arguments.len() {
                        return Err("declaration arity".into());
                    }
                    lowered[2] = located(
                        &items[2],
                        SExprKind::List(
                            arguments
                                .iter()
                                .zip(&signature.arguments)
                                .map(|(source, sort)| {
                                    if *sort == Sort::Bool {
                                        token(
                                            source,
                                            TokenKind::SimpleSymbol,
                                            if real { "Real" } else { "Int" },
                                        )
                                    } else {
                                        source.clone()
                                    }
                                })
                                .collect(),
                        ),
                    );
                }
            }
            Some("define-fun") => {
                let [_, _, parameters, _, body] = items else {
                    return Err("malformed definition".into());
                };
                let SExprKind::List(parameters) = &parameters.kind else {
                    return Err("malformed parameters".into());
                };
                let bound = parameters
                    .iter()
                    .map(|parameter| {
                        Ok(term::atom(&parts(parameter)?[0])
                            .ok_or("parameter name")?
                            .to_owned())
                    })
                    .collect::<Result<HashSet<_>, String>>()?;
                lowered[4] = lower_term(body, script, &names, real, &bound, &mut work, 0)?;
            }
            Some("assert") => {
                let [_, body] = items else {
                    return Err("malformed assertion".into());
                };
                lowered[1] = lower_term(body, script, &names, real, &HashSet::new(), &mut work, 0)?;
            }
            _ => {}
        }
        result.push(located(command, SExprKind::List(lowered)));
    }
    Ok((result, names))
}

fn decode(
    original: &Script,
    names: &HashMap<String, String>,
    mut model: Model,
    control: &CheckControl,
) -> Result<Model, String> {
    let mut work = Work::new(control);
    for (name, signature) in &original.functions {
        work.visit(0)?;
        let Some(encoded) = names.get(name) else {
            continue;
        };
        let mut table = model
            .functions
            .remove(encoded)
            .ok_or("encoded function missing")?;
        let mut rows = Vec::new();
        for (mut arguments, result) in std::mem::take(&mut table.rows) {
            work.visit(0)?;
            if arguments.len() != signature.arguments.len() {
                return Err("encoded model arity".into());
            }
            let mut accessible = true;
            for (argument, sort) in arguments.iter_mut().zip(&signature.arguments) {
                work.visit(0)?;
                if *sort == Sort::Bool {
                    let Value::Number(number) = argument else {
                        return Err("encoded Boolean argument is not numeric".into());
                    };
                    if *number == 0 {
                        *argument = Value::Bool(false);
                    } else if *number == 1 {
                        *argument = Value::Bool(true);
                    } else {
                        accessible = false;
                    }
                }
            }
            if accessible {
                rows.push((arguments, result));
            }
        }
        table.rows = rows;
        model.functions.insert(name.clone(), table);
    }
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    Ok(model)
}

pub(super) fn solve(
    commands: &[&SExpr],
    original: &Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Result<refine::Outcome, String> {
    let (lowered, names) = lower(commands, original, real, control)?;
    binding::admit(commands, &lowered, real, control)?;
    let mut script = term::ReadCache::new(real).read(std::slice::from_ref(&lowered))?;
    #[cfg(test)]
    super::binding::tamper::apply(&mut script);
    let outcome = refine::solve(&mut script, real, nonlinear, required, control);
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    match outcome {
        refine::Outcome::Sat(model) => Ok(refine::Outcome::Sat(decode(
            original, &names, model, control,
        )?)),
        refine::Outcome::Unsat(level) => {
            super::binding::bind(&lowered.iter().collect::<Vec<_>>(), &script, real, control)
                .map_err(|reason| format!("encoded source binding: {reason}"))?;
            Ok(refine::Outcome::Unsat(level))
        }
        other => Ok(other),
    }
}
