use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::model::Value;
use super::term::{atom, list, reserved};
use super::{judge, CheckControl, Decision, Driver, PrintedModel, ScriptDriver};
use crate::reader::{FormReader, ReadOutcome, SExpr, SExprKind, Token, TokenKind};

pub(super) mod array_instances;
mod refutation;

struct Witnesses {
    position: usize,
    symbols: Vec<String>,
}

fn sequence(template: &SExpr, items: Vec<SExpr>) -> SExpr {
    SExpr {
        kind: SExprKind::List(items),
        span: template.span.clone(),
    }
}

fn token(template: &SExpr, kind: TokenKind, text: &str) -> SExpr {
    SExpr {
        kind: SExprKind::Atom(Token {
            kind,
            text: text.into(),
            span: template.span.clone(),
        }),
        span: template.span.clone(),
    }
}

fn application(template: &SExpr, head: &str, arguments: Vec<SExpr>) -> SExpr {
    let kind = if matches!(head, "not" | "select" | "or" | "and" | "distinct") {
        TokenKind::SimpleSymbol
    } else {
        TokenKind::Reserved
    };
    let mut items = vec![token(template, kind, head)];
    items.extend(arguments);
    sequence(template, items)
}

fn symbol(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(t)
            if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) =>
        {
            Some(&t.text)
        }
        _ => None,
    }
}

fn lower(source: &Driver, control: &CheckControl) -> Option<(Driver, Vec<Witnesses>)> {
    let mut used = HashSet::new();
    let mut pending: Vec<_> = source.levels.iter().flatten().collect();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match &form.kind {
            SExprKind::Atom(t) => {
                used.insert(t.text.clone());
            }
            SExprKind::List(items) => pending.extend(items),
        }
    }
    let mut driver = Driver::new(if source.real { "UFNRA" } else { "UFNIA" })?;
    #[cfg(feature = "certify")]
    {
        driver.equality_logic = None;
    }
    driver.levels = source.levels.clone();
    let mut declarations = Vec::new();
    let mut witnesses = Vec::new();
    let mut fresh = 0usize;
    for (position, command) in driver.levels.iter_mut().flatten().enumerate() {
        control.poll().ok()?;
        let Some([assert, assertion]) = list(command) else {
            continue;
        };
        if reserved(assert) != Some("assert") {
            continue;
        }
        let Some([not, quantified]) = list(assertion) else {
            continue;
        };
        if !matches!(&not.kind, SExprKind::Atom(t)
            if t.kind == TokenKind::SimpleSymbol && t.text == "not")
        {
            continue;
        }
        let Some([forall, bindings, body]) = list(quantified) else {
            continue;
        };
        if reserved(forall) != Some("forall") {
            continue;
        }
        let bindings = list(bindings)?;
        let mut names = HashSet::new();
        let mut values = Vec::new();
        let mut symbols = Vec::new();
        for binding in bindings {
            let [name, sort] = list(binding)? else {
                return None;
            };
            if !names.insert(symbol(name)?)
                || !matches!(&sort.kind, SExprKind::Atom(t)
                    if t.kind == TokenKind::SimpleSymbol
                        && matches!(t.text.as_str(), "Int" | "Real" | "Bool"))
            {
                return None;
            }
            let name_of_value = loop {
                let candidate = format!("ufla!w{fresh}");
                fresh = fresh.checked_add(1)?;
                if used.insert(candidate.clone()) {
                    break candidate;
                }
                control.poll().ok()?;
            };
            let value = token(name, TokenKind::SimpleSymbol, &name_of_value);
            declarations.push(application(
                binding,
                "declare-const",
                vec![value.clone(), sort.clone()],
            ));
            values.push(sequence(binding, vec![name.clone(), value]));
            symbols.push(name_of_value);
        }
        let bound = application(
            quantified,
            "let",
            vec![sequence(quantified, values), body.clone()],
        );
        let lowered = application(assertion, "not", vec![bound]);
        *command = application(command, "assert", vec![lowered]);
        witnesses.push(Witnesses { position, symbols });
    }
    if witnesses.is_empty() {
        return None;
    }
    driver.global_names = source
        .global_names
        .iter()
        .map(|position| position + declarations.len())
        .collect();
    declarations.append(&mut driver.levels[0]);
    driver.levels[0] = declarations;
    Some((driver, witnesses))
}

fn model(
    printed: &str,
    witnesses: &[Witnesses],
    control: &CheckControl,
) -> Option<(String, HashMap<String, SExpr>)> {
    let names: HashSet<_> = witnesses
        .iter()
        .flat_map(|w| w.symbols.iter().map(String::as_str))
        .collect();
    let mut reader = FormReader::new("witness model");
    reader.feed(printed.as_bytes()).ok()?;
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().ok()? else {
        return None;
    };
    let tree = form.to_sexpr();
    if !matches!(reader.next_form().ok()?, ReadOutcome::Eof) {
        return None;
    }
    let mut public = String::from("(");
    let mut values = HashMap::new();
    for definition in list(&tree)? {
        control.poll().ok()?;
        let [head, name, parameters, _, body] = list(definition)? else {
            return None;
        };
        if reserved(head) != Some("define-fun") {
            return None;
        }
        let name = symbol(name)?;
        if names.contains(name) {
            if !matches!(&parameters.kind, SExprKind::List(items) if items.is_empty())
                || values.insert(name.to_owned(), body.clone()).is_some()
            {
                return None;
            }
        } else {
            public.push('\n');
            public.push_str(printed.get(definition.span.start..definition.span.end)?);
        }
    }
    public.push_str("\n)");
    (values.len() == names.len()).then_some((public, values))
}

fn counterexample(command: &SExpr) -> Option<(&[SExpr], &SExpr)> {
    let [head, assertion] = list(command)? else {
        return None;
    };
    let [negation, quantified] = list(assertion)? else {
        return None;
    };
    let [quantifier, bindings, body] = list(quantified)? else {
        return None;
    };
    if reserved(head) != Some("assert")
        || !matches!(&negation.kind, SExprKind::Atom(t)
            if t.kind == TokenKind::SimpleSymbol && t.text == "not")
        || reserved(quantifier) != Some("forall")
    {
        return None;
    }
    Some((list(bindings)?, body))
}

fn checked(
    levels: &[Vec<SExpr>],
    witnesses: &[Witnesses],
    values: &HashMap<String, SExpr>,
    printed: &str,
    control: &CheckControl,
) -> Option<()> {
    let original: Vec<_> = levels.iter().flatten().collect();
    let mut positions = HashSet::new();
    for witness in witnesses {
        if !positions.insert(witness.position) {
            return None;
        }
    }
    let background: Vec<_> = original
        .iter()
        .enumerate()
        .filter(|(position, _)| !positions.contains(position))
        .map(|(_, &command)| command)
        .collect();
    let mut checked: Vec<_> = original.iter().map(|&command| command.clone()).collect();
    for witness in witnesses {
        control.poll().ok()?;
        let command = *original.get(witness.position)?;
        let (bindings, body) = counterexample(command)?;
        if bindings.len() != witness.symbols.len() {
            return None;
        }
        let terms = witness
            .symbols
            .iter()
            .map(|name| values.get(name).cloned())
            .collect::<Option<Vec<_>>>()?;
        let evaluated = judge::evaluate(&background, printed, &terms).ok()?;
        let mut names = HashSet::new();
        let mut concrete = Vec::new();
        for ((binding, term), value) in bindings.iter().zip(terms).zip(evaluated) {
            let [name, sort] = list(binding)? else {
                return None;
            };
            if !names.insert(symbol(name)?)
                || !matches!(&sort.kind, SExprKind::Atom(t)
                    if t.kind == TokenKind::SimpleSymbol)
                || !match (atom(sort), value) {
                    (Some("Int"), Value::Number(n)) => *n.denom() == 1,
                    (Some("Real"), Value::Number(_)) | (Some("Bool"), Value::Bool(_)) => true,
                    _ => false,
                }
            {
                return None;
            }
            concrete.push(sequence(binding, vec![name.clone(), term]));
        }
        let bound = application(
            command,
            "let",
            vec![sequence(command, concrete), body.clone()],
        );
        let assertion = application(command, "not", vec![bound]);
        checked[witness.position] = application(command, "assert", vec![assertion]);
    }
    let commands: Vec<_> = checked.iter().collect();
    judge::judge(&commands, printed).ok()
}

pub(super) fn candidate(
    source: &Driver,
    control: &Rc<CheckControl>,
) -> Option<Result<PrintedModel, super::UnsatEvidenceLevel>> {
    let (mut driver, witnesses) = lower(source, control)?;
    if !matches!(driver.check(control.clone()).ok()?, Decision::Sat) {
        return refutation::prove(source, &witnesses, control).map(Err);
    }
    let (printed, mut constants) = driver.model.take()?;
    let (printed, values) = model(&printed, &witnesses, control)?;
    checked(&source.levels, &witnesses, &values, &printed, control)?;
    constants.retain(|(name, _)| !values.contains_key(name));
    Some(Ok((printed, constants)))
}

#[cfg(test)]
mod tests;
