//! A model of the source extends to one of these ground commands. Only a
//! refutation transfers back. Never use a model of the weakened definitions.

use super::super::{term, UnsatEvidenceLevel};
use super::*;

fn simple(form: &SExpr, name: &str) -> bool {
    matches!(&form.kind, SExprKind::Atom(t) if t.kind == TokenKind::SimpleSymbol && t.text == name)
}

fn integers(bindings: &[SExpr]) -> Option<Vec<SExpr>> {
    let mut names = HashSet::new();
    bindings
        .iter()
        .map(|binding| {
            let [name, sort] = list(binding)? else {
                return None;
            };
            (names.insert(symbol(name)?) && simple(sort, "Int")).then(|| sort.clone())
        })
        .collect()
}

// Type-check even the bodies that will be forgotten. A dummy Int let has
// the same lexical scope, and negation requires a Boolean body. These
// expressions are only read for sorts, never asserted in the proof.
fn check_binders(definition: &mut SExpr, control: &CheckControl) -> Option<bool> {
    let mut pending = vec![definition];
    let mut found = false;
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        let SExprKind::List(items) = &mut form.kind else {
            continue;
        };
        if items.first().and_then(reserved) != Some("forall") {
            pending.extend(items);
            continue;
        }
        let [head, params, body] = items.as_mut_slice() else {
            return None;
        };
        let bindings = list(params)?;
        if bindings.is_empty() {
            return None;
        }
        integers(bindings)?;
        let mut values = Vec::new();
        for binding in bindings {
            let name = &list(binding)?[0];
            values.push(sequence(
                binding,
                vec![name.clone(), token(name, TokenKind::Numeral, "0")],
            ));
        }
        *head = token(head, TokenKind::Reserved, "let");
        *params = sequence(params, values);
        *body = application(body, "not", vec![body.clone()]);
        // Remaining nested quantifiers are refused by the ground reader.
        found = true;
    }
    Some(found)
}

fn ground(source: &[SExpr], witnesses: &[Witnesses], control: &CheckControl) -> Option<Vec<SExpr>> {
    let mut used = HashSet::new();
    let mut pending: Vec<_> = source.iter().collect();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match &form.kind {
            SExprKind::Atom(t) => {
                if t.kind == TokenKind::Keyword && t.text == ":named" {
                    return None;
                }
                used.insert(t.text.as_str());
            }
            SExprKind::List(items) => pending.extend(items),
        }
    }
    // Independently read the live assertions. Each negated universal has
    // its own tuple of witnesses, even for two identical binder lists.
    let mut result = Vec::new();
    let mut commands = source.to_vec();
    for witness in witnesses {
        control.poll().ok()?;
        let command = commands.get_mut(witness.position)?;
        let (bindings, body) = counterexample(command)?;
        if bindings.is_empty() || bindings.len() != witness.symbols.len() {
            return None;
        }
        let mut values = Vec::new();
        for ((binding, sort), fresh) in bindings
            .iter()
            .zip(integers(bindings)?)
            .zip(&witness.symbols)
        {
            if !used.insert(fresh) {
                return None;
            }
            let value = token(binding, TokenKind::SimpleSymbol, fresh);
            result.push(application(
                binding,
                "declare-const",
                vec![value.clone(), sort],
            ));
            values.push(sequence(binding, vec![list(binding)?[0].clone(), value]));
        }
        let bound = application(
            command,
            "let",
            vec![sequence(command, values), body.clone()],
        );
        *command = application(
            command,
            "assert",
            vec![application(command, "not", vec![bound])],
        );
    }
    let offset = result.len();
    result.extend(commands);
    let mut declarations = Vec::new();
    for (index, command) in result.iter_mut().enumerate().skip(offset) {
        control.poll().ok()?;
        let [head, rest @ ..] = list(command)? else {
            return None;
        };
        match reserved(head)? {
            "assert" => continue,
            "define-fun" | "declare-fun" | "declare-const" if symbol(rest.first()?)? != "not" => (),
            _ => return None,
        }
        if reserved(head) != Some("define-fun") || !check_binders(command, control)? {
            continue;
        }
        let [_, name, parameters, sort, _] = list(command)? else {
            return None;
        };
        if !simple(sort, "Bool") {
            return None;
        }
        // Interpret the predicate by its original definition in any source
        // model. The converse need not hold, regardless of polarity.
        // A nullary definition has an empty parameter list.
        let SExprKind::List(params) = &parameters.kind else {
            return None;
        };
        let sorts = integers(params)?;
        declarations.push((
            index,
            application(
                command,
                "declare-fun",
                vec![name.clone(), sequence(parameters, sorts), sort.clone()],
            ),
        ));
    }
    if !declarations.is_empty() {
        term::ReadCache::with_boolean_arguments(false)
            .read(std::slice::from_ref(&result))
            .ok()?;
        for (index, declaration) in declarations {
            result[index] = declaration;
        }
    }
    Some(result)
}

pub(super) fn prove(
    source: &Driver,
    witnesses: &[Witnesses],
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    let [commands] = source.levels.as_slice() else {
        return None;
    };
    if source.real
        || !source.defer_sort_checks
        || source.datatype.is_some()
        || source.cores
        || !source.global_names.is_empty()
    {
        return None;
    }
    let mut trial = Driver::new("QF_UFNIA")?;
    trial.levels[0] = ground(commands, witnesses, control)?;
    let level = UnsatEvidenceLevel::Lemma;
    if !matches!(trial.check_at(control.clone(), level), Ok(Decision::Unsat)) {
        return None;
    }
    control.poll().ok()?;
    trial.unsat_level?.satisfies(level).then_some(level)
}
