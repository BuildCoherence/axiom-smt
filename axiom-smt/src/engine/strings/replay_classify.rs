//! The classification pass over one read script: it balances lists of
//! languages into trees, eliminates the Bool constants defined exactly once,
//! and pins the string variables to their constants.

use std::collections::{BTreeMap, BTreeSet};

use super::replay_reader::{Form, Pin};
use super::replay_term::is_bool_var;
use crate::engine::strings::RegExpr;
use crate::regular_language::CodePoint;

/// The bound on the rounds of substitution to a fixpoint.
const MAX_ELIMINATION_ROUNDS: usize = 128;
/// The bound on the free Booleans one file may carry: the decision
/// enumerates two to that many assignments.
const MAX_ENUM_BOOLS: usize = 8;

/// Intersects a list of languages into a balanced binary tree; the empty
/// list is the product identity.
pub(crate) fn balance_inter(langs: Vec<RegExpr>) -> RegExpr {
    balance_binary(langs, RegExpr::All, |a, b| RegExpr::Inter {
        e0: Box::new(a),
        e1: Box::new(b),
    })
}

/// Unions a list of languages into a balanced binary tree; the empty list is
/// the sum identity.
pub(crate) fn balance_union(langs: Vec<RegExpr>) -> RegExpr {
    balance_binary(langs, RegExpr::None, |a, b| RegExpr::Union {
        e0: Box::new(a),
        e1: Box::new(b),
    })
}

/// Concatenates a list of languages into a balanced binary tree; the empty
/// list is the language of the empty word.
pub(crate) fn balance_concat(langs: Vec<RegExpr>) -> RegExpr {
    balance_binary(langs, RegExpr::ToRe { word: Vec::new() }, |a, b| {
        RegExpr::Concat {
            e0: Box::new(a),
            e1: Box::new(b),
        }
    })
}

/// The balanced binary fold of one list under one operation.
fn balance_binary(
    langs: Vec<RegExpr>,
    identity: RegExpr,
    build: impl Fn(RegExpr, RegExpr) -> RegExpr,
) -> RegExpr {
    let mut langs = langs;
    while langs.len() > 1 {
        let next: Vec<RegExpr> = {
            let mut next = Vec::with_capacity(langs.len() / 2 + 1);
            let mut it = langs.drain(..);
            while let Some(a) = it.next() {
                match it.next() {
                    Some(b) => next.push(build(a, b)),
                    None => next.push(a),
                }
            }
            next
        };
        langs = next;
    }
    match langs.pop() {
        Some(e) => e,
        None => identity,
    }
}

/// Visits every atom of one Boolean form: it recurses through and, or, not,
/// ite and ->, and every other form is one atom. The visitor receives the
/// atom with the parity of the `not` count on the path to it: even parity
/// is the atom as written.
fn each_atom(form: &Form, negated: bool, visit: &mut dyn FnMut(&Form, bool)) {
    let Form::List(items) = form else {
        visit(form, negated);
        return;
    };
    match items.first().and_then(Form::sym_text).unwrap_or("") {
        "and" | "or" | "ite" | "->" => {
            for item in &items[1..] {
                each_atom(item, negated, visit);
            }
        }
        "not" => {
            if let Some(inner) = items.get(1) {
                each_atom(inner, !negated, visit);
            }
        }
        _ => visit(form, negated),
    }
}

/// Whether one atom names the string variable `v` on a side.
fn atom_names_v(atom: &Form, v: &str) -> bool {
    match atom {
        Form::List(items) => items.iter().any(|item| item.sym_text() == Some(v)),
        _ => false,
    }
}

/// The word of a positive equality of `v` with a constant, if the atom is
/// one.
fn pin_eq_word(atom: &Form, v: &str) -> Option<Vec<CodePoint>> {
    let Form::List(items) = atom else {
        return None;
    };
    if items.len() != 3 || items.first().and_then(Form::sym_text) != Some("=") {
        return None;
    }
    match (&items[1], &items[2]) {
        (Form::Sym(name), Form::Str(word)) if name == v => Some(word.clone()),
        (Form::Str(word), Form::Sym(name)) if name == v => Some(word.clone()),
        _ => None,
    }
}

/// The pin of one variable, if exactly one of its atoms is a positive
/// equality with a constant: a negated equality is not a pin, because the
/// pin word would falsify it.
fn scan_pin(v: &str, asserts: &[Form]) -> Option<(usize, Vec<CodePoint>)> {
    let mut count = 0usize;
    let mut pin: Option<(usize, Vec<CodePoint>)> = None;
    for (i, form) in asserts.iter().enumerate() {
        each_atom(form, false, &mut |atom, negated| {
            if !atom_names_v(atom, v) {
                return;
            }
            count += 1;
            if pin.is_none() && !negated {
                pin = pin_eq_word(atom, v).map(|word| (i, word));
            }
        });
    }
    if count == 1 {
        pin
    } else {
        None
    }
}

/// Applies one function to every symbol of a form.
fn for_sym(form: &Form, f: &mut dyn FnMut(&str)) {
    match form {
        Form::Sym(s) => f(s),
        Form::OtherLiteral(_)
        | Form::Num(_)
        | Form::Reserved(_)
        | Form::Keyword(_)
        | Form::Str(_) => {}
        Form::List(items) => {
            for item in items {
                for_sym(item, f);
            }
        }
    }
}

/// Eliminates the Bool constants defined exactly once by an equality whose
/// body does not name the constant; substitutes to a fixpoint, and drops the
/// definition assert of every eliminated constant. The constants left in a
/// definition cycle stay free, with their definition asserts kept. Returns
/// the remaining asserts and the indices of the free Bool variables.
pub(crate) fn eliminate_bools(
    mut rest: Vec<Form>,
    bool_vars: &[String],
) -> Result<(Vec<Form>, Vec<usize>), String> {
    // name -> (body, index of the definition assert)
    let mut defs: BTreeMap<String, (Form, usize)> = BTreeMap::new();
    for (i, form) in rest.iter().enumerate() {
        let Form::List(items) = form else {
            continue;
        };
        if items.len() != 3 || items.first().and_then(Form::sym_text) != Some("=") {
            continue;
        }
        let (name, body) = if is_bool_var(&items[1], bool_vars) {
            (items[1].sym_text().unwrap().to_owned(), items[2].clone())
        } else if is_bool_var(&items[2], bool_vars) {
            (items[2].sym_text().unwrap().to_owned(), items[1].clone())
        } else {
            continue;
        };
        if body.contains_sym(&name) {
            continue; // a constraint on the variable, not a definition
        }
        if defs.insert(name, (body, i)).is_some() {
            return Err("a doubled Bool definition".to_string());
        }
    }
    let mut bodies: BTreeMap<String, Form> = defs
        .iter()
        .map(|(k, (b, _))| (k.clone(), b.clone()))
        .collect();
    let mut def_idx: BTreeMap<String, usize> =
        defs.iter().map(|(k, (_, i))| (k.clone(), *i)).collect();
    let mut eliminated = BTreeSet::new();
    loop {
        let mut next: Option<(String, Form)> = None;
        for (name, body) in &bodies {
            if body.contains_sym(name) {
                continue; // a cycle: the constant stays free
            }
            next = Some((name.clone(), body.clone()));
            break;
        }
        let Some((name, body)) = next else {
            break;
        };
        let def = def_idx.get(&name).copied();
        bodies.remove(&name);
        def_idx.remove(&name);
        eliminated.insert(name.clone());
        if eliminated.len() > MAX_ELIMINATION_ROUNDS {
            return Err("Bool elimination past the round bound".into());
        }
        let mut next_rest = Vec::with_capacity(rest.len());
        for (i, f) in rest.iter().enumerate() {
            if def == Some(i) {
                continue;
            }
            next_rest.push(f.subst(&name, &body));
        }
        rest = next_rest;
        for b in bodies.values_mut() {
            *b = b.subst(&name, &body);
        }
        for i in def_idx.values_mut() {
            if let Some(d) = def {
                if *i > d {
                    *i -= 1;
                }
            }
        }
    }
    let mut free: BTreeSet<String> = BTreeSet::new();
    for form in &rest {
        for_sym(form, &mut |s| {
            free.insert(s.to_owned());
        });
    }
    let enum_bools: Vec<usize> = bool_vars
        .iter()
        .enumerate()
        .filter(|(_, name)| free.contains(name.as_str()))
        .map(|(i, _)| i)
        .collect();
    if enum_bools.len() > MAX_ENUM_BOOLS {
        return Err("more free Booleans than the enumeration bound".into());
    }
    Ok((rest, enum_bools))
}

/// Pins the string variables whose only atom is a positive equality with a
/// constant; substitutes the pin word everywhere, to a fixpoint. Returns the
/// remaining asserts and the pins, by variable index, assert index and word.
pub(crate) fn pin_strings(
    mut rest: Vec<Form>,
    string_vars: &[String],
) -> Result<(Vec<Form>, Vec<Pin>), String> {
    let mut pins = Vec::new();
    let mut rounds = 0;
    loop {
        rounds += 1;
        if rounds > MAX_ELIMINATION_ROUNDS {
            return Err("string pinning past the round bound".into());
        }
        let next = string_vars
            .iter()
            .enumerate()
            .find(|(v, _)| !pins.iter().any(|(u, _, _)| *u == *v))
            .and_then(|(v, name)| scan_pin(name, &rest).map(|(a, w)| (v, a, w)));
        let Some((v, assert_idx, word)) = next else {
            break;
        };
        let name = string_vars[v].clone();
        rest = rest
            .iter()
            .map(|f| f.subst(&name, &Form::Str(word.clone())))
            .collect();
        pins.push((v, assert_idx, word));
    }
    Ok((rest, pins))
}
