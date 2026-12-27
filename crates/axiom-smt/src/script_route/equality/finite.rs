//! Look for a finite interpretation of the free sorts in a UFDT script.
//! Replace each such sort by an enumeration and expand each quantifier over
//! every constructor of its sort. Forgetting the new constructors leaves a
//! model of the original script. Failure at a given size proves nothing.

use super::{CheckControl, Decision, Rc, SExpr, SExprKind, Token, TokenKind};
use crate::reader::Syntax;
use std::collections::HashMap;

mod instances;
pub(super) use instances::refutes;
mod tables;
pub(super) use tables::free_sort_model;

const PREFIX: &str = "axiom.fd.";
const MAX_NODES: usize = 65_536;

fn atom(e: &SExpr) -> Option<&str> {
    match &e.kind {
        SExprKind::Atom(t) => Some(&t.text),
        _ => None,
    }
}

fn list(e: &SExpr) -> Option<&[SExpr]> {
    match &e.kind {
        SExprKind::List(xs) => Some(xs),
        _ => None,
    }
}

fn symbol(at: &SExpr, text: &str) -> SExpr {
    SExpr {
        span: at.span.clone(),
        kind: SExprKind::Atom(Token {
            kind: TokenKind::SimpleSymbol,
            text: text.to_owned(),
            span: at.span.clone(),
        }),
    }
}

fn group(at: &SExpr, children: Vec<SExpr>) -> SExpr {
    SExpr {
        span: at.span.clone(),
        kind: SExprKind::List(children),
    }
}

struct Expansion<'a> {
    domains: HashMap<&'a str, Vec<SExpr>>,
    bindings: Vec<(&'a str, SExpr)>,
    left: usize,
    control: &'a CheckControl,
}

#[derive(Clone, Copy, PartialEq)]
enum Scope {
    Complete,
    UniversalPrefix,
    Ground,
}

impl<'a> Expansion<'a> {
    fn term(&mut self, e: &'a SExpr, depth: usize, scope: Scope) -> Option<SExpr> {
        self.control.poll().ok()?;
        self.left = self.left.checked_sub(1)?;
        if depth > 64 {
            return None;
        }
        if let Some(name) = atom(e) {
            let bound = self.bindings.iter().rev().find(|(n, _)| *n == name);
            return Some(bound.map_or(e, |(_, value)| value).clone());
        }
        let (head, args) = list(e)?.split_first()?;
        match atom(head) {
            Some(op @ ("forall" | "exists")) => {
                if scope == Scope::Ground || (scope == Scope::UniversalPrefix && op != "forall") {
                    return None;
                }
                let [vars, body] = args else { return None };
                let [var] = list(vars)? else { return None };
                let [name, sort] = list(var)? else {
                    return None;
                };
                let sort = atom(sort)?;
                let count = self.domains.get(sort)?.len();
                if count == 0 || count > self.left {
                    return None;
                }
                let mut parts = Vec::with_capacity(count + 1);
                if count > 1 {
                    parts.push(symbol(head, if op == "forall" { "and" } else { "or" }));
                }
                for index in 0..count {
                    self.bindings
                        .push((atom(name)?, self.domains[sort][index].clone()));
                    parts.push(self.term(body, depth + 1, scope)?);
                    self.bindings.pop();
                }
                if parts.len() == 1 {
                    parts.pop()
                } else {
                    Some(group(e, parts))
                }
            }
            Some("let" | "match" | "!" | "as" | "_") => None,
            _ => {
                // Constructor names in indexed testers are never variable occurrences.
                if atom(head).is_none() {
                    let [under, test, ctor] = list(head)? else {
                        return None;
                    };
                    if atom(under)? != "_" || atom(test)? != "is" || atom(ctor).is_none() {
                        return None;
                    }
                }
                let mut children = vec![head.clone()];
                // Sampling is sound only for an unbroken universal prefix.
                let nested = if scope == Scope::Complete {
                    scope
                } else {
                    Scope::Ground
                };
                for arg in args {
                    children.push(self.term(arg, depth + 1, nested)?);
                }
                Some(group(e, children))
            }
        }
    }
}

fn attempt(levels: &[Vec<SExpr>], size: usize, control: Rc<CheckControl>) -> Option<bool> {
    let mut driver = crate::script_route::driver("QF_UFDT")?;
    let mut expansion = Expansion {
        domains: HashMap::new(),
        bindings: Vec::new(),
        left: MAX_NODES,
        control: &control,
    };
    for command in levels.iter().flatten() {
        control.poll().ok()?;
        let (op, args) = list(command)?.split_first()?;
        let output;
        let form = match (atom(op)?, args) {
            ("declare-sort", [name, arity]) if atom(arity)? == "0" => {
                let id = expansion.domains.len();
                let values = (0..size)
                    .map(|i| symbol(name, &format!("{PREFIX}{id}.{i}")))
                    .collect::<Vec<_>>();
                let constructors = values.iter().map(|v| group(v, vec![v.clone()])).collect();
                expansion.domains.insert(atom(name)?, values);
                output = group(
                    command,
                    vec![
                        symbol(op, "declare-datatype"),
                        name.clone(),
                        group(name, constructors),
                    ],
                );
                &output
            }
            ("assert", [term]) => {
                output = group(
                    command,
                    vec![op.clone(), expansion.term(term, 0, Scope::Complete)?],
                );
                &output
            }
            ("declare-fun" | "declare-const" | "declare-datatypes" | "declare-datatype", _) => {
                command
            }
            _ => return None,
        };
        driver
            .command(Syntax::from_tree(form).root(), &control)
            .ok()?;
    }
    Some(matches!(driver.check(control).ok()?, Decision::Sat) && driver.has_model())
}

pub(super) fn satisfies(levels: &[Vec<SExpr>], parent: &CheckControl) -> Option<()> {
    let control = Rc::new(parent.within_work(1 << 24));
    let mut pending = levels.iter().flatten().collect::<Vec<_>>();
    let mut quantified = false;
    while let Some(expr) = pending.pop() {
        control.poll().ok()?;
        match &expr.kind {
            SExprKind::List(xs) => pending.extend(xs),
            SExprKind::Atom(token) => {
                if token.kind == TokenKind::QuotedSymbol || token.text.starts_with(PREFIX) {
                    return None;
                }
                quantified |= matches!(token.text.as_str(), "forall" | "exists");
            }
        }
    }
    if quantified {
        for size in 1..=6 {
            let result = attempt(levels, size, Rc::clone(&control));
            parent.propagate_stop(&control).ok()?;
            if result? {
                parent.poll().ok()?;
                return Some(());
            }
        }
    }
    None
}
