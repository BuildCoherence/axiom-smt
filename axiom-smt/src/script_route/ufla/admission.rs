//! The admission of one refinement round before the arithmetic lane reads it. The abstract script
//! is walked against the term graph it was printed from: each declaration names a generated
//! constant of the node it is generated from, with that node's sort; each original root is
//! printed as its own node, every abstracted term by its own constant; each lemma is printed as
//! the clause the kernel re-derives from its record. The walk is directed by the graph, never by
//! the printer, so a printed formula the graph does not hold is refused.

use std::collections::{HashMap, HashSet};

use rug::Rational;

use super::term::{Head, Id, Node, Script, Signature, Sort};
use crate::certify::ufla::LemmaTerms;
use crate::reader::{SExpr, SExprKind, TokenKind};

/// The term graph as the lemma kernel reads it.
pub(super) struct Terms<'a> {
    pub(super) arena: &'a mut super::term::Arena,
    pub(super) functions: &'a HashMap<String, Signature>,
}

impl LemmaTerms for Terms<'_> {
    fn application(&self, term: u32) -> Option<(&str, &[u32])> {
        match self.arena.node(term) {
            Node::App(head, arguments) if self.functions.contains_key(head.as_str()) => {
                Some((head.as_str(), arguments.as_slice()))
            }
            _ => None,
        }
    }

    fn is_boolean(&self, term: u32) -> bool {
        *self.arena.sort(term) == Sort::Bool
    }

    fn equality(&mut self, left: u32, right: u32) -> u32 {
        self.arena.equal(left, right)
    }

    fn implication(&mut self, premises: Vec<u32>, conclusion: u32) -> u32 {
        self.arena.implies(premises, conclusion)
    }

    fn negation(&mut self, term: u32) -> u32 {
        self.arena.bool_app("not", vec![term])
    }

    fn store(&self, term: u32) -> Option<(u32, u32, u32)> {
        match self.arena.node(term) {
            Node::App(head, args) if head == "store" => Some((args[0], args[1], args[2])),
            _ => None,
        }
    }

    fn select(&self, term: u32) -> Option<(u32, u32)> {
        match self.arena.node(term) {
            Node::App(head, args) if head == "select" => Some((args[0], args[1])),
            _ => None,
        }
    }

    fn is_array(&self, term: u32) -> bool {
        self.arena.sort(term).is_array()
    }

    fn array_equality(&self, term: u32) -> Option<&[u32]> {
        let (Node::App(Head::Symbol(head), args), Sort::Bool) = self.arena.get(term)? else {
            return None;
        };
        if head != "=" || self.functions.contains_key("=") {
            return None;
        }
        let (_, sort) = self.arena.get(*args.first()?)?;
        if !sort.is_array()
            || args
                .iter()
                .any(|&id| self.arena.get(id).map(|(_, other)| other) != Some(sort))
        {
            return None;
        }
        Some(args)
    }

    fn read(&mut self, array: u32, index: u32) -> u32 {
        let element = self
            .arena
            .sort(array)
            .element()
            .cloned()
            .expect("a read of an array");
        self.arena.app("select", vec![array, index], element)
    }

    fn witness(&mut self, number: u32) -> u32 {
        self.arena.intern(Node::Fresh(number), Sort::Int)
    }

    fn witnesses_in(&self, term: u32) -> Vec<u32> {
        let mut found = Vec::new();
        let mut seen = HashSet::new();
        let mut pending = vec![term];
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.arena.node(id) {
                Node::Fresh(number) => found.push(*number),
                Node::App(_, args) => pending.extend(args),
                _ => {}
            }
        }
        found
    }
}

/// Whether `id` is a term the abstraction must name by its own constant: an application of a
/// declared function or a select, of a non-array sort, or an equality between arrays.
fn abstracted(script: &Script, id: Id) -> bool {
    let arena = &script.arena;
    match arena.node(id) {
        Node::App(head, args) => match head.as_str() {
            "select" => !arena.sort(id).is_array(),
            "=" => arena.sort(args[0]).is_array(),
            name => script.functions.contains_key(name) && !arena.sort(id).is_array(),
        },
        _ => false,
    }
}

/// A generated name: its prefix and the number it carries, written without a leading zero.
fn generated(name: &str) -> Option<(char, u32)> {
    let mut chars = name.chars();
    let prefix = chars.next()?;
    let digits = chars.as_str();
    if !matches!(prefix, 'v' | 'a' | 'w' | 'd')
        || digits.is_empty()
        || (digits.len() > 1 && digits.starts_with('0'))
        || !digits.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    Some((prefix, digits.parse().ok()?))
}

fn atom(e: &SExpr) -> Option<&str> {
    match &e.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

fn items(e: &SExpr) -> Option<&[SExpr]> {
    match &e.kind {
        SExprKind::List(items) if !items.is_empty() => Some(items),
        _ => None,
    }
}

/// The value of a printed number: a numeral, a decimal, `(- n)` or `(/ n m)` over printed numbers.
fn number(e: &SExpr) -> Option<Rational> {
    match &e.kind {
        SExprKind::Atom(token) => match token.kind {
            TokenKind::Numeral => token.text.parse::<rug::Integer>().ok().map(Rational::from),
            TokenKind::Decimal => super::term::decimal(&token.text),
            _ => None,
        },
        SExprKind::List(items) => match items.as_slice() {
            [head, inner] if atom(head) == Some("-") => number(inner).map(|v| -v),
            [head, a, b] if atom(head) == Some("/") => {
                let (a, b) = (number(a)?, number(b)?);
                (b != 0).then(|| a / b)
            }
            _ => None,
        },
    }
}

/// The sort a declaration names, in the lane's numbers.
fn sort_named(e: &SExpr, real: bool) -> Option<Sort> {
    super::term::sort_of(e, real).ok()
}

/// Admits the abstract script `forms` of one round: its declarations, its definitions, then one
/// assertion per original root of `script` and one per lemma of `lemmas`, in that order.
pub(super) fn admit_round(
    script: &Script,
    forms: &[SExpr],
    lemmas: &[Id],
    real: bool,
) -> Result<(), String> {
    let arena = &script.arena;
    let mut declared: HashSet<(char, u32)> = HashSet::new();
    let mut definitions: HashMap<u32, &SExpr> = HashMap::new();
    let expected: Vec<Id> = script.roots.iter().chain(lemmas).copied().collect();
    let mut asserted = 0usize;
    // Declarations and definitions precede the assertions they name.
    let mut assertions = Vec::new();
    for form in forms {
        let parts = items(form).ok_or("a command is not a list")?;
        match atom(&parts[0]) {
            Some("set-logic") | Some("check-sat") => {}
            Some("declare-fun") => {
                let [_, name, arguments, sort] = parts else {
                    return Err("a malformed declaration".into());
                };
                if items(arguments).is_some() {
                    return Err("a declared function in the abstraction".into());
                }
                let key = atom(name)
                    .and_then(generated)
                    .filter(|(prefix, _)| *prefix != 'd')
                    .ok_or("a declared name the abstraction does not generate")?;
                let sort = sort_named(sort, real).ok_or("a declaration of another sort")?;
                let node_sort = match key {
                    ('w', number) => arena
                        .lookup(&Node::Fresh(number))
                        .map(|id| arena.sort(id).clone()),
                    ('v', id) | ('a', id) => {
                        let fits = (id as usize) < arena.len()
                            && match arena.node(id) {
                                Node::Var(_) => key.0 == 'v',
                                _ => key.0 == 'a' && abstracted(script, id),
                            };
                        fits.then(|| arena.sort(id).clone())
                    }
                    _ => None,
                };
                if node_sort.as_ref() != Some(&sort) || sort.is_array() {
                    return Err(format!("declaration {key:?} names no node of its sort"));
                }
                if !declared.insert(key) {
                    return Err(format!("declaration {key:?} twice"));
                }
            }
            Some("define-fun") => {
                let [_, name, parameters, sort, body] = parts else {
                    return Err("a malformed definition".into());
                };
                if !matches!(&parameters.kind, SExprKind::List(p) if p.is_empty()) {
                    return Err("a definition with parameters in the abstraction".into());
                }
                let ('d', id) = atom(name)
                    .and_then(generated)
                    .ok_or("a defined name the abstraction does not generate")?
                else {
                    return Err("a defined name the abstraction does not generate".into());
                };
                let sort = sort_named(sort, real).ok_or("a definition of another sort")?;
                if (id as usize) >= arena.len()
                    || items(body).is_none()
                    || !matches!(arena.node(id), Node::App(..))
                    || abstracted(script, id)
                    || *arena.sort(id) != sort
                    || definitions.insert(id, body).is_some()
                {
                    return Err(format!("definition d{id} names no shared node of its sort"));
                }
            }
            Some("assert") => {
                let [_, term] = parts else {
                    return Err("a malformed assertion".into());
                };
                let &id = expected
                    .get(asserted)
                    .ok_or("more assertions than roots and lemmas")?;
                asserted += 1;
                assertions.push((term, id));
            }
            _ => return Err("a command the abstraction does not print".into()),
        }
    }
    if asserted != expected.len() {
        return Err(format!(
            "{asserted} assertions for {} roots and lemmas",
            expected.len()
        ));
    }
    let mut walk = Walk {
        script,
        declared: &declared,
        definitions: &definitions,
        checked: HashSet::new(),
    };
    for (term, id) in assertions {
        walk.term(term, id)?;
    }
    Ok(())
}

struct Walk<'a> {
    script: &'a Script,
    declared: &'a HashSet<(char, u32)>,
    definitions: &'a HashMap<u32, &'a SExpr>,
    /// The shared nodes whose definition body is already walked.
    checked: HashSet<u32>,
}

impl Walk<'_> {
    /// Walks the printed term `top` against node `id`, without recursion.
    fn term(&mut self, top: &SExpr, id: Id) -> Result<(), String> {
        let arena = &self.script.arena;
        let mut pending: Vec<(&SExpr, Id)> = vec![(top, id)];
        while let Some((e, id)) = pending.pop() {
            if let Some(key) = atom(e).and_then(generated) {
                if key.0 == 'd' {
                    let body = *self
                        .definitions
                        .get(&key.1)
                        .ok_or("an undefined shared name")?;
                    if key.1 != id {
                        return Err(format!("d{} printed for node {id}", key.1));
                    }
                    if self.checked.insert(id) {
                        pending.push((body, id));
                    }
                    continue;
                }
                if !self.declared.contains(&key) {
                    return Err(format!("an undeclared name {key:?}"));
                }
                let fits = match (key.0, arena.node(id)) {
                    ('v', Node::Var(_)) | ('a', _) => key.1 == id,
                    ('w', Node::Fresh(number)) => key.1 == *number,
                    _ => false,
                };
                if !fits {
                    return Err(format!("{key:?} printed for node {id}"));
                }
                continue;
            }
            if abstracted(self.script, id) {
                return Err(format!("abstracted node {id} printed as a formula"));
            }
            match arena.node(id) {
                Node::Number(value) => {
                    if number(e).as_ref() != Some(value) {
                        return Err(format!("number node {id} printed as another value"));
                    }
                }
                Node::Bool(value) => {
                    if atom(e) != Some(if *value { "true" } else { "false" }) {
                        return Err(format!("Boolean node {id} printed as another term"));
                    }
                }
                Node::App(head, args) => {
                    if arena.sort(id).is_array() {
                        return Err(format!("array node {id} printed as a formula"));
                    }
                    let parts = items(e).ok_or_else(|| format!("node {id} printed as an atom"))?;
                    if atom(&parts[0]) != Some(head.as_str()) || parts.len() != args.len() + 1 {
                        return Err(format!("node {id} printed with another head or arity"));
                    }
                    for (part, &arg) in parts[1..].iter().zip(args) {
                        pending.push((part, arg));
                    }
                }
                Node::Var(_) | Node::Fresh(_) | Node::Param(..) => {
                    return Err(format!("node {id} printed without its generated name"));
                }
            }
        }
        Ok(())
    }
}
