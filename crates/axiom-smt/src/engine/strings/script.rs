//! The lowering front of a string script: the script text read into its
//! commands, the String declarations and the assertions kept, every `let`
//! and nonrecursive definitions expanded. The deciders' readers take the result; a script outside what
//! this front reads is declined with a reason, never answered.
//!
//! Commands: `set-logic`, `set-info`, `set-option`, `get-info`,
//! `get-option` and `echo` are protocol and are passed over; `exit` and
//! the first `check-sat` end the script; `declare-const` and a nullary
//! `declare-fun` declare a constant; `define-fun` records a macro; `assert` adds an assertion. Every
//! other command declines the script, so no command that could change its
//! meaning is passed over.
//!
//! `let` is expanded with the standard's parallel binding: every bound
//! term is read in the scope outside its `let`, and an inner binding
//! shadows an outer one. The nesting of the source and of every expanded
//! assertion is bounded, so the readers' recursion is bounded, and the
//! expanded size is bounded, so a shared `let` cannot blow up unread.

use crate::check_control::{CheckControl, StopReason};
use crate::elaboration::string_syntax::decode_string;
use crate::reader::{NodeKind, ReadOutcome, SExpr, SExprKind, SExprReader, Syntax, TokenKind};
use crate::regular_language::CodePoint;

use super::form::Form;
use crate::engine::hash::FxHashSet;

/// The bound on the nesting of a source form and of an expanded assertion.
pub(crate) const MAX_NESTING: usize = 4096;

/// The bound on the nodes of the expanded assertions together.
pub(crate) const MAX_EXPANDED_NODES: usize = 4_000_000;

/// Why a script is not lowered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Declined {
    /// The script is outside what the front reads; the reason names it.
    Outside(String),
    /// The caller's control stopped the lowering.
    Stopped(StopReason),
}

impl From<String> for Declined {
    fn from(reason: String) -> Self {
        Declined::Outside(reason)
    }
}

impl From<&str> for Declined {
    fn from(reason: &str) -> Self {
        Declined::Outside(reason.to_owned())
    }
}

/// One declared constant: its name and its sort as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Declaration {
    pub(crate) name: String,
    pub(crate) sort: Form,
}

/// The script as the readers take it: the declarations in order and the
/// assertion bodies, `let` expanded, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Lowered {
    pub(crate) declarations: Vec<Declaration>,
    pub(crate) assertions: Vec<Form>,
    pub(crate) originals: Option<super::source::Originals>,
    pub(crate) reglan: Option<Box<super::reglan::Context>>,
}

/// Reads the whole script text.
pub(crate) fn lower_script(text: &str, control: &CheckControl) -> Result<Lowered, Declined> {
    let commands = read_forms(text)?
        .iter()
        .map(|expr| to_form(expr, text))
        .collect::<Result<Vec<_>, _>>()?;
    lower_commands(&commands, control)
}

/// Reads commands already decoded, in order.
pub(crate) fn lower_commands(
    commands: &[Form],
    control: &CheckControl,
) -> Result<Lowered, Declined> {
    let mut lowered = Lowered::default();
    let mut budget = Expansion {
        nodes: 0,
        control,
        declared: FxHashSet::default(),
        definitions: Vec::new(),
        available: 0,
    };
    for form in commands {
        match add_command(&mut lowered, form, &mut budget)? {
            Next::Continue => {}
            Next::End => break,
        }
    }
    lowered.originals = Some(super::source::Originals::capture(commands, control)?);
    Ok(lowered)
}

/// Whether reading continues after a command.
enum Next {
    Continue,
    End,
}

/// The commands that are protocol only.
const PROTOCOL: &[&str] = &[
    "set-logic",
    "set-info",
    "set-option",
    "get-info",
    "get-option",
    "echo",
];

/// Adds one command of the script to `lowered`.
fn add_command(
    lowered: &mut Lowered,
    form: &Form,
    budget: &mut Expansion<'_>,
) -> Result<Next, Declined> {
    if !matches!(form, Form::List(items) if matches!(items.first(), Some(Form::Reserved(_)))) {
        return Err("a command without a reserved head".into());
    }
    let head = form.head().ok_or("a command that is not a list")?;
    let args = match form {
        Form::List(items) => &items[1..],
        _ => &[][..],
    };
    match head {
        _ if PROTOCOL.contains(&head) => Ok(Next::Continue),
        "exit" | "check-sat" => Ok(Next::End),
        "declare-const" => {
            let [name, sort] = args else {
                return Err("a declare-const with the wrong arity".into());
            };
            declare(lowered, &mut budget.declared, name, sort)?;
            Ok(Next::Continue)
        }
        "declare-fun" => {
            let [name, Form::List(domain), sort] = args else {
                return Err("a declare-fun with the wrong arity".into());
            };
            if !domain.is_empty() {
                return Err("a declared function with arguments".into());
            }
            declare(lowered, &mut budget.declared, name, sort)?;
            Ok(Next::Continue)
        }
        "define-fun" => {
            let [Form::Sym(name), Form::List(parameters), sort, body] = args else {
                return Err("a define-fun without a signature and body".into());
            };
            if matches!(name.as_str(), "true" | "false") || !budget.declared.insert(name.clone()) {
                return Err("a repeated or reserved definition name".into());
            }
            if !matches!(sort.sym_text(), Some("Bool" | "Int" | "String" | "RegLan")) {
                return Err("an unsupported definition result sort".into());
            }
            let mut names = Vec::new();
            for parameter in parameters {
                budget.charge(1)?;
                let Form::List(pair) = parameter else {
                    return Err("a definition parameter that is not a pair".into());
                };
                let [Form::Sym(name), sort] = pair.as_slice() else {
                    return Err("a definition parameter without a name and sort".into());
                };
                if names.contains(name)
                    || !matches!(sort.sym_text(), Some("Bool" | "Int" | "String" | "RegLan"))
                {
                    return Err("a repeated or unsupported definition parameter".into());
                }
                names.push(name.clone());
            }
            budget.definitions.push(MacroDefinition {
                name: name.clone(),
                parameters: names,
                body: body.clone(),
            });
            budget.available = budget.definitions.len();
            Ok(Next::Continue)
        }
        "assert" => {
            let [body] = args else {
                return Err("an assert with the wrong arity".into());
            };
            let expanded = budget.expand(body, &mut Vec::new(), 0)?;
            lowered.assertions.push(expanded);
            Ok(Next::Continue)
        }
        other => Err(Declined::Outside(format!("the command {other}"))),
    }
}

/// Records one constant declaration; a duplicate name declines.
fn declare(
    lowered: &mut Lowered,
    declared: &mut FxHashSet<String>,
    name: &Form,
    sort: &Form,
) -> Result<(), Declined> {
    let name = name.sym_text().ok_or("a declaration without a name")?;
    if matches!(name, "true" | "false") {
        return Err("a declaration of a numeral or Boolean constant name".into());
    }
    if !declared.insert(name.to_owned()) {
        return Err(Declined::Outside(format!("a second declaration of {name}")));
    }
    lowered.declarations.push(Declaration {
        name: name.to_owned(),
        sort: sort.clone(),
    });
    Ok(())
}

/// The running state of one lowering: the bound on the expanded assertions
/// and the names declared so far.
struct Expansion<'a> {
    nodes: usize,
    control: &'a CheckControl,
    declared: FxHashSet<String>,
    definitions: Vec<MacroDefinition>,
    available: usize,
}

#[derive(Clone)]
struct MacroDefinition {
    name: String,
    parameters: Vec<String>,
    body: Form,
}

impl Expansion<'_> {
    /// Charges `count` expanded nodes and polls the control.
    fn charge(&mut self, count: usize) -> Result<(), Declined> {
        self.control.poll().map_err(Declined::Stopped)?;
        self.nodes = self.nodes.saturating_add(count);
        if self.nodes > MAX_EXPANDED_NODES {
            return Err("let expansion past the size bound".into());
        }
        Ok(())
    }

    /// Expands the `let` bindings of `form` under `scope`, the bindings in
    /// force, innermost last. `depth` is the nesting of `form` in its
    /// assertion as expanded so far.
    fn expand(
        &mut self,
        form: &Form,
        scope: &mut Vec<(String, Form)>,
        depth: usize,
    ) -> Result<Form, Declined> {
        if depth > MAX_NESTING {
            return Err("an assertion past the nesting bound".into());
        }
        match form {
            Form::Sym(name) => match scope.iter().rev().find(|(bound, _)| bound == name) {
                Some((_, value)) => {
                    if depth + nesting(value) > MAX_NESTING {
                        return Err("an assertion past the nesting bound".into());
                    }
                    self.charge(size(value))?;
                    Ok(value.clone())
                }
                None => match self.definition(name) {
                    Some(index) => self.apply(index, &[], scope, depth),
                    None => {
                        self.charge(1)?;
                        Ok(form.clone())
                    }
                },
            },
            Form::OtherLiteral(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::Str(_) => {
                self.charge(1)?;
                Ok(form.clone())
            }
            Form::List(items) => {
                if let Some(Form::Sym(name)) = items.first() {
                    if let Some(index) = self.definition(name) {
                        if scope.iter().any(|(bound, _)| bound == name) {
                            return Err("a local value applied as a definition".into());
                        }
                        return self.apply(index, &items[1..], scope, depth);
                    }
                }
                match items
                    .first()
                    .filter(|head| matches!(head, Form::Reserved(_)))
                    .and_then(Form::atom_text)
                {
                    Some("let") => {
                        let [_, Form::List(pairs), body] = &items[..] else {
                            return Err("a let without a binding list and a body".into());
                        };
                        if pairs.is_empty() {
                            return Err("a let without bindings".into());
                        }
                        let mut bound = Vec::with_capacity(pairs.len());
                        for pair in pairs {
                            let Form::List(two) = pair else {
                                return Err("a let binding that is not a pair".into());
                            };
                            let [Form::Sym(name), value] = &two[..] else {
                                if matches!(two.first(), Some(Form::Num(_))) {
                                    return Err("a let binding a numeral".into());
                                }
                                return Err("a let binding that is not a named pair".into());
                            };
                            if bound.iter().any(|(other, _)| other == name) {
                                return Err("a let binding a name twice".into());
                            }
                            bound.push((name.clone(), self.expand(value, scope, depth)?));
                        }
                        let outer = scope.len();
                        scope.extend(bound);
                        let expanded = self.expand(body, scope, depth);
                        scope.truncate(outer);
                        expanded
                    }
                    Some("forall" | "exists" | "match" | "lambda" | "!") => {
                        Err(Declined::Outside(format!(
                            "a binder or annotation {}",
                            items[0].atom_text().unwrap_or("")
                        )))
                    }
                    _ => {
                        self.charge(1)?;
                        let mut out = Vec::with_capacity(items.len());
                        for item in items {
                            out.push(self.expand(item, scope, depth + 1)?);
                        }
                        Ok(Form::List(out))
                    }
                }
            }
        }
    }

    fn definition(&self, name: &str) -> Option<usize> {
        self.definitions
            .iter()
            .take(self.available)
            .position(|definition| definition.name == name)
    }

    fn apply(
        &mut self,
        index: usize,
        arguments: &[Form],
        scope: &mut Vec<(String, Form)>,
        depth: usize,
    ) -> Result<Form, Declined> {
        self.charge(1)?;
        let definition = self.definitions[index].clone();
        if arguments.len() != definition.parameters.len() {
            return Err("a definition application with the wrong arity".into());
        }
        let mut local = Vec::new();
        for (parameter, argument) in definition.parameters.iter().zip(arguments) {
            local.push((parameter.clone(), self.expand(argument, scope, depth + 1)?));
        }
        let available = self.available;
        self.available = index;
        let result = self.expand(&definition.body, &mut local, depth + 1);
        self.available = available;
        result
    }
}

/// The nodes of a form.
pub(super) fn size(form: &Form) -> usize {
    let mut count = 0usize;
    let mut pending = vec![form];
    while let Some(next) = pending.pop() {
        count += 1;
        if let Form::List(items) = next {
            pending.extend(items);
        }
    }
    count
}

/// The nesting of a form: an atom is 0, a list one more than its deepest
/// item.
pub(super) fn nesting(form: &Form) -> usize {
    let mut deepest = 0;
    let mut pending = vec![(form, 0usize)];
    while let Some((next, depth)) = pending.pop() {
        if let Form::List(items) = next {
            deepest = deepest.max(depth + 1);
            pending.extend(items.iter().map(|item| (item, depth + 1)));
        }
    }
    deepest
}

/// Reads the whole source into S-expressions; a read error declines.
pub(crate) fn read_forms(text: &str) -> Result<Vec<SExpr>, Declined> {
    let mut reader = SExprReader::new(text);
    reader
        .feed(text.as_bytes())
        .map_err(|e| Declined::Outside(format!("a source read error: {e:?}")))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader
            .next_form()
            .map_err(|e| Declined::Outside(format!("a source read error: {e:?}")))?
        {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::NeedMore => return Err("an incomplete form at the end".into()),
            ReadOutcome::Eof => break,
        }
    }
    Ok(forms)
}

/// The source text of a form as the reader read it, where each token keeps
/// only its text: a string literal is written between quotes with every
/// quote doubled, a quoted symbol between bars, a list between parentheses.
/// Reading the text back gives the same tokens, with spans into it.
pub(crate) fn render(expr: &SExpr) -> String {
    let mut text = String::new();
    // `None` closes the innermost open list.
    let mut pending = vec![Some(expr)];
    while let Some(item) = pending.pop() {
        let Some(item) = item else {
            text.push_str(") ");
            continue;
        };
        match &item.kind {
            SExprKind::Atom(token) => {
                match token.kind {
                    TokenKind::String => {
                        text.push('"');
                        text.push_str(&token.text.replace('"', "\"\""));
                        text.push('"');
                    }
                    TokenKind::QuotedSymbol => {
                        text.push('|');
                        text.push_str(&token.text);
                        text.push('|');
                    }
                    _ => text.push_str(&token.text),
                }
                text.push(' ');
            }
            SExprKind::List(items) => {
                text.push('(');
                pending.push(None);
                pending.extend(items.iter().rev().map(Some));
            }
        }
    }
    text
}

/// One S-expression to its decoded form, refusing one nested past the
/// bound; the walk keeps its own stack.
pub(crate) fn to_form(expr: &SExpr, source: &str) -> Result<Form, Declined> {
    // Each frame is a list being built: its source items, the next item
    // to read, and the items read so far.
    let mut frames: Vec<(&[SExpr], usize, Vec<Form>)> = Vec::new();
    let mut current = expr;
    loop {
        let finished = match &current.kind {
            SExprKind::List(items) => {
                if frames.len() >= MAX_NESTING {
                    return Err("a form past the nesting bound".into());
                }
                frames.push((items, 0, Vec::with_capacity(items.len())));
                None
            }
            SExprKind::Atom(token) => Some(match token.kind {
                TokenKind::String => Form::Str(string_literal(current, source)?),
                TokenKind::OpenParen | TokenKind::CloseParen => {
                    return Err("a parenthesis token where an atom was expected".into())
                }
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => Form::Sym(token.text.clone()),
                TokenKind::Numeral => Form::Num(token.text.clone()),
                TokenKind::Reserved => Form::Reserved(token.text.clone()),
                TokenKind::Keyword => Form::Keyword(token.text.clone()),
                TokenKind::Decimal | TokenKind::Binary | TokenKind::Hexadecimal => {
                    Form::OtherLiteral(token.text.clone())
                }
            }),
        };
        let mut value = finished;
        loop {
            let Some((items, next, built)) = frames.last_mut() else {
                return value.ok_or_else(|| "an empty source form".into());
            };
            if let Some(form) = value.take() {
                built.push(form);
            }
            if let Some(item) = items.get(*next) {
                *next += 1;
                current = item;
                break;
            }
            let Some((_, _, built)) = frames.pop() else {
                return Err("an unbalanced form".into());
            };
            value = Some(Form::List(built));
        }
    }
}

/// The word of a string-literal atom, by the elaboration decoder's
/// SMT-LIB 2.6 rules; `source` is the text the atom's span points into.
fn string_literal(expr: &SExpr, source: &str) -> Result<Vec<CodePoint>, Declined> {
    let syntax = Syntax::from_tree(expr);
    let NodeKind::Atom(token) = syntax.root().kind() else {
        return Err("a string literal that is not an atom".into());
    };
    let (values, _) = decode_string(token, source)
        .map_err(|error| Declined::Outside(format!("an invalid string literal: {error:?}")))?;
    values
        .iter()
        .map(|value| {
            CodePoint::new(*value).ok_or_else(|| {
                Declined::Outside(format!("a code point {value:#x} outside the alphabet"))
            })
        })
        .collect()
}

#[cfg(test)]
#[path = "script_tests.rs"]
mod tests;
