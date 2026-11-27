//! A test-only reader for membership-shaped SMT-LIB files: it converts a
//! script into the file model the replay decision works on, and refuses every
//! file that falls outside the shapes it reads. No answer is ever produced for
//! a refused file.
//!
//! The shapes read: a conjunction of asserts, each a Boolean structure (and,
//! or, xor, ite, `->`, `not`, equality of two Booleans) over atoms, where an
//! atom is a membership of a string variable or a string constant in a
//! regular expression, or an equality of a string variable or constant with a
//! string constant. `let` bindings are expanded. A declared Bool constant
//! defined exactly once by an equality `(= T Phi)` is eliminated by
//! substitution; the remaining free Booleans are enumerated by the decision,
//! bounded. A string variable constrained by exactly one equality with a
//! string constant is pinned to that constant and substituted everywhere.
//!
//! Everything else is refused with a reason: a sort other than String and
//! Bool, a domain on a declaration, a define-fun, an equation between two
//! live string variables, an assert naming two live string variables, a
//! string term (a concatenation, a function application, a length), a
//! constant where a Bool was expected, and more free Booleans than the
//! enumeration bound.

use std::fs;

pub(crate) use super::form::Form;
use super::replay_classify::{eliminate_bools, pin_strings};
use super::replay_term::{bterm_var_count, expand_let, lower};
use crate::elaboration::string_syntax::decode_string;
use crate::engine::strings::RegExpr;
use crate::reader::{NodeKind, ReadOutcome, SExpr, SExprKind, SExprReader, Syntax, TokenKind};
use crate::regular_language::CodePoint;

/// One pinned string variable: its index, the index of the assert carrying
/// its pin atom, and the pin word.
pub(crate) type Pin = (usize, usize, Vec<CodePoint>);

/// The model of one read file.
#[derive(Debug)]
pub(crate) struct FileModel {
    /// The string variables, in declaration order. Pinned ones stay in the
    /// list; their witness is their pin word.
    pub(crate) string_vars: Vec<String>,
    /// The Bool variables, in declaration order. Eliminated ones stay in the
    /// list but name no atom.
    pub(crate) bool_vars: Vec<String>,
    /// The indices into [`Self::bool_vars`] of the Booleans the decision
    /// enumerates.
    pub(crate) enum_bools: Vec<usize>,
    /// One entry per assert, in file order, after elimination.
    pub(crate) asserts: Vec<Bterm>,
    /// The interned regular expressions; an atom names one by index.
    pub(crate) exps: Vec<RegExpr>,
    /// One entry per pinned string variable: its index, the index of the
    /// assert carrying its pin atom, and the pin word.
    pub(crate) pins: Vec<Pin>,
    /// The declared `:status` of the file, if any.
    pub(crate) status: Option<String>,
}

/// One atom of the replay model.
#[derive(Debug)]
pub(crate) struct Atom {
    /// The live string variable the atom constrains; `None` for a closed
    /// atom, which carries its word in [`Self::word`].
    pub(crate) var: Option<usize>,
    /// The index of the assert the atom came from.
    pub(crate) assert_idx: usize,
    /// The word of a closed atom.
    pub(crate) word: Option<Vec<CodePoint>>,
    pub(crate) kind: AtomKind,
}

/// The kinds of one atom. A negated atom is the same kind with
/// `positive` false; the reader never wraps an atom in a `not`.
#[derive(Debug)]
pub(crate) enum AtomKind {
    /// A membership, by the index of the interned expression.
    InRe { exp: usize, positive: bool },
    /// An equality with a string constant.
    Eq {
        word: Vec<CodePoint>,
        positive: bool,
    },
    /// An equation between two string variables; the reader refuses such
    /// files and never produces this.
    EqVar,
}

/// One Boolean term over atoms.
#[derive(Debug)]
pub(crate) enum Bterm {
    Atom(Atom),
    True,
    False,
    /// A free Bool, by its index in the model's `bool_vars`.
    BoolVar(usize),
    Not(Box<Bterm>),
    And(Vec<Bterm>),
    Or(Vec<Bterm>),
    Xor(Vec<Bterm>),
    Itt(Box<Bterm>, Box<Bterm>, Box<Bterm>),
    Imp(Box<Bterm>, Box<Bterm>),
    /// Equality of two Boolean subterms.
    Eq(Box<Bterm>, Box<Bterm>),
}

/// Reads one file from disk and converts it to the model.
pub(crate) fn read_file(path: &str) -> Result<FileModel, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    read_text(&text)
}

/// Converts the text of one file to the model.
pub(crate) fn read_text(text: &str) -> Result<FileModel, String> {
    let forms: Vec<Form> = read_forms(text)?
        .iter()
        .map(|form| to_form(form, text))
        .collect::<Result<Vec<Form>, String>>()?;
    let mut string_vars: Vec<String> = Vec::new();
    let mut bool_vars: Vec<String> = Vec::new();
    let mut asserts: Vec<Form> = Vec::new();
    let mut status: Option<String> = None;
    for form in &forms {
        let head = form.head().unwrap_or("");
        match head {
            "declare-const" => {
                let Some(items) = form.args() else {
                    return Err("a declare-const without arguments".into());
                };
                if items.len() != 2 {
                    return Err("a declare-const with the wrong arity".into());
                }
                declare(
                    &mut string_vars,
                    &mut bool_vars,
                    items[0].sym_text(),
                    items[1].sym_text(),
                )?;
            }
            "declare-fun" => {
                let Some(items) = form.args() else {
                    return Err("a declare-fun without arguments".into());
                };
                if items.len() != 3 {
                    return Err("a declare-fun with the wrong arity".into());
                }
                let Form::List(domain) = &items[1] else {
                    return Err("a declare-fun without a domain list".into());
                };
                if !domain.is_empty() {
                    return Err("a declare-fun with a domain".into());
                }
                declare(
                    &mut string_vars,
                    &mut bool_vars,
                    items[0].sym_text(),
                    items[2].sym_text(),
                )?;
            }
            "define-fun" => return Err("a define-fun".into()),
            "assert" => {
                let body = form
                    .args()
                    .and_then(|a| a.first())
                    .ok_or("an assert without a body")?
                    .clone();
                asserts.push(expand_let(&body, 0)?);
            }
            "set-info" => {
                status = set_info_status(form).or(status);
            }
            _ => {}
        }
    }
    if string_vars.is_empty() {
        return Err("no string variable".into());
    }

    // Eliminate the Bool constants defined exactly once by an equality.
    let (asserts, enum_bools) = eliminate_bools(asserts, &bool_vars)?;

    // Pin the string variables constrained by exactly one equality with a
    // constant; substitute the pin word everywhere.
    let (asserts, pins) = pin_strings(asserts, &string_vars)?;

    // Lower the asserts to Boolean terms, interning the expressions.
    let mut exps: Vec<RegExpr> = Vec::new();
    let mut lowered: Vec<Bterm> = Vec::new();
    for (i, form) in asserts.iter().enumerate() {
        let term = lower(form, i, &string_vars, &bool_vars, &mut exps)?;
        if bterm_var_count(&term) > 1 {
            return Err("an assert naming two string variables".into());
        }
        lowered.push(term);
    }

    Ok(FileModel {
        string_vars,
        bool_vars,
        enum_bools,
        asserts: lowered,
        exps,
        pins,
        status,
    })
}

/// Records one declaration; the sort must be String or Bool.
fn declare(
    string_vars: &mut Vec<String>,
    bool_vars: &mut Vec<String>,
    name: Option<&str>,
    sort: Option<&str>,
) -> Result<(), String> {
    let Some(name) = name else {
        return Err("a declaration without a name".into());
    };
    let Some(sort) = sort else {
        return Err("a declaration without a sort".into());
    };
    match sort {
        "String" => {
            if string_vars.iter().any(|v| v == name) {
                return Err(format!("a double declaration: {name}"));
            }
            string_vars.push(name.to_owned());
        }
        "Bool" => {
            if bool_vars.iter().any(|v| v == name) {
                return Err(format!("a double declaration: {name}"));
            }
            bool_vars.push(name.to_owned());
        }
        other => return Err(format!("a sort the reader does not read: {other}")),
    }
    Ok(())
}

/// The value of a `set-info :status` command, if this is one.
fn set_info_status(form: &Form) -> Option<String> {
    let Form::List(items) = form else {
        return None;
    };
    if !items.first().is_some_and(|head| head.reserved("set-info")) {
        return None;
    }
    let key = items.get(1).and_then(Form::atom_text)?;
    if key != ":status" {
        return None;
    }
    items.get(2).and_then(Form::sym_text).map(str::to_owned)
}

/// Reads the whole source into S-expressions.
fn read_forms(text: &str) -> Result<Vec<SExpr>, String> {
    let mut reader = SExprReader::new(text);
    reader
        .feed(text.as_bytes())
        .map_err(|e| format!("a source read error: {e:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader
            .next_form()
            .map_err(|e| format!("a source read error: {e:?}"))?
        {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::NeedMore => {
                return Err("the form reader asked for more after the whole source".into())
            }
            ReadOutcome::Eof => break,
        }
    }
    Ok(forms)
}

/// The word of a string-literal atom, by the elaboration decoder's SMT-LIB
/// 2.6 rules; `source` is the text the atom's span points into.
pub(super) fn string_literal(expr: &SExpr, source: &str) -> Result<Vec<CodePoint>, String> {
    let syntax = Syntax::from_tree(expr);
    let NodeKind::Atom(token) = syntax.root().kind() else {
        return Err("a string literal that is not an atom".into());
    };
    let (values, _) = decode_string(token, source)
        .map_err(|error| format!("an invalid string literal: {error:?}"))?;
    Ok(values
        .iter()
        .map(|value| {
            CodePoint::new(*value).expect("the shared decoder restricts string code points")
        })
        .collect())
}

/// One S-expression to its decoded form.
pub(super) fn to_form(expr: &SExpr, source: &str) -> Result<Form, String> {
    match &expr.kind {
        SExprKind::Atom(token) => match token.kind {
            TokenKind::String => Ok(Form::Str(string_literal(expr, source)?)),
            TokenKind::OpenParen | TokenKind::CloseParen => {
                Err("a parenthesis token where an atom was expected".into())
            }
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => Ok(Form::Sym(token.text.clone())),
            TokenKind::Numeral => Ok(Form::Num(token.text.clone())),
            TokenKind::Reserved => Ok(Form::Reserved(token.text.clone())),
            TokenKind::Keyword => Ok(Form::Keyword(token.text.clone())),
            TokenKind::Decimal | TokenKind::Binary | TokenKind::Hexadecimal => {
                Ok(Form::OtherLiteral(token.text.clone()))
            }
        },
        SExprKind::List(items) => Ok(Form::List(
            items
                .iter()
                .map(|form| to_form(form, source))
                .collect::<Result<Vec<Form>, String>>()?,
        )),
    }
}
