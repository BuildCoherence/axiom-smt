//! A reader of SMT-LIB scripts into the slice's script form, for the
//! census and the generated tests: string and integer constants,
//! memberships, word literals, lengths and linear integer arithmetic
//! under the Boolean connectives. Anything else is an error naming it.

use std::collections::HashMap;

use super::{Formula, IntRelation, IntTerm, Piece, Script};
use crate::engine::strings::replay_reader::string_literal;
use crate::engine::strings::RegExpr;
use crate::exact::ExactInteger;
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use crate::regular_language::CodePoint;

/// The deepest term the reader lowers.
const MAX_DEPTH: usize = 2048;
/// The most nodes a `let` expansion may produce.
const MAX_EXPANDED: usize = 1_000_000;

#[derive(Clone, Debug)]
enum Form {
    Sym(String),
    Str(Vec<CodePoint>),
    Num(ExactInteger),
    List(Vec<Form>),
}

impl Form {
    fn head(&self) -> Option<&str> {
        match self {
            Form::List(items) => match items.first() {
                Some(Form::Sym(s)) => Some(s),
                _ => None,
            },
            _ => None,
        }
    }

    fn args(&self) -> &[Form] {
        match self {
            Form::List(items) if !items.is_empty() => &items[1..],
            _ => &[],
        }
    }
}

/// A read script and its declared status.
pub(super) struct ReadScript {
    pub(super) script: Script,
    pub(super) status: Option<String>,
}

#[derive(Clone, Copy)]
enum Declared {
    String(u32),
    Int(u32),
}

struct Lowering {
    names: HashMap<String, Declared>,
}

fn to_form(expr: &SExpr, source: &str) -> Result<Form, String> {
    match &expr.kind {
        SExprKind::Atom(token) => match token.kind {
            TokenKind::String => Ok(Form::Str(string_literal(expr, source)?)),
            TokenKind::Numeral => Ok(Form::Num(ExactInteger::from_rug(
                token.text.parse().map_err(|_| "a numeral".to_string())?,
            ))),
            _ => Ok(Form::Sym(token.text.clone())),
        },
        SExprKind::List(items) => Ok(Form::List(
            items
                .iter()
                .map(|item| to_form(item, source))
                .collect::<Result<_, _>>()?,
        )),
    }
}

/// Expands `let` by parallel substitution, inner bindings shadowing.
fn expand(form: &Form, env: &HashMap<String, Form>, size: &mut usize) -> Result<Form, String> {
    *size += 1;
    if *size > MAX_EXPANDED {
        return Err("a let expansion beyond the bound".into());
    }
    match form {
        Form::Sym(s) => Ok(env.get(s).cloned().unwrap_or_else(|| form.clone())),
        Form::List(items) if form.head() == Some("let") && items.len() == 3 => {
            let Form::List(bindings) = &items[1] else {
                return Err("a let without bindings".into());
            };
            let mut inner = env.clone();
            for binding in bindings {
                match binding {
                    Form::List(pair) if pair.len() == 2 => {
                        let Form::Sym(name) = &pair[0] else {
                            return Err("a let binding without a name".into());
                        };
                        inner.insert(name.clone(), expand(&pair[1], env, size)?);
                    }
                    _ => return Err("a malformed let binding".into()),
                }
            }
            expand(&items[2], &inner, size)
        }
        Form::List(items) => Ok(Form::List(
            items
                .iter()
                .map(|i| expand(i, env, size))
                .collect::<Result<_, _>>()?,
        )),
        other => Ok(other.clone()),
    }
}

impl Lowering {
    fn string_var(&self, form: &Form) -> Option<u32> {
        match form {
            Form::Sym(s) => match self.names.get(s) {
                Some(Declared::String(x)) => Some(*x),
                _ => None,
            },
            _ => None,
        }
    }

    fn is_string(&self, form: &Form) -> bool {
        match form {
            Form::Str(_) => true,
            Form::Sym(_) => self.string_var(form).is_some(),
            Form::List(_) => matches!(
                form.head(),
                Some(
                    "str.++"
                        | "str.at"
                        | "str.substr"
                        | "str.replace"
                        | "str.replace_all"
                        | "str.from_int"
                        | "str.from_code"
                        | "ite"
                )
            ),
            Form::Num(_) => false,
        }
    }

    fn literal(&self, form: &Form) -> Result<Vec<CodePoint>, String> {
        match form {
            Form::Str(w) => Ok(w.clone()),
            Form::List(_) if form.head() == Some("str.++") => {
                let mut out = Vec::new();
                for part in form.args() {
                    out.extend(self.literal(part)?);
                }
                Ok(out)
            }
            _ => Err("a string term that is not a literal".into()),
        }
    }

    /// The pieces of a concatenation of variables and literals, nested
    /// concatenations flattened, adjacent literals joined and empty ones
    /// dropped; any other string term is not read.
    fn pieces(&self, form: &Form, depth: usize, out: &mut Vec<Piece>) -> Result<(), String> {
        if depth > MAX_DEPTH {
            return Err("a term beyond the depth bound".into());
        }
        match (form, form.head()) {
            (Form::Str(word), _) => {
                if let Some(Piece::Word(last)) = out.last_mut() {
                    last.extend(word);
                } else if !word.is_empty() {
                    out.push(Piece::Word(word.clone()));
                }
            }
            (_, Some("str.++")) => {
                for part in form.args() {
                    self.pieces(part, depth + 1, out)?;
                }
            }
            _ => match self.string_var(form) {
                Some(var) => out.push(Piece::Var(var)),
                None => return Err("a membership of a string term".into()),
            },
        }
        Ok(())
    }

    fn word_relation(&self, a: &Form, b: &Form) -> Result<Formula, String> {
        match (self.string_var(a), self.string_var(b)) {
            (Some(_), Some(_)) => Err("a word equation".into()),
            (Some(var), None) => Ok(Formula::WordIs {
                var,
                word: self.literal(b)?,
            }),
            (None, Some(var)) => Ok(Formula::WordIs {
                var,
                word: self.literal(a)?,
            }),
            (None, None) => Ok(Formula::Bool(self.literal(a)? == self.literal(b)?)),
        }
    }

    /// The pairwise chain `a0 r a1`, `a1 r a2`, ... as a conjunction.
    fn chain(&self, args: &[Form], relation: IntRelation, depth: usize) -> Result<Formula, String> {
        if args.len() < 2 {
            return Err("a comparison with fewer than two operands".into());
        }
        let terms = args
            .iter()
            .map(|a| self.term(a, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        let mut parts: Vec<Formula> = terms
            .windows(2)
            .map(|w| Formula::Compare(w[0].clone(), relation, w[1].clone()))
            .collect();
        Ok(if parts.len() == 1 {
            parts.pop().expect("one part")
        } else {
            Formula::And(parts)
        })
    }

    fn formula(&self, form: &Form, depth: usize) -> Result<Formula, String> {
        if depth > MAX_DEPTH {
            return Err("a term beyond the depth bound".into());
        }
        let args = form.args();
        let sub = |f: &Form| self.formula(f, depth + 1);
        match (form, form.head()) {
            (Form::Sym(s), _) if s == "true" => Ok(Formula::Bool(true)),
            (Form::Sym(s), _) if s == "false" => Ok(Formula::Bool(false)),
            (_, Some("and")) => Ok(Formula::And(
                args.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("or")) => Ok(Formula::Or(args.iter().map(sub).collect::<Result<_, _>>()?)),
            (_, Some("not")) if args.len() == 1 => Ok(Formula::Not(Box::new(sub(&args[0])?))),
            (_, Some("=>")) if args.len() == 2 => Ok(Formula::Or(vec![
                Formula::Not(Box::new(sub(&args[0])?)),
                sub(&args[1])?,
            ])),
            (_, Some("=")) if args.len() == 2 && self.is_string(&args[0]) => {
                self.word_relation(&args[0], &args[1])
            }
            (_, Some("distinct")) if args.len() == 2 && self.is_string(&args[0]) => Ok(
                Formula::Not(Box::new(self.word_relation(&args[0], &args[1])?)),
            ),
            (_, Some("=")) => self.chain(args, IntRelation::Eq, depth),
            (_, Some("distinct")) if args.len() == 2 => {
                self.chain(args, IntRelation::Distinct, depth)
            }
            (_, Some("<=")) => self.chain(args, IntRelation::Le, depth),
            (_, Some("<")) => self.chain(args, IntRelation::Lt, depth),
            (_, Some(">=")) => self.chain(args, IntRelation::Ge, depth),
            (_, Some(">")) => self.chain(args, IntRelation::Gt, depth),
            (_, Some("str.in_re")) if args.len() == 2 => match self.string_var(&args[0]) {
                Some(var) => Ok(Formula::InRe {
                    var,
                    language: self.regex(&args[1], depth + 1)?,
                }),
                None => {
                    let mut pieces = Vec::new();
                    self.pieces(&args[0], depth + 1, &mut pieces)?;
                    let language = self.regex(&args[1], depth + 1)?;
                    Ok(match pieces[..] {
                        [Piece::Var(var)] => Formula::InRe { var, language },
                        _ => Formula::InConcat { pieces, language },
                    })
                }
            },
            (_, head) => Err(format!("a Boolean term the reader does not read: {head:?}")),
        }
    }

    fn term(&self, form: &Form, depth: usize) -> Result<IntTerm, String> {
        if depth > MAX_DEPTH {
            return Err("a term beyond the depth bound".into());
        }
        let args = form.args();
        let sub = |f: &Form| self.term(f, depth + 1);
        match (form, form.head()) {
            (Form::Num(n), _) => Ok(IntTerm::Const(n.clone())),
            (Form::Sym(s), _) => match self.names.get(s) {
                Some(Declared::Int(i)) => Ok(IntTerm::Var(*i)),
                _ => Err(format!("an integer symbol the reader does not read: {s}")),
            },
            (_, Some("str.len")) if args.len() == 1 => match self.string_var(&args[0]) {
                Some(x) => Ok(IntTerm::Len(x)),
                None => Err("a length of a string term".into()),
            },
            (_, Some("+")) => Ok(IntTerm::Add(
                args.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("-")) if args.len() == 1 => Ok(IntTerm::Neg(Box::new(sub(&args[0])?))),
            (_, Some("-")) => Ok(IntTerm::Sub(
                args.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("*")) => Ok(IntTerm::Mul(
                args.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, head) => Err(format!(
                "an integer term the reader does not read: {head:?}"
            )),
        }
    }

    fn count(form: &Form) -> Result<u32, String> {
        match form {
            Form::Num(n) => n
                .as_small()
                .and_then(|v| u32::try_from(v).ok())
                .ok_or_else(|| "a repetition count beyond the bound".to_string()),
            _ => Err("a repetition count that is not a numeral".into()),
        }
    }

    fn regex(&self, form: &Form, depth: usize) -> Result<RegExpr, String> {
        if depth > MAX_DEPTH {
            return Err("a term beyond the depth bound".into());
        }
        let args = form.args();
        let sub = |f: &Form| self.regex(f, depth + 1);
        let fold = |make: fn(Box<RegExpr>, Box<RegExpr>) -> RegExpr| -> Result<RegExpr, String> {
            let mut it = args.iter();
            let mut acc = sub(it.next().ok_or("an operator without operands")?)?;
            for next in it {
                acc = make(Box::new(acc), Box::new(sub(next)?));
            }
            Ok(acc)
        };
        let one = || -> Result<Box<RegExpr>, String> {
            match args {
                [a] => Ok(Box::new(sub(a)?)),
                _ => Err("a unary operator with another operand count".into()),
            }
        };
        match (form, form.head()) {
            (Form::Sym(s), _) if s == "re.none" => Ok(RegExpr::None),
            (Form::Sym(s), _) if s == "re.all" => Ok(RegExpr::All),
            (Form::Sym(s), _) if s == "re.allchar" => Ok(RegExpr::AllChar),
            (_, Some("str.to_re")) if args.len() == 1 => Ok(RegExpr::ToRe {
                word: self.literal(&args[0])?,
            }),
            (_, Some("re.range")) if args.len() == 2 => {
                match (
                    self.literal(&args[0])?.as_slice(),
                    self.literal(&args[1])?.as_slice(),
                ) {
                    ([lo], [hi]) => Ok(RegExpr::Range { lo: *lo, hi: *hi }),
                    _ => Ok(RegExpr::None),
                }
            }
            (_, Some("re.++")) => fold(|e0, e1| RegExpr::Concat { e0, e1 }),
            (_, Some("re.union")) => fold(|e0, e1| RegExpr::Union { e0, e1 }),
            (_, Some("re.inter")) => fold(|e0, e1| RegExpr::Inter { e0, e1 }),
            (_, Some("re.diff")) if args.len() == 2 => fold(|e0, e1| RegExpr::Diff { e0, e1 }),
            (_, Some("re.*")) => Ok(RegExpr::Star(one()?)),
            (_, Some("re.+")) => Ok(RegExpr::Plus(one()?)),
            (_, Some("re.opt")) => Ok(RegExpr::Opt(one()?)),
            (_, Some("re.comp")) => Ok(RegExpr::Comp(one()?)),
            (Form::List(items), None) if args.len() == 1 => match &items[0] {
                Form::List(index) if index.len() >= 3 => match (&index[0], &index[1]) {
                    (Form::Sym(u), Form::Sym(op)) if u == "_" && op == "re.loop" => {
                        let lower = Self::count(&index[2])?;
                        let upper = Self::count(index.get(3).ok_or("a loop without an upper")?)?;
                        Ok(RegExpr::Loop {
                            lower,
                            upper,
                            base: Box::new(sub(&args[0])?),
                        })
                    }
                    (Form::Sym(u), Form::Sym(op)) if u == "_" && op == "re.^" => Ok(RegExpr::Pow {
                        exponent: Self::count(&index[2])?,
                        base: Box::new(sub(&args[0])?),
                    }),
                    _ => Err("an indexed operator the reader does not read".into()),
                },
                _ => Err("a regular expression the reader does not read".into()),
            },
            (_, head) => Err(format!(
                "a regular expression the reader does not read: {head:?}"
            )),
        }
    }
}

/// Reads a script: declarations, assertions, and the declared status.
pub(super) fn read_script(text: &str) -> Result<ReadScript, String> {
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
            ReadOutcome::Item(form) => forms.push(to_form(&form, text)?),
            ReadOutcome::NeedMore => return Err("an unterminated form".into()),
            ReadOutcome::Eof => break,
        }
    }
    let mut lowering = Lowering {
        names: HashMap::new(),
    };
    let mut script = Script::default();
    let mut status = None;
    for form in &forms {
        let args = form.args();
        match form.head() {
            Some("declare-const") | Some("declare-fun") => {
                let (name, sort) = match (form.head(), args) {
                    (Some("declare-const"), [Form::Sym(n), Form::Sym(s)]) => (n, s),
                    (Some("declare-fun"), [Form::Sym(n), Form::List(d), Form::Sym(s)])
                        if d.is_empty() =>
                    {
                        (n, s)
                    }
                    _ => return Err("a declaration the reader does not read".into()),
                };
                let declared = match sort.as_str() {
                    "String" => {
                        script.string_vars += 1;
                        Declared::String(script.string_vars - 1)
                    }
                    "Int" => {
                        script.int_vars += 1;
                        Declared::Int(script.int_vars - 1)
                    }
                    other => return Err(format!("a constant of sort {other}")),
                };
                lowering.names.insert(name.clone(), declared);
            }
            Some("assert") if args.len() == 1 => {
                let mut size = 0;
                let expanded = expand(&args[0], &HashMap::new(), &mut size)?;
                script.assertions.push(lowering.formula(&expanded, 0)?);
            }
            Some("set-info") => {
                if let [Form::Sym(key), Form::Sym(value)] = args {
                    if key == ":status" {
                        status = Some(value.clone());
                    }
                }
            }
            Some("set-logic" | "set-option" | "check-sat" | "exit" | "get-model") => {}
            other => return Err(format!("a command the reader does not read: {other:?}")),
        }
    }
    Ok(ReadScript { script, status })
}
