//! The slice's reader of a lowered script: the declarations and the
//! `let`-expanded assertion forms the strings front keeps, read into the
//! slice's script form. String and integer constants, memberships, word
//! literals, lengths and linear integer arithmetic under the Boolean
//! connectives are read; anything else is an error naming it. Regular
//! expressions are read by the stabilization reader's own reading, so both
//! deciders take the same language for the same form.

use super::{Formula, IntRelation, IntTerm, Piece, Script};
use crate::engine::hash::FxHashMap;
use crate::engine::strings::form::Form;
use crate::engine::strings::script::Lowered;
use crate::engine::strings::stab_reader::read_expr;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

/// The deepest term the reader lowers.
const MAX_DEPTH: u32 = 2048;

/// Where a declared constant lives in the slice's script: the index of a
/// string variable or of an integer variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    String(u32),
    Int(u32),
}

/// A lowered script read into the slice: the script and, per declaration
/// in declaration order, its slot.
#[derive(Clone, Debug)]
pub(crate) struct LengthScript {
    pub(crate) script: Script,
    pub(crate) slots: Vec<Slot>,
}

impl LengthScript {
    /// Whether the script states anything about integers: an integer
    /// constant or a comparison. A script without either is a string
    /// script, which the slice leaves to the other deciders.
    pub(crate) fn has_integers(&self) -> bool {
        self.script.int_vars > 0 || self.script.assertions.iter().any(mentions_integer)
    }
}

fn mentions_integer(formula: &Formula) -> bool {
    let mut stack = vec![formula];
    while let Some(f) = stack.pop() {
        match f {
            Formula::Compare(..) => return true,
            Formula::Not(inner) => stack.push(inner),
            Formula::And(parts) | Formula::Or(parts) => stack.extend(parts),
            Formula::Bool(_)
            | Formula::InRe { .. }
            | Formula::InConcat { .. }
            | Formula::WordIs { .. } => {}
        }
    }
    false
}

/// Reads the lowered script into the slice's form.
pub(crate) fn script_of(lowered: &Lowered) -> Result<LengthScript, String> {
    let mut script = Script::default();
    let mut slots = Vec::with_capacity(lowered.declarations.len());
    let mut names: FxHashMap<&str, Slot> = FxHashMap::default();
    for declaration in &lowered.declarations {
        let slot = match declaration.sort.sym_text() {
            Some("String") => {
                let slot = Slot::String(script.string_vars);
                script.string_vars = script
                    .string_vars
                    .checked_add(1)
                    .ok_or("too many string constants")?;
                slot
            }
            Some("Int") => {
                let slot = Slot::Int(script.int_vars);
                script.int_vars = script
                    .int_vars
                    .checked_add(1)
                    .ok_or("too many integer constants")?;
                slot
            }
            _ => return Err(format!("a constant of sort {:?}", declaration.sort)),
        };
        names.insert(declaration.name.as_str(), slot);
        slots.push(slot);
    }
    let reader = Reader { names };
    for assertion in &lowered.assertions {
        script.assertions.push(reader.formula(assertion, 0)?);
    }
    Ok(LengthScript { script, slots })
}

struct Reader<'a> {
    names: FxHashMap<&'a str, Slot>,
}

/// The arguments of a list form; none for an atom or a bare head.
fn args(form: &Form) -> &[Form] {
    form.args().unwrap_or(&[])
}

fn deeper(depth: u32) -> Result<u32, String> {
    if depth >= MAX_DEPTH {
        return Err("a term beyond the depth bound".into());
    }
    Ok(depth + 1)
}

/// A numeral's value; any other symbol is not one.
fn numeral(text: &str) -> Option<ExactInteger> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    ExactInteger::parse(text).ok()
}

impl Reader<'_> {
    fn string_var(&self, form: &Form) -> Option<u32> {
        match self.names.get(form.sym_text()?) {
            Some(Slot::String(x)) => Some(*x),
            _ => None,
        }
    }

    fn is_string(&self, form: &Form) -> bool {
        match form {
            Form::Str(_) => true,
            Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => false,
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
        }
    }

    /// The word of a literal, or of a concatenation of literals.
    fn literal(&self, form: &Form, depth: u32) -> Result<Vec<CodePoint>, String> {
        let depth = deeper(depth)?;
        match form {
            Form::Str(word) => Ok(word.clone()),
            Form::List(_) if form.head() == Some("str.++") => {
                let mut out = Vec::new();
                for part in args(form) {
                    out.extend(self.literal(part, depth)?);
                }
                Ok(out)
            }
            _ => Err("a string term that is not a literal".into()),
        }
    }

    /// The pieces of a concatenation of variables and literals, nested
    /// concatenations flattened, adjacent literals joined and empty ones
    /// dropped; any other string term is not read.
    fn pieces(&self, form: &Form, depth: u32, out: &mut Vec<Piece>) -> Result<(), String> {
        let depth = deeper(depth)?;
        match (form, form.head()) {
            (Form::Str(word), _) => {
                if let Some(Piece::Word(last)) = out.last_mut() {
                    last.extend(word);
                } else if !word.is_empty() {
                    out.push(Piece::Word(word.clone()));
                }
            }
            (_, Some("str.++")) => {
                for part in args(form) {
                    self.pieces(part, depth, out)?;
                }
            }
            _ => match self.string_var(form) {
                Some(var) => out.push(Piece::Var(var)),
                None => return Err("a membership of a string term".into()),
            },
        }
        Ok(())
    }

    fn word_relation(&self, a: &Form, b: &Form, depth: u32) -> Result<Formula, String> {
        match (self.string_var(a), self.string_var(b)) {
            (Some(_), Some(_)) => Err("a word equation".into()),
            (Some(var), None) => Ok(Formula::WordIs {
                var,
                word: self.literal(b, depth)?,
            }),
            (None, Some(var)) => Ok(Formula::WordIs {
                var,
                word: self.literal(a, depth)?,
            }),
            (None, None) => Ok(Formula::Bool(
                self.literal(a, depth)? == self.literal(b, depth)?,
            )),
        }
    }

    /// The pairwise chain `a0 r a1`, `a1 r a2`, ... as a conjunction.
    fn chain(
        &self,
        operands: &[Form],
        relation: IntRelation,
        depth: u32,
    ) -> Result<Formula, String> {
        if operands.len() < 2 {
            return Err("a comparison with fewer than two operands".into());
        }
        let terms = operands
            .iter()
            .map(|a| self.term(a, depth))
            .collect::<Result<Vec<_>, _>>()?;
        let mut parts: Vec<Formula> = terms
            .windows(2)
            .map(|w| Formula::Compare(w[0].clone(), relation, w[1].clone()))
            .collect();
        Ok(match parts.len() {
            1 => parts.remove(0),
            _ => Formula::And(parts),
        })
    }

    fn formula(&self, form: &Form, depth: u32) -> Result<Formula, String> {
        let depth = deeper(depth)?;
        let operands = args(form);
        let sub = |f: &Form| self.formula(f, depth);
        match (form, form.head()) {
            (Form::Sym(s), _) if s == "true" => Ok(Formula::Bool(true)),
            (Form::Sym(s), _) if s == "false" => Ok(Formula::Bool(false)),
            (_, Some("and")) => Ok(Formula::And(
                operands.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("or")) => Ok(Formula::Or(
                operands.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("not")) if operands.len() == 1 => {
                Ok(Formula::Not(Box::new(sub(&operands[0])?)))
            }
            (_, Some("=>")) if operands.len() == 2 => Ok(Formula::Or(vec![
                Formula::Not(Box::new(sub(&operands[0])?)),
                sub(&operands[1])?,
            ])),
            (_, Some("=")) if operands.len() == 2 && self.is_string(&operands[0]) => {
                self.word_relation(&operands[0], &operands[1], depth)
            }
            (_, Some("distinct")) if operands.len() == 2 && self.is_string(&operands[0]) => {
                Ok(Formula::Not(Box::new(self.word_relation(
                    &operands[0],
                    &operands[1],
                    depth,
                )?)))
            }
            (_, Some("=")) => self.chain(operands, IntRelation::Eq, depth),
            (_, Some("distinct")) if operands.len() == 2 => {
                self.chain(operands, IntRelation::Distinct, depth)
            }
            (_, Some("<=")) => self.chain(operands, IntRelation::Le, depth),
            (_, Some("<")) => self.chain(operands, IntRelation::Lt, depth),
            (_, Some(">=")) => self.chain(operands, IntRelation::Ge, depth),
            (_, Some(">")) => self.chain(operands, IntRelation::Gt, depth),
            (_, Some("str.in_re")) if operands.len() == 2 => {
                let language = read_expr(&operands[1], depth)?;
                match self.string_var(&operands[0]) {
                    Some(var) => Ok(Formula::InRe { var, language }),
                    None => {
                        let mut pieces = Vec::new();
                        self.pieces(&operands[0], depth, &mut pieces)?;
                        Ok(match pieces[..] {
                            [Piece::Var(var)] => Formula::InRe { var, language },
                            _ => Formula::InConcat { pieces, language },
                        })
                    }
                }
            }
            (_, head) => Err(format!("a Boolean term the reader does not read: {head:?}")),
        }
    }

    fn term(&self, form: &Form, depth: u32) -> Result<IntTerm, String> {
        let depth = deeper(depth)?;
        let operands = args(form);
        let sub = |f: &Form| self.term(f, depth);
        match (form, form.head()) {
            (Form::Num(s), _) => numeral(s)
                .map(IntTerm::Const)
                .ok_or_else(|| "a malformed numeral".into()),
            (Form::Sym(s), _) => match self.names.get(s.as_str()) {
                Some(Slot::Int(i)) => Ok(IntTerm::Var(*i)),
                _ => Err(format!("an integer symbol the reader does not read: {s}")),
            },
            (_, Some("str.len")) if operands.len() == 1 => match self.string_var(&operands[0]) {
                Some(x) => Ok(IntTerm::Len(x)),
                None => Err("a length of a string term".into()),
            },
            (_, Some("+")) => Ok(IntTerm::Add(
                operands.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("-")) if operands.len() == 1 => Ok(IntTerm::Neg(Box::new(sub(&operands[0])?))),
            (_, Some("-")) => Ok(IntTerm::Sub(
                operands.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, Some("*")) => Ok(IntTerm::Mul(
                operands.iter().map(sub).collect::<Result<_, _>>()?,
            )),
            (_, head) => Err(format!(
                "an integer term the reader does not read: {head:?}"
            )),
        }
    }
}

#[cfg(test)]
#[path = "lowered_tests.rs"]
mod tests;
