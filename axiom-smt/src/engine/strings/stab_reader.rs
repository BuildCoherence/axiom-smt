//! The reader for word-equation-shaped scripts: it converts a lowered
//! script into the system the stabilization decision works on, and refuses
//! every script that falls outside the shapes it reads. No answer is ever
//! produced for a refused script.
//!
//! The shapes read: a conjunction of asserts (a single atom, or an `and`),
//! each atom a word equation `(= A B)` where each side is a `str.++`
//! concatenation of string variables and string constants, or a membership
//! `(str.in_re v R)` (or its negation) on a single string variable in a
//! regular expression. `let` bindings are expanded by the lowering front.
//!
//! A guarded character-replacement chain with a pinned endpoint and one pinned
//! source substring is also read, retaining all original assertions for rechecking.
//!
//! Everything else is refused with a reason: a sort other than String or
//! Bool, a domain on a declaration, a define-fun, a length term, an extended
//! function, a term (a concatenation) where a single variable was expected in
//! a membership, a disequation, a free Boolean, and any Boolean structure
//! other than a conjunction of positive atoms (`or`, `ite`, `xor`, `->`).

use super::form::Form;
#[cfg(test)]
use super::script::Declined;
use super::script::Lowered;
use super::stab::{Equation, Membership, Piece, System};
use crate::engine::hash::FxHashMap;
use crate::engine::strings::RegExpr;
#[cfg(test)]
use crate::reader::SExpr;
use crate::regular_language::CodePoint;

/// Reads one file from disk and converts it to the system.
#[cfg(test)]
pub(crate) fn read_file(path: &str) -> Result<Problem, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    read_problem(&text)
}

/// The original equation fragment or a guarded exact replacement inverse language.
#[derive(Debug)]
pub(crate) enum Problem {
    Equations(System),
    Letters(super::stab_letter::LetterSystem),
}

/// Preserves the equation reader and tries the guarded replacement fragment on refusal.
pub(crate) fn problem_of(lowered: &Lowered) -> Result<Problem, String> {
    match system_of(lowered) {
        Ok(system) => Ok(Problem::Equations(system)),
        Err(original) => super::stab_letter_reader::letters_of(lowered)
            .map(Problem::Letters)
            .map_err(|_| original),
    }
}

/// The script text lowered with a control that never stops; a decline is
/// its reason.
#[cfg(test)]
pub(crate) fn lowered_text(text: &str) -> Result<Lowered, String> {
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    super::script::lower_script(text, &control).map_err(|declined| match declined {
        Declined::Outside(reason) => reason,
        Declined::Stopped(reason) => format!("stopped: {reason:?}"),
    })
}

/// The problem of one script text.
#[cfg(test)]
pub(crate) fn read_problem(text: &str) -> Result<Problem, String> {
    problem_of(&lowered_text(text)?)
}

/// Converts the text of one script to the system.
#[cfg(test)]
pub(crate) fn read_text(text: &str) -> Result<System, String> {
    system_of(&lowered_text(text)?)
}

/// The declared String variables: their count and each name's index.
struct Names {
    count: usize,
    index: FxHashMap<String, usize>,
}

impl Names {
    fn position(&self, name: &str) -> Option<usize> {
        self.index.get(name).copied()
    }
}

/// Converts a lowered script to the system.
pub(crate) fn system_of(lowered: &Lowered) -> Result<System, String> {
    let mut string_vars = Names {
        count: 0,
        index: FxHashMap::default(),
    };
    for declaration in &lowered.declarations {
        record_declare(
            &mut string_vars,
            Some(&declaration.name),
            declaration.sort.sym_text(),
        )?;
    }
    let mut atoms: Vec<Atom> = Vec::new();
    for assertion in &lowered.assertions {
        atoms.extend(parse_assert(assertion, &string_vars)?);
    }
    if atoms.is_empty() {
        return Err("no assert".into());
    }
    build_system(string_vars.count, &atoms)
}

/// Records one declaration: a String variable is kept, a Bool is refused
/// (this reader is for word equations and memberships, no free Booleans), and
/// any other sort is refused.
fn record_declare(
    string_vars: &mut Names,
    name: Option<&str>,
    sort: Option<&str>,
) -> Result<(), String> {
    let (name, sort) = (
        name.ok_or("a declaration without a name")?,
        sort.ok_or("a declaration without a sort")?,
    );
    match sort {
        "String" => {
            if string_vars.index.contains_key(name) {
                return Err(format!("a duplicate declaration of {name}"));
            }
            string_vars.index.insert(name.to_owned(), string_vars.count);
            string_vars.count += 1;
            Ok(())
        }
        "Bool" => Err("a Bool declaration".into()),
        other => Err(format!("a declaration with the sort {other}")),
    }
}

/// One atom of the system: a word equation or a membership.
enum Atom {
    Eq {
        lhs: Vec<(usize, Vec<CodePoint>)>,
        rhs: Vec<(usize, Vec<CodePoint>)>,
    },
    Mem {
        var: usize,
        expr: RegExpr,
        positive: bool,
    },
}

/// Parses one assert into the atoms of the conjunction it is: a single atom,
/// or the conjuncts of an `and`. Any other Boolean structure is refused.
fn parse_assert(form: &Form, string_vars: &Names) -> Result<Vec<Atom>, String> {
    let is_bool_var = |f: &Form| {
        f.sym_text()
            .is_some_and(|t| string_vars.position(t).is_none())
    };
    let is_and = form.head() == Some("and");
    if is_and {
        let conjuncts = form.args().ok_or("an and without conjuncts")?;
        if conjuncts.is_empty() {
            return Err("an and with no conjuncts".into());
        }
        let mut out = Vec::new();
        for c in conjuncts {
            out.push(parse_atom(c, string_vars, is_bool_var)?);
        }
        return Ok(out);
    }
    Ok(vec![parse_atom(form, string_vars, is_bool_var)?])
}

/// Parses one atom of the conjunction: a word equation or a membership.
fn parse_atom(
    form: &Form,
    string_vars: &Names,
    is_bool_var: impl Fn(&Form) -> bool,
) -> Result<Atom, String> {
    // A negation: only a membership may be negated; a negated equation is a
    // disequation, refused.
    if form.head() == Some("not") {
        let inner = form
            .args()
            .ok_or("a not without a body")?
            .first()
            .ok_or("a not without a body")?;
        if is_bool_var(inner) {
            return Err("a negated free Boolean".into());
        }
        if inner.head() == Some("=") {
            return Err("a disequation".into());
        }
        return parse_membership(inner, string_vars, false);
    }
    // A word equation.
    if form.head() == Some("=") {
        let args = form.args().ok_or("an equality without two sides")?;
        if args.len() != 2 {
            return Err("an equality with the wrong arity".into());
        }
        let lhs = flatten_side(&args[0], string_vars)?;
        let rhs = flatten_side(&args[1], string_vars)?;
        if lhs.is_empty() && rhs.is_empty() {
            return Err("an empty equation".into());
        }
        return Ok(Atom::Eq { lhs, rhs });
    }
    // A positive membership.
    parse_membership(form, string_vars, true)
}

/// Parses a membership `(str.in_re v R)` with the given polarity.
fn parse_membership(form: &Form, string_vars: &Names, positive: bool) -> Result<Atom, String> {
    let args = form.args().ok_or("a str.in_re without arguments")?;
    if form.head() != Some("str.in_re") || args.len() != 2 {
        return Err("an unrecognized atom".into());
    }
    let var = single_var(&args[0], string_vars)?;
    let expr = read_expr(&args[1], 0)?;
    Ok(Atom::Mem {
        var,
        expr,
        positive,
    })
}

/// The index of a single string variable, if the form is one.
fn single_var(form: &Form, string_vars: &Names) -> Result<usize, String> {
    match form.sym_text() {
        Some(t) => string_vars
            .position(t)
            .ok_or_else(|| format!("a name that is not a declared string variable: {t}")),
        None => Err("a term where a single string variable was expected".into()),
    }
}

/// Flattens one side of a word equation: a `str.++` concatenation (of any
/// arity) of string variables and string constants, into a list of pieces.
/// A piece is the variable's index or a literal word; an empty literal is
/// dropped. Anything else (a length, an extended function, a membership) is
/// refused.
fn flatten_side(form: &Form, string_vars: &Names) -> Result<Vec<(usize, Vec<CodePoint>)>, String> {
    let mut out: Vec<(usize, Vec<CodePoint>)> = Vec::new();
    flatten(form, string_vars, &mut out)?;
    Ok(out)
}

fn flatten(
    form: &Form,
    string_vars: &Names,
    out: &mut Vec<(usize, Vec<CodePoint>)>,
) -> Result<(), String> {
    // The pieces left to read, the next one last.
    let mut pending = vec![form];
    while let Some(form) = pending.pop() {
        // A string constant.
        if let Some(word) = form.str_chars() {
            if !word.is_empty() {
                out.push((usize::MAX, word.to_vec()));
            }
            continue;
        }
        // A single string variable.
        if let Some(t) = form.sym_text() {
            let Some(i) = string_vars.position(t) else {
                return Err(format!(
                    "a name that is not a declared string variable: {t}"
                ));
            };
            out.push((i, Vec::new()));
            continue;
        }
        // A str.++ concatenation.
        if form.head() == Some("str.++") {
            let args = form.args().ok_or("a str.++ without arguments")?;
            if args.len() < 2 {
                return Err("a str.++ with fewer than two arguments".into());
            }
            pending.extend(args.iter().rev());
            continue;
        }
        return Err("a term that is not a concatenation of variables and constants".into());
    }
    Ok(())
}

/// A variable or atom index as a `u32`: below the variable count or atom
/// count, both of which `build_system` checks fit a `u32`.
fn small_u32(v: usize) -> u32 {
    u32::try_from(v).expect("an index is below a count checked to fit a u32")
}

/// Builds the system: the compact variables, the equations, the
/// memberships.
fn build_system(string_vars: usize, atoms: &[Atom]) -> Result<System, String> {
    let nvars =
        u32::try_from(string_vars).map_err(|e| format!("too many string variables: {e}"))?;
    let _n_atoms = u32::try_from(atoms.len()).map_err(|e| format!("too many atoms: {e}"))?;
    let mut equations: Vec<Equation> = Vec::new();
    let mut memberships: Vec<Membership> = Vec::new();
    for (i, atom) in atoms.iter().enumerate() {
        match atom {
            Atom::Eq { lhs, rhs } => {
                equations.push(Equation {
                    idx: small_u32(i),
                    lhs: pieces(lhs),
                    rhs: pieces(rhs),
                });
            }
            Atom::Mem {
                var,
                expr,
                positive,
            } => {
                memberships.push(Membership {
                    idx: small_u32(i),
                    var: small_u32(*var),
                    expr: expr.clone(),
                    positive: *positive,
                });
            }
        }
    }
    Ok(System {
        nvars,
        equations,
        memberships,
    })
}

/// The flat pieces of one side, as variable pieces or literal pieces.
fn pieces(flat: &[(usize, Vec<CodePoint>)]) -> Vec<Piece> {
    flat.iter()
        .map(|(i, word)| {
            if *i == usize::MAX {
                Piece::Lit(word.clone())
            } else {
                Piece::Var(small_u32(*i))
            }
        })
        .collect()
}

// --- S-expression reading ------------------------------------------------

/// Reads the whole source into S-expressions.
#[cfg(test)]
pub(super) fn read_forms(text: &str) -> Result<Vec<SExpr>, String> {
    super::script::read_forms(text).map_err(|declined| format!("{declined:?}"))
}

/// One code point, checked to the theory's alphabet.
fn cp(value: u32) -> Result<CodePoint, String> {
    CodePoint::new(value).ok_or_else(|| format!("a code point outside the alphabet: {value:#x}"))
}

/// The bound on regular-expression nesting in one membership.
const MAX_EXPR_DEPTH: u32 = 2048;

/// The word denoted by a string term: a string literal, or `str.++` of such
/// terms.
fn concat_word(form: &Form) -> Option<Vec<CodePoint>> {
    match form {
        Form::Str(word) => Some(word.clone()),
        Form::List(items)
            if items.len() == 3 && items.first().and_then(Form::sym_text) == Some("str.++") =>
        {
            let mut out = concat_word(&items[1])?;
            out.extend(concat_word(&items[2])?);
            Some(out)
        }
        _ => None,
    }
}

/// Reads a regular expression: the SMT-LIB RegLan operators, with the
/// indexed spellings `((_ re.loop n1 n2) r)` and `((_ re.^ n) r)`. Every
/// operator takes exactly its arity; `re.++`, `re.union`, `re.inter` and
/// `re.diff` take two or more, folded left. The bound counts the nesting of
/// the expression, not the number of its operators.
pub(super) fn read_expr(form: &Form, depth: u32) -> Result<RegExpr, String> {
    if depth > MAX_EXPR_DEPTH {
        return Err("a regular expression past the depth bound".into());
    }
    let items = match form {
        Form::List(items) => items,
        Form::Sym(name) => {
            return match name.as_str() {
                "re.none" => Ok(RegExpr::None),
                "re.all" => Ok(RegExpr::All),
                "re.allchar" => Ok(RegExpr::AllChar),
                other => Err(format!(
                    "a regular operator the reader does not read: {other}"
                )),
            }
        }
        Form::OtherLiteral(_)
        | Form::Num(_)
        | Form::Reserved(_)
        | Form::Keyword(_)
        | Form::Str(_) => {
            return Err("a bare string where a regular expression was expected".into())
        }
    };
    let Some((head, args)) = items.split_first() else {
        return Err("an empty list as a regular expression".into());
    };
    let read = |arg: &Form| read_expr(arg, depth + 1);
    if let Form::List(indexed) = head {
        // An indexed operator applied to one base.
        let [base] = args else {
            return Err("an indexed regular operator without exactly one base".into());
        };
        let base = Box::new(read(base)?);
        return match &indexed[..] {
            [Form::Reserved(underscore), Form::Sym(op), Form::Num(n)]
                if underscore == "_" && op == "re.^" =>
            {
                Ok(RegExpr::Pow {
                    exponent: numeral(n)?,
                    base,
                })
            }
            [Form::Reserved(underscore), Form::Sym(op), Form::Num(lo), Form::Num(hi)]
                if underscore == "_" && op == "re.loop" =>
            {
                Ok(RegExpr::Loop {
                    lower: numeral(lo)?,
                    upper: numeral(hi)?,
                    base,
                })
            }
            _ => Err("an indexed regular operator the reader does not read".into()),
        };
    }
    let Form::Sym(name) = head else {
        return Err("a bad regular expression head".into());
    };
    let unary = |make: fn(Box<RegExpr>) -> RegExpr| -> Result<RegExpr, String> {
        match args {
            [arg] => Ok(make(Box::new(read(arg)?))),
            _ => Err(format!("a {name} without exactly one argument")),
        }
    };
    match name.as_str() {
        "str.to_re" => {
            let [arg] = args else {
                return Err("a str.to_re without exactly one argument".into());
            };
            let word = concat_word(arg).ok_or_else(|| "a str.to_re of a non-string".to_owned())?;
            Ok(RegExpr::ToRe { word })
        }
        "re.range" => {
            let [lo, hi] = args else {
                return Err("a re.range without two arguments".into());
            };
            let (Some(lo), Some(hi)) = (lo.str_chars(), hi.str_chars()) else {
                return Err("a re.range of a non-literal".into());
            };
            // The standard's range is empty unless both ends are one character.
            Ok(match (lo, hi) {
                ([lo], [hi]) => RegExpr::Range { lo: *lo, hi: *hi },
                _ => RegExpr::None,
            })
        }
        "re.comp" => unary(RegExpr::Comp),
        "re.opt" => unary(RegExpr::Opt),
        "re.*" => unary(RegExpr::Star),
        "re.+" => unary(RegExpr::Plus),
        "re.union" | "re.inter" | "re.++" | "re.diff" => {
            if args.len() < 2 {
                return Err(format!("a {name} with fewer than two arguments"));
            }
            let mut operands = args.iter();
            let mut acc = match operands.next() {
                Some(first) => read(first)?,
                None => return Err(format!("a {name} without arguments")),
            };
            for operand in operands {
                let (e0, e1) = (Box::new(acc), Box::new(read(operand)?));
                acc = match name.as_str() {
                    "re.union" => RegExpr::Union { e0, e1 },
                    "re.inter" => RegExpr::Inter { e0, e1 },
                    "re.diff" => RegExpr::Diff { e0, e1 },
                    _ => RegExpr::Concat { e0, e1 },
                };
            }
            Ok(acc)
        }
        other => Err(format!(
            "a regular operator the reader does not read: {other}"
        )),
    }
}

/// An SMT-LIB numeral that fits a `u32`: `0`, or digits without a leading
/// zero.
fn numeral(text: &str) -> Result<u32, String> {
    let digits = !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
    if !digits || (text.len() > 1 && text.starts_with('0')) {
        return Err(format!("{text} is not a numeral"));
    }
    text.parse()
        .map_err(|e| format!("a bad bound in an indexed operator: {e}"))
}
