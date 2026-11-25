//! The term reader: it expands one script's let bindings, reads its regular
//! expressions, and lowers each assert body to the model's Boolean term.

use super::replay_reader::{Atom, AtomKind, Bterm, Form};
use crate::engine::strings::RegExpr;
use crate::regular_language::CodePoint;

/// The bound on nested let bindings in one assert body.
const MAX_LET_DEPTH: u32 = 64;
/// The bound on regular-expression nesting.
const MAX_EXPR_DEPTH: u32 = 2048;

/// Expands one form's let bindings; the bound names are substituted into the
/// body, nested lets included. The bound counts the nesting of lets, not the
/// size of the term.
pub(crate) fn expand_let(form: &Form, let_depth: u32) -> Result<Form, String> {
    let out = match form {
        Form::List(items)
            if items.len() >= 3 && items.first().is_some_and(|head| head.reserved("let")) =>
        {
            if let_depth + 1 > MAX_LET_DEPTH {
                return Err("let bindings past the depth bound".into());
            }
            let Form::List(pairs) = &items[1] else {
                return Err("a let without a binding list".into());
            };
            let mut body = expand_let(&items[2], let_depth + 1)?;
            for pair in pairs {
                let Form::List(two) = pair else {
                    return Err("a let binding that is not a pair".into());
                };
                if two.len() != 2 {
                    return Err("a let binding that is not a pair".into());
                }
                let Form::Sym(name) = &two[0] else {
                    return Err("a let binding without a name".into());
                };
                body = body.subst(name, &expand_let(&two[1], let_depth + 1)?);
            }
            body
        }
        Form::List(items) => Form::List(
            items
                .iter()
                .map(|item| expand_let(item, let_depth))
                .collect::<Result<Vec<Form>, String>>()?,
        ),
        other => other.clone(),
    };
    Ok(out)
}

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
/// applied spellings of `re.loop` and `re.^`. The bound counts the nesting
/// of the expression, not the number of its operators.
fn read_expr(form: &Form, depth: u32) -> Result<RegExpr, String> {
    if depth > MAX_EXPR_DEPTH {
        return Err("a regular expression past the depth bound".into());
    }
    let Form::List(items) = form else {
        return match form {
            Form::Sym(name) => match name.as_str() {
                "re.none" => Ok(RegExpr::None),
                "re.all" | "re.allcode" | "re.unicode" => Ok(RegExpr::All),
                "re.allchar" => Ok(RegExpr::AllChar),
                other => Err(format!(
                    "a regular operator the reader does not read: {other}"
                )),
            },
            Form::OtherLiteral(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::Str(_) => Err("a bare string where a regular expression was expected".into()),
            Form::List(_) => unreachable!("a list is handled by the let-else"),
        };
    };
    if items.is_empty() {
        return Err("an empty list as a regular expression".into());
    }
    let head = &items[0];
    let args = &items[1..];
    if let Form::Sym(name) = head {
        let one = |i: usize| -> Result<RegExpr, String> {
            let arg = args
                .get(i)
                .ok_or_else(|| format!("an arity-missing regular argument: {name}"))?;
            read_expr(arg, depth + 1)
        };
        let two = |i0: usize, i1: usize| -> Result<(RegExpr, RegExpr), String> {
            Ok((one(i0)?, one(i1)?))
        };
        let e = match name.as_str() {
            "str.to_re" => {
                let Some(arg) = args.first() else {
                    return Err("a str.to_re without an argument".into());
                };
                let word =
                    concat_word(arg).ok_or_else(|| "a str.to_re of a non-string".to_owned())?;
                RegExpr::ToRe { word }
            }
            "re.range" => {
                let lo = args
                    .first()
                    .and_then(Form::str_chars)
                    .and_then(|w| w.first())
                    .copied();
                let hi = args
                    .get(1)
                    .and_then(Form::str_chars)
                    .and_then(|w| w.first())
                    .copied();
                let (Some(lo), Some(hi)) = (lo, hi) else {
                    return Err("a re.range without two one-character strings".into());
                };
                RegExpr::Range { lo, hi }
            }
            "re.comp" => RegExpr::Comp(Box::new(one(0)?)),
            "re.union" | "re.inter" | "re.++" | "re.concat" => {
                // N-ary in the standard: the arguments are folded left to
                // right into the binary operators.
                let rest = args
                    .iter()
                    .map(|a| read_expr(a, depth + 1))
                    .collect::<Result<Vec<RegExpr>, String>>()?;
                if rest.is_empty() {
                    return Err(format!("a {name} without arguments"));
                }
                let mut it = rest.into_iter();
                let first = it.next().expect("the argument list is non-empty");
                it.fold(first, |acc, e| match name.as_str() {
                    "re.union" => RegExpr::Union {
                        e0: Box::new(acc),
                        e1: Box::new(e),
                    },
                    "re.inter" => RegExpr::Inter {
                        e0: Box::new(acc),
                        e1: Box::new(e),
                    },
                    _ => RegExpr::Concat {
                        e0: Box::new(acc),
                        e1: Box::new(e),
                    },
                })
            }
            "re.diff" => {
                let (a, b) = two(0, 1)?;
                RegExpr::Diff {
                    e0: Box::new(a),
                    e1: Box::new(b),
                }
            }
            "re.opt" => RegExpr::Opt(Box::new(one(0)?)),
            "re.*" => RegExpr::Star(Box::new(one(0)?)),
            "re.+" => RegExpr::Plus(Box::new(one(0)?)),
            other => {
                return Err(format!(
                    "a regular operator the reader does not read: {other}"
                ))
            }
        };
        return Ok(e);
    }
    if let Form::List(apply) = head {
        // An applied symbol: ((_ re.loop lo hi) base) or ((_ re.^ ...)).
        let parts: Vec<&Form> = apply.iter().filter(|p| !p.reserved("_")).collect();
        let Some(Form::Sym(op)) = parts.first() else {
            return Err("an applied symbol without an operator".into());
        };
        let num = |i: usize| -> Result<u32, String> {
            match parts.get(i).and_then(|p| p.numeral_text()) {
                Some(text) => text
                    .parse()
                    .map_err(|e| format!("a bad bound in an applied symbol: {e}")),
                None => Err("a missing bound in an applied symbol".into()),
            }
        };
        let base = items
            .get(1)
            .cloned()
            .ok_or_else(|| "an applied regular operator without a base".to_owned())?;
        let base = read_expr(&base, depth + 1)?;
        return match op.as_str() {
            "re.loop" => Ok(RegExpr::Loop {
                lower: num(1)?,
                upper: num(2)?,
                base: Box::new(base),
            }),
            "re.^" if parts.len() >= 3 => Err("a re.^ applied to its base".into()),
            "re.^" => Ok(RegExpr::Pow {
                exponent: num(1)?,
                base: Box::new(base),
            }),
            other => Err(format!(
                "an applied regular operator the reader does not read: {other}"
            )),
        };
    }
    Err("a bad regular expression head".into())
}

/// The equality of two string sides, as an atom, or a refusal.
fn string_eq_atom(
    a: &Form,
    b: &Form,
    assert_idx: usize,
    string_vars: &[String],
) -> Result<Atom, String> {
    let var_of = |f: &Form| -> Option<usize> {
        f.sym_text()
            .and_then(|n| string_vars.iter().position(|v| v == n))
    };
    let word_of = |f: &Form| -> Option<Vec<CodePoint>> { f.str_chars().map(|w| w.to_vec()) };
    let (va, wa) = (var_of(a), word_of(a));
    let (vb, wb) = (var_of(b), word_of(b));
    match (va, wa, vb, wb) {
        (Some(v), _, None, Some(word)) | (None, Some(word), Some(v), _) => Ok(Atom {
            var: Some(v),
            assert_idx,
            word: None,
            kind: AtomKind::Eq {
                word,
                positive: true,
            },
        }),
        (None, Some(w1), None, Some(w2)) => Ok(Atom {
            var: None,
            assert_idx,
            word: Some(w1),
            kind: AtomKind::Eq {
                word: w2,
                positive: true,
            },
        }),
        (Some(_), _, Some(_), _) => Err("an equation between two variables".into()),
        _ => Err("an equation with a side the reader does not read".into()),
    }
}

/// The membership atom of one `str.in_re` with the given polarity.
fn inre_atom(
    arg: &Form,
    expr: &Form,
    positive: bool,
    assert_idx: usize,
    string_vars: &[String],
    exps: &mut Vec<RegExpr>,
) -> Result<Atom, String> {
    let re = read_expr(expr, 0)?;
    let exp = exps.len();
    exps.push(re);
    let var = arg
        .sym_text()
        .and_then(|n| string_vars.iter().position(|v| v == n));
    match (var, arg.str_chars()) {
        (Some(v), _) => Ok(Atom {
            var: Some(v),
            assert_idx,
            word: None,
            kind: AtomKind::InRe { exp, positive },
        }),
        (None, Some(word)) => Ok(Atom {
            var: None,
            assert_idx,
            word: Some(word.to_vec()),
            kind: AtomKind::InRe { exp, positive },
        }),
        _ => Err("a str.in_re of a term or of an undeclared symbol".into()),
    }
}

/// Whether a form is a string side of an equation: a string variable or a
/// string constant.
fn is_string_side(f: &Form, string_vars: &[String]) -> bool {
    f.str_chars().is_some()
        || f.sym_text()
            .is_some_and(|n| string_vars.iter().any(|v| v == n))
}

/// Whether a form is one of the model's Bool variables.
pub(crate) fn is_bool_var(f: &Form, bool_vars: &[String]) -> bool {
    f.sym_text()
        .is_some_and(|n| bool_vars.iter().any(|v| v == n))
}

/// A negated atom: the same kind with the polarity flipped.
fn negate_atom(mut atom: Atom, negated: bool) -> Atom {
    if negated {
        atom.kind = match atom.kind {
            AtomKind::InRe { exp, positive } => AtomKind::InRe {
                exp,
                positive: !positive,
            },
            AtomKind::Eq { word, positive } => AtomKind::Eq {
                word,
                positive: !positive,
            },
            other => other,
        };
    }
    atom
}

/// Lowers one single atom, if the form is one; `None` otherwise.
fn single_atom(
    form: &Form,
    negated: bool,
    assert_idx: usize,
    string_vars: &[String],
    exps: &mut Vec<RegExpr>,
) -> Result<Option<Atom>, String> {
    let Form::List(items) = form else {
        return Ok(None);
    };
    match items.first().and_then(Form::sym_text).unwrap_or("") {
        "str.in_re" if items.len() == 3 => {
            let atom = inre_atom(
                &items[1],
                &items[2],
                !negated,
                assert_idx,
                string_vars,
                exps,
            )?;
            Ok(Some(atom))
        }
        "=" if items.len() == 3
            && is_string_side(&items[1], string_vars)
            && is_string_side(&items[2], string_vars) =>
        {
            let atom = string_eq_atom(&items[1], &items[2], assert_idx, string_vars)?;
            Ok(Some(negate_atom(atom, negated)))
        }
        _ => Ok(None),
    }
}

/// Lowers one assert body to its Boolean term.
pub(crate) fn lower(
    form: &Form,
    assert_idx: usize,
    string_vars: &[String],
    bool_vars: &[String],
    exps: &mut Vec<RegExpr>,
) -> Result<Bterm, String> {
    match form {
        Form::Sym(name) => {
            if name == "true" {
                return Ok(Bterm::True);
            }
            if name == "false" {
                return Ok(Bterm::False);
            }
            if let Some(j) = bool_vars.iter().position(|v| v == name) {
                return Ok(Bterm::BoolVar(j));
            }
            if string_vars.iter().any(|v| v == name) {
                return Err("a bare string symbol where a Bool was expected".into());
            }
            Err(format!(
                "a symbol the reader does not read as an atom: {name}"
            ))
        }
        Form::List(items) => {
            let head = items
                .first()
                .and_then(Form::sym_text)
                .ok_or("a list without a symbol head")?;
            match head {
                "and" | "or" | "xor" => {
                    let vs: Vec<Bterm> = items
                        .iter()
                        .skip(1)
                        .map(|item| lower(item, assert_idx, string_vars, bool_vars, exps))
                        .collect::<Result<Vec<_>, _>>()?;
                    if vs.is_empty() {
                        return Err("an empty Boolean constructor".into());
                    }
                    match head {
                        "and" => Ok(Bterm::And(vs)),
                        "or" => Ok(Bterm::Or(vs)),
                        _ => Ok(Bterm::Xor(vs)),
                    }
                }
                "not" => {
                    let inner = items.get(1).ok_or("a not without an operand")?;
                    if inner.head() == Some("not") {
                        if let Some(grand) = inner.args().and_then(|a| a.first()) {
                            return lower(grand, assert_idx, string_vars, bool_vars, exps);
                        }
                    }
                    if let Some(atom) = single_atom(inner, true, assert_idx, string_vars, exps)? {
                        return Ok(Bterm::Atom(atom));
                    }
                    Ok(Bterm::Not(Box::new(lower(
                        inner,
                        assert_idx,
                        string_vars,
                        bool_vars,
                        exps,
                    )?)))
                }
                "ite" => {
                    if items.len() != 4 {
                        return Err("an ite with the wrong arity".into());
                    }
                    let a = lower(&items[1], assert_idx, string_vars, bool_vars, exps)?;
                    let b = lower(&items[2], assert_idx, string_vars, bool_vars, exps)?;
                    let c = lower(&items[3], assert_idx, string_vars, bool_vars, exps)?;
                    Ok(Bterm::Itt(Box::new(a), Box::new(b), Box::new(c)))
                }
                "->" => {
                    if items.len() != 3 {
                        return Err("an implication with the wrong arity".into());
                    }
                    let a = lower(&items[1], assert_idx, string_vars, bool_vars, exps)?;
                    let b = lower(&items[2], assert_idx, string_vars, bool_vars, exps)?;
                    Ok(Bterm::Imp(Box::new(a), Box::new(b)))
                }
                "str.in_re" => {
                    if items.len() != 3 {
                        return Err("a str.in_re with the wrong arity".into());
                    }
                    Ok(Bterm::Atom(inre_atom(
                        &items[1],
                        &items[2],
                        true,
                        assert_idx,
                        string_vars,
                        exps,
                    )?))
                }
                "=" => {
                    if items.len() != 3 {
                        return Err("an = with the wrong arity".into());
                    }
                    if is_string_side(&items[1], string_vars)
                        && is_string_side(&items[2], string_vars)
                    {
                        return Ok(Bterm::Atom(string_eq_atom(
                            &items[1],
                            &items[2],
                            assert_idx,
                            string_vars,
                        )?));
                    }
                    if is_string_side(&items[1], string_vars)
                        != is_string_side(&items[2], string_vars)
                    {
                        return Err("an equation mixing string and Bool sides".into());
                    }
                    let a = lower(&items[1], assert_idx, string_vars, bool_vars, exps)?;
                    let b = lower(&items[2], assert_idx, string_vars, bool_vars, exps)?;
                    Ok(Bterm::Eq(Box::new(a), Box::new(b)))
                }
                other => Err(format!("a constructor the reader does not read: {other}")),
            }
        }
        Form::OtherLiteral(_)
        | Form::Num(_)
        | Form::Reserved(_)
        | Form::Keyword(_)
        | Form::Str(_) => Err("a bare string where a Bool was expected".into()),
    }
}

/// The count of the distinct string variables named by one term.
pub(crate) fn bterm_var_count(term: &Bterm) -> usize {
    let mut vars = Vec::new();
    bterm_vars(term, &mut vars);
    vars.sort();
    vars.dedup();
    vars.len()
}

/// Appends every string variable index named by one term to `out`.
pub(crate) fn bterm_vars(term: &Bterm, out: &mut Vec<usize>) {
    match term {
        Bterm::Atom(a) => {
            if let Some(v) = a.var {
                out.push(v);
            }
        }
        Bterm::Not(b) => bterm_vars(b, out),
        Bterm::And(v) | Bterm::Or(v) | Bterm::Xor(v) => {
            for b in v {
                bterm_vars(b, out);
            }
        }
        Bterm::Itt(a, b, c) => {
            bterm_vars(a, out);
            bterm_vars(b, out);
            bterm_vars(c, out);
        }
        Bterm::Imp(a, b) | Bterm::Eq(a, b) => {
            bterm_vars(a, out);
            bterm_vars(b, out);
        }
        _ => {}
    }
}
