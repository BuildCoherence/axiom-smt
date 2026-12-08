use std::collections::HashSet;

use super::super::model::Value;
use super::{reserved, symbol};
use crate::reader::{SExpr, SExprKind, TokenKind};

pub(super) struct Pattern<'a> {
    pub(super) width: u32,
    pub(super) upper: &'a SExpr,
    pub(super) excluded: Vec<&'a SExpr>,
    pub(super) guards: Vec<&'a SExpr>,
}

fn list(term: &SExpr) -> Option<&[SExpr]> {
    match &term.kind {
        SExprKind::List(items) => Some(items),
        _ => None,
    }
}

fn operator(term: &SExpr, name: &str) -> bool {
    matches!(&term.kind, SExprKind::Atom(token)
        if token.kind == TokenKind::SimpleSymbol && token.text == name)
}

fn ground(term: &SExpr, binder: &str, depth: usize) -> Result<bool, String> {
    if depth > 512 {
        return Err("prefix existential depth".into());
    }
    match &term.kind {
        SExprKind::Atom(_) => Ok(symbol(term) != Some(binder)),
        SExprKind::List(items) => {
            if items
                .first()
                .is_some_and(|head| matches!(reserved(head), Some("let" | "forall" | "exists")))
            {
                return Err("prefix existential nested binding".into());
            }
            for item in items {
                if !ground(item, binder, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

pub(super) fn recognize(term: &SExpr) -> Result<Option<Pattern<'_>>, String> {
    let Some([head, bindings, body]) = list(term) else {
        return Ok(None);
    };
    if reserved(head) != Some("exists") {
        return Ok(None);
    }
    let Some([binding]) = list(bindings) else {
        return Ok(None);
    };
    let Some([name, sort]) = list(binding) else {
        return Ok(None);
    };
    let Some([underscore, bitvec, width]) = list(sort) else {
        return Ok(None);
    };
    if reserved(underscore) != Some("_") || !operator(bitvec, "BitVec") {
        return Ok(None);
    }
    let binder = symbol(name).ok_or("prefix existential name")?;
    let width = match &width.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Numeral => token
            .text
            .parse::<u32>()
            .ok()
            .filter(|width| *width > 0)
            .ok_or("prefix existential width")?,
        _ => return Err("prefix existential width".into()),
    };
    let Some([head, conjuncts @ ..]) = list(body) else {
        return Ok(None);
    };
    if !operator(head, "and") {
        return Ok(None);
    }
    let mut upper = None;
    let mut excluded = Vec::new();
    let mut guards = Vec::new();
    excluded
        .try_reserve(conjuncts.len())
        .map_err(|_| "prefix existential allocation")?;
    guards
        .try_reserve(conjuncts.len())
        .map_err(|_| "prefix existential allocation")?;
    for conjunct in conjuncts {
        let bound = match list(conjunct) {
            Some([op, left, right]) if operator(op, "bvult") && symbol(left) == Some(binder) => {
                Some(right)
            }
            Some([op, left, right]) if operator(op, "bvugt") && symbol(right) == Some(binder) => {
                Some(left)
            }
            _ => None,
        };
        if let Some(bound) = bound {
            if upper.is_some() || !ground(bound, binder, 0)? {
                return Err("prefix existential bound".into());
            }
            upper = Some(bound);
            continue;
        }
        if let Some([not, equality]) = list(conjunct) {
            if operator(not, "not") {
                if let Some([equal, left, right]) = list(equality) {
                    if operator(equal, "=") {
                        let other = if symbol(left) == Some(binder) {
                            Some(right)
                        } else if symbol(right) == Some(binder) {
                            Some(left)
                        } else {
                            None
                        };
                        if let Some(other) = other {
                            if !ground(other, binder, 0)? {
                                return Err("prefix existential exclusion".into());
                            }
                            excluded.push(other);
                            continue;
                        }
                    }
                }
            }
        }
        if !ground(conjunct, binder, 0)? {
            return Err("prefix existential unsupported binder occurrence".into());
        }
        guards.push(conjunct);
    }
    Ok(Some(Pattern {
        width,
        upper: upper.ok_or("prefix existential missing bound")?,
        excluded,
        guards,
    }))
}

pub(super) fn decide(
    width: u32,
    exclusions: usize,
    guards: usize,
    values: &[Value],
) -> Result<Value, String> {
    if values.len()
        != 1usize
            .checked_add(exclusions)
            .and_then(|n| n.checked_add(guards))
            .ok_or("prefix existential arity")?
    {
        return Err("prefix existential arity".into());
    }
    let mut words = Vec::new();
    words
        .try_reserve_exact(exclusions + 1)
        .map_err(|_| "prefix existential allocation")?;
    for value in &values[..=exclusions] {
        let Value::BitVec(value, actual_width) = value else {
            return Err("prefix existential expected bit-vector".into());
        };
        if *actual_width != width || value < &0 || value.significant_bits() > width {
            return Err("prefix existential bit-vector width".into());
        }
        words.push(value);
    }
    let mut all_guards = true;
    for value in &values[exclusions + 1..] {
        let Value::Bool(value) = value else {
            return Err("prefix existential expected Boolean guard".into());
        };
        all_guards &= *value;
    }
    let upper = words[0];
    let mut distinct = HashSet::new();
    distinct
        .try_reserve(exclusions)
        .map_err(|_| "prefix existential allocation")?;
    for value in &words[1..] {
        if *value < upper {
            distinct.insert(*value);
        }
    }
    Ok(Value::Bool(
        all_guards && upper > &rug::Integer::from(distinct.len()),
    ))
}
