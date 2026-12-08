//! Finite-prefix proposals for a single bounded existential bit-vector.

use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Token, TokenKind};

use super::term::{atom, list, reserved};

/// How deep the walk may go before refusing to rewrite further nodes.
const MAX_DEPTH: usize = 512;

/// The engine's largest supported bit-vector width; wider sorts cannot be read by the mixed lane.
const MAX_WIDTH: u32 = crate::engine::bv_query::MAX_BV_WIDTH;

/// Rewrites every supported existential in `levels` to the OR of candidate bodies by
/// substitution. Unmatched binders remain subject to the existing grounding check.
pub(super) fn expand(
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<Option<Vec<Vec<SExpr>>>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    let mut changed = false;
    let mut out = Vec::new();
    out.try_reserve(levels.len())
        .map_err(|_| "prefix expansion: level capacity".to_string())?;
    for level in levels {
        let mut new_level = Vec::new();
        new_level
            .try_reserve_exact(level.len())
            .map_err(|_| "prefix level capacity")?;
        for command in level {
            match rewrite(command, 0, &mut changed, control)? {
                Some(command) => new_level.push(command),
                None => return Ok(None), // unsupported exists anywhere: refuse the attempt
            }
        }
        out.push(new_level);
    }
    Ok(if changed { Some(out) } else { None })
}

/// Returns `Ok(None)` for an unsupported exists found anywhere under `node`.
fn rewrite(
    node: &SExpr,
    depth: usize,
    changed: &mut bool,
    control: &CheckControl,
) -> Result<Option<SExpr>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    if depth >= MAX_DEPTH {
        return Err("too deep".to_string());
    }
    let Some(items) = list(node) else {
        return Ok(Some(node.clone()));
    };
    let [head, rest @ ..] = items else {
        return Ok(Some(node.clone()));
    };
    if reserved(head) == Some("exists") {
        return match expand_exists(node, depth, control)? {
            Some(expanded) => {
                *changed = true;
                Ok(Some(expanded))
            }
            None => Ok(Some(node.clone())),
        };
    }
    let mut children = Vec::new();
    children
        .try_reserve_exact(items.len())
        .map_err(|_| "prefix child capacity")?;
    children.push(head.clone());
    for item in rest {
        match rewrite(item, depth + 1, changed, control)? {
            Some(item) => children.push(item),
            None => return Ok(None),
        }
    }
    Ok(Some(SExpr {
        span: node.span.clone(),
        kind: SExprKind::List(children),
    }))
}

/// Rewrites one `exists` node if it matches the strict prefix shape.
/// Returns `None` when the node is not rewritable (unsupported).
fn expand_exists(
    node: &SExpr,
    depth: usize,
    control: &CheckControl,
) -> Result<Option<SExpr>, String> {
    let Some(items) = list(node) else {
        return Ok(None);
    };
    let [head, bindings, body] = items else {
        return Ok(None);
    };
    if reserved(head) != Some("exists") {
        return Ok(None);
    }
    // Exactly one binding, simple or quoted symbol, width-guarded sort.
    let Some(bindings_items) = list(bindings) else {
        return Ok(None);
    };
    if bindings_items.len() != 1 {
        return Ok(None);
    }
    let Some(binding_items) = list(&bindings_items[0]) else {
        return Ok(None);
    };
    if binding_items.len() != 2 {
        return Ok(None);
    }
    let Some(name) = symbol_name(&binding_items[0]) else {
        return Ok(None);
    };
    let Some(width) = sort_width(&binding_items[1]) else {
        return Ok(None);
    };
    // Body must be an `and` with at least the comparison.
    let Some((body_head, args)) = list(body).and_then(|s| s.split_first()) else {
        return Ok(None);
    };
    if atom(body_head) != Some("and") {
        return Ok(None);
    }
    let mut bounds = 0usize;
    let mut exclusions = 0usize;
    for arg in args {
        if classify_cmp(arg, name, control)? {
            bounds += 1;
            continue;
        }
        if classify_exclusion(arg, name, control)? {
            exclusions += 1;
            continue;
        }
        if x_free(arg, name, control)? {
            continue;
        }
        return Ok(None); // compound/other x-dependent conjunct: refuse
    }
    if bounds != 1 {
        return Ok(None);
    }
    // At most m exclusions cannot cover m+1 prefix points; smaller bounds already lie in that prefix.
    let last_k = if width >= 64 {
        exclusions as u64
    } else {
        (exclusions as u64).min((1u64 << width) - 1)
    };
    let branch_count = last_k
        .checked_add(1)
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| "prefix branch count overflow".to_string())?;
    let mut branches = Vec::new();
    branches
        .try_reserve(branch_count)
        .map_err(|_| "prefix branch capacity".to_string())?;
    for k in 0..=last_k {
        control
            .poll()
            .map_err(|stop| format!("stopped: {stop:?}"))?;
        let literal = literal(k, width, body.span.clone())?;
        let Some(candidate) = substitute(body, name, &literal, depth + 1, control)? else {
            return Ok(None);
        };
        branches.push(candidate);
    }
    if branches.len() == 1 {
        return Ok(branches.pop());
    }
    let mut items = Vec::new();
    items
        .try_reserve_exact(
            branches
                .len()
                .checked_add(1)
                .ok_or("prefix branch overflow")?,
        )
        .map_err(|_| "prefix branch capacity")?;
    items.push(SExpr {
        span: body.span.clone(),
        kind: SExprKind::Atom(Token {
            kind: TokenKind::SimpleSymbol,
            text: "or".to_owned(),
            span: body.span.clone(),
        }),
    });
    items.extend(branches);
    Ok(Some(SExpr {
        span: node.span.clone(),
        kind: SExprKind::List(items),
    }))
}

/// `(_ BitVec w)` with a positive width that the mixed lane can read.
fn sort_width(node: &SExpr) -> Option<u32> {
    let [head, name, width] = list(node)? else {
        return None;
    };
    if reserved(head) != Some("_") {
        return None;
    }
    if atom(name) != Some("BitVec") {
        return None;
    }
    let SExprKind::Atom(token) = &width.kind else {
        return None;
    };
    if token.kind != TokenKind::Numeral {
        return None;
    }
    let width: u32 = token.text.parse().ok()?;
    if width == 0 || width > MAX_WIDTH {
        return None;
    }
    Some(width)
}

/// True when `node` carries the bound symbol as an exact atom.
fn is_bound(node: &SExpr, name: &str) -> bool {
    match &node.kind {
        SExprKind::Atom(token) => {
            matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) && token.text == name
        }
        _ => false,
    }
}

fn symbol_name(node: &SExpr) -> Option<&str> {
    match &node.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(token.text.as_str())
        }
        _ => None,
    }
}

/// True when the subtree contains neither the bound symbol nor a nested binder
/// (exists/forall/let/as/!).
fn x_free(node: &SExpr, name: &str, control: &CheckControl) -> Result<bool, String> {
    let mut todo = Vec::new();
    todo.try_reserve_exact(1)
        .map_err(|_| "prefix walk capacity")?;
    todo.push((node, 0));
    while let Some((node, depth)) = todo.pop() {
        control
            .poll()
            .map_err(|stop| format!("stopped: {stop:?}"))?;
        if depth >= MAX_DEPTH {
            return Ok(false);
        }
        match &node.kind {
            SExprKind::Atom(token) => {
                if matches!(
                    token.kind,
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                ) && token.text == name
                {
                    return Ok(false);
                }
            }
            SExprKind::List(items) => {
                if let Some(head) = items.first() {
                    if matches!(atom(head), Some("exists" | "forall" | "let" | "as" | "!")) {
                        return Ok(false);
                    }
                }
                todo.try_reserve(items.len())
                    .map_err(|_| "prefix walk capacity")?;
                for item in items {
                    todo.push((item, depth + 1));
                }
            }
        }
    }
    Ok(true)
}

/// The one unsigned upper bound, in either source orientation.
fn classify_cmp(node: &SExpr, name: &str, control: &CheckControl) -> Result<bool, String> {
    let [head, a, b] = list(node).unwrap_or(&[]) else {
        return Ok(false);
    };
    Ok(match atom(head) {
        Some("bvult") => is_bound(a, name) && x_free(b, name, control)?,
        Some("bvugt") => is_bound(b, name) && x_free(a, name, control)?,
        _ => false,
    })
}

/// A single-point exclusion: not(x = a) or not(a = x) with x bound and a ground.
fn classify_exclusion(node: &SExpr, name: &str, control: &CheckControl) -> Result<bool, String> {
    let [head, body] = list(node).unwrap_or(&[]) else {
        return Ok(false);
    };
    if atom(head) != Some("not") {
        return Ok(false);
    }
    let [eq_head, a, b] = list(body).unwrap_or(&[]) else {
        return Ok(false);
    };
    if atom(eq_head) != Some("=") {
        return Ok(false);
    }
    Ok((is_bound(a, name) && x_free(b, name, control)?)
        || (is_bound(b, name) && x_free(a, name, control)?))
}

/// Substitutes the bound atom everywhere under `node` with the literal.
fn substitute(
    node: &SExpr,
    name: &str,
    literal: &SExpr,
    depth: usize,
    control: &CheckControl,
) -> Result<Option<SExpr>, String> {
    control
        .poll()
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    if depth >= MAX_DEPTH {
        return Ok(None);
    }
    match &node.kind {
        SExprKind::Atom(token) => {
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) && token.text == name
            {
                Ok(Some(literal.clone()))
            } else {
                Ok(Some(node.clone()))
            }
        }
        SExprKind::List(items) => {
            let mut children = Vec::new();
            children
                .try_reserve_exact(items.len())
                .map_err(|_| "prefix substitution capacity")?;
            for item in items {
                let Some(child) = substitute(item, name, literal, depth + 1, control)? else {
                    return Ok(None);
                };
                children.push(child);
            }
            Ok(Some(SExpr {
                span: node.span.clone(),
                kind: SExprKind::List(children),
            }))
        }
    }
}

fn literal(value: u64, width: u32, span: crate::reader::SourceSpan) -> Result<SExpr, String> {
    let mut items = Vec::new();
    items
        .try_reserve_exact(3)
        .map_err(|_| "prefix literal capacity")?;
    for (kind, text) in [
        (TokenKind::Reserved, "_".to_owned()),
        (TokenKind::SimpleSymbol, format!("bv{value}")),
        (TokenKind::Numeral, width.to_string()),
    ] {
        items.push(SExpr {
            span: span.clone(),
            kind: SExprKind::Atom(Token {
                kind,
                text,
                span: span.clone(),
            }),
        });
    }
    Ok(SExpr {
        span,
        kind: SExprKind::List(items),
    })
}
