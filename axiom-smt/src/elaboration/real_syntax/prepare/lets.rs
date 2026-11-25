use super::super::model::*;
use super::error;
use crate::reader::{Node, NodeKind, TokenKind};
use std::collections::HashSet;
use std::sync::Arc;

/// Checks a `let` form; returns its first binding's index, the binding count, and the body's index.
pub(super) fn validate_let(form: Node) -> Result<(usize, usize, usize), RealSyntaxOutcome> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!("a let form is a list");
    };
    if items.len() != 3 {
        return Err(error(form, RealSyntaxErrorKind::MalformedLet));
    }
    let bindings_form = items.get(1);
    let NodeKind::List(bindings) = bindings_form.kind() else {
        return Err(error(bindings_form, RealSyntaxErrorKind::MalformedLet));
    };
    if bindings.is_empty() {
        return Err(error(bindings_form, RealSyntaxErrorKind::MalformedLet));
    }
    let mut seen: HashSet<&str> = HashSet::new();
    for binding in bindings.iter() {
        let NodeKind::List(pair) = binding.kind() else {
            return Err(error(binding, RealSyntaxErrorKind::MalformedLet));
        };
        if pair.len() != 2 {
            return Err(error(binding, RealSyntaxErrorKind::MalformedLet));
        }
        let name_form = pair.get(0);
        let NodeKind::Atom(name_token) = name_form.kind() else {
            return Err(error(name_form, RealSyntaxErrorKind::MalformedLet));
        };
        if !matches!(
            name_token.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Err(error(name_form, RealSyntaxErrorKind::MalformedLet));
        }
        if !seen.insert(name_token.text()) {
            return Err(error(
                name_form,
                RealSyntaxErrorKind::DuplicateBinder {
                    name: Arc::from(name_token.text()),
                },
            ));
        }
    }
    let first = bindings.first().expect("nonempty bindings");
    Ok((first.index(), bindings.len(), items.get(2).index()))
}

/// The binder names of a validated `let` form, in order.
pub(super) fn let_names(form: Node<'_>) -> impl Iterator<Item = Arc<str>> + '_ {
    let NodeKind::List(items) = form.kind() else {
        unreachable!("a let frame names a let form");
    };
    let NodeKind::List(bindings) = items.get(1).kind() else {
        unreachable!("validated let bindings");
    };
    bindings.iter().map(|pair| {
        let NodeKind::List(pair_items) = pair.kind() else {
            unreachable!("validated let binding is a pair");
        };
        let NodeKind::Atom(name_token) = pair_items.get(0).kind() else {
            unreachable!("validated let binder");
        };
        Arc::from(name_token.text())
    })
}
