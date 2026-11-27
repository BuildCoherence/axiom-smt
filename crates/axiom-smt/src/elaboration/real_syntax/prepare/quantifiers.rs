use super::super::model::*;
use super::error;
use crate::check_control::CheckControl;
use crate::reader::{Node, NodeKind, TokenKind};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

type Binders = Vec<(Arc<str>, RealSyntaxSort)>;

pub(super) fn binders(
    form: Node<'_>,
    env: &RealSyntaxEnvironment,
) -> Result<(Binders, usize), RealSyntaxOutcome> {
    let malformed = |at| {
        if env.validation_only {
            error(
                form,
                RealSyntaxErrorKind::MalformedDeclaration {
                    name: Arc::from("quantifier"),
                },
            )
        } else {
            error(at, RealSyntaxErrorKind::MalformedQuantifier)
        }
    };
    let NodeKind::List(items) = form.kind() else {
        return Err(malformed(form));
    };
    if items.len() != 3 {
        return Err(malformed(form));
    }
    let NodeKind::List(declarations) = items.get(1).kind() else {
        return Err(malformed(items.get(1)));
    };
    if declarations.is_empty() {
        return Err(malformed(items.get(1)));
    }
    let mut names = HashSet::new();
    let mut binders = Vec::with_capacity(declarations.len());
    for declaration in declarations.iter() {
        let NodeKind::List(pair) = declaration.kind() else {
            return Err(malformed(declaration));
        };
        if pair.len() != 2 {
            return Err(malformed(declaration));
        }
        let NodeKind::Atom(name) = pair.get(0).kind() else {
            return Err(malformed(pair.get(0)));
        };
        if !matches!(
            name.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Err(malformed(pair.get(0)));
        }
        if !names.insert(name.text()) {
            return Err(error(
                pair.get(0),
                RealSyntaxErrorKind::DuplicateBinder {
                    name: Arc::from(name.text()),
                },
            ));
        }
        if env.validation_only {
            let sort = super::super::file_driver::command_sort(pair.get(1), env)?;
            binders.push((Arc::from(name.text()), sort));
            continue;
        }
        let NodeKind::Atom(sort) = pair.get(1).kind() else {
            return Err(malformed(pair.get(1)));
        };
        if !matches!(
            sort.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Err(malformed(pair.get(1)));
        }
        let sort = match sort.text() {
            "Bool" => RealSyntaxSort::Boolean,
            "Int" if env.logic.is_integer() => RealSyntaxSort::Integer,
            "Real" if !env.logic.is_integer() => RealSyntaxSort::Real,
            "Int" | "Real" => {
                return Err(error(
                    pair.get(1),
                    RealSyntaxErrorKind::OutsideLogic {
                        name: Arc::from(sort.text()),
                    },
                ))
            }
            name if env.logic.has_uf() && env.sort_by_name.contains_key(name) => {
                RealSyntaxSort::Uninterpreted(env.sort_by_name[name])
            }
            _ => {
                return Err(error(
                    pair.get(1),
                    RealSyntaxErrorKind::UnknownSort {
                        name: Arc::from(sort.text()),
                    },
                ))
            }
        };
        binders.push((Arc::from(name.text()), sort));
    }
    Ok((binders, items.get(2).index()))
}

pub(super) fn lift(
    root: usize,
    amount: usize,
    nodes: &mut Vec<PreparedRealSyntaxNode>,
    control: &CheckControl,
    budget: usize,
) -> Result<usize, RealSyntaxOutcome> {
    if amount == 0 {
        return Ok(root);
    }
    let mut mapped = HashMap::new();
    let mut stack = vec![(root, 0, false)];
    while let Some((id, cutoff, complete)) = stack.pop() {
        control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        if mapped.contains_key(&(id, cutoff)) {
            continue;
        }
        let child_cutoff = match &nodes[id] {
            PreparedRealSyntaxNode::Quantifier { binders, .. } => cutoff + binders.len(),
            _ => cutoff,
        };
        if !complete {
            stack.push((id, cutoff, true));
            for &child in nodes[id].children().iter().rev() {
                stack.push((child, child_cutoff, false));
            }
            continue;
        }
        let mut node = nodes[id].clone();
        let mut changed = false;
        match &mut node {
            PreparedRealSyntaxNode::Bound { index, .. } if *index >= cutoff => {
                *index += amount;
                changed = true;
            }
            PreparedRealSyntaxNode::Application { children, .. }
            | PreparedRealSyntaxNode::IndexedApplication { children, .. }
            | PreparedRealSyntaxNode::Annotated { children, .. }
            | PreparedRealSyntaxNode::Quantifier { children, .. } => {
                for child in children {
                    let replacement = mapped[&(*child, child_cutoff)];
                    changed |= replacement != *child;
                    *child = replacement;
                }
            }
            _ => {}
        }
        let replacement = if changed {
            if nodes.len() >= budget {
                return Err(RealSyntaxOutcome::Incomplete { bound: budget });
            }
            let replacement = nodes.len();
            nodes.push(node);
            replacement
        } else {
            id
        };
        mapped.insert((id, cutoff), replacement);
    }
    Ok(mapped[&(root, 0)])
}
