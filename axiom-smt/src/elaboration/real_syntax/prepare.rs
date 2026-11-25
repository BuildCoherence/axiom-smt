use super::model::*;
use crate::check_control::CheckControl;
use crate::exact::ExactRational;
use crate::reader::Node;
use std::sync::Arc;

mod engine;
mod lets;
mod operators;
mod quantifiers;
mod scope;
#[cfg(test)]
mod tests_quantified;

pub(super) use engine::{prepare_into_shared, PreparationMode};
pub(super) use operators::{
    admitted_operator, classify_head, operator_arity, outside_integer_sort, outside_logic,
};
pub(super) use scope::LocalEnv;

pub(super) fn push_literal(
    nodes: &mut Vec<PreparedRealSyntaxNode>,
    value: ExactRational,
    spelling: Arc<str>,
) -> usize {
    nodes.push(PreparedRealSyntaxNode::Literal { value, spelling });
    nodes.len() - 1
}
pub(super) fn push_app(
    nodes: &mut Vec<PreparedRealSyntaxNode>,
    operator: RealSyntaxOperator,
    children: Vec<usize>,
    sort: RealSyntaxSort,
) -> usize {
    nodes.push(PreparedRealSyntaxNode::Application {
        operator,
        children,
        sort,
        constant: None,
    });
    nodes.len() - 1
}
pub(super) fn error(form: Node, kind: RealSyntaxErrorKind) -> RealSyntaxOutcome {
    RealSyntaxOutcome::Error(PreparedRealSyntaxError {
        span: form.span(),
        kind,
    })
}
pub(crate) fn prepare(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    node_budget: usize,
) -> RealSyntaxOutcome {
    prepare_root(root, env, control, node_budget, true)
}
/// As `prepare`; a Real graph leaves out the definitions' nodes.
pub(crate) fn prepare_term(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    node_budget: usize,
) -> RealSyntaxOutcome {
    prepare_root(root, env, control, node_budget, false)
}
fn prepare_root(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    node_budget: usize,
    with_definitions: bool,
) -> RealSyntaxOutcome {
    if env.logic.is_integer() {
        return super::definitions::prepare_integer(root, env, control, node_budget);
    }
    if let Err(reason) = control.poll() {
        return RealSyntaxOutcome::Stopped(reason);
    }
    if let Err(kind) = env.validate_real_signature() {
        return error(root, kind);
    }
    super::definitions::prepare_with_definitions(root, env, control, node_budget, with_definitions)
}
pub(crate) fn prepare_definitions_only(
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    node_budget: usize,
) -> RealSyntaxOutcome {
    let prepared = || match super::definitions::build_definitions(env, control, node_budget) {
        Ok(set) => RealSyntaxOutcome::Prepared(set.graph),
        Err(outcome) => outcome,
    };
    if env.logic.is_integer() {
        return prepared();
    }
    if let Err(reason) = control.poll() {
        return RealSyntaxOutcome::Stopped(reason);
    }
    if let Err(kind) = env.validate_real_signature() {
        return RealSyntaxOutcome::Error(PreparedRealSyntaxError {
            span: crate::reader::SourceSpan {
                source: Arc::from("environment"),
                start: 0,
                end: 0,
            },
            kind,
        });
    }
    prepared()
}

/// Prepares a linear arithmetic term with typed, scoped quantifiers.
pub(crate) fn prepare_quantified(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    node_budget: usize,
) -> RealSyntaxOutcome {
    if !matches!(
        env.logic,
        RealSyntaxLogic::QfLia
            | RealSyntaxLogic::QfNia
            | RealSyntaxLogic::QfNra
            | RealSyntaxLogic::QfLra
            | RealSyntaxLogic::QfUflia
            | RealSyntaxLogic::QfUflra
            | RealSyntaxLogic::QfUfidl
    ) {
        return error(
            root,
            RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("quantified arithmetic"),
            },
        );
    }
    if let Err(reason) = control.poll() {
        return RealSyntaxOutcome::Stopped(reason);
    }
    if env.logic.is_integer() {
        if let Some(name) = env.uf_declaration_outside_logic() {
            return error(root, RealSyntaxErrorKind::OutsideLogic { name });
        }
        let admitted = |sort| {
            matches!(sort, RealSyntaxSort::Integer | RealSyntaxSort::Boolean)
                || matches!(sort, RealSyntaxSort::Uninterpreted(id) if env.logic.has_uf() && id < env.sorts.len())
        };
        if env.symbols.iter().any(|symbol| {
            !admitted(symbol.result_sort) || symbol.arg_sorts.iter().any(|&sort| !admitted(sort))
        }) || env.definitions.iter().any(|definition| {
            !admitted(definition.result_sort)
                || definition.params.iter().any(|(_, sort)| !admitted(*sort))
        }) {
            return error(
                root,
                RealSyntaxErrorKind::OutsideLogic {
                    name: Arc::from("Real"),
                },
            );
        }
    } else if let Err(kind) = env.validate_real_signature() {
        return error(root, kind);
    }
    super::definitions::prepare_quantified(root, env, control, node_budget)
}
