use super::model::*;
use super::prepare::{error, prepare_into_shared, LocalEnv, PreparationMode};
use crate::check_control::CheckControl;
use crate::reader::{Node, Syntax};
use std::cell::RefCell;

pub(super) fn append_definition(
    env: &RealSyntaxEnvironment,
    set: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
) -> Result<(), RealSyntaxOutcome> {
    append_definition_mode(env, set, control, budget, false)
}

fn append_definition_mode(
    env: &RealSyntaxEnvironment,
    set: &mut DefinitionSet,
    control: &CheckControl,
    budget: usize,
    quantified: bool,
) -> Result<(), RealSyntaxOutcome> {
    let id = set.graph.definitions.len();
    let definition = &env.definitions[id];
    let mut local = LocalEnv::default();
    let mut names = std::collections::HashSet::new();
    for (index, (name, sort)) in definition.params.iter().enumerate() {
        if !names.insert(name.as_ref()) {
            let syntax = Syntax::from_tree(&definition.body);
            return Err(error(
                syntax.root(),
                RealSyntaxErrorKind::DuplicateBinder { name: name.clone() },
            ));
        }
        control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        if set.graph.nodes.len() >= budget {
            return Err(RealSyntaxOutcome::Incomplete { bound: budget });
        }
        let node = set.graph.nodes.len();
        set.graph
            .nodes
            .push(PreparedRealSyntaxNode::Argument { index, sort: *sort });
        local.push(name.clone(), node);
    }
    let syntax = Syntax::from_tree(&definition.body);
    let body = prepare_into_shared(
        syntax.root(),
        env,
        &mut local,
        &mut set.graph.nodes,
        control,
        budget,
        PreparationMode {
            definitions: None,
            template: true,
            quantified,
            definition_limit: id,
            difference: None,
        },
    )?;
    let found = set.graph.nodes[body].sort();
    if found != definition.result_sort {
        return Err(error(
            syntax.root(),
            RealSyntaxErrorKind::SortMismatch {
                expected: definition.result_sort,
                found,
            },
        ));
    }
    set.graph.root = body;
    set.graph.definitions.push(PreparedRealSyntaxDefinition {
        name: definition.name.clone(),
        params: definition.params.clone(),
        result_sort: definition.result_sort,
        body,
    });
    Ok(())
}

pub(super) fn build_definitions(
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    budget: usize,
) -> Result<DefinitionSet, RealSyntaxOutcome> {
    let mut set = DefinitionSet::default();
    for _ in &env.definitions {
        append_definition(env, &mut set, control, budget)?;
    }
    Ok(set)
}

fn shared_definitions<'a>(
    env: &'a RealSyntaxEnvironment,
    control: &CheckControl,
    budget: usize,
) -> Result<&'a DefinitionSet, RealSyntaxOutcome> {
    if let Some(set) = env.prepared_definitions() {
        return Ok(set);
    }
    Ok(env.keep_prepared_definitions(build_definitions(env, control, budget)?))
}

pub(super) fn finish_node(
    id: usize,
    env: &RealSyntaxEnvironment,
    nodes: &mut [PreparedRealSyntaxNode],
    mode: PreparationMode<'_>,
    control: &CheckControl,
    budget: usize,
    at: Node<'_>,
) -> Result<(), RealSyntaxOutcome> {
    if nodes.len() > budget {
        return Err(RealSyntaxOutcome::Incomplete { bound: budget });
    }
    if env.logic.is_difference() {
        super::difference::validate_operator(&nodes[id], at)?;
    }
    if let PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::DefinedFunction(definition),
        children,
        ..
    } = &nodes[id]
    {
        if *definition >= mode.definition_limit {
            return Err(error(at, RealSyntaxErrorKind::UnknownSymbol));
        }
        if !mode.template {
            let set = mode
                .definitions
                .expect("term uses have prepared definitions");
            let args = children
                .iter()
                .map(|&child| nodes[child].constant())
                .collect();
            let constant = super::summaries::definition_constant(
                *definition,
                args,
                set,
                env.logic,
                control,
                at,
            )?;
            if let PreparedRealSyntaxNode::Application { constant: slot, .. } = &mut nodes[id] {
                *slot = constant;
            }
        }
    }
    if env.logic.is_difference() && !mode.template {
        if let PreparedRealSyntaxNode::Application {
            operator, children, ..
        } = &nodes[id]
        {
            let relation = matches!(
                operator,
                RealSyntaxOperator::Equal
                    | RealSyntaxOperator::Distinct
                    | RealSyntaxOperator::Lt
                    | RealSyntaxOperator::Leq
                    | RealSyntaxOperator::Gt
                    | RealSyntaxOperator::Geq
            ) && !children.is_empty()
                && nodes[children[0]].sort() == env.logic.numeric_sort();
            if relation || matches!(operator, RealSyntaxOperator::DefinedFunction(_)) {
                super::difference::validate(
                    nodes,
                    id,
                    mode.definitions.expect("prepared definitions"),
                    &mut mode
                        .difference
                        .expect("difference checks keep one cache per term")
                        .borrow_mut(),
                    env.logic,
                    control,
                    at,
                )?;
            }
        }
    }
    Ok(())
}

pub(super) fn prepare_definition_term(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    set: &DefinitionSet,
    control: &CheckControl,
    budget: usize,
) -> RealSyntaxOutcome {
    prepare_definition_term_mode(root, env, set, control, budget, false)
}

fn prepare_definition_term_mode(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    set: &DefinitionSet,
    control: &CheckControl,
    budget: usize,
    quantified: bool,
) -> RealSyntaxOutcome {
    let mut nodes = Vec::new();
    let mut local = LocalEnv::default();
    let difference = RefCell::default();
    match prepare_into_shared(
        root,
        env,
        &mut local,
        &mut nodes,
        control,
        budget,
        PreparationMode {
            definitions: Some(set),
            template: false,
            quantified,
            definition_limit: env.definitions.len(),
            difference: Some(&difference),
        },
    ) {
        Ok(id) => {
            let graph = PreparedRealSyntaxGraph {
                nodes,
                root: id,
                definitions: Vec::new(),
            };
            RealSyntaxOutcome::Prepared(graph)
        }
        Err(outcome) => outcome,
    }
}

/// Prepare a term against the environment's definitions; `joined` returns the definitions'
/// nodes first and the term's after them, in one graph.
pub(super) fn prepare_with_definitions(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    budget: usize,
    joined: bool,
) -> RealSyntaxOutcome {
    let set = match shared_definitions(env, control, budget) {
        Ok(set) => set,
        Err(outcome) => return outcome,
    };
    let remaining = budget.saturating_sub(set.graph.nodes.len());
    let term = match prepare_definition_term(root, env, set, control, remaining) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Incomplete { .. } => {
            return RealSyntaxOutcome::Incomplete { bound: budget }
        }
        outcome => return outcome,
    };
    if !joined {
        return RealSyntaxOutcome::Prepared(term);
    }
    join_definition_term(set.graph.clone(), term)
}

fn join_definition_term(
    mut graph: PreparedRealSyntaxGraph,
    mut term: PreparedRealSyntaxGraph,
) -> RealSyntaxOutcome {
    let offset = graph.nodes.len();
    for node in &mut term.nodes {
        match node {
            PreparedRealSyntaxNode::Application { children, .. }
            | PreparedRealSyntaxNode::IndexedApplication { children, .. }
            | PreparedRealSyntaxNode::Annotated { children, .. }
            | PreparedRealSyntaxNode::Quantifier { children, .. } => {
                for child in children {
                    *child += offset;
                }
            }
            _ => {}
        }
    }
    graph.root = term.root + offset;
    graph.nodes.extend(term.nodes);
    RealSyntaxOutcome::Prepared(graph)
}

pub(super) fn prepare_integer(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    budget: usize,
) -> RealSyntaxOutcome {
    if let Err(reason) = control.poll() {
        return RealSyntaxOutcome::Stopped(reason);
    }
    if let Some(name) = env.uf_declaration_outside_logic() {
        return error(root, RealSyntaxErrorKind::OutsideLogic { name });
    }
    let admitted = |sort| {
        matches!(
            sort,
            RealSyntaxSort::Integer | RealSyntaxSort::Boolean | RealSyntaxSort::Uninterpreted(_)
        )
    };
    if env
        .symbols
        .iter()
        .any(|s| !admitted(s.result_sort) || s.arg_sorts.iter().any(|s| !admitted(*s)))
        || env
            .definitions
            .iter()
            .any(|d| !admitted(d.result_sort) || d.params.iter().any(|(_, s)| !admitted(*s)))
    {
        return error(
            root,
            RealSyntaxErrorKind::OutsideLogic {
                name: std::sync::Arc::from("Real"),
            },
        );
    }
    prepare_with_definitions(root, env, control, budget, true)
}

pub(super) fn prepare_quantified(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    control: &CheckControl,
    budget: usize,
) -> RealSyntaxOutcome {
    let mut set = DefinitionSet::default();
    for _ in &env.definitions {
        if let Err(outcome) = append_definition_mode(env, &mut set, control, budget, true) {
            return outcome;
        }
    }
    let remaining = budget.saturating_sub(set.graph.nodes.len());
    let term = match prepare_definition_term_mode(root, env, &set, control, remaining, true) {
        RealSyntaxOutcome::Prepared(graph) => graph,
        RealSyntaxOutcome::Incomplete { .. } => {
            return RealSyntaxOutcome::Incomplete { bound: budget }
        }
        outcome => return outcome,
    };
    join_definition_term(set.graph, term)
}
