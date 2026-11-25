use super::super::lowering::pipe::{read_integer, Parsed};
use super::super::{prepare_definitions_only, prepare_term, RealSyntaxLogic, RealSyntaxOutcome};
use super::{lower_bundle, original::Originals, pipe::Prepared, Failure, Meter, Refusal};
use crate::reader::{Node, SExpr, Syntax};
use std::rc::Rc;

#[path = "refinement_prefix.rs"]
mod prefix;
pub(super) use prefix::ReadPrefix;

pub(super) fn prepare(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
) -> Result<Prepared, Failure> {
    #[cfg(test)]
    if let Ok(path) = std::env::var("INTEGER_REFINEMENT_DIFFERENTIAL") {
        return super::refinement_shared_tests::compare_source(bytes, logic, lemmas, meter, &path);
    }
    prepare_mode(bytes, logic, lemmas, meter, false)
}

fn prepared(outcome: RealSyntaxOutcome) -> Result<super::super::PreparedRealSyntaxGraph, Failure> {
    match outcome {
        RealSyntaxOutcome::Prepared(graph) => Ok(graph),
        RealSyntaxOutcome::Stopped(reason) => Err(Failure::Stopped(reason)),
        RealSyntaxOutcome::Incomplete { bound } => Err(Failure::Incomplete {
            stage: "preparation",
            bound,
        }),
        RealSyntaxOutcome::Error(error) => Err(Failure::Refused(Refusal::Unbound(format!(
            "refinement preparation: {error:?}"
        )))),
    }
}

pub(super) fn prepare_graph(
    root: Node<'_>,
    environment: &super::super::RealSyntaxEnvironment,
    definitions: usize,
    validated: &mut bool,
    expanded: bool,
    meter: &Meter<'_>,
) -> Result<(super::super::PreparedRealSyntaxGraph, usize), Failure> {
    let separate = *validated && environment.logic.is_integer() && !expanded;
    let outcome = if separate {
        meter.control.poll().map_err(Failure::Stopped)?;
        // The immutable signature was checked by the first successful preparation.
        super::super::definitions::prepare_with_definitions(
            root,
            environment,
            meter.control,
            meter.bound,
            false,
        )
    } else {
        prepare_term(root, environment, meter.control, meter.bound)
    };
    let graph = prepared(outcome)?;
    *validated = true;
    let nodes = graph
        .nodes
        .len()
        .saturating_add(if separate { definitions } else { 0 });
    Ok((graph, nodes))
}

pub(super) fn prepare_mode(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
    expanded: bool,
) -> Result<Prepared, Failure> {
    #[cfg(test)]
    if expanded {
        return super::refinement_reference::prepare(bytes, logic, lemmas, meter);
    }
    let bundle = read_bundle(bytes, logic, lemmas, meter, expanded)?;
    let lowered = lower_bundle(&bundle.originals, &bundle.lemmas, meter)?;
    Ok(Prepared {
        originals: bundle.originals,
        lowered,
        status: None,
        prepared_nodes: bundle.prepared_nodes,
    })
}

pub(super) struct OriginalBundle {
    pub(super) originals: Originals,
    pub(super) lemmas: Vec<Vec<u32>>,
    pub(super) prepared_nodes: usize,
}

pub(super) fn read_bundle(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
    expanded: bool,
) -> Result<OriginalBundle, Failure> {
    read_bundle_with_prefix(bytes, logic, lemmas, meter, expanded, 0, &mut None)
}

pub(super) fn read_bundle_reusing(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
    parent_assertions: usize,
    retained: &mut Option<ReadPrefix>,
) -> Result<OriginalBundle, Failure> {
    read_bundle_with_prefix(
        bytes,
        logic,
        lemmas,
        meter,
        false,
        parent_assertions,
        retained,
    )
}

fn read_bundle_with_prefix(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
    expanded: bool,
    parent_assertions: usize,
    retained: &mut Option<ReadPrefix>,
) -> Result<OriginalBundle, Failure> {
    let previous = retained.take();
    let work_start = meter.used;
    let Parsed { environment, forms } = read_integer(&mut &bytes[..], meter.control, logic)
        .map_err(|error| {
            Failure::Refused(Refusal::Unbound(format!("refinement read: {error:?}")))
        })?;
    let definitions = Rc::new(prepared(prepare_definitions_only(
        &environment,
        meter.control,
        meter.bound,
    ))?);
    let eligible = !expanded && parent_assertions > 0 && parent_assertions <= forms.len();
    let previous = match previous {
        Some(previous)
            if eligible
                && previous.definitions.nodes.len() == definitions.nodes.len()
                && previous.matches(&environment, &forms[..parent_assertions], meter)? =>
        {
            Some(previous)
        }
        _ => None,
    };
    let environment = Rc::new(environment);
    let (mut originals, mut count, mut validated, start, mut next) =
        if let Some(previous) = previous {
            // Recheck the current signature and its logic guards before using the parent graph.
            let syntax = Syntax::from_tree(&forms[0]);
            prepared(prepare_term(
                syntax.root(),
                &environment,
                meter.control,
                meter.bound,
            ))?;
            meter.take(previous.work)?;
            let originals = previous.originals_in(&environment, meter)?;
            (
                originals,
                previous.count,
                true,
                parent_assertions,
                Some(previous),
            )
        } else {
            (Originals::new(), definitions.nodes.len(), false, 0, None)
        };
    for (position, form) in forms.iter().enumerate().skip(start) {
        let syntax = Syntax::from_tree(form);
        let (graph, nodes) = prepare_graph(
            syntax.root(),
            &environment,
            definitions.nodes.len(),
            &mut validated,
            expanded,
            meter,
        )?;
        count = count.saturating_add(nodes);
        originals.append_with_work(&graph, &definitions, &environment, position, nodes, meter)?;
        if eligible && position + 1 == parent_assertions {
            next = ReadPrefix::capture(
                Rc::clone(&environment),
                Rc::clone(&definitions),
                &forms[..parent_assertions],
                &originals,
                count,
                meter.used - work_start,
                meter,
            )?;
        }
    }
    let mut lemma_nodes = Vec::with_capacity(lemmas.len());
    for clauses in lemmas {
        let mut nodes = Vec::with_capacity(clauses.len());
        for form in clauses {
            let syntax = Syntax::from_tree(form);
            let (graph, prepared_nodes) = prepare_graph(
                syntax.root(),
                &environment,
                definitions.nodes.len(),
                &mut validated,
                expanded,
                meter,
            )?;
            count = count.saturating_add(prepared_nodes);
            nodes.push(originals.append_term_with_work(
                &graph,
                &definitions,
                &environment,
                prepared_nodes,
                meter,
            )?);
        }
        lemma_nodes.push(nodes);
    }
    if eligible {
        meter.control.poll().map_err(Failure::Stopped)?;
    }
    *retained = next;
    Ok(OriginalBundle {
        originals,
        lemmas: lemma_nodes,
        prepared_nodes: count,
    })
}
