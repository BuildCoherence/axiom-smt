use super::super::lowering::pipe::{read_integer, Parsed};
use super::super::{prepare_definitions_only, prepare_term, RealSyntaxLogic, RealSyntaxOutcome};
use super::{lower_bundle, original::Originals, pipe::Prepared, Failure, Meter, Refusal};
use crate::reader::{SExpr, Syntax};

pub(super) fn prepare(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
) -> Result<Prepared, Failure> {
    let Parsed { environment, forms } = read_integer(&mut &bytes[..], meter.control, logic)
        .map_err(|error| {
            Failure::Refused(Refusal::Unbound(format!("refinement read: {error:?}")))
        })?;
    let prepared = |outcome| match outcome {
        RealSyntaxOutcome::Prepared(graph) => Ok(graph),
        RealSyntaxOutcome::Stopped(reason) => Err(Failure::Stopped(reason)),
        RealSyntaxOutcome::Incomplete { bound } => Err(Failure::Incomplete {
            stage: "preparation",
            bound,
        }),
        RealSyntaxOutcome::Error(error) => Err(Failure::Refused(Refusal::Unbound(format!(
            "refinement preparation: {error:?}"
        )))),
    };
    let definitions = prepared(prepare_definitions_only(
        &environment,
        meter.control,
        meter.bound,
    ))?;
    let mut originals = Originals::new();
    let mut count = definitions.nodes.len();
    for (position, form) in forms.iter().enumerate() {
        let syntax = Syntax::from_tree(form);
        let graph = prepared(prepare_term(
            syntax.root(),
            &environment,
            meter.control,
            meter.bound,
        ))?;
        count = count.saturating_add(graph.nodes.len());
        originals.append(&graph, &definitions, &environment, position, meter)?;
    }
    let mut lemma_nodes = Vec::with_capacity(lemmas.len());
    for clauses in lemmas {
        let mut nodes = Vec::with_capacity(clauses.len());
        for form in clauses {
            let syntax = Syntax::from_tree(form);
            let graph = prepared(prepare_term(
                syntax.root(),
                &environment,
                meter.control,
                meter.bound,
            ))?;
            count = count.saturating_add(graph.nodes.len());
            nodes.push(originals.append_term(&graph, &definitions, &environment, meter)?);
        }
        lemma_nodes.push(nodes);
    }
    let lowered = lower_bundle(&originals, &lemma_nodes, meter)?;
    Ok(Prepared {
        originals,
        lowered,
        status: None,
        prepared_nodes: count,
    })
}
