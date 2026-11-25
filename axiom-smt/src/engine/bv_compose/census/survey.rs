use super::*;

pub(crate) fn graph(
    problem: &BvProblem,
    budget: &AigBudget,
    bound: usize,
    control: &CheckControl,
) -> Result<String, ComposeError> {
    phase("aig_build");
    resources::preflight(problem, budget, control)?;
    let mut aig = Aig::new();
    let mut nodes = Vec::new();
    let mut index = FxHashMap::default();
    let mut complete = true;
    let mut stop = String::new();
    for node in problem.nodes() {
        if let Err(reason) = control.poll() {
            complete = false;
            stop = format!("{reason:?}");
            break;
        }
        let edges = compile_node(
            &mut aig,
            ProjectionView::new(&nodes, &index),
            node.kind,
            node.id,
            &node.arguments,
            node.width.map(|width| width.get()),
            node.constant.as_deref(),
        )?;
        index.insert(node.id, nodes.len());
        nodes.push(NodeProjection {
            source: node.id,
            width: node.width.map(|width| width.get()),
            edges,
        });
        if aig.node_count() as usize > bound + 1 && nodes.len() < problem.nodes().len() {
            complete = false;
            stop = "node_bound".into();
            break;
        }
    }
    let built = aig.node_count().saturating_sub(1);
    phase("graph_analysis");
    let opportunity = if complete {
        aig.census_opportunity()
    } else {
        "null".into()
    };
    Ok(format!(
        "{{\"complete\":{complete},\"nodes\":{built},\"compiled_source_nodes\":{},\"source_nodes\":{},\"stop\":{stop:?},\"opportunity\":{opportunity}}}",
        nodes.len(), problem.nodes().len()
    ))
}

pub(crate) fn first_check(
    problem: &BvProblem,
    budget: &AigBudget,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    phase("aig_build");
    let compiled = compile_bv(problem, budget, control)?;
    update(|counters| {
        counters.gates = compiled.metrics.borrow().gates;
        counters.variables = compiled.payload.num_vars;
        counters.clauses = compiled.payload.clauses.len();
        counters.operations = compiled.operations.len();
        counters.wide_operations = compiled.metrics.borrow().operations_above_four;
    });
    phase("first_check_gate");
    let accepted =
        check_bit_blast_with(&compiled.payload, control).map_err(|error| match error {
            ProducerFailure::Invalid(error) => ComposeError::GateCheck(error),
            ProducerFailure::Stopped(reason) => ComposeError::Stopped(reason),
        })?;
    phase("first_check_binding");
    binding::check_binding(
        &compiled.problem,
        &compiled.manifest,
        &compiled.operations,
        &compiled.payload,
    )
    .map_err(ComposeError::BindingRejected)?;
    phase("first_check_operations_and_insertion");
    let mut solver = Solver::new(NoTheory);
    insert_accepted(&compiled, &accepted, &mut solver, control)?;
    phase("first_check_complete");
    Ok(())
}
