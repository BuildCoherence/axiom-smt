use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Default)]
pub(crate) struct Counters {
    pub(crate) phase: &'static str,
    pub(crate) gates: usize,
    pub(crate) aig_nodes: usize,
    pub(crate) variables: u32,
    pub(crate) clauses: usize,
    pub(crate) decisions: u64,
    pub(crate) conflicts: u64,
    pub(crate) bve_variables: usize,
    pub(crate) bve_prefix_checked: bool,
    pub(crate) bve_fallback: bool,
    /// Eliminated pivots that are manifest node edges.
    pub(crate) bve_edge_pivots: usize,
    /// Eliminated pivots that are root or atom literals.
    pub(crate) bve_root_pivots: usize,
    pub(crate) root_hint_probes: u64,
    pub(crate) root_hint_seeds: u64,
    pub(crate) operand_width: Option<u32>,
    pub(crate) arithmetic_width: Option<u32>,
    pub(crate) operations: usize,
    pub(crate) wide_operations: usize,
    pub(crate) original_model_check: &'static str,
    /// Whether local search proposed the published model.
    pub(crate) local_search_model: bool,
    pub(crate) phase_ns: BTreeMap<&'static str, u128>,
    phase_started: Option<Instant>,
}

impl Counters {
    fn account_phase(&mut self) {
        if let Some(started) = self.phase_started.take() {
            *self.phase_ns.entry(self.phase).or_default() += started.elapsed().as_nanos();
        }
    }
}

thread_local! {
    static RECORD: RefCell<Option<Counters>> = const { RefCell::new(None) };
}

pub(crate) fn start() {
    RECORD.with(|record| *record.borrow_mut() = Some(Counters::default()));
}

pub(crate) fn take() -> Counters {
    update(Counters::account_phase);
    RECORD.with(|record| record.borrow_mut().take().unwrap_or_default())
}

pub(crate) fn update(change: impl FnOnce(&mut Counters)) {
    RECORD.with(|record| {
        if let Some(counters) = record.borrow_mut().as_mut() {
            change(counters);
        }
    });
}

pub(crate) fn phase(value: &'static str) {
    update(|counters| {
        counters.account_phase();
        counters.phase = value;
        counters.phase_started = Some(Instant::now());
    });
}

pub(crate) mod survey;

pub(crate) fn widths(problem: &BvProblem) {
    let index: FxHashMap<_, _> = problem
        .nodes()
        .iter()
        .map(|node| (node.id, node.width.map(|width| width.get())))
        .collect();
    let mut operand_width = 0;
    let mut arithmetic_width = 0;
    for node in problem.nodes() {
        for argument in &node.arguments {
            let width = index[argument].unwrap_or(1);
            operand_width = operand_width.max(width);
            if matches!(
                node.kind,
                IrKind::BitVector(
                    BvKind::Multiply
                        | BvKind::Udiv
                        | BvKind::Urem
                        | BvKind::Sdiv
                        | BvKind::Srem
                        | BvKind::Smod
                )
            ) {
                arithmetic_width = arithmetic_width.max(width);
            }
        }
    }
    update(|counters| {
        counters.operand_width = Some(operand_width);
        counters.arithmetic_width = Some(arithmetic_width);
    });
}

pub(crate) fn decide(
    problem: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    phase("aig_build");
    let compiled = match compile_bv_with_limits(problem, budget, limits, control) {
        Ok(compiled) => compiled,
        Err(ComposeError::Stopped(reason)) => {
            return Ok((BvOutcome::Unknown(reason), Metrics::default()));
        }
        Err(error) => return Err(error),
    };
    update(|counters| {
        counters.gates = compiled.metrics.borrow().gates;
        #[cfg(feature = "certify")]
        {
            counters.variables = compiled.payload.num_vars;
            counters.clauses = compiled.payload.clauses.len();
        }
        #[cfg(not(feature = "certify"))]
        {
            counters.variables = compiled.encoding.num_vars();
            counters.clauses = compiled.encoding.clauses().len();
        }
    });
    #[cfg(feature = "certify")]
    same_input(problem, &compiled.problem, control)?;
    let result = check(&compiled, control);
    let metrics = *compiled.metrics.borrow();
    match result {
        Err(ComposeError::Stopped(reason)) => Ok((BvOutcome::Unknown(reason), metrics)),
        result => result.map(|outcome| (outcome, metrics)),
    }
}

#[cfg(feature = "certify")]
fn check(compiled: &CompiledBv, control: &CheckControl) -> Result<BvOutcome, ComposeError> {
    phase("certificate");
    check_compiled(compiled, control)
}

#[cfg(not(feature = "certify"))]
fn check(compiled: &CompiledBv, control: &CheckControl) -> Result<BvOutcome, ComposeError> {
    decide_native(compiled, control)
}
