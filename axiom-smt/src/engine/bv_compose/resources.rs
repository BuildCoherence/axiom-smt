use super::*;

pub(super) const POLL_INTERVAL: usize = 256;
const MAX_DISTINCT_ARITY: usize = 3;

pub(super) fn poll(control: &CheckControl, count: usize) -> Result<(), ComposeError> {
    if count.is_multiple_of(POLL_INTERVAL) {
        control.poll().map_err(ComposeError::Stopped)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct ProjectionView<'a> {
    nodes: &'a [NodeProjection],
    index: &'a FxHashMap<IrId, usize>,
}

impl<'a> ProjectionView<'a> {
    pub(super) fn new(nodes: &'a [NodeProjection], index: &'a FxHashMap<IrId, usize>) -> Self {
        Self { nodes, index }
    }

    pub(super) fn get(self, id: IrId) -> Result<&'a NodeProjection, ComposeError> {
        self.index
            .get(&id)
            .and_then(|&index| self.nodes.get(index))
            .filter(|node| node.source == id)
            .ok_or(ComposeError::MissingNode(id))
    }
}

pub(super) fn projection_index(
    nodes: &[NodeProjection],
    control: &CheckControl,
) -> Result<FxHashMap<IrId, usize>, ComposeError> {
    let mut index = FxHashMap::default();
    for (count, node) in nodes.iter().enumerate() {
        poll(control, count)?;
        index.entry(node.source).or_insert(count);
    }
    Ok(index)
}

fn charge_lookup(count: &mut usize, budget: &AigBudget) -> Result<(), ComposeError> {
    if *count >= budget.max_work {
        return Err(ComposeError::Lower(AigError::Exhausted {
            kind: crate::engine::aig::AigBudgetKind::Work,
            needed: count.saturating_add(1),
            allowed: budget.max_work,
        }));
    }
    *count += 1;
    Ok(())
}

// A retained slot must fit an addressable vector of source/wire references.
pub(super) const MAX_RETAINED_SLOTS: usize = isize::MAX as usize / std::mem::size_of::<usize>();

fn work_exhausted(needed: usize, allowed: usize) -> ComposeError {
    ComposeError::Lower(AigError::Exhausted {
        kind: crate::engine::aig::AigBudgetKind::Work,
        needed,
        allowed,
    })
}

pub(super) fn charge_slots(
    used: usize,
    slots: usize,
    control: &CheckControl,
) -> Result<usize, ComposeError> {
    control.poll().map_err(ComposeError::Stopped)?;
    match used.checked_add(slots) {
        Some(needed) if needed <= MAX_RETAINED_SLOTS => Ok(needed),
        _ => Err(ComposeError::Stopped(
            control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .expect_err("unaddressable storage exhausts memory"),
        )),
    }
}

pub(super) fn preflight(
    problem: &BvProblem,
    budget: &AigBudget,
    control: &CheckControl,
) -> Result<usize, ComposeError> {
    let mut widths = FxHashMap::default();
    let mut used = 0usize;
    let mut count = 0usize;
    for node in problem.nodes() {
        poll(control, count)?;
        charge_lookup(&mut count, budget)?;
        #[cfg(any(test, feature = "certify"))]
        operation_name(node.kind, node.id)?;
        let mut operand_width = 0usize;
        let mut operand_sum = 0usize;
        for id in &node.arguments {
            poll(control, count)?;
            charge_lookup(&mut count, budget)?;
            let width = *widths.get(id).ok_or(ComposeError::MissingNode(*id))?;
            operand_width = operand_width.max(width);
            operand_sum = operand_sum.saturating_add(width);
        }
        let result_width = usize::try_from(node.width.map_or(1, |width| width.get())).unwrap();
        // Construction estimates are per-operation peak guards. Summing them
        // would charge shared and simplified gates repeatedly.
        let gates = wide::construction_gates_for_shape(
            node.kind,
            operand_width.max(result_width),
            node.arguments.len(),
        );
        if gates > budget.max_work {
            return Err(work_exhausted(gates, budget.max_work));
        }
        let slots = operand_sum
            .saturating_mul(2)
            .saturating_add(result_width.saturating_mul(6));
        used = charge_slots(used, slots, control)?;
        widths.insert(node.id, result_width);
    }
    let structural = problem
        .roots()
        .len()
        .saturating_mul(7)
        .saturating_add(problem.atoms().len().saturating_mul(3));
    charge_slots(used, structural, control)
}

// Preserve the admitted arities after resource preflight, before gate construction.
// Preflight retains its budget and cancellation precedence for large operand lists.
pub(super) fn check_admitted_arities(
    problem: &BvProblem,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    for (count, node) in problem.nodes().iter().enumerate() {
        poll(control, count)?;
        if node.kind == IrKind::Ground(Operator::Distinct)
            && node.arguments.len() > MAX_DISTINCT_ARITY
        {
            return Err(ComposeError::ArityMismatch {
                node: node.id,
                expected: 2,
                got: node.arguments.len(),
            });
        }
    }
    Ok(())
}

pub(super) fn check_projection_widths(
    problem: &BvProblem,
    projections: ProjectionView<'_>,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    for (count, source) in problem.nodes().iter().enumerate() {
        poll(control, count)?;
        let node = projections.get(source.id)?;
        if node.width != source.width.map(|width| width.get()) {
            return Err(ComposeError::WidthMismatch(source.id));
        }
        if node.edges.len() != usize::try_from(node.width.unwrap_or(1)).unwrap() {
            return Err(ComposeError::MissingBit(source.id));
        }
    }
    Ok(())
}

pub(super) trait Projections {
    fn projection(&self, id: IrId) -> Result<&NodeProjection, ComposeError>;
}

impl Projections for ProjectionView<'_> {
    fn projection(&self, id: IrId) -> Result<&NodeProjection, ComposeError> {
        self.get(id)
    }
}

#[cfg(test)]
impl<T: AsRef<[NodeProjection]> + ?Sized> Projections for &T {
    fn projection(&self, id: IrId) -> Result<&NodeProjection, ComposeError> {
        super::projection(self.as_ref(), id)
    }
}
