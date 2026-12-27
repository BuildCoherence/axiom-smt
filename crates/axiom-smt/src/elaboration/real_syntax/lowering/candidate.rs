//! Check proposed assignments against every original assertion.
use crate::certify::real_eval::{RealLimits, RealModel};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrId};
use crate::engine::theory::lra::{
    join::Declared,
    original::{DeclaredConstant, OriginalProblem},
    pipeline,
};
use crate::exact::ExactRational;
use crate::term::Sort;

pub(super) fn checked(
    arena: &IrArena,
    boolean: Sort,
    roots: &[IrId],
    declared: &[Declared],
    control: &CheckControl,
    propose: impl FnOnce(&OriginalProblem) -> Option<Vec<ExactRational>>,
) -> Option<RealModel> {
    if declared.iter().any(|v| !v.real) {
        return None;
    }
    let real = arena.real_sort()?;
    let constants = declared
        .iter()
        .map(|v| DeclaredConstant {
            name: v.name.clone(),
            node: v.node,
            sort: real,
        })
        .collect::<Vec<_>>();
    let original =
        OriginalProblem::capture(arena, &constants, roots, &[], real, boolean, control).ok()?;
    let values = propose(&original)?;
    let variables = declared.iter().map(|v| v.node).collect::<Vec<_>>();
    let model = original.model(&variables, &values, &[], control).ok()?;
    let evaluation = original.evaluate(&model, &RealLimits::unbounded(), control);
    match pipeline::sat_answer(evaluation, model) {
        pipeline::Answer::CheckedSat(model) => Some(*model),
        _ => None,
    }
}
