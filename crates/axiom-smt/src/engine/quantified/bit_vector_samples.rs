use super::*;
use crate::certify::bv_eval::BvSort;
use crate::certify::quantified::SampledInstanceClaim;
use crate::term::quantified::{OriginalBinderLocation, OriginalFormulaRef, OriginalKind};

pub(super) fn refute(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    ground_nodes: u64,
) -> Option<QuantifiedRefutation> {
    if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv) {
        return None;
    }
    let view = snapshot.original_view().ok()?;
    let budget = InstanceBudget {
        nodes: InstanceBudget::DEFAULT_NODES.min(ground_nodes),
    };
    let mut checker = QuantifiedChecker::new(snapshot);
    let mut facts = Vec::new();
    for assertion in view.assertions() {
        control.poll().ok()?;
        let OriginalFormulaRef::Syntax(id) = assertion.root else {
            continue;
        };
        let node = view.node(id).ok()?;
        if node.kind != OriginalKind::Forall || node.binders.is_empty() {
            continue;
        }
        let source = assertion.source?;
        for point in [0, 1, 2] {
            let vector = values(snapshot, node.binders, point, control)?;
            let claim = SampledInstanceClaim {
                assertion_id: assertion.id,
                block: OriginalBinderLocation {
                    root: source,
                    path: Box::new([]),
                },
                vector: vector.into_boxed_slice(),
            };
            let fact = checker
                .admit_sampled_instance(claim, &budget, control)
                .ok()?;
            facts.try_reserve(1).ok()?;
            facts.push(fact);
        }
    }
    if facts.is_empty() {
        return None;
    }
    let query = checker.ground_query(&facts, &budget, control).ok()?;
    checker.ground_bv_refuted(query, control).ok()?;
    let proof = checker.finalize().ok()?;
    control.poll().ok()?;
    (proof.has_bv_receipt() && proof.refutes(snapshot)).then_some(proof)
}

fn values(
    snapshot: &QuerySnapshot,
    binders: &[Sort],
    point: u8,
    control: &CheckControl,
) -> Option<Vec<Value>> {
    let mut values = Vec::new();
    values.try_reserve(binders.len()).ok()?;
    for &sort in binders {
        control.poll().ok()?;
        values.push(match evaluator::sort(snapshot, sort).ok()? {
            BvSort::Boolean => Value::Bool(point != 0),
            BvSort::BitVec { width } => {
                let integer = if point == 2 {
                    (Integer::from(1) << width) - 1
                } else {
                    Integer::from(point)
                };
                Value::Word(Word::try_from_int(width, integer).ok()?)
            }
        });
    }
    Some(values)
}
