use super::*;
use crate::query::{CancellationToken, CheckLimits};

#[test]
fn packed_literal_capacity_rejects_overflow_before_narrowing() {
    assert_eq!(literal_count(0), Ok(0));
    assert_eq!(literal_count(MAX_LIT_VAR as usize), Ok(MAX_LIT_VAR));
    for count in [MAX_LIT_VAR as usize + 1, usize::MAX] {
        assert_eq!(
            literal_count(count),
            Err(AigError::Exhausted {
                kind: AigBudgetKind::LitSpace,
                needed: count,
                allowed: MAX_LIT_VAR as usize,
            })
        );
    }
}

#[test]
fn controlled_budget_lowers_beyond_all_three_former_limits() {
    assert_lowers_beyond_former_limits(&AigBudget::CONTROLLED);
    assert_eq!(AigBudget::CONTROLLED.max_vars, MAX_LIT_VAR as usize);
}

pub(crate) fn assert_lowers_beyond_former_limits(budget: &AigBudget) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut aig = Aig::controlled(&control);
    let inputs: Vec<_> = (0..100_001).map(|_| aig.new_input()).collect();
    let roots: Vec<_> = inputs.iter().copied().cycle().take(1_000_001).collect();
    let lowered = aig.lower(&roots, budget, &control).unwrap();
    assert_eq!(lowered.num_vars(), 100_001);
    assert_eq!(lowered.clauses().len(), 1_000_001);
    assert_eq!(lowered.roots().len(), roots.len());
}

#[test]
fn cancelled_construction_cannot_lower_even_constant_roots() {
    let cancellation = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation.clone()),
    });
    let mut aig = Aig::controlled(&control);
    cancellation.cancel();
    assert_eq!(aig.new_input(), AigLit::FALSE);
    assert!(matches!(
        aig.lower(&[AigLit::TRUE], &AigBudget::CONTROLLED, &control),
        Err(AigError::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn construction_observes_existing_memory_pressure() {
    use crate::__runtime::{AccountingScope, MemoryGovernor};
    let governor =
        MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true)).unwrap();
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(governor.resources()));
    let mut aig = Aig::controlled(&control);
    assert_eq!(aig.new_input(), AigLit::FALSE);
    assert_eq!(aig.node_count(), 1);
    assert_eq!(
        aig.check(),
        Err(AigError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
}

#[test]
fn allocation_failure_is_a_latched_memory_stop() {
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        allocate::<u64>(usize::MAX, &control),
        Err(AigError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    ));
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}
