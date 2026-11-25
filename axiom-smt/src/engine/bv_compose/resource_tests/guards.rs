use super::*;

/// A control that never stops and counts how often its clock is read.
fn counting_control() -> (CheckControl, Rc<Cell<usize>>) {
    let reads = Rc::new(Cell::new(0));
    let counter = Rc::clone(&reads);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(3_600)),
            ..CheckLimits::default()
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    (control, reads)
}

/// `terms` roots `(= ((_ repeat width) x_i) ((_ repeat width) y_i))` over one-bit words.
fn repeated_words(width: u32, terms: usize) -> BvProblem {
    let mut f = Fixture::new(1, 2 * terms);
    let mut roots = Vec::with_capacity(terms);
    for pair in f.words.clone().chunks(2) {
        let left = f
            .arena
            .intern_bv_repeat(&mut f.context, pair[0], width)
            .unwrap();
        let right = f
            .arena
            .intern_bv_repeat(&mut f.context, pair[1], width)
            .unwrap();
        roots.push(f.arena.intern_bv_equal(left, right).unwrap());
    }
    f.arena.freeze_bv_problem(&roots).unwrap()
}

/// Retained slots of one `repeated_words` term and its root: two one-bit words (6 each), two
/// repeats (2 for the operand, 6 per result bit), the equality (2 per operand bit, 6 for its
/// result), then 7 for the root and 3 for its equality atom.
fn repeated_term_slots(width: usize) -> usize {
    2 * 6 + 2 * (2 + 6 * width) + (2 * 2 * width + 6) + 7 + 3
}

/// Compile limits that allow no gate, so any construction is refused as a gate count.
fn no_gates(budget: &AigBudget) -> ComposeLimits {
    let mut limits = ComposeLimits::for_budget(budget);
    limits.max_gates = 0;
    limits
}

#[test]
fn two_thousand_operand_distinct_is_refused_before_any_gate() {
    let mut f = Fixture::new(1, 2_000);
    let problem = f.distinct();
    let b = budget();
    let (control, reads) = counting_control();
    // 1,999,000 word pairs at 5 gates each, against the pass's 1,000,000 work.
    refused_work(
        compile_bv_with_limits(&problem, &b, &no_gates(&b), &control),
        9_995_000,
        1_000_000,
    );
    // Storage growth polls once per node, in addition to the bounded lookup polling.
    assert!(
        reads.get() <= 2 + 2_001 + 4_001 / resources::POLL_INTERVAL,
        "{}",
        reads.get()
    );
}

#[test]
fn many_repeated_wide_words_are_admitted_above_the_legacy_slot_charge() {
    let b = budget();
    let width = 16_384usize;
    let problem = repeated_words(u32::try_from(width).unwrap(), 64);
    assert_eq!(
        resources::preflight(&problem, &b, &control()),
        Ok(64 * repeated_term_slots(width))
    );
    assert!(64 * repeated_term_slots(width) > 8_800_000);
}

#[test]
fn the_per_operation_peak_admits_its_exact_bound_and_refuses_one_below() {
    let mut f = Fixture::new(1, 80);
    let problem = f.distinct();
    let mut b = budget();
    // 3,160 pairs at 5 gates: a peak of 15,800. Slots: 80 words at 6, the distinct at 2 per
    // operand and 6, its root 7 and its atom 3.
    b.max_work = 15_800;
    assert_eq!(
        resources::preflight(&problem, &b, &control()),
        Ok(80 * 6 + (2 * 80 + 6) + 7 + 3)
    );
    b.max_work = 15_799;
    assert_eq!(
        resources::preflight(&problem, &b, &control()),
        Err(ComposeError::Lower(AigError::Exhausted {
            kind: AigBudgetKind::Work,
            needed: 15_800,
            allowed: 15_799,
        }))
    );
}

#[test]
fn retained_slots_do_not_spend_the_aig_variable_allowance() {
    let problem = repeated_words(64, 32);
    let needed = 32 * repeated_term_slots(64);
    assert_eq!(needed, 33_792);
    let mut b = budget();
    b.max_work = 2_048;
    b.max_vars = 0;
    assert_eq!(resources::preflight(&problem, &b, &control()), Ok(needed));
}

#[test]
fn retained_slot_growth_observes_the_shared_memory_stop() {
    use crate::__runtime::{AccountingScope, MemoryGovernor};
    use crate::check_control::ResourceKind;
    let governor =
        MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true)).unwrap();
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(governor.resources()));
    assert_eq!(
        resources::charge_slots(0, 1, &control),
        Err(ComposeError::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert_eq!(resources::charge_slots(0, 1, &super::control()), Ok(1));
}
