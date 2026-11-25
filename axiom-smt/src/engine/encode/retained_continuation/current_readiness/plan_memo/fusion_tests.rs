#[test]
fn fused_readiness_consumption_uses_private_evidence_with_reference_off() {
    with_owner(|owner, snapshot, control, activation| {
        use crate::engine::recompute_switch as sw;
        let _references = sw::set_off_for_test(true);
        let mut memo = PlanMemo::new(snapshot, control);
        let before = sw::readiness_consumptions();
        let ready = CurrentReplayReady::seal_for_search(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        )
        .unwrap();
        assert_eq!(sw::readiness_consumptions(), before);
        let current = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        )
        .unwrap();
        ready.0.compare_audited(&current).unwrap();
        ready.revalidate(&current).unwrap();
    });
}

#[test]
fn fused_readiness_consumption_keeps_the_full_reference() {
    with_owner(|owner, snapshot, control, activation| {
        use crate::engine::recompute_switch as sw;
        let _references = sw::set_off_for_test(false);
        let mut memo = PlanMemo::new(snapshot, control);
        let before = sw::readiness_consumptions();
        CurrentReplayReady::seal_for_search(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        assert_eq!(sw::readiness_consumptions(), before + 1);
    });
}

#[test]
fn readiness_consumption_reference_counter_is_independent() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let before = [
        sw::reference_walks(),
        sw::differential_seals(),
        sw::plan_recomputes(),
        sw::census_recaptures(),
        sw::structural_audits(),
        sw::plan_inputs(),
    ];
    let count = sw::readiness_consumptions();
    assert!(sw::gate_readiness_consumption());
    assert_eq!(sw::readiness_consumptions(), count + 1);
    assert_eq!(
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures(),
            sw::structural_audits(),
            sw::plan_inputs()
        ],
        before
    );
}

#[test]
fn fused_readiness_consumption_polls_before_search_authority() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (_, snapshot, _) = prepared_script(SCRIPT);
    let reads = Rc::new(Cell::new(0usize));
    let stop_at = Rc::new(Cell::new(usize::MAX));
    let clock_reads = reads.clone();
    let clock_stop = stop_at.clone();
    let limits = CheckLimits {
        timeout: Some(Duration::from_millis(1)),
        cancellation: None,
    };
    let control = CheckControl::with_test_clock(&limits, move || {
        let current = clock_reads.get() + 1;
        clock_reads.set(current);
        if current >= clock_stop.get() {
            Duration::from_millis(1)
        } else {
            Duration::ZERO
        }
    });
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    with_bound_owner(
        &snapshot,
        &control,
        |owner, snapshot, control, activation| {
            reads.set(0);
            let mut memo = PlanMemo::new(snapshot, control);
            CurrentReplayReady::seal_with_plan(
                owner,
                snapshot,
                control,
                activation,
                &[],
                &mut memo,
            )
            .unwrap();
            let seal_reads = reads.get();
            reads.set(0);
            stop_at.set(seal_reads + 1);
            let mut memo = PlanMemo::new(snapshot, control);
            let result = CurrentReplayReady::seal_for_search(
                owner,
                snapshot,
                control,
                activation,
                &[],
                &mut memo,
            );
            assert!(matches!(
                result,
                Err(RepeatFailure::Execution(Failure::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
                )))
            ));
            assert_eq!(reads.get(), seal_reads + 1);
        },
    );
}

#[test]
fn replay_collectors_stay_empty_with_references_off() {
    use crate::engine::encode::replay_approval::{recapture_meter, records_meter};
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    recapture_meter::reset();
    records_meter::reset();
    with_owner(|_, _, _, _| {
        assert!(recapture_meter::passes().is_empty());
        assert!(records_meter::passes().is_empty());
    });
}

#[test]
fn replay_collectors_record_with_references_on() {
    use crate::engine::encode::replay_approval::{recapture_meter, records_meter};
    let _references = crate::engine::recompute_switch::set_off_for_test(false);
    recapture_meter::reset();
    records_meter::reset();
    with_owner(|_, _, _, _| {
        assert!(!recapture_meter::passes().is_empty());
        assert!(!records_meter::passes().is_empty());
    });
}

#[test]
fn borrowed_replay_records_compare_the_owned_reference_on_every_recapture() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let before = sw::replay_records();
    with_owner(|_, _, _, _| {
        assert_eq!(sw::replay_records(), before + 1);
    });
}

#[test]
fn borrowed_replay_records_skip_the_owned_reference_when_disabled() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(true);
    let before = sw::replay_records();
    with_owner(|_, _, _, _| {
        assert_eq!(sw::replay_records(), before);
    });
}

#[test]
fn borrowed_replay_reference_counter_is_independent() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let before = [
        sw::reference_walks(),
        sw::differential_seals(),
        sw::plan_recomputes(),
        sw::census_recaptures(),
        sw::structural_audits(),
        sw::plan_inputs(),
        sw::readiness_consumptions(),
        sw::preview_handoffs(),
    ];
    let count = sw::replay_records();
    assert!(sw::gate_replay_records());
    assert_eq!(sw::replay_records(), count + 1);
    assert_eq!(
        before,
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures(),
            sw::structural_audits(),
            sw::plan_inputs(),
            sw::readiness_consumptions(),
            sw::preview_handoffs(),
        ]
    );
}
