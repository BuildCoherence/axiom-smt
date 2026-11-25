#[test]
fn reference_walk_counter_respects_the_switch() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = PlanMemo::new(snapshot, control);
        let before = crate::engine::recompute_switch::reference_walks();
        let switch = crate::engine::recompute_switch::set_off_for_test(true);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::reference_walks(),
            before,
            "reference walk ran with the switch set"
        );
        let before = crate::engine::recompute_switch::reference_walks();
        let switch = crate::engine::recompute_switch::set_off_for_test(false);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert!(
            crate::engine::recompute_switch::reference_walks() > before,
            "reference walk did not run with the switch unset"
        );
    });
}

#[test]
fn differential_seal_counter_respects_the_switch() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = PlanMemo::new(snapshot, control);
        let _path = SealPathGuard::enter(SealPath::External);
        let before = crate::engine::recompute_switch::differential_seals();
        let switch = crate::engine::recompute_switch::set_off_for_test(true);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::differential_seals(),
            before,
            "differential seal ran with the switch set"
        );
        let before = crate::engine::recompute_switch::differential_seals();
        let switch = crate::engine::recompute_switch::set_off_for_test(false);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert!(
            crate::engine::recompute_switch::differential_seals() > before,
            "differential seal did not run with the switch unset"
        );
    });
}

#[test]
fn plan_recompute_counter_respects_the_switch() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = PlanMemo::new(snapshot, control);
        let before = crate::engine::recompute_switch::plan_recomputes();
        let switch = crate::engine::recompute_switch::set_off_for_test(true);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::plan_recomputes(),
            before,
            "plan recomputation ran with the switch set"
        );
        let before = crate::engine::recompute_switch::plan_recomputes();
        let switch = crate::engine::recompute_switch::set_off_for_test(false);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert!(
            crate::engine::recompute_switch::plan_recomputes() > before,
            "plan recomputation did not run with the switch unset"
        );
    });
}

#[test]
fn census_recapture_counter_respects_the_switch() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = PlanMemo::new(snapshot, control);
        let before = crate::engine::recompute_switch::census_recaptures();
        let switch = crate::engine::recompute_switch::set_off_for_test(true);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::census_recaptures(),
            before,
            "census re-capture ran with the switch set"
        );
        let before = crate::engine::recompute_switch::census_recaptures();
        let switch = crate::engine::recompute_switch::set_off_for_test(false);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert!(
            crate::engine::recompute_switch::census_recaptures() > before,
            "census re-capture did not run with the switch unset"
        );
    });
}

#[test]
fn reference_walk_snapshot_respects_the_switch() {
    with_owner(|owner, snapshot, control, activation| {
        let mut memo = PlanMemo::new(snapshot, control);
        let before = crate::engine::recompute_switch::snapshots_taken();
        let switch = crate::engine::recompute_switch::set_off_for_test(true);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::snapshots_taken(),
            before,
            "snapshot taken with the switch set"
        );
        let walks = crate::engine::recompute_switch::reference_walks();
        let before = crate::engine::recompute_switch::snapshots_taken();
        let switch = crate::engine::recompute_switch::set_off_for_test(false);
        let _ = CurrentReplayReady::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            &[],
            &mut memo,
        );
        drop(switch);
        assert_eq!(
            crate::engine::recompute_switch::snapshots_taken() - before,
            crate::engine::recompute_switch::reference_walks() - walks,
            "snapshot not taken once per walk with the switch unset"
        );
        assert!(
            crate::engine::recompute_switch::snapshots_taken() > before,
            "snapshot not taken with the switch unset"
        );
    });
}
