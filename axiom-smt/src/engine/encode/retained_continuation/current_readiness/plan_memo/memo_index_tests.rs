#[test]
fn request_indexes_reuse_only_unchanged_capture_and_query() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    with_owner(|owner, snapshot, control, _| {
        let mut memo = PlanMemo::new(snapshot, control);
        let graph = &owner.solver.certificate.structural_capture;
        let first = memo.introductions(graph, control).unwrap();
        let second = memo.introductions(graph, control).unwrap();
        assert!(Arc::ptr_eq(&first, &second));
        let first = memo.dag(snapshot, control).unwrap();
        let second = memo.dag(snapshot, control).unwrap();
        assert!(Arc::ptr_eq(&first, &second));
    });
}

#[test]
fn request_introduction_index_rebuilds_after_current_acceptance() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    with_owner(|owner, snapshot, control, _| {
        let mut memo = PlanMemo::new(snapshot, control);
        let before = memo
            .introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        let term = snapshot.assertions()[0].term;
        let captured = captured_original(snapshot, term).unwrap();
        let key = (captured, captured, owner.true_lit);
        assert!(!before.reflexive.contains(&key));
        assert!(owner.solver.certificate.reflexive_equality(
            TermRef::Original(term),
            TermRef::Original(term),
            owner.true_lit,
        ));
        let after = memo
            .introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        assert!(!Arc::ptr_eq(&before, &after));
        assert!(after.reflexive.contains(&key));
    });
}

#[test]
fn request_introduction_index_rebuilds_for_foreign_or_absent_revision() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    with_owner(|owner, snapshot, control, _| {
        let mut memo = PlanMemo::new(snapshot, control);
        let first = memo
            .introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        let foreign = StructuralCapture::default();
        let empty = memo.introductions(&foreign, control).unwrap();
        assert!(!Arc::ptr_eq(&first, &empty));
        assert!(empty.bindings.is_empty());
        owner
            .solver
            .certificate
            .structural_capture
            .exhaust_input_revision_for_test();
        let first = memo
            .introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        assert!(!Arc::ptr_eq(&empty, &first));
        let second = memo
            .introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        assert!(!Arc::ptr_eq(&first, &second));
        assert!(memo.introductions.is_none());
    });
}

#[test]
fn request_dag_never_reuses_foreign_snapshot_or_control() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    let (_foreign_session, foreign, _) =
        prepared_script("(set-logic QF_UF)(declare-const z Bool)(assert z)(check-sat)");
    with_owner(|_, snapshot, control, _| {
        let mut memo = PlanMemo::new(snapshot, control);
        let first = memo.dag(snapshot, control).unwrap();
        let other = memo.dag(&foreign, control).unwrap();
        assert!(!Arc::ptr_eq(&first, &other));
        assert_eq!(
            other.node(other.assertions[0]).term,
            foreign.assertions()[0].term
        );
        let other_control = CheckControl::new(&CheckLimits::default());
        let other = memo.dag(snapshot, &other_control).unwrap();
        assert!(!Arc::ptr_eq(&first, &other));
        assert!(Arc::ptr_eq(&first, &memo.dag(snapshot, control).unwrap()));
    });
}

#[test]
fn request_indexes_poll_on_cache_hits() {
    let _references = crate::engine::recompute_switch::set_off_for_test(true);
    with_owner(|owner, snapshot, control, _| {
        let mut memo = PlanMemo::new(snapshot, control);
        memo.dag(snapshot, control).unwrap();
        memo.introductions(&owner.solver.certificate.structural_capture, control)
            .unwrap();
        let stop = control
            .exhaust(crate::check_control::ResourceKind::Steps)
            .unwrap_err();
        for error in [
            memo.dag(snapshot, control).err().unwrap(),
            memo.introductions(&owner.solver.certificate.structural_capture, control)
                .err()
                .unwrap(),
        ] {
            assert!(matches!(error,
                RepeatFailure::Execution(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                )) if reason == stop));
        }
    });
}

#[test]
fn request_index_references_reject_corrupt_cached_outputs() {
    let _references = crate::engine::recompute_switch::set_off_for_test(false);
    let (_foreign_session, foreign, _) =
        prepared_script("(set-logic QF_UF)(declare-const z Bool)(assert z)(check-sat)");
    with_owner(|owner, snapshot, control, _| {
        let graph = &owner.solver.certificate.structural_capture;
        for field in 0..6 {
            let mut memo = PlanMemo::new(snapshot, control);
            drop(memo.introductions(graph, control).unwrap());
            let index = Arc::get_mut(&mut memo.introductions.as_mut().unwrap().1).unwrap();
            let term = CapturedTerm::Derived(usize::MAX);
            let literal = Var(999).pos();
            match field {
                0 => {
                    index.bindings.insert((term, literal));
                }
                1 => {
                    index.equalities.insert((term, term, literal));
                }
                2 => {
                    index
                        .originals
                        .insert((InputOccurrence::Assumption(999), term));
                }
                3 => {
                    index.roots.insert(InputOccurrence::Assumption(999));
                }
                4 => {
                    index.reflexive.insert((term, term, literal));
                }
                5 => {
                    index.assumptions.insert(999, literal);
                }
                _ => unreachable!(),
            }
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    memo.introductions(graph, control).unwrap();
                }))
                .is_err(),
                "corrupt introduction field {field} was reused"
            );
        }
        for field in 0..13 {
            let mut memo = PlanMemo::new(snapshot, control);
            drop(memo.dag(snapshot, control).unwrap());
            Arc::get_mut(memo.dag.as_mut().unwrap())
                .unwrap()
                .damage_for_test(field, &foreign);
            assert!(
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    memo.dag(snapshot, control).unwrap();
                }))
                .is_err(),
                "corrupt DAG field {field} was reused"
            );
        }
    });
}

#[test]
fn request_index_references_count_each_lookup_and_stay_off_in_measurements() {
    use crate::engine::recompute_switch as sw;
    with_owner(|owner, snapshot, control, _| {
        for off in [false, true] {
            let _references = sw::set_off_for_test(off);
            let before = (sw::introduction_indexes(), sw::query_dags());
            let mut memo = PlanMemo::new(snapshot, control);
            for _ in 0..2 {
                memo.introductions(&owner.solver.certificate.structural_capture, control)
                    .unwrap();
                memo.dag(snapshot, control).unwrap();
            }
            let delta = if off { 0 } else { 2 };
            assert_eq!(sw::introduction_indexes(), before.0 + delta);
            assert_eq!(sw::query_dags(), before.1 + delta);
        }
    });
}

#[test]
fn request_index_reference_counters_are_independent() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let others = || {
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures(),
            sw::structural_audits(),
            sw::plan_inputs(),
            sw::readiness_consumptions(),
            sw::preview_handoffs(),
            sw::replay_records(),
        ]
    };
    let before = others();
    let counts = (sw::introduction_indexes(), sw::query_dags());
    assert!(sw::gate_introduction_index());
    assert_eq!(
        (sw::introduction_indexes(), sw::query_dags()),
        (counts.0 + 1, counts.1)
    );
    assert_eq!(others(), before);
    assert!(sw::gate_query_dag());
    assert_eq!(
        (sw::introduction_indexes(), sw::query_dags()),
        (counts.0 + 1, counts.1 + 1)
    );
    assert_eq!(others(), before);
}
