#[test]
fn missing_graph_revision_never_reuses_a_plan() {
    with_owner(|owner, snapshot, control, activation| {
        let _references = crate::engine::recompute_switch::set_off_for_test(true);
        let mut memo = filled_memo(owner, snapshot, control, activation);
        memo.entry.as_mut().unwrap().inputs.graph_revision = None;
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        let after = observations_for_test();
        assert_eq!(after.computed - before.computed, 1);
        assert_eq!(after.reused - before.reused, 0);
    });
}

#[test]
fn changed_graph_revision_recomputes_with_references_off() {
    with_owner(|owner, snapshot, control, activation| {
        let _references = crate::engine::recompute_switch::set_off_for_test(true);
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let graph = &mut owner.solver.certificate.structural_capture;
        let recipe = graph
            .introductions()
            .iter()
            .find(|recipe| matches!(recipe, IntroductionRecipe::Atom { .. }))
            .unwrap()
            .clone();
        let position = graph
            .introductions()
            .iter()
            .position(|item| item == &recipe)
            .unwrap();
        graph.introductions_mut_for_test()[position] = recipe;
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        let after = observations_for_test();
        assert_eq!(after.computed - before.computed, 1);
        assert_eq!(after.reused - before.reused, 0);
    });
}

#[test]
fn disabled_plan_reference_keeps_no_graph_copy() {
    with_owner(|owner, snapshot, control, activation| {
        use crate::engine::recompute_switch as sw;
        let _references = sw::set_off_for_test(true);
        let mut memo = filled_memo(owner, snapshot, control, activation);
        let key = &memo.entry.as_ref().unwrap().inputs;
        assert!(!key.has_reference);
        assert!(key.introductions.is_empty());
        assert!(key.clauses.is_empty());
        assert!(key.links.is_empty());
        assert!(key.normalizations.is_empty());
        assert!(key.metadata.is_empty());
        assert!(key.binding.is_none());
        assert!(key.local_context.is_none());
        let before = sw::plan_inputs();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        assert_eq!(sw::plan_inputs(), before);
    });
}

#[test]
fn enabling_plan_reference_rebuilds_an_unrecorded_key() {
    with_owner(|owner, snapshot, control, activation| {
        use crate::engine::recompute_switch as sw;
        let off = sw::set_off_for_test(true);
        let mut memo = filled_memo(owner, snapshot, control, activation);
        drop(off);
        let _references = sw::set_off_for_test(false);
        let before = observations_for_test();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        let after = observations_for_test();
        assert_eq!(after.computed - before.computed, 1);
        assert_eq!(after.reused - before.reused, 0);
        let before = sw::plan_inputs();
        CurrentReplayReady::seal_with_plan(owner, snapshot, control, activation, &[], &mut memo)
            .unwrap();
        assert!(sw::plan_inputs() > before);
    });
}

#[test]
fn plan_input_reference_counter_is_independent() {
    use crate::engine::recompute_switch as sw;
    let _references = sw::set_off_for_test(false);
    let before = [
        sw::reference_walks(),
        sw::differential_seals(),
        sw::plan_recomputes(),
        sw::census_recaptures(),
        sw::structural_audits(),
    ];
    let inputs = sw::plan_inputs();
    assert!(sw::gate_plan_inputs());
    assert_eq!(sw::plan_inputs(), inputs + 1);
    assert_eq!(
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures(),
            sw::structural_audits()
        ],
        before
    );
}

#[test]
fn unchanged_graph_revision_still_checks_every_current_input() {
    let changes: &[fn(&mut PlanInputs)] = &[
        |key| {
            let mut view = (*key.view).clone();
            view.corrupt_current_readiness_for_test(false);
            key.view = Arc::new(view);
        },
        |key| {
            let mut view = (*key.view).clone();
            view.corrupt_current_readiness_for_test(true);
            key.view = Arc::new(view);
        },
        |key| {
            key.consumers.pop().unwrap();
        },
        |key| {
            key.consumers[0].source = CheckedOccurrenceSource::Unit {
                slot: usize::MAX,
                role: u8::MAX,
            };
        },
        |key| key.consumers[0].administrative ^= true,
        |key| key.consumers[0].artifact = ArtifactId::LOCAL,
        |key| key.consumers[0].raw.push(Lit(0)),
        |key| key.consumers[0].semantic.push(Lit(0)),
        |key| key.consumers[0].positions.push(None),
        |key| {
            let mut ids: Vec<_> = key.consumers[0].ancestry.ids().collect();
            ids.push(ArtifactId::LOCAL);
            key.consumers[0].ancestry.replace_ids_for_test(ids);
        },
        |key| key.registry = None,
        |key| key.registry.as_mut().unwrap().damage_identity_for_test(),
        |key| key.registry.as_mut().unwrap().damage_revision_for_test(),
        |key| key.registry.as_mut().unwrap().damage_container_for_test(),
    ];
    with_owner(|owner, snapshot, control, activation| {
        let _references = crate::engine::recompute_switch::set_off_for_test(true);
        for (field, change) in changes.iter().enumerate() {
            let mut memo = filled_memo(owner, snapshot, control, activation);
            change(&mut memo.entry.as_mut().unwrap().inputs);
            let before = observations_for_test();
            CurrentReplayReady::seal_with_plan(
                owner,
                snapshot,
                control,
                activation,
                &[],
                &mut memo,
            )
            .unwrap();
            let after = observations_for_test();
            assert_eq!(after.computed - before.computed, 1, "field {field}");
            assert_eq!(after.reused - before.reused, 0, "field {field}");
        }
    });
}
