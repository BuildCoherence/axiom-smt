#[test]
fn actual_boolean_root_normalization_keeps_both_producers_through_inprocessing() {
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(assert (or (not p) q))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let observation = Observation::start();
    let mut encoder = Encoder::new(&snapshot, &dag);
    let parents = encoder.assertion_artifacts.clone();
    assert_eq!(parents.len(), 2);
    encoder.encode(&control).unwrap();
    let events = observation.take();
    let (normalized, before, after) = events
        .iter()
        .find_map(|event| match event {
            Event::Normalized(source, result, before, after)
                if *source == parents[1] && before.len() == 2 && after.len() == 1 =>
            {
                Some((*result, before.clone(), after.clone()))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("actual Boolean root replacement missing: {events:?}"));
    let root = after[0];
    let predecessor = before.iter().copied().find(|&lit| lit != root).unwrap();
    assert!(events.iter().any(|event| matches!(event,
        Event::Assigned(lit, id, _) if *lit == !predecessor && *id == parents[0])));
    assert!(events.iter().any(|event| matches!(event,
        Event::Consumed(id) if *id == parents[0])));
    let ancestry = encoder.solver.ancestry_for_test(normalized);
    for parent in &parents {
        assert!(
            ancestry.contains(parent),
            "missing actual producer {parent:?}: {ancestry:?}"
        );
        assert_eq!(
            encoder
                .solver
                .metadata_for_test(*parent)
                .unwrap()
                .discipline(),
            PassDiscipline::Scoped
        );
    }
    let meta = encoder.solver.metadata_for_test(normalized).unwrap();
    assert_eq!(meta.discipline(), PassDiscipline::Scoped);
    assert_eq!(
        meta.provenance().as_slice(),
        &[snapshot.assertions()[0].id, snapshot.assertions()[1].id]
    );
    assert!(encoder
        .solver
        .consumers_for_test()
        .iter()
        .any(|consumer| consumer.artifact == normalized
            && consumer.location.0 == "unit"
            && consumer.lits == after));
    let learned = encoder
        .solver
        .root_inprocessing_for_test(root, normalized, &parents);
    let events = observation.take();
    assert!(events.iter().any(|event| matches!(event,
        Event::Consumed(id) if *id == normalized)));
    assert!(events.iter().any(|event| matches!(event,
        Event::Learned(id, _) if *id == learned)));
    assert_eq!(
        encoder
            .solver
            .metadata_for_test(learned)
            .unwrap()
            .provenance()
            .as_slice(),
        &[snapshot.assertions()[0].id, snapshot.assertions()[1].id]
    );
    assert_eq!(encoder.solver.solve(&[], &mut || false), SolveResult::Sat);
}
