fn retained_barrier_roots_for_test(
    owner: &RetainedEngine,
    expired: &[ArtifactId],
) -> Vec<ArtifactId> {
    let mut roots = Vec::new();
    for occurrence in owner.occurrences.values() {
        roots.extend([
            occurrence.artifact,
            occurrence.coverage,
            occurrence.coverage_recipe,
        ]);
    }
    for gate in &owner.gates {
        roots.extend(gate.coverage.iter().flatten().copied());
    }
    for recipe in owner.recipes.values() {
        roots.extend(recipe.coverage);
        roots.extend(recipe.coverage_recipe);
        assert_eq!(recipe.prerequisites, recipe.prerequisite_recipe);
    }
    for &root in &roots {
        assert!(
            !expired.contains(&root),
            "expired retained export root: {root:?}"
        );
        assert!(!owner
            .solver
            .ancestry_for_test(root)
            .iter()
            .any(|id| expired.contains(id)));
    }
    roots
}

#[test]
fn retained_actual_pass_retirement_preserves_identical_binary_artifact_occurrences() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or (not p) q))(assert (or (not p) (not q)))(check-sat)");
    let saved = std::rc::Rc::new(std::cell::RefCell::new(None));
    BEFORE_RETAINED_SEARCH.with(|hook| {
        let snapshot = first.clone();
        let saved = saved.clone();
        *hook.borrow_mut() = Some(Box::new(move |owner, activation| {
            let dag = Dag::build(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
            let p = retained_literal(&dag, &snapshot, owner, "p");
            let learned = owner.solver.learn_decision_for_test(activation, p);
            *saved.borrow_mut() = Some((p, learned));
        }));
    });
    let observation = Observation::start();
    let (owner, candidate, _) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    retained_driver_model(&first, candidate.unwrap());
    let identity = owner.solver.retained_identity_for_test();
    let (p, survivor) = saved.borrow().unwrap();
    let (second, control) = append_prepared(&mut session, "(assert (not p))(declare-sort U 0)(declare-const d U)(declare-const e U)(declare-const y U)(declare-const z U)(push 1)(assert (not p))(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))(check-sat)");
    let expired = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    BEFORE_RETAINED_SEARCH.with(|hook| {
        let expired = expired.clone();
        *hook.borrow_mut() = Some(Box::new(move |owner, activation| {
            let pass = pass_emissions()
                .into_iter()
                .find(|emission| emission.source == ClauseSource::EqualityLearning)
                .unwrap();
            assert_pass_storage(owner, &pass);
            let t = owner.solver.new_var().pos();
            let r = owner.solver.new_var().pos();
            let equality = pass.semantic[0];
            assert!(owner.solver.add_clause(&[!equality, !t, r]));
            let mut conflict = vec![!equality, !t, !r];
            conflict.extend(owner.solver.expected_guards_for_test(pass.artifact));
            assert!(owner.solver.add_clause(&conflict));
            let learned = owner.solver.learn_decision_for_test(activation, t);
            assert!(owner
                .solver
                .ancestry_for_test(learned)
                .contains(&pass.artifact));
            let mirrors: Vec<_> = owner
                .solver
                .consumers_for_test()
                .into_iter()
                .filter(|consumer| {
                    consumer.artifact == learned
                        && consumer.location.0 == "binary"
                        && consumer.lits.contains(&!t)
                })
                .collect();
            assert_eq!(mirrors.len(), 2, "source-guarded learned binary mirrors");
            for mirror in &mirrors {
                owner.solver.assert_guards_for_test(learned, &mirror.lits);
            }
            *expired.borrow_mut() = vec![pass.artifact, learned];
        }));
    });
    let (owner, candidate, _) = retained_driver_compare(&second, &control, owner);
    retained_driver_model(&second, candidate.unwrap());
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    let physical = owner.solver.consumers_for_test();
    let survivor_mirrors: Vec<_> = physical
        .iter()
        .filter(|consumer| consumer.artifact == survivor && consumer.location.0 == "binary")
        .cloned()
        .collect();
    assert_eq!(survivor_mirrors.len(), 2);
    let duplicate = physical
        .iter()
        .find(|consumer| {
            consumer.location.0 == "binary"
                && consumer.artifact != survivor
                && consumer.lits == survivor_mirrors[0].lits
        })
        .unwrap()
        .artifact;
    let duplicate_mirrors: Vec<_> = physical
        .iter()
        .filter(|consumer| consumer.artifact == duplicate && consumer.location.0 == "binary")
        .cloned()
        .collect();
    assert_eq!(duplicate_mirrors.len(), 2);
    for consumer in survivor_mirrors.iter().chain(&duplicate_mirrors) {
        owner
            .solver
            .assert_guards_for_test(consumer.artifact, &consumer.lits);
    }
    observation.take();
    let child_artifact = owner.occurrences[&second.assertions()[3].id].artifact;
    let child_consumers: Vec<_> = physical
        .iter()
        .filter(|consumer| consumer.artifact == child_artifact && consumer.location.0 == "binary")
        .collect();
    assert_eq!(child_consumers.len(), 2);
    assert_ne!(child_artifact, duplicate);
    assert_ne!(child_artifact, survivor);
    assert!(child_consumers
        .iter()
        .all(|consumer| consumer.lits.contains(&!p)));
    let mut expired_ids = expired.borrow().clone();
    expired_ids.push(child_artifact);
    let (third, control) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p))");
    let snapshot = third.clone();
    let barrier_survivor_mirrors = survivor_mirrors.clone();
    let barrier_duplicate_mirrors = duplicate_mirrors.clone();
    let barrier = RetainedBarrierWitness::expect(move |owner| {
        owner.solver.assert_barrier_for_test(&expired_ids);
        let roots = retained_barrier_roots_for_test(owner, &expired_ids);
        let exported = owner
            .solver
            .export_checked_artifacts(&snapshot, roots)
            .unwrap();
        for id in &expired_ids {
            assert!(exported.ids.answer_id(*id).is_err());
        }
        let physical = owner.solver.consumers_for_test();
        for consumer in barrier_survivor_mirrors
            .iter()
            .chain(&barrier_duplicate_mirrors)
        {
            assert!(
                physical.contains(consumer),
                "same-literal artifact occurrence lost: {consumer:?}"
            );
        }
    });
    let (owner, candidate, _) = retained_driver_compare(&third, &control, owner);
    barrier.assert_observed();
    assert!(candidate.is_none());
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    assert!(observation.take().iter().any(|event| {
        matches!(event, Event::Assigned(lit, artifact, None) if *lit == !p && [survivor, duplicate].contains(artifact))
    }));
    let (sibling, control) = append_prepared(&mut session, "(push 1)(assert (not p))(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&sibling, &control, owner);
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&sibling, candidate.unwrap());
    let sibling_artifact = owner.occurrences[&sibling.assertions().last().unwrap().id].artifact;
    assert_ne!(sibling_artifact, child_artifact);
    let siblings: Vec<_> = owner
        .solver
        .consumers_for_test()
        .into_iter()
        .filter(|consumer| consumer.artifact == sibling_artifact && consumer.location.0 == "binary")
        .collect();
    assert_eq!(siblings.len(), 2);
    for consumer in &siblings {
        assert!(consumer.lits.contains(&!p));
        owner
            .solver
            .assert_guards_for_test(sibling_artifact, &consumer.lits);
        assert!(!child_consumers.iter().any(|old| old.lits == consumer.lits));
    }
    let barrier = assert_retired_at_barrier(vec![sibling_artifact]);
    let (last, control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&last, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&last, candidate.unwrap());
    let physical = owner.solver.consumers_for_test();
    for consumer in survivor_mirrors.iter().chain(&duplicate_mirrors) {
        assert!(physical.contains(consumer));
    }
}

#[test]
fn retained_actual_theory_conflict_scratch_expires_before_later_bcp() {
    let helpers: String = ["a", "b", "c"]
        .into_iter()
        .map(|member| format!("(assert (or (not (= (f x) (f {member}))) t))"))
        .collect();
    let (mut session, first, control) = prepared_script(&format!("{SYMMETRY_ORIGINALS}(declare-fun f (U) U)(declare-sort V 0)(declare-const k V)(declare-const l V)(declare-const m V)(declare-const n V)(declare-const t Bool)(push 1)(assert (or (and (= k m) (= m l)) (and (= k n) (= n l)))){helpers}(assert (or (not (= k l)) (not t)))(check-sat)"));
    seed_retained_symmetry(&first, &control);
    let observation = Observation::start();
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    assert_eq!(stats.symmetry_clauses, 0);
    assert!(stats.learned_equalities > 0);
    assert!(stats.sat.theory_conflicts > 0);
    let scratch = owner.solver.conflict_scratch_for_test().to_vec();
    assert!(
        !scratch.is_empty(),
        "actual theory-conflict scratch was not populated"
    );
    let emitted = pass_emissions();
    let symmetry = emitted
        .iter()
        .find(|pass| pass.source == ClauseSource::Symmetry)
        .unwrap();
    let events = observation.take();
    assert!(events.iter().any(|event| matches!(event,
        Event::AnalysisStarted(artifact, clause)
            if *clause == scratch && owner.solver.ancestry_for_test(*artifact).contains(&symmetry.artifact))),
        "populated scratch was not the actual pass-derived analysis conflict: {events:?}");
    let descendants = causal_descendants(&owner, &emitted, &events, ClauseSource::Symmetry);
    let identity = owner.solver.retained_identity_for_test();
    let barrier = assert_retired_at_barrier(descendants);
    let (next, control) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (n1))");
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
}
