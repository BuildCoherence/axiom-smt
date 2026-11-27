use super::super::sat::observe::{Consumer, Event, Observation};
use crate::engine::hash::FxHashSet;

const SYMMETRY_ORIGINALS: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(define-fun n1 () Bool (= x c))(define-fun n2 () Bool (= x a))(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (or n1 (= a a)))";

fn seed_retained_symmetry(snapshot: &QuerySnapshot, control: &CheckControl) {
    let dag = Dag::build(snapshot, control).unwrap();
    let breaking = symmetry::symmetry_breaking(&dag, &SymmetryBudget::default());
    let named = |name: &str| {
        (0..dag.len() as u32)
            .find(|&id| {
                matches!(dag.node(id).operator, Operator::Apply(decl)
                if snapshot.declaration(decl).unwrap().name == name)
            })
            .unwrap()
    };
    assert_eq!(breaking.clauses.len(), 1);
    assert_eq!(breaking.clauses[0].value(), &[(named("x"), named("a"))]);
    let snapshot = snapshot.clone();
    BEFORE_RETAINED_SEARCH.with(|hook| {
        assert!(hook.borrow().is_none());
        *hook.borrow_mut() = Some(Box::new(move |owner, _| {
            for clause in breaking.clauses {
                let (pairs, original) = clause.into_parts();
                let semantic: Vec<_> = pairs
                    .into_iter()
                    .map(|(left, right)| {
                        let (left, right) = (dag.ir_id(left), dag.ir_id(right));
                        let terms = if left < right {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        owner
                            .equalities
                            .values()
                            .find(|value| value.terms == terms)
                            .unwrap()
                            .lit
                    })
                    .collect();
                let artifact = owner
                    .solver
                    .admit_guarded_artifact(&snapshot, original.clone())
                    .unwrap();
                assert!(owner
                    .solver
                    .add_clause_with_artifact(&semantic, artifact)
                    .unwrap());
                RETAINED_PASS_EMISSIONS.with(|emitted| {
                    emitted.borrow_mut().push(PassEmission {
                        source: ClauseSource::Symmetry,
                        original,
                        artifact,
                        semantic,
                    });
                });
            }
        }));
    });
}

fn pass_emissions() -> Vec<PassEmission> {
    RETAINED_PASS_EMISSIONS.with(|emitted| emitted.borrow().clone())
}

fn assert_pass_storage(owner: &RetainedEngine, emission: &PassEmission) -> Vec<Consumer> {
    assert_eq!(emission.original.discipline(), PassDiscipline::SingleQuery);
    assert!(emission.original.guards().is_empty());
    let metadata = owner.solver.metadata_for_test(emission.artifact).unwrap();
    assert_eq!(metadata.provenance(), emission.original.provenance());
    if emission.source == ClauseSource::EqualityLearning {
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        assert!(matches!(metadata.validity(), ValidityContext::Scoped(_)));
        assert!(metadata.single_query_key().is_none());
    } else {
        assert_eq!(metadata.validity(), emission.original.validity());
    }
    assert_pass_artifact_storage(owner, emission.artifact, &emission.semantic)
}

fn assert_pass_artifact_storage(
    owner: &RetainedEngine,
    artifact: ArtifactId,
    semantic: &[Lit],
) -> Vec<Consumer> {
    let physical: Vec<_> = owner
        .solver
        .consumers_for_test()
        .into_iter()
        .filter(|c| {
            c.artifact == artifact
                && c.location.0 != "reason"
                && semantic.iter().all(|lit| c.lits.contains(lit))
        })
        .collect();
    assert!(
        !physical.is_empty(),
        "pass produced no storage: {artifact:?} {semantic:?}"
    );
    for consumer in &physical {
        owner
            .solver
            .assert_guards_for_test(artifact, &consumer.lits);
        for &lit in semantic
            .iter()
            .chain(owner.solver.expected_guards_for_test(artifact).iter())
        {
            assert!(consumer.lits.contains(&lit));
        }
    }
    physical
}

struct RetainedBarrierWitness(std::rc::Rc<std::cell::Cell<bool>>);

impl RetainedBarrierWitness {
    fn expect(check: impl FnOnce(&mut RetainedEngine) + 'static) -> Self {
        let observed = std::rc::Rc::new(std::cell::Cell::new(false));
        let witness = observed.clone();
        AFTER_RETAINED_PREPARE.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move |owner| {
                check(owner);
                witness.set(true);
            }));
        });
        Self(observed)
    }

    fn assert_observed(self) {
        assert!(self.0.get(), "retirement barrier callback was not observed");
    }
}

fn assert_retired_at_barrier(ids: Vec<ArtifactId>) -> RetainedBarrierWitness {
    RetainedBarrierWitness::expect(move |owner| {
        owner.solver.assert_barrier_for_test(&ids);
        retained_barrier_roots_for_test(owner, &ids);
        for consumer in owner.solver.consumers_for_test() {
            assert!(
                !ids.contains(&consumer.artifact),
                "expired consumer: {consumer:?}"
            );
        }
        for id in ids {
            assert!(
                owner.solver.metadata_for_test(id).is_none(),
                "expired ancestry retained"
            );
        }
    })
}

#[test]
fn retained_symmetry_first_sat_then_incompatible_assumption_and_append() {
    let (mut session, first, control) =
        prepared_script(&format!("{SYMMETRY_ORIGINALS}(check-sat)"));
    seed_retained_symmetry(&first, &control);
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert_eq!(stats.symmetry_clauses, 0);
    let identity = owner.solver.retained_identity_for_test();
    let emitted = pass_emissions();
    let breaker = emitted
        .iter()
        .find(|e| e.source == ClauseSource::Symmetry)
        .unwrap()
        .clone();
    assert_pass_storage(&owner, &breaker);
    retained_driver_model(&first, candidate.unwrap());
    let projections = owner.projections.clone();
    let (next, control) = append_prepared(&mut session, "(check-sat-assuming (n1 n1))");
    let barrier = assert_retired_at_barrier(emitted.iter().map(|e| e.artifact).collect());
    let (mut owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    for (key, projection) in &projections {
        assert_eq!(owner.projections[key].lit, projection.lit);
    }
    retained_driver_model(&next, candidate.unwrap());
    owner.solver.add_clause(&breaker.semantic);
    let activation = RETAINED_ASSUMPTIONS.with(|a| a.borrow().clone());
    assert_eq!(
        owner.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    );
    let (owner, candidate, _) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    retained_driver_model(&first, candidate.unwrap());
    let identity = owner.solver.retained_identity_for_test();
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    retained_driver_model(&next, candidate.unwrap());
    let (plain, control) = append_prepared(&mut session, "(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&plain, &control, owner);
    retained_driver_model(&plain, candidate.unwrap());
    let mut owner = owner;
    for commands in [
        "(push 1)(assert n1)(check-sat)",
        "(pop 1)(check-sat-assuming ((not n1)))",
        "(check-sat-assuming (n1 (not n2) n1))",
        "(check-sat-assuming ((not n2) n1 n1))",
        "(check-sat-assuming ((not n1) n1))",
        "(check-sat)",
    ] {
        let (current, control) = append_prepared(&mut session, commands);
        let (next_owner, candidate, _) = retained_driver_compare(&current, &control, owner);
        assert_eq!(identity, next_owner.solver.retained_identity_for_test());
        if let Some(candidate) = candidate {
            retained_driver_model(&current, candidate);
        }
        owner = next_owner;
    }
    let (appended, control) = append_prepared(&mut session, "(assert n1)(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&appended, &control, owner);
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&appended, candidate.unwrap());
}

#[test]
fn retained_symmetry_descendants_are_purged_before_later_reasoning() {
    let helpers: String = ["a", "b", "c"]
        .into_iter()
        .map(|v| format!("(assert (or (not (= (f x) (f {v}))) t))"))
        .collect();
    let conditional_equalities: String = ["a", "b", "c"]
        .into_iter()
        .map(|v| {
            format!(
                "(assert (or (not (= x {v})) (or (and (= k m) (= m l)) (and (= k n) (= n l)))))"
            )
        })
        .collect();
    let (mut session, first, control) = prepared_script(&format!("{SYMMETRY_ORIGINALS}(declare-fun f (U) U)(declare-sort V 0)(declare-const k V)(declare-const l V)(declare-const m V)(declare-const n V)(declare-fun h (V) V)(declare-const t Bool)(push 1){conditional_equalities}{helpers}(assert (or (not (= (h k) (h l))) (not t)))(check-sat)"));
    seed_retained_symmetry(&first, &control);
    let observation = Observation::start();
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    assert_eq!(stats.symmetry_clauses, 0);
    assert!(stats.sat.learned_clauses > 0);
    let emitted = pass_emissions();
    let events = observation.take();
    let identity = owner.solver.retained_identity_for_test();
    let descendants = causal_descendants(&owner, &emitted, &events, ClauseSource::Symmetry);
    let barrier = assert_retired_at_barrier(descendants);
    let (next, control) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (n1))");
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
}

fn causal_descendants(
    owner: &RetainedEngine,
    emitted: &[PassEmission],
    events: &[Event],
    source: ClauseSource,
) -> Vec<ArtifactId> {
    let pass = emitted.iter().find(|e| e.source == source).unwrap();
    assert_pass_storage(owner, pass);
    assert!(events.iter().any(|e| matches!(e, Event::Assigned(lit, id, _) if *id == pass.artifact && pass.semantic.contains(lit))));
    assert!(events
        .iter()
        .any(|e| matches!(e, Event::Consumed(id) if *id == pass.artifact)));
    let descendants: Vec<_> = events
        .iter()
        .filter_map(|e| match e {
            Event::Learned(id, lits)
                if owner.solver.ancestry_for_test(*id).contains(&pass.artifact) =>
            {
                let meta = owner.solver.metadata_for_test(*id).unwrap();
                assert_eq!(
                    meta.discipline(),
                    if source == ClauseSource::EqualityLearning {
                        PassDiscipline::Scoped
                    } else {
                        PassDiscipline::SingleQuery
                    }
                );
                owner.solver.assert_guards_for_test(*id, lits);
                Some(*id)
            }
            _ => None,
        })
        .collect();
    assert!(
        !descendants.is_empty(),
        "no learned descendant of {pass:?}: {events:?}"
    );
    let mut ids = descendants;
    ids.extend(emitted.iter().map(|e| e.artifact));
    ids.extend(
        owner
            .solver
            .consumers_for_test()
            .into_iter()
            .filter(|c| {
                owner
                    .solver
                    .ancestry_for_test(c.artifact)
                    .contains(&pass.artifact)
            })
            .map(|c| c.artifact),
    );
    let mut seen = FxHashSet::default();
    ids.retain(|id| seen.insert(*id));
    ids
}

#[test]
fn retained_equality_pass_drives_congruence_learning_then_pop_is_sat() {
    equality_transition(true);
}

fn equality_transition(cache: bool) {
    equality_transition_with_depth(cache, 0, cache);
}

#[test]
fn retained_equality_cache_size_fallback_records_actual_uncached_reason() {
    let depth = super::super::sat::observe::explanation_cache_limit_for_test() + 1;
    equality_transition_with_depth(true, depth, false);
}

fn equality_transition_with_depth(cache_requested: bool, depth: usize, cache_selected: bool) {
    let scopes = depth.max(1);
    let mut declarations = String::new();
    let mut diamonds = String::new();
    for index in 0..scopes {
        let left = if index == 0 {
            "d".to_string()
        } else {
            format!("c{index}")
        };
        let right = if index + 1 == scopes {
            "e".to_string()
        } else {
            let name = format!("c{}", index + 1);
            declarations.push_str(&format!("(declare-const {name} U)"));
            name
        };
        declarations.push_str(&format!(
            "(declare-const y{index} U)(declare-const z{index} U)"
        ));
        diamonds.push_str(&format!("(push 1)(assert (or (and (= {left} y{index}) (= y{index} {right})) (and (= {left} z{index}) (= z{index} {right}))))"));
    }
    let (mut session, first, control) = prepared_script(&format!("(set-logic QF_UF)(declare-sort U 0)(declare-const d U)(declare-const e U){declarations}(declare-fun f (U) U)(declare-const k U)(declare-const l U)(declare-const m U)(declare-const n U)(declare-const t Bool){diamonds}(assert (or (and (= k m) (= m l)) (and (= k n) (= n l))))(assert (or (not (= (f d) (f e))) t))(assert (or (not (= (f k) (f l))) (not t)))(check-sat)"));
    let observation = Observation::start();
    if !cache_requested {
        observation.uncached();
    }
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    assert!(
        stats.learned_equalities > 0 && stats.sat.learned_clauses > 0 && stats.sat.explanations > 0
    );
    let emitted = pass_emissions();
    let events = observation.take();

    let equality = emitted
        .iter()
        .find(|e| e.source == ClauseSource::EqualityLearning)
        .unwrap();
    assert_eq!(
        equality.original.provenance().as_slice(),
        &[first.assertions()[0].id]
    );
    let descendants = causal_descendants(&owner, &emitted, &events, ClauseSource::EqualityLearning);
    let target = retained_function_equality(&first, &owner, "f", "d", "e");
    let (explanation, learned) =
        connected_explanation(&owner, &events, equality, target, cache_selected);
    if depth > 0 {
        let size = events
            .iter()
            .find_map(|event| match event {
                Event::ExplanationStored(lit, physical)
                    if *lit == target && physical.artifact == explanation =>
                {
                    Some(physical.lits.len())
                }
                _ => None,
            })
            .unwrap();
        let limit = super::super::sat::observe::explanation_cache_limit_for_test();
        assert!(size > limit, "oversized explanation: {size} <= {limit}");
        eprintln!("source-scoped equality chain: {scopes} sources, explanation {size} literals, cache limit {limit}");
    }
    assert!(descendants.contains(&learned));
    assert!(descendants.contains(&explanation));
    let identity = owner.solver.retained_identity_for_test();
    let barrier = assert_retired_at_barrier(descendants);
    let (next, control) = append_prepared(
        &mut session,
        &format!("(pop {scopes})(assert (distinct d e))(check-sat)"),
    );
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
}

#[test]
fn retained_real_learning_survivor_is_consumed_on_later_check() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const u Bool)(declare-const v Bool)(declare-const w Bool)(assert (or (not p) q))(assert (or (not p) (not q)))(assert (or p r))(push 1)(assert (or u v w))(check-sat)");
    let saved = std::rc::Rc::new(std::cell::RefCell::new(None));
    BEFORE_RETAINED_SEARCH.with(|hook| {
        let snapshot = first.clone();
        let saved = saved.clone();
        *hook.borrow_mut() = Some(Box::new(move |owner, active| {
            let dag = Dag::build(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
            let p = retained_literal(&dag, &snapshot, owner, "p");
            let q = retained_literal(&dag, &snapshot, owner, "q");
            let source = owner
                .solver
                .consumers_for_test()
                .into_iter()
                .find(|c| c.location.0 == "original" && c.lits.contains(&!p) && c.lits.contains(&q))
                .unwrap();
            let learned = owner.solver.learn_decision_for_test(active, p);
            assert!(owner
                .solver
                .ancestry_for_test(learned)
                .contains(&source.artifact));
            let metadata = owner.solver.metadata_for_test(learned).unwrap();
            assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
            assert_eq!(
                metadata.provenance().as_slice(),
                &[snapshot.assertions()[0].id, snapshot.assertions()[1].id]
            );
            *saved.borrow_mut() = Some((p, learned, source.artifact));
        }));
    });
    let observation = Observation::start();
    let (mut owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    retained_driver_model(&first, candidate.unwrap());
    assert!(stats.sat.learned_clauses > 0);
    let (p, learned, source) = saved.borrow().unwrap();
    let identity = owner.solver.retained_identity_for_test();
    let physical: Vec<_> = owner
        .solver
        .consumers_for_test()
        .into_iter()
        .filter(|c| c.artifact == learned && c.location.0 != "reason")
        .collect();
    assert_eq!(physical.len(), 2, "both mirrors of guarded learned binary");
    assert!(owner.solver.delete_sources_for_test(source) > 0);
    assert!(owner.solver.ancestry_for_test(learned).contains(&source));
    observation.take();
    let (next, control) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p))");
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    assert!(candidate.is_none());
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    let consumers = owner.solver.consumers_for_test();
    for c in physical {
        assert!(consumers.contains(&c), "survivor was replaced: {c:?}");
    }
    let events = observation.take();
    assert!(events
        .iter()
        .any(|e| matches!(e, Event::Assigned(lit, id, None) if *lit == !p && *id == learned)));
    assert!(!events
        .iter()
        .any(|e| matches!(e, Event::Learned(id, _) if *id == learned)));
    let (last, control) = append_prepared(&mut session, "(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&last, &control, owner);
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&last, candidate.unwrap());
}

#[test]
fn retained_pass_descendants_keep_ancestry_through_inprocessing() {
    equality_transition(false);
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const d U)(declare-const e U)(declare-const y U)(declare-const z U)(push 1)(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))(check-sat)");
    let saved = std::rc::Rc::new(std::cell::RefCell::new(None));
    BEFORE_RETAINED_SEARCH.with(|hook| {
        let saved = saved.clone();
        *hook.borrow_mut() = Some(Box::new(move |owner, active| {
            let pass = pass_emissions()
                .into_iter()
                .find(|p| p.source == ClauseSource::EqualityLearning)
                .unwrap();
            let learned = owner.solver.inprocess_pass_for_test(
                active,
                pass.artifact,
                pass.semantic[0],
                owner.true_lit,
            );
            *saved.borrow_mut() = Some((pass, learned));
        }));
    });
    let observation = Observation::start();
    let (mut owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(stats.sat.minimized_literals > 0);
    retained_driver_model(&first, candidate.unwrap());
    let (pass, learned) = saved.borrow().clone().unwrap();
    let events = observation.take();
    assert!(events.iter().any(|e| matches!(e, Event::Normalized(source, result, before, after) if *source == pass.artifact && before.contains(&!owner.true_lit) && !after.contains(&!owner.true_lit) && after.len() < before.len() && owner.solver.ancestry_for_test(*result).contains(&pass.artifact))));
    let pass_metadata = owner.solver.metadata_for_test(pass.artifact).unwrap();
    let source = owner
        .solver
        .consumers_for_test()
        .into_iter()
        .find(|consumer| {
            consumer.location.0 == "original"
                && consumer.artifact != pass.artifact
                && owner.solver.metadata_for_test(consumer.artifact) == Some(pass_metadata.clone())
        })
        .expect("an original long clause carries the equality's exact source metadata")
        .artifact;
    assert_ne!(source, pass.artifact);
    assert_eq!(owner.solver.metadata_for_test(source), Some(pass_metadata));
    assert!(owner.solver.delete_sources_for_test(source) > 0);
    let survivors = owner.solver.consumers_for_test();
    assert!(!survivors
        .iter()
        .any(|consumer| consumer.location.0 == "original" && consumer.artifact == source));
    assert!(survivors
        .iter()
        .any(|consumer| consumer.location.0 == "learned" && consumer.artifact == learned));
    assert!(owner
        .solver
        .ancestry_for_test(learned)
        .contains(&pass.artifact));
    let identity = owner.solver.retained_identity_for_test();
    let barrier = assert_retired_at_barrier(vec![pass.artifact, learned]);
    let (next, control) =
        append_prepared(&mut session, "(pop 1)(assert (distinct d e))(check-sat)");
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
}

#[test]
fn retained_equality_live_root_survives_and_unsupported_delivery_rebuilds() {
    use super::super::retained::{RetainedPreparationError, ReuseRejection};
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const d U)(declare-const e U)(declare-const y U)(declare-const z U)(define-fun same () Bool (= d e))(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))(check-sat)");
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(stats.learned_equalities > 0);
    let first_pass = pass_emissions()
        .into_iter()
        .find(|p| p.source == ClauseSource::EqualityLearning)
        .unwrap();
    retained_driver_model(&first, candidate.unwrap());
    let identity = owner.solver.retained_identity_for_test();
    let first_metadata = owner.solver.metadata_for_test(first_pass.artifact).unwrap();
    let physical = assert_pass_storage(&owner, &first_pass);
    let saved_pass = first_pass.clone();
    let saved_metadata = first_metadata.clone();
    let barrier = RetainedBarrierWitness::expect(move |owner| {
        assert_eq!(
            owner.solver.metadata_for_test(saved_pass.artifact),
            Some(saved_metadata)
        );
        assert_pass_storage(owner, &saved_pass);
    });
    let (next, control) = append_prepared(&mut session, "(check-sat-assuming (same same))");
    let (owner, candidate, stats) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(stats.learned_equalities, 0);
    assert!(pass_emissions()
        .iter()
        .all(|pass| pass.source != ClauseSource::EqualityLearning));
    assert_eq!(
        owner.solver.metadata_for_test(first_pass.artifact),
        Some(first_metadata.clone())
    );
    for consumer in &physical {
        assert!(owner.solver.consumers_for_test().contains(consumer));
    }
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
    let (incompatible, control) =
        append_prepared(&mut session, "(check-sat-assuming ((not same)))");
    let (owner, candidate, stats) = retained_driver_compare(&incompatible, &control, owner);
    assert!(candidate.is_none());
    assert_eq!(stats.learned_equalities, 0);
    assert_eq!(
        owner.solver.metadata_for_test(first_pass.artifact),
        Some(first_metadata.clone())
    );
    let (plain, control) = append_prepared(&mut session, "(check-sat)");
    let (mut owner, candidate, stats) = retained_driver_compare(&plain, &control, owner);
    retained_driver_model(&plain, candidate.unwrap());
    assert_eq!(stats.learned_equalities, 0);
    assert!(pass_emissions()
        .iter()
        .all(|pass| pass.source != ClauseSource::EqualityLearning));
    assert_eq!(
        owner.solver.metadata_for_test(first_pass.artifact),
        Some(first_metadata)
    );
    assert_pass_storage(&owner, &first_pass);
    assert!(owner.solver.add_clause(&first_pass.semantic));
    let activation = RETAINED_ASSUMPTIONS.with(|a| a.borrow().clone());
    assert_eq!(
        owner.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
    let result =
        solve_retained_with_fallback(&plain, &control, &mut EngineStats::default(), Some(owner));
    assert_eq!(
        result.preparation_error,
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::UnsupportedRoot
        ))
    );
    RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 2));
    let fresh = result.tentative_owner.unwrap();
    assert_ne!(identity, fresh.solver.retained_identity_for_test());
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("cold equality rebuild failed");
    };
    retained_driver_model(&plain, candidate);
}

fn retained_function_equality(
    snapshot: &QuerySnapshot,
    owner: &RetainedEngine,
    function: &str,
    left: &str,
    right: &str,
) -> Lit {
    let dag = Dag::build(snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    let application = |id, argument: &str| {
        matches!(dag.node(id).operator, Operator::Apply(decl)
            if snapshot.declaration(decl).unwrap().name == function)
            && dag.args(id).len() == 1
            && matches!(dag.node(dag.args(id)[0]).operator, Operator::Apply(decl)
                if snapshot.declaration(decl).unwrap().name == argument)
    };
    let id = (0..dag.len() as u32)
        .find(|&id| {
            let args = dag.args(id);
            dag.node(id).operator == Operator::Equal
                && args.len() == 2
                && ((application(args[0], left) && application(args[1], right))
                    || (application(args[0], right) && application(args[1], left)))
        })
        .expect("captured function equality");
    owner.projections[&dag.ir_id(id)].lit
}

fn connected_explanation(
    owner: &RetainedEngine,
    events: &[Event],
    pass: &PassEmission,
    target: Lit,
    cached: bool,
) -> (ArtifactId, ArtifactId) {
    assert_eq!(pass.semantic.len(), 1, "single observed pass equality");
    for (start, event) in events.iter().enumerate() {
        let Event::AnalysisStarted(conflict, conflict_lits) = event else {
            continue;
        };
        assert!(!conflict_lits.is_empty());
        owner
            .solver
            .assert_guards_for_test(*conflict, conflict_lits);
        let Some(end) = events[start + 1..]
            .iter()
            .position(|e| matches!(e, Event::AnalysisFinished(_, _)))
            .map(|at| start + 1 + at)
        else {
            continue;
        };
        let Event::AnalysisFinished(learned, learned_lits) = &events[end] else {
            unreachable!()
        };
        let analysis = &events[start + 1..end];
        for event in analysis {
            let Event::ExplanationStored(lit, physical) = event else {
                continue;
            };
            if *lit != target
                || !owner
                    .solver
                    .ancestry_for_test(physical.artifact)
                    .contains(&pass.artifact)
            {
                continue;
            }
            let actual = analysis
                .iter()
                .find_map(|event| match event {
                    Event::Explained(lit, id, lits, actual)
                        if *lit == target && *id == physical.artifact && *lits == physical.lits =>
                    {
                        Some(*actual)
                    }
                    _ => None,
                })
                .unwrap();
            assert_eq!(actual, cached, "actual explanation storage: {physical:?}");
            assert_eq!(physical.lits[0], target);
            assert!(pass
                .semantic
                .iter()
                .any(|lit| physical.lits.contains(&!*lit)));
            owner
                .solver
                .assert_guards_for_test(physical.artifact, &physical.lits);
            if cached {
                assert!(matches!(physical.location.0, "learned" | "binary"));
                assert_eq!(
                    physical.occurrences.len(),
                    2,
                    "cached watches/mirrors: {physical:?}"
                );
            } else {
                assert_eq!(physical.location.0, "explanation");
                assert!(physical.occurrences.is_empty());
            }
            assert!(
                analysis.iter().any(|event| matches!(event,
                Event::ReasonConsumed(lit, consumed) if *lit == target && consumed == physical)),
                "materialized explanation was not the physical analysis reason: {analysis:?}"
            );
            assert!(
                analysis
                    .windows(2)
                    .any(|events| matches!((&events[0], &events[1]),
                (Event::ReasonConsumed(lit, consumed), Event::Consumed(id))
                    if *lit == target && consumed == physical && *id == physical.artifact)),
                "physical explanation authority never accumulated"
            );
            let ancestry = owner.solver.ancestry_for_test(*learned);
            assert!(
                ancestry.contains(&physical.artifact) && ancestry.contains(&pass.artifact),
                "disconnected explanation/learned ancestry: {analysis:?}"
            );
            owner.solver.assert_guards_for_test(*learned, learned_lits);
            assert!(
                events[end + 1..].iter().any(|event| matches!(event,
                Event::Learned(id, lits) if id == learned && lits == learned_lits)),
                "analysis result was not admitted"
            );
            return (physical.artifact, *learned);
        }
    }
    panic!("no connected pass -> target {target:?} explanation -> learning: {events:?}")
}

#[test]
fn retained_symmetry_function_explanation_cached_descendants_retire() {
    symmetry_function_transition(true);
}

#[test]
fn retained_symmetry_function_explanation_uncached_descendants_retire() {
    symmetry_function_transition(false);
}

fn symmetry_function_transition(cache: bool) {
    let helpers: String = ["a", "b", "c"]
        .into_iter()
        .map(|v| format!("(assert (or (not (= (f x) (f {v}))) t))"))
        .collect();
    let conditional_equalities: String = ["a", "b", "c"]
        .into_iter()
        .map(|v| {
            format!(
                "(assert (or (not (= x {v})) (or (and (= k m) (= m l)) (and (= k n) (= n l)))))"
            )
        })
        .collect();
    let (mut session, first, control) = prepared_script(&format!("{SYMMETRY_ORIGINALS}(declare-fun f (U) U)(declare-sort V 0)(declare-const k V)(declare-const l V)(declare-const m V)(declare-const n V)(declare-fun h (V) V)(declare-const t Bool)(push 1){conditional_equalities}{helpers}(assert (or (not (= (h k) (h l))) (not t)))(check-sat)"));
    seed_retained_symmetry(&first, &control);
    let observation = Observation::start();
    if !cache {
        observation.uncached();
    }
    let (owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    assert_eq!(stats.symmetry_clauses, 0);
    assert!(
        stats.sat.learned_clauses > 0 && stats.sat.explanations > 0,
        "stats {stats:?}"
    );
    let emitted = pass_emissions();
    let pass = emitted
        .iter()
        .find(|e| e.source == ClauseSource::Symmetry)
        .unwrap();
    let target = retained_function_equality(&first, &owner, "f", "x", "a");
    let events = observation.take();
    let (explanation, learned) = connected_explanation(&owner, &events, pass, target, cache);
    let mut descendants = causal_descendants(&owner, &emitted, &events, ClauseSource::Symmetry);
    assert!(descendants.contains(&learned));
    descendants.push(explanation);
    let barrier = assert_retired_at_barrier(descendants);
    let identity = owner.solver.retained_identity_for_test();
    let (next, control) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (n1))");
    let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    assert_eq!(identity, owner.solver.retained_identity_for_test());
    retained_driver_model(&next, candidate.unwrap());
}
