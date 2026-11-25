const RETAINED_METADATA_DECLARATIONS: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const y V)(declare-const z V)(declare-const p Bool)(declare-const q Bool)(define-fun guard () Bool (and p q))(declare-sort W 0)(declare-const u0 W)(declare-const u1 W)(declare-fun h (Bool) W)";
const RETAINED_METADATA_DIAMOND: &str = "(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))";
const RETAINED_METADATA_ORIGINALS: &str = "(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (= (h guard) (ite guard u0 u1)))(assert (distinct a b c))(assert true)(assert true)";

fn assert_emitted_assumptions(metadata: &ArtifactMeta, snapshot: &QuerySnapshot) {
    let entries = metadata.single_query_key().unwrap().assumptions();
    assert_eq!(entries.len(), snapshot.assumptions().len());
    for (ordinal, ((entry, assumption), &(term, atom))) in entries
        .iter()
        .zip(snapshot.assumptions())
        .zip(snapshot.ir_assumptions().unwrap())
        .enumerate()
    {
        assert_eq!(entry.ordinal as usize, ordinal);
        assert_eq!(entry.term, term);
        assert_eq!(entry.atom, atom);
        assert_eq!(entry.negated, assumption.negated);
    }
}

fn assert_pass_error(
    records: &[PassEmission],
    snapshot: &QuerySnapshot,
    expected: super::super::artifact::ArtifactError,
) {
    for record in records {
        assert_eq!(record.original.validate_for(snapshot), Err(expected));
    }
}

fn assert_metadata_passes(owner: &RetainedEngine, snapshot: &QuerySnapshot) -> Vec<PassEmission> {
    let records = pass_emissions();
    for source in [ClauseSource::Symmetry, ClauseSource::EqualityLearning] {
        assert!(records.iter().any(|record| record.source == source));
    }
    let all =
        ProvenanceSet::for_snapshot(snapshot.assertions()[..5].iter().map(|a| a.id), snapshot)
            .unwrap();
    let diamond = ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], snapshot).unwrap();
    for record in &records {
        assert!(!record.semantic.is_empty());
        assert_pass_storage(owner, record);
        let admitted = owner.solver.metadata_for_test(record.artifact).unwrap();
        if record.source == ClauseSource::EqualityLearning {
            let [source] = admitted.provenance().as_slice() else {
                panic!("one equality source");
            };
            assert_eq!(
                admitted.validity(),
                &ValidityContext::Scoped(ScopeToken::for_assertion(snapshot, *source).unwrap())
            );
        }
        record.original.validate_for(snapshot).unwrap();
        assert_emitted_assumptions(&record.original, snapshot);
        assert_eq!(
            record.original.provenance(),
            if record.source == ClauseSource::Symmetry {
                &all
            } else {
                &diamond
            }
        );
    }
    assert_eq!(owner.occurrences.len(), snapshot.assertions().len());
    records
}

#[test]
fn retained_real_pass_metadata_exact_4_10_addendum() {
    use super::super::artifact::ArtifactError;
    for assumptions in [
        "(guard guard p)",
        "(p guard guard)",
        "((not guard) p (not guard))",
    ] {
        let (mut session, first, control) = prepared_script(&format!("{RETAINED_METADATA_DECLARATIONS}(push 1){RETAINED_METADATA_DIAMOND}{RETAINED_METADATA_ORIGINALS}(check-sat-assuming {assumptions})"));
        seed_retained_symmetry(&first, &control);
        let (mut owner, candidate, stats) = retained_driver_compare(
            &first,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        assert_eq!(stats.symmetry_clauses, 0);
        assert!(stats.learned_equalities > 0);
        let records = assert_metadata_passes(&owner, &first);
        let identity = owner.solver.retained_identity_for_test();
        let export = owner
            .solver
            .export_checked_artifacts_controlled(
                &first,
                records.iter().map(|r| r.artifact),
                &control,
            )
            .unwrap();
        for record in &records {
            let answer = export.ids.answer_id(record.artifact).unwrap();
            assert_eq!(
                export.ledger.try_get(answer).unwrap(),
                &owner.solver.metadata_for_test(record.artifact).unwrap()
            );
        }
        let mut old = candidate.unwrap();
        old.reconstruct(&first).unwrap();
        for pass in [
            ReconstructionPass::BooleanEncoding,
            ReconstructionPass::FreshIte,
        ] {
            assert!(old.reconstruction().pass_record_count(pass) > 0);
        }
        let admitted: Vec<_> = records
            .iter()
            .map(|record| owner.solver.metadata_for_test(record.artifact).unwrap())
            .collect();
        let barrier = assert_retired_at_barrier(
            records
                .iter()
                .filter(|record| record.source == ClauseSource::Symmetry)
                .map(|record| record.artifact)
                .collect(),
        );
        let (mut owner, candidate, repeated_stats) =
            retained_driver_compare(&first, &control, owner);
        assert_eq!(repeated_stats.learned_equalities, 0);
        barrier.assert_observed();
        assert_eq!(identity, owner.solver.retained_identity_for_test());
        retained_driver_model(&first, candidate.unwrap());
        for record in &records {
            record.original.validate_for(&first).unwrap();
        }
        let current = pass_emissions();
        assert!(current
            .iter()
            .all(|record| record.source != ClauseSource::EqualityLearning));
        for (record, metadata) in records.iter().zip(&admitted) {
            if record.source == ClauseSource::EqualityLearning {
                assert_eq!(
                    owner.solver.metadata_for_test(record.artifact),
                    Some(metadata.clone())
                );
                assert_pass_storage(&owner, record);
            }
        }
        let next_export = owner
            .solver
            .export_checked_artifacts_controlled(
                &first,
                current.iter().map(|r| r.artifact).chain(
                    records
                        .iter()
                        .filter(|record| record.source == ClauseSource::EqualityLearning)
                        .map(|record| record.artifact),
                ),
                &control,
            )
            .unwrap();
        assert_ne!(export.ledger.identity(), next_export.ledger.identity());
        for record in &records {
            let id = export.ids.answer_id(record.artifact).unwrap();
            assert_eq!(
                next_export.ledger.try_get(id),
                Err(ArtifactError::AnswerContextMismatch)
            );
            if record.source == ClauseSource::Symmetry {
                assert_eq!(
                    next_export.ids.answer_id(record.artifact),
                    Err(ArtifactError::UnknownArtifactId(record.artifact.raw()))
                );
            } else {
                let current_id = next_export.ids.answer_id(record.artifact).unwrap();
                assert_eq!(
                    next_export.ledger.try_get(current_id).unwrap(),
                    &owner.solver.metadata_for_test(record.artifact).unwrap()
                );
            }
        }
        let (recaptured, _) =
            append_prepared(&mut session, &format!("(check-sat-assuming {assumptions})"));
        assert_pass_error(
            &records,
            &recaptured,
            ArtifactError::IncompatibleSingleQueryContexts,
        );
        for (record, metadata) in records.iter().zip(&admitted) {
            assert_eq!(
                metadata.validate_for(&recaptured),
                if record.source == ClauseSource::EqualityLearning {
                    Ok(())
                } else {
                    Err(ArtifactError::IncompatibleSingleQueryContexts)
                }
            );
        }
        assert_eq!(
            old.reconstruct(&recaptured),
            Err(ArtifactError::AnswerContextMismatch)
        );
        for commands in [
            "(check-sat-assuming (q))",
            "(check-sat-assuming ((not q)))",
            "(check-sat-assuming (q p q))",
            "(check-sat-assuming (p q q))",
        ] {
            let (changed, _) = append_prepared(&mut session, commands);
            assert_pass_error(
                &records,
                &changed,
                ArtifactError::IncompatibleSingleQueryContexts,
            );
            for (record, metadata) in records.iter().zip(&admitted) {
                assert_eq!(
                    metadata.validate_for(&changed),
                    if record.source == ClauseSource::EqualityLearning {
                        Ok(())
                    } else {
                        Err(ArtifactError::IncompatibleSingleQueryContexts)
                    }
                );
            }
        }
        let (popped, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        assert_pass_error(
            &records,
            &popped,
            ArtifactError::RetiredSupport(first.assertions()[0].id),
        );
        let (cleared, _) = append_prepared(&mut session, "(reset-assertions)(check-sat)");
        assert_pass_error(
            &records,
            &cleared,
            ArtifactError::RetiredSupport(first.assertions()[0].id),
        );
        let (reset, _) = append_prepared(&mut session, "(reset)(set-logic QF_UF)(check-sat)");
        assert_eq!(reset.owner(), first.owner());
        assert_pass_error(
            &records,
            &reset,
            ArtifactError::RetiredSupport(first.assertions()[0].id),
        );
        let (_foreign_session, foreign, _) = prepared_script("(set-logic QF_UF)(check-sat)");
        assert_ne!(foreign.owner(), first.owner());
        assert_pass_error(&records, &foreign, ArtifactError::AlienProvenanceOwner);
        for record in &records {
            for &source in record.original.provenance().as_slice() {
                assert_eq!(
                    ProvenanceSet::for_snapshot([source], &foreign),
                    Err(ArtifactError::AlienSupport(source))
                );
            }
            record.original.validate_for(&first).unwrap();
        }
        export.ledger.validate_for(&first).unwrap();
        drop(owner);
        retained_driver_model(&first, old);
    }
}

#[test]
fn retained_real_pass_metadata_ancestor_support_precedes_capture_error() {
    use super::super::artifact::ArtifactError;
    let (mut session, first, control) = prepared_script(&format!("{RETAINED_METADATA_DECLARATIONS}{RETAINED_METADATA_DIAMOND}(push 1){RETAINED_METADATA_ORIGINALS}(check-sat-assuming (guard))"));
    seed_retained_symmetry(&first, &control);
    let (mut owner, old, _) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    let records = assert_metadata_passes(&owner, &first);
    let equality = records
        .iter()
        .find(|record| record.source == ClauseSource::EqualityLearning)
        .unwrap();
    let equality_metadata = owner.solver.metadata_for_test(equality.artifact).unwrap();
    let (popped, popped_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    equality_metadata.validate_for(&popped).unwrap();
    let (next_owner, candidate, stats) = retained_driver_compare(&popped, &popped_control, owner);
    owner = next_owner;
    assert_eq!(stats.learned_equalities, 0);
    assert_eq!(
        owner.solver.metadata_for_test(equality.artifact),
        Some(equality_metadata)
    );
    assert_pass_storage(&owner, equality);
    retained_driver_model(&popped, candidate.unwrap());
    for record in &records {
        let expected = if record.source == ClauseSource::EqualityLearning {
            ArtifactError::IncompatibleSingleQueryContexts
        } else {
            ArtifactError::RetiredSupport(first.assertions()[1].id)
        };
        assert_eq!(record.original.validate_for(&popped), Err(expected));
    }
    let (reset, _) = append_prepared(&mut session, "(reset-assertions)(check-sat)");
    assert_pass_error(
        &records,
        &reset,
        ArtifactError::RetiredSupport(first.assertions()[0].id),
    );
    drop(owner);
    retained_driver_model(&first, old.unwrap());
}

#[test]
fn retained_real_pass_descendants_export_exact_current_ancestry() {
    use super::super::artifact::ArtifactError;
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const d U)(declare-const e U)(declare-const y U)(declare-const z U)(declare-fun f (U) U)(declare-const k U)(declare-const l U)(declare-const m U)(declare-const n U)(declare-const t Bool)(push 1)(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))(assert (or (and (= k m) (= m l)) (and (= k n) (= n l))))(assert (or (not (= (f d) (f e))) t))(assert (or (not (= (f k) (f l))) (not t)))(check-sat)");
    let observation = Observation::start();
    let (mut owner, candidate, stats) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    assert!(stats.sat.learned_clauses > 0 && stats.sat.explanations > 0);
    let records = pass_emissions();
    let events = observation.take();
    let equality = records
        .iter()
        .find(|r| r.source == ClauseSource::EqualityLearning)
        .unwrap();
    let descendants = causal_descendants(&owner, &records, &events, ClauseSource::EqualityLearning);
    let target = retained_function_equality(&first, &owner, "f", "d", "e");
    let (explanation, learned) = connected_explanation(&owner, &events, equality, target, true);
    assert!(descendants.contains(&explanation) && descendants.contains(&learned));
    assert_eq!(
        owner
            .solver
            .metadata_for_test(explanation)
            .unwrap()
            .provenance()
            .as_slice(),
        &[first.assertions()[0].id]
    );
    assert_eq!(
        owner
            .solver
            .metadata_for_test(learned)
            .unwrap()
            .provenance(),
        &ProvenanceSet::for_snapshot(first.assertions().iter().map(|a| a.id), &first).unwrap()
    );
    let export = owner
        .solver
        .export_checked_artifacts_controlled(&first, descendants.iter().copied(), &control)
        .unwrap();
    for &id in &descendants {
        let metadata = owner.solver.metadata_for_test(id).unwrap();
        assert_eq!(
            export
                .ledger
                .try_get(export.ids.answer_id(id).unwrap())
                .unwrap(),
            &metadata
        );
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        assert_eq!(
            metadata.validity(),
            &ValidityContext::Scoped(ScopeToken::for_snapshot(&first))
        );
        assert!(metadata.single_query_key().is_none());
        metadata.validate_for(&first).unwrap();
    }
    let barrier = assert_retired_at_barrier(descendants.clone());
    let (next, control) =
        append_prepared(&mut session, "(pop 1)(assert (distinct d e))(check-sat)");
    let (mut owner, candidate, _) = retained_driver_compare(&next, &control, owner);
    barrier.assert_observed();
    retained_driver_model(&next, candidate.unwrap());
    let current = owner
        .solver
        .export_checked_artifacts_controlled(&next, [], &control)
        .unwrap();
    assert_ne!(export.ledger.identity(), current.ledger.identity());
    for id in descendants {
        let answer_id = export.ids.answer_id(id).unwrap();
        assert_eq!(
            current.ledger.try_get(answer_id),
            Err(ArtifactError::AnswerContextMismatch)
        );
        assert_eq!(
            current.ids.answer_id(id),
            Err(ArtifactError::UnknownArtifactId(id.raw()))
        );
        let old = export.ledger.try_get(answer_id).unwrap();
        old.validate_for(&first).unwrap();
        let missing = *old.provenance().as_slice().first().unwrap();
        assert_eq!(
            old.validate_for(&next),
            Err(ArtifactError::RetiredSupport(missing))
        );
    }
}

fn clear_retained_capture_observers() {
    RETAINED_PASSES.with(|records| records.borrow_mut().clear());
    RETAINED_PASS_EMISSIONS.with(|records| records.borrow_mut().clear());
}

#[test]
fn retained_real_pass_learning_churn_releases_join_memos() {
    use std::sync::Arc;
    let declarations = "(set-logic QF_UF)(declare-sort U 0)(declare-const d U)(declare-const e U)(declare-const y U)(declare-const z U)(declare-fun f (U) U)(declare-const k U)(declare-const l U)(declare-const m U)(declare-const n U)(declare-const t Bool)";
    let child = "(push 1)(assert (or (and (= d y) (= y e)) (and (= d z) (= z e))))(assert (or (and (= k m) (= m l)) (and (= k n) (= n l))))(assert (or (not (= (f d) (f e))) t))(assert (or (not (= (f k) (f l))) (not t)))(check-sat)";
    let (mut session, mut previous, mut control) =
        prepared_script(&format!("{declarations}{child}"));
    let observation = Observation::start();
    let (mut owner, candidate, _) = retained_driver_compare(
        &previous,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    assert!(candidate.is_none());
    let identity = owner.solver.retained_identity_for_test();
    let mut bound = None;
    for ordinal in 0..16 {
        let records = pass_emissions();
        let events = observation.take();
        let descendants =
            causal_descendants(&owner, &records, &events, ClauseSource::EqualityLearning);
        let mut scopes = Vec::new();
        let mut supports = Vec::new();
        for &id in &descendants {
            let metadata = owner.solver.metadata_for_test(id).unwrap();
            let ValidityContext::Scoped(scope) = metadata.validity() else {
                panic!("source-scoped descendant");
            };
            scopes.push(Arc::downgrade(scope.identity()));
            supports.extend(metadata.provenance().support_weak_for_test());
        }
        assert!(!supports.is_empty(), "no composed support memo observed");
        let cache = owner.solver.support_cache_weak_for_test(&previous).unwrap();
        drop(records);
        clear_retained_capture_observers();
        let barrier = assert_retired_at_barrier(descendants);
        let (next, next_control) = append_prepared(&mut session, &format!("(pop 1){child}"));
        let (next_owner, candidate, _) = retained_driver_compare(&next, &next_control, owner);
        owner = next_owner;
        barrier.assert_observed();
        assert!(candidate.is_none());
        assert_eq!(identity, owner.solver.retained_identity_for_test());
        let populations = owner.solver.released_payloads_for_test(&previous);
        match bound {
            None => bound = Some(populations),
            Some(bound) => assert_eq!(
                populations[1..4],
                bound[1..4],
                "joined payload growth at {ordinal}"
            ),
        }
        drop(previous);
        assert!(scopes.iter().all(|scope| scope.upgrade().is_none()));
        assert!(supports.iter().all(|support| support.upgrade().is_none()));
        assert!(cache.upgrade().is_none());
        previous = next;
        control = next_control;
    }
    drop((owner, previous, control));
    clear_retained_capture_observers();
}

#[test]
fn retained_real_pass_churn_releases_expired_capture_payloads() {
    use std::sync::Arc;
    for live in [0, 8, 32] {
        for churn in [4, 16, 32] {
            for force_cold_enabled in [false, true] {
                let extra = "(assert (or p q))".repeat(live);
                let (mut session, mut previous, mut control) = prepared_script(&format!("{RETAINED_METADATA_DECLARATIONS}{RETAINED_METADATA_DIAMOND}{RETAINED_METADATA_ORIGINALS}{extra}(push 1)(assert true)(check-sat-assuming (guard guard p))"));
                sat::observe::start_attribution();
                let start = Instant::now();
                seed_retained_symmetry(&previous, &control);
                let (mut owner, candidate, stats) = retained_driver_compare(
                    &previous,
                    &control,
                    RetainedEngine::new(DisabledCertificateSink),
                );
                assert_eq!(stats.symmetry_clauses, 0);
                assert!(stats.learned_equalities > 0);
                let first_elapsed = start.elapsed();
                let (mut equality_artifact, mut equality_semantic) = {
                    let equality = pass_emissions()
                        .into_iter()
                        .find(|record| record.source == ClauseSource::EqualityLearning)
                        .unwrap();
                    (equality.artifact, equality.semantic)
                };
                let mut equality_metadata =
                    owner.solver.metadata_for_test(equality_artifact).unwrap();
                let mut held = candidate.unwrap();
                let reconstruction = sat::observe::AttributionSpan::new("answer_reconstruction");
                held.reconstruct(&previous).unwrap();
                drop(reconstruction);
                eprintln!("retained_attribution live_extra={live} checks={churn} force_cold={force_cold_enabled} ordinal=first {:?}", sat::observe::take_attribution());
                let held_snapshot = previous.clone();
                let mut held_keys = Vec::new();
                let mut held_support = Vec::new();
                let mut retired_ids = Vec::new();
                let mut cold = 0;
                let mut later = Duration::ZERO;
                let mut final_payloads = [0; 8];
                let mut initial_payloads = [0; 8];
                for ordinal in 0..churn {
                    let cache = owner.solver.support_cache_weak_for_test(&previous).unwrap();
                    let records = pass_emissions();
                    assert!(records
                        .iter()
                        .any(|record| record.source == ClauseSource::Symmetry));
                    assert_pass_artifact_storage(&owner, equality_artifact, &equality_semantic);
                    assert_eq!(
                        owner.solver.metadata_for_test(equality_artifact),
                        Some(equality_metadata.clone())
                    );
                    let mut keys = Vec::new();
                    let mut supports = Vec::new();
                    for record in records
                        .into_iter()
                        .filter(|record| record.source == ClauseSource::Symmetry)
                    {
                        retired_ids.push(record.artifact);
                        let ValidityContext::SingleQuery(key) = record.original.validity() else {
                            panic!("query-local pass");
                        };
                        keys.push(Arc::downgrade(key));
                        supports.extend(record.original.provenance().support_weak_for_test());
                        let stored = owner.solver.metadata_for_test(record.artifact).unwrap();
                        let ValidityContext::SingleQuery(key) = stored.validity() else {
                            panic!("query-local storage");
                        };
                        keys.push(Arc::downgrade(key));
                        supports.extend(stored.provenance().support_weak_for_test());
                    }
                    clear_retained_capture_observers();
                    let assumptions = if ordinal % 2 == 0 {
                        "((not guard) p (not guard))"
                    } else {
                        "(p guard guard)"
                    };
                    let (next, next_control) = append_prepared(
                        &mut session,
                        &format!("(pop 1)(push 1)(assert true)(check-sat-assuming {assumptions})"),
                    );
                    let identity = owner.solver.retained_identity_for_test();
                    let force_cold = force_cold_enabled && ordinal % 7 == 6;
                    if force_cold {
                        owner.solver.corrupt_retained_binding_for_test(0);
                    }
                    sat::observe::start_attribution();
                    let mut stats = EngineStats::default();
                    seed_retained_symmetry(&next, &next_control);
                    let result =
                        solve_retained_with_fallback(&next, &next_control, &mut stats, Some(owner));
                    later += result.elapsed;
                    assert_eq!(stats.symmetry_clauses, 0);
                    owner = result.tentative_owner.expect("usable owner after churn");
                    if force_cold {
                        assert!(stats.learned_equalities > 0);
                        let equality = pass_emissions()
                            .into_iter()
                            .find(|record| record.source == ClauseSource::EqualityLearning)
                            .unwrap();
                        equality_artifact = equality.artifact;
                        equality_semantic = equality.semantic;
                        equality_metadata =
                            owner.solver.metadata_for_test(equality_artifact).unwrap();
                        assert!(matches!(
                            result.preparation_error,
                            Some(super::super::retained::RetainedPreparationError::Rejected(
                                _
                            ))
                        ));
                        assert_ne!(identity, owner.solver.retained_identity_for_test());
                        cold += 1;
                        retired_ids.clear();
                    } else {
                        assert!(result.preparation_error.is_none());
                        assert_eq!(stats.learned_equalities, 0);
                        assert!(pass_emissions()
                            .iter()
                            .all(|record| record.source != ClauseSource::EqualityLearning));
                        assert_eq!(
                            owner.solver.metadata_for_test(equality_artifact),
                            Some(equality_metadata.clone())
                        );
                        assert_pass_artifact_storage(&owner, equality_artifact, &equality_semantic);
                        assert_eq!(identity, owner.solver.retained_identity_for_test());
                        for &id in &retired_ids {
                            assert!(owner.solver.metadata_for_test(id).is_none());
                        }
                    }
                    let EngineAnswer::Sat(candidate) = result.answer else {
                        panic!("churn query must be SAT");
                    };
                    retained_driver_model(&next, candidate);
                    eprintln!("retained_attribution live_extra={live} checks={churn} force_cold={force_cold_enabled} ordinal={ordinal} retry={force_cold} {:?}", sat::observe::take_attribution());
                    let fresh = solve(&next, &next_control, &mut EngineStats::default());
                    let EngineAnswer::Sat(candidate) = fresh else {
                        panic!("fresh churn query must be SAT");
                    };
                    retained_driver_model(&next, candidate);
                    final_payloads = owner.solver.released_payloads_for_test(&previous);
                    assert!(
                        cache.upgrade().is_none(),
                        "expired aggregate support cache pinned at {ordinal}"
                    );
                    if ordinal == 0 {
                        initial_payloads = final_payloads;
                        held_keys = keys;
                        held_support = supports;
                    } else {
                        assert!(
                            final_payloads[1..4]
                                .iter()
                                .zip(&initial_payloads[1..4])
                                .all(|(current, initial)| current <= initial),
                            "payload growth at check {ordinal} before a rebuild"
                        );
                        drop(previous);
                        assert!(
                            keys.iter().all(|key| key.upgrade().is_none()),
                            "expired pass key pinned at {ordinal}"
                        );
                        assert!(!supports.is_empty());
                        assert!(
                            supports.iter().all(|support| support.upgrade().is_none()),
                            "expired support pinned at {ordinal}"
                        );
                    }
                    previous = next;
                    control = next_control;
                }
                assert!(
                    held_keys.iter().all(|key| key.upgrade().is_some()),
                    "historical answer must pin its own pass metadata"
                );
                assert!(!held_support.is_empty());
                assert!(held_support
                    .iter()
                    .all(|support| support.upgrade().is_some()));
                retained_driver_model(&held_snapshot, held);
                drop(held_snapshot);
                assert!(
                    held_keys.iter().all(|key| key.upgrade().is_none()),
                    "dropped historical answer retains capture payload"
                );
                assert!(
                    held_support
                        .iter()
                        .all(|support| support.upgrade().is_none()),
                    "dropped historical answer retains support payload"
                );
                assert_eq!(
                    initial_payloads[1..4],
                    final_payloads[1..4],
                    "payload size grows with historical churn"
                );
                assert!(final_payloads[0] > initial_payloads[0]);
                assert!(final_payloads[4] > initial_payloads[4]);
                eprintln!("retained_churn live_extra={live} checks={churn} force_cold={force_cold_enabled} cold={cold} first_us={} later_us={} initial={initial_payloads:?} final={final_payloads:?}", first_elapsed.as_micros(), later.as_micros());
                drop((owner, previous, control));
                clear_retained_capture_observers();
            }
        }
    }
}
