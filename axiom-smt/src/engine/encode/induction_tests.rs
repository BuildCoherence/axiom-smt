use crate::engine::encode::retained_continuation::{
    reseal_for_test, RetiredEngine as SearchedStore,
};
use crate::engine::sat::retained::{
    damage_full_seal_result_for_test, observe_occurrence_seals_for_test,
    probe_occurrence_seal_for_test, OccurrenceFallback, OccurrenceFault,
};

fn with_completed_searched_store(
    inspect: impl FnOnce(&mut SearchedStore<'_, NoLrat>, &QuerySnapshot, &CheckControl),
) {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    assert!(owner.solver.stats().conflicts > 0);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("searched repeat retires"),
    };
    let mut completed =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed searched SAT")
    };
    retained_driver_model(&second, candidate);
    inspect(&mut completed.retired, &second, &control);
}

fn baseline_probe_refreshes(fault: OccurrenceFault, reason: OccurrenceFallback) {
    let observations = observe_occurrence_seals_for_test();
    probe_occurrence_seal_for_test(2, fault);
    with_completed_searched_store(|_, _, _| {});
    let counts = observations.counts();
    assert_eq!(counts.seals_compared, 5);
    assert_eq!(counts.disagreements, 0);
    assert_eq!(counts.fallbacks.get(&reason), Some(&1));
    assert_eq!(counts.full_seals, 1);
}

#[test]
fn inductive_seal_stale_cursor_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(OccurrenceFault::Stale, OccurrenceFallback::Stale);
}

#[test]
fn inductive_seal_stream_qualification_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(OccurrenceFault::Stream, OccurrenceFallback::Stream);
}

#[test]
fn inductive_seal_transaction_qualification_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(
        OccurrenceFault::Transaction,
        OccurrenceFallback::Transaction,
    );
}

#[test]
fn inductive_seal_selector_qualification_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(OccurrenceFault::Selector, OccurrenceFallback::Selector);
}

#[test]
fn inductive_seal_registry_qualification_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(OccurrenceFault::Registry, OccurrenceFallback::Registry);
    baseline_probe_refreshes(
        OccurrenceFault::RegistryRevision,
        OccurrenceFallback::Registry,
    );
}

#[test]
fn inductive_seal_registry_identity_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(
        OccurrenceFault::RegistryIdentity,
        OccurrenceFallback::Registry,
    );
}

#[test]
fn inductive_seal_foreign_searched_store_runs_the_native_seal() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|first, snapshot, control| {
        with_completed_searched_store(|other, other_snapshot, other_control| {
            let pending = {
                let (_, pending) = other
                    .owner()
                    .solver
                    .current_occurrence_records_by_induction(other_snapshot, other_control)
                    .unwrap();
                pending
            };
            assert!(first
                .owner()
                .solver
                .publish_occurrence_baseline(pending, control)
                .is_err());
            let other_activation = other.activation().to_vec();
            reseal_for_test(
                other.owner_mut(),
                other_snapshot,
                other_control,
                &other_activation,
                &[],
            )
            .unwrap();
            first
                .owner()
                .solver
                .swap_occurrence_baseline_for_test(&other.owner().solver);
            let before = observations.counts().full_seals;
            let activation = first.activation().to_vec();
            reseal_for_test(first.owner_mut(), snapshot, control, &activation, &[]).unwrap();
            let counts = observations.counts();
            assert_eq!(counts.full_seals, before + 1);
            assert_eq!(counts.fallbacks.get(&OccurrenceFallback::Foreign), Some(&1));
            assert_eq!(counts.disagreements, 0);
        });
    });
}

#[test]
fn inductive_seal_arena_remap_runs_the_native_seal() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        store.owner_mut().solver.collect_garbage_for_test();
        let before = observations.counts().full_seals;
        let activation = store.activation().to_vec();
        reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).unwrap();
        let counts = observations.counts();
        assert_eq!(counts.full_seals, before + 1);
        assert_eq!(counts.fallbacks.get(&OccurrenceFallback::Remap), Some(&1));
        assert_eq!(counts.disagreements, 0);
    });
}

#[test]
fn inductive_seal_capture_stream_replacement_refuses_or_runs_native() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        assert!(observations.counts().inductive_seals > 0);
        use crate::engine::encode::structural_capture::CaptureStorage;
        let before = observations.counts().full_seals;
        let captured = store
            .owner_mut()
            .solver
            .certificate
            .structural_capture
            .seal();
        assert!(captured.is_some());
        let activation = store.activation().to_vec();
        let result = reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]);
        let counts = observations.counts();
        assert!(result.is_err() || counts.full_seals > before);
        assert_eq!(counts.disagreements, 0);
    });
}

#[test]
fn inductive_seal_pop_and_prune_run_the_native_seal() {
    let observations = observe_occurrence_seals_for_test();
    checked_completion_append_then_pop_replays_and_finishes_a_third_search();
    let counts = observations.counts();
    assert!(counts
        .fallbacks
        .get(&OccurrenceFallback::Pop)
        .is_some_and(|count| *count > 0));
    assert!(counts
        .seeded_fallbacks
        .get(&OccurrenceFallback::Prune)
        .is_some_and(|count| *count > 0));
    assert_eq!(counts.disagreements, 0);
}

fn baseline_row_refreshes(fault: OccurrenceFault) {
    let observations = observe_occurrence_seals_for_test();
    probe_occurrence_seal_for_test(2, fault);
    with_completed_searched_store(|_, _, _| {});
    let counts = observations.counts();
    assert_eq!(counts.seals_compared, 5);
    assert_eq!(counts.disagreements, 0);
    assert!(counts.refreshed_entries > 0);
    assert!(counts.inductive_seals > 0);
    if fault == OccurrenceFault::Source {
        assert!(counts.probed_source_refreshed);
    }
}

#[test]
fn inductive_seal_changed_raw_body_is_independently_checked() {
    baseline_row_refreshes(OccurrenceFault::Raw);
    baseline_projection_refreshes(OccurrenceFault::Semantic);
}

#[test]
fn inductive_seal_changed_artifact_is_independently_checked() {
    baseline_row_refreshes(OccurrenceFault::Artifact);
}

#[test]
fn inductive_seal_changed_source_is_independently_checked() {
    baseline_row_refreshes(OccurrenceFault::Source);
    baseline_projection_refreshes(OccurrenceFault::Positions);
}

fn baseline_projection_refreshes(fault: OccurrenceFault) {
    let observations = observe_occurrence_seals_for_test();
    probe_occurrence_seal_for_test(1, fault);
    with_completed_searched_store(|_, _, _| {});
    let counts = observations.counts();
    assert_eq!(counts.seeded_censuses, 1);
    assert_eq!(counts.seals_compared, 5);
    assert_eq!(counts.disagreements, 0);
}

fn with_completed_guarded_join(
    inspect: impl FnOnce(&mut SearchedStore<'_, NoLrat>, &QuerySnapshot, &CheckControl),
) {
    let (mut session, first, control) = prepared_script(concat!(
        "(set-logic QF_UF)(declare-const escape Bool)(declare-const a Bool)",
        "(declare-const b Bool)(declare-const p Bool)(push 1)",
        "(assert (or escape a))(assert (or escape b))",
        "(assert (or (not a) (not b) p))(check-sat)"
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let escape = encoder.lit(dag.args(dag.assertions[0])[0]);
    let p = encoder.lit(*dag.args(dag.assertions[2]).last().unwrap());
    let activation = encoder.solver.certificate.activation_prefix();
    // The two decisions derive a non-unit clause from the three scoped originals.
    let learned = encoder
        .solver
        .learn_decisions_for_test(&activation, &[!p, !escape]);
    assert!(!learned.is_local());
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    // Both satisfying literals are decisions, so the join remains an ordinary occurrence.
    encoder.solver.set_phase(escape.var(), !escape.is_negated());
    encoder.solver.set_phase(p.var(), !p.is_negated());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    let truth = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    assert!(owner.solver.stats().conflicts > 0);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("searched repeat retires"),
    };
    let mut completed =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed searched SAT")
    };
    retained_driver_model(&second, candidate);
    inspect(&mut completed.retired, &second, &control);
}

#[test]
fn inductive_seal_freshly_checks_cached_join_guard_context() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_guarded_join(|store, snapshot, control| {
        assert!(observations.counts().inductive_seals > 0);
        store
            .owner_mut()
            .solver
            .damage_cached_required_guards_for_test();
        let activation = store.activation().to_vec();
        assert!(reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).is_err());
        assert_eq!(observations.counts().disagreements, 0);
    });
    with_completed_guarded_join(|store, snapshot, control| {
        assert!(observations.counts().inductive_seals > 0);
        let activation = store.activation().to_vec();
        damage_full_seal_result_for_test();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[])
        }));
        assert!(result.is_err());
        assert_eq!(observations.counts().whole_seal_disagreements, 1);
    });
}

#[test]
fn inductive_seal_never_acknowledges_an_unchecked_physical_change() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        assert!(observations.counts().inductive_seals > 0);
        let published = observations.counts().published_baselines;
        let mut wrong_activation = store.activation().to_vec();
        assert!(!wrong_activation.is_empty());
        wrong_activation.pop();
        assert!(
            reseal_for_test(store.owner_mut(), snapshot, control, &wrong_activation, &[],).is_err()
        );
        assert_eq!(observations.counts().published_baselines, published);
        let pending = {
            let (_, pending) = store
                .owner()
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .unwrap();
            pending
        };
        store
            .owner_mut()
            .solver
            .corrupt_retained_driver_storage_for_test();
        assert!(store
            .owner()
            .solver
            .publish_occurrence_baseline(pending, control)
            .is_err());
    });
}

#[test]
fn inductive_seals_match_native_on_completed_boolean_and_theory_chains() {
    let observations = observe_occurrence_seals_for_test();
    checked_completion_repeat_answers_and_removes_only_completed_deficit();
    checked_completion_append_then_pop_replays_and_finishes_a_third_search();
    checked_completion_reasoned_normalizations_and_recap_of_second_delta_finish_third_search();
    checked_completion_warm_searched_unsat_finishes_current_terminal();
    completed_sat_repeat(&diag15_script(3), false);
    completed_sat_repeat(include_str!("searched_theory_original.smt2"), true);
    let counts = observations.counts();
    assert_eq!(counts.seals_compared, 40);
    assert_eq!(counts.disagreements, 0);
    assert_eq!(counts.whole_seals_compared, 40);
    assert_eq!(counts.whole_seal_disagreements, 0);
    assert!(counts.inductive_seals > 0);
    assert!(counts.reused_entries > 0);
    eprintln!(
        "differential chains=6 seals={} disagreements={} full={} inductive={} held_bytes={}",
        counts.seals_compared,
        counts.disagreements,
        counts.full_seals,
        counts.inductive_seals,
        counts.held_bytes
    );
}

#[test]
fn inductive_seals_match_native_on_mutating_completed_chain() {
    let observations = observe_occurrence_seals_for_test();
    use crate::engine::sat::observe::{Event, Observation, ReductionProbe};
    let mut script = String::from("(set-logic QF_UF)(declare-const escape Bool)(declare-const a Bool)(declare-const b Bool)(declare-const p Bool)(assert (or escape a))(assert (or escape b))(assert (or (not a) (not b) p))");
    for pigeon in 0..8 {
        for hole in 0..7 {
            script.push_str(&format!("(declare-const p{pigeon}h{hole} Bool)"));
        }
        script.push_str("(assert (or");
        for hole in 0..7 {
            script.push_str(&format!(" p{pigeon}h{hole}"));
        }
        script.push_str(" escape))");
    }
    for hole in 0..7 {
        for first in 0..8 {
            for second in first + 1..8 {
                script.push_str(&format!(
                    "(assert (or (not p{first}h{hole}) (not p{second}h{hole}) escape))"
                ));
            }
        }
    }
    script.push_str("(push 1)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    reset_observation();
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let escape = encoder.lit(dag.args(dag.assertions[0])[0]);
    let guard = encoder.lit(*dag.args(dag.assertions[2]).last().unwrap());
    let activation = encoder.solver.certificate.activation_prefix();
    let learned = encoder
        .solver
        .learn_decisions_for_test(&activation, &[!guard, !escape]);
    assert!(!learned.is_local());
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    encoder.solver.set_phase(escape.var(), !escape.is_negated());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));

    let truth = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("mutating repeat retires"),
    };
    let before = retired.owner().solver.stats().clone();
    for index in 0..retired.owner().solver.num_vars() {
        retired.owner_mut().solver.set_phase(Var(index), false);
    }
    retired
        .owner_mut()
        .solver
        .set_phase(guard.var(), !guard.is_negated());
    retired
        .owner_mut()
        .solver
        .set_phase(escape.var(), escape.is_negated());
    retired
        .owner_mut()
        .solver
        .reduction_interval_for_test(before.conflicts + 1);
    let events = Observation::start();
    let reductions = ReductionProbe::start();
    let completed =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let learned = events
        .take()
        .iter()
        .filter(|event| matches!(event, Event::Learned(..)))
        .count();
    let deleted = reductions.take().len();
    assert!(learned > 0);
    assert!(deleted > 0);
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed repeat SAT")
    };
    retained_driver_model(&second, candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh repeat SAT")
    };
    retained_driver_model(&second, candidate);
    let second_counts = observations.counts();
    eprintln!("second seals {:?}", second_counts);
    assert_eq!(second_counts.seals_compared, 5);
    assert!(second_counts.full_seals <= 1);
    let decisions = completed.retired.owner().solver.stats().decisions;
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed = match complete_pop(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ) {
        Ok(completed) => completed,
        Err(_) => panic!("completed pop"),
    };
    assert!(completed.retired.owner().solver.stats().decisions > decisions);
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed pop SAT")
    };
    retained_driver_model(&third, candidate);
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh pop SAT")
    };
    retained_driver_model(&third, candidate);
    let counts = observations.counts();
    assert_eq!(counts.seals_compared, 10);
    assert_eq!(counts.whole_seals_compared, 10);
    assert_eq!(counts.whole_seal_disagreements, 0);
    assert!(counts.full_seals - second_counts.full_seals <= 1);
    assert_eq!(counts.disagreements, 0);
    assert!(counts.reused_entries > 0);
    eprintln!("differential chains=1 seals={} disagreements={} second_full={} third_full={} learned={learned} deleted={deleted} held_bytes={}",
        counts.seals_compared, counts.disagreements, second_counts.full_seals,
        counts.full_seals-second_counts.full_seals, counts.held_bytes);
}

#[test]
fn delayed_registry_installation_rechecks_a_completed_owner() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        let delayed = store
            .owner()
            .solver
            .prepare_delayed_occurrence_entries_for_test();
        let activation = store.activation().to_vec();
        reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).unwrap();
        let before = observations.counts();
        assert!(before.inductive_seals > 0);
        store
            .owner_mut()
            .solver
            .install_delayed_occurrence_entries_for_test(delayed);
        assert!(store
            .owner()
            .solver
            .current_occurrence_records(snapshot, control)
            .is_err());
        assert!(reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).is_err());
        let after = observations.counts();
        assert_eq!(after.full_seals, before.full_seals + 1);
        assert_eq!(after.published_baselines, before.published_baselines);
        assert_eq!(after.disagreements, 0);
    });
}

#[test]
fn inductive_seal_never_publishes_a_changed_artifact() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        assert!(observations.counts().inductive_seals > 0);
        let pending = {
            let (_, pending) = store
                .owner()
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .unwrap();
            pending
        };
        let published = observations.counts().published_baselines;
        store
            .owner_mut()
            .solver
            .corrupt_retained_consumer_artifact_for_test();
        assert!(store
            .owner()
            .solver
            .current_occurrence_records(snapshot, control)
            .is_err());
        assert!(store
            .owner()
            .solver
            .publish_occurrence_baseline(pending, control)
            .is_err());
        assert_eq!(observations.counts().published_baselines, published);
        let activation = store.activation().to_vec();
        assert!(reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).is_err());
        assert_eq!(observations.counts().disagreements, 0);
    });
}

#[test]
fn ordinary_certify_search_holds_no_occurrence_baseline() {
    let (_session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut certificate =
        CheckingCertificate::<NoLrat>::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .ok()
        .unwrap();
    encoder.encode(&control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    assert!(encoder.solver.certificate.ready_for_search());
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.stats().decisions > 0);
    assert!(!encoder.solver.has_occurrence_baseline_slot_for_test());
    with_completed_searched_store(|store, snapshot, control| {
        let (_, pending) = store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .unwrap();
        assert!(encoder
            .solver
            .publish_occurrence_baseline(pending, control)
            .is_err());
    });
}

#[test]
fn pending_occurrence_publication_checks_each_input() {
    for field in 0..13 {
        let observations = observe_occurrence_seals_for_test();
        with_completed_searched_store(|store, snapshot, control| {
            let (_, mut pending) = store
                .owner()
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .unwrap();
            pending.damage_for_test(field);
            let published = observations.counts().published_baselines;
            assert!(
                store
                    .owner()
                    .solver
                    .publish_occurrence_baseline(pending, control)
                    .is_err(),
                "pending field {field}"
            );
            assert_eq!(observations.counts().published_baselines, published);
            let activation = store.activation().to_vec();
            reseal_for_test(store.owner_mut(), snapshot, control, &activation, &[]).unwrap();
            assert_eq!(observations.counts().disagreements, 0);
        });
    }
}

fn polling_control(stop: Option<usize>) -> (CheckControl, std::rc::Rc<std::cell::Cell<usize>>) {
    use crate::query::CheckLimits;
    let polls = std::rc::Rc::new(std::cell::Cell::new(0));
    let counted = polls.clone();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_millis(1)),
        ..CheckLimits::default()
    };
    let control = CheckControl::with_test_clock(&limits, move || {
        let poll = counted.get();
        counted.set(poll + 1);
        if stop.is_some_and(|stop| poll >= stop) {
            std::time::Duration::from_millis(1)
        } else {
            std::time::Duration::ZERO
        }
    });
    (control, polls)
}
#[test]
fn pending_occurrence_publication_polls_each_current_occurrence() {
    with_completed_searched_store(|store, snapshot, control| {
        let (_, pending) = store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .unwrap();
        let (polling, calls) = polling_control(None);
        store
            .owner()
            .solver
            .publish_occurrence_baseline(pending, &polling)
            .unwrap();
        let polls = calls.get();
        assert!(polls > 2);
        let (_, current, _) = store
            .owner()
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        assert_eq!(polls, current.len() + 2);
        for stop in 0..polls {
            let observations = observe_occurrence_seals_for_test();
            let (_, pending) = store
                .owner()
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .unwrap();
            let (stopped, _) = polling_control(Some(stop));
            let published = observations.counts().published_baselines;
            assert!(matches!(
                store
                    .owner()
                    .solver
                    .publish_occurrence_baseline(pending, &stopped),
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)))
            ));
            assert_eq!(observations.counts().published_baselines, published);
        }
    });
}

#[test]
fn inductive_seal_variable_bound_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(OccurrenceFault::Limit, OccurrenceFallback::Selector);
}

#[test]
fn inductive_seal_registry_container_refreshes_a_real_searched_chain() {
    baseline_probe_refreshes(
        OccurrenceFault::RegistryContainer,
        OccurrenceFallback::Registry,
    );
}

#[test]
fn pending_occurrence_preparation_polls_each_current_occurrence() {
    with_completed_searched_store(|store, snapshot, control| {
        let (_, current, _) = store
            .owner()
            .solver
            .current_occurrence_records(snapshot, control)
            .unwrap();
        let count = current.len();
        let (polling, calls) = polling_control(None);
        store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, &polling)
            .unwrap();
        assert_eq!(calls.get(), 2 * count + 2);
        let observations = observe_occurrence_seals_for_test();
        store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .unwrap();
        assert_eq!(observations.counts().full_seals, 1);
        assert_eq!(
            observations
                .counts()
                .fallbacks
                .get(&OccurrenceFallback::First),
            Some(&1)
        );
        for stop in 0..count + 2 {
            let (stopped, _) = polling_control(Some(stop));
            assert!(matches!(
                store
                    .owner()
                    .solver
                    .current_occurrence_records_by_induction(snapshot, &stopped),
                Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)))
            ));
        }
    });
}

#[test]
fn pending_occurrence_without_evidence_publishes_nothing() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        let (_, mut pending) = store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .unwrap();
        pending.discard_for_test();
        let published = observations.counts().published_baselines;
        store
            .owner()
            .solver
            .publish_occurrence_baseline(pending, control)
            .unwrap();
        assert_eq!(observations.counts().published_baselines, published);
        let before = observations.counts().full_seals;
        store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .unwrap();
        assert_eq!(observations.counts().full_seals, before + 1);
    });
}

#[test]
fn occurrence_cache_keeps_root_justifications_and_administration_fresh() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        store
            .owner_mut()
            .solver
            .duplicate_administrative_unit_for_test();
        store
            .owner_mut()
            .solver
            .seed_current_occurrences_for_test(snapshot, control)
            .unwrap();
        for _ in 0..2 {
            let (_, pending) = store
                .owner()
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .unwrap();
            store
                .owner()
                .solver
                .publish_occurrence_baseline(pending, control)
                .unwrap();
        }
    });
    let counts = observations.counts();
    assert!(counts.seeded_reasons > 0);
    assert!(counts.seeded_candidates > 0);
    assert!(counts.prepared_reasons > 0);
    assert!(counts.prepared_candidates > 0);
    assert!(counts.prepared_administrative > 0);
    assert_eq!(counts.cached_seed_reasons, 0);
    assert_eq!(counts.cached_seed_candidates, 0);
    assert_eq!(counts.cached_prepared_reasons, 0);
    assert_eq!(counts.cached_prepared_candidates, 0);
    assert_eq!(counts.disagreements, 0);
}

#[test]
fn ordinary_certify_policy_refuses_a_retained_occurrence_slot() {
    let (_session, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let certificate =
        CheckingCertificate::<NoLrat>::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .ok()
        .unwrap();
    with_completed_searched_store(|store, _, _| {
        assert!(!encoder
            .solver
            .occurrence_slot_with_context_from_for_test(&mut store.owner_mut().solver));
    });
}

#[test]
fn occurrence_seal_refuses_an_unqualified_current_registry() {
    let observations = observe_occurrence_seals_for_test();
    with_completed_searched_store(|store, snapshot, control| {
        let before = observations.counts().full_seals;
        store
            .owner_mut()
            .solver
            .quarantine_occurrence_registry_for_test();
        assert!(store
            .owner()
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .is_err());
        let counts = observations.counts();
        assert_eq!(counts.full_seals, before + 1);
        assert_eq!(
            counts.fallbacks.get(&OccurrenceFallback::Unqualified),
            Some(&1)
        );
    });
}
