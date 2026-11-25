#[test]
fn retained_corrupt_old_state_rebuilds_exact_originals_once() {
    for corruption in 0..12 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 2)(declare-const s Bool)(assert p)(assert p)(assert true)(check-sat)",
        );
        let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let (mut owner, old, _) =
            retained_driver_compare(&first, &control, retained_driver_probed_owner(&drops));
        if corruption < 9 {
            owner.solver.corrupt_retained_binding_for_test(corruption);
        } else if corruption < 11 {
            owner
                .solver
                .corrupt_retained_driver_queue_for_test(corruption == 10);
        } else {
            let key = *owner.projections.keys().next().unwrap();
            owner.projections.get_mut(&key).unwrap().lit = Lit(u32::MAX - 1);
        }
        let (next, control) = append_prepared(
            &mut session,
            "(pop 1)(push 1)(declare-const s Bool)(assert p)(assert p)(assert true)(assert true)(assert (or p s))(check-sat-assuming (p q q (not q)))",
        );
        let old_token = owner.solver.begin_retained_check(&next, &control).unwrap();
        let cold_drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        RETAINED_COLD_OWNER.with(|hook| {
            let drops = drops.clone();
            let cold_drops = cold_drops.clone();
            *hook.borrow_mut() = Some(Box::new(move |owner| {
                assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
                owner.disposal_probe = Some(super::super::retained::DisposalProbe(cold_drops));
            }));
        });
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let mut stats = EngineStats::default();
        let result = solve_retained_with_fallback(&next, &control, &mut stats, Some(owner));
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 2));
        assert!(matches!(
            result.preparation_error,
            Some(super::super::retained::RetainedPreparationError::Rejected(
                _
            ))
        ));
        assert!(matches!(result.answer, EngineAnswer::Unsat(_)));
        assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
        let mut owner = result.tentative_owner.expect("cold owner");
        let cold_token = owner.solver.begin_retained_check(&next, &control).unwrap();
        assert!(!old_token.same_transaction(&cold_token));
        let truth = owner.true_lit;
        let (next, control) = append_prepared(&mut session, "(check-sat-assuming (p q q))");
        let (owner, candidate, _) = retained_driver_compare(&next, &control, owner);
        retained_driver_model(&next, candidate.unwrap());
        assert_eq!(owner.true_lit, truth);
        assert_eq!(cold_drops.load(std::sync::atomic::Ordering::SeqCst), 0);
        drop(owner);
        assert_eq!(cold_drops.load(std::sync::atomic::Ordering::SeqCst), 1);
        retained_driver_model(&first, old.unwrap());
    }
}

#[test]
fn retained_fallback_never_retries_abort_stop_or_consumed_failure() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    for field in 0..18 {
        let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        super::super::retained::COUNTER_FAULT.with(|fault| fault.set(Some(field)));
        let result = solve_retained_with_fallback(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            Some(retained_driver_probed_owner(&drops)),
        );
        super::super::retained::COUNTER_FAULT.with(|fault| fault.set(None));
        assert!(matches!(result.answer, EngineAnswer::Incomplete));
        assert!(result.preparation_error.is_none());
        assert!(result.tentative_owner.is_none());
        assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
    }
}

#[test]
fn retained_fallback_preserves_all_attempt_work_and_control() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let mut stats = EngineStats::default();
    let result = solve_retained_with_fallback(&snapshot, &control, &mut stats, None);
    let owner = result.tentative_owner.unwrap();
    assert_eq!(stats.vars, u64::from(owner.solver.num_vars()));
    assert!(stats.sat.propagations > 0);
    assert!(
        result.elapsed
            >= stats.dag_time
                + stats.encode_time
                + stats.symmetry_time
                + stats.eq_learn_time
                + stats.search_time
                + stats.model_time
    );
}

#[test]
fn retained_fallback_sweeps_purge_replay_export_stop_and_unwind() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    let run = |stop_at, panic_at| {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert (or p q))(assert (or r (and p q)))(check-sat)");
        let (mut owner, old, _) = retained_driver_compare(
            &first,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        owner.solver.remove_encoding_clauses_for_test(None);
        let drops = Arc::new(AtomicUsize::new(0));
        owner.disposal_probe = Some(super::super::retained::DisposalProbe(drops.clone()));
        let (next, _) = append_prepared(
            &mut session,
            "(pop 1)(assert (or r (and p q)))(check-sat-assuming (p q q))",
        );
        let polls = std::rc::Rc::new(std::cell::Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            {
                let polls = polls.clone();
                move || {
                    let n = polls.get() + 1;
                    polls.set(n);
                    assert_ne!(n, panic_at, "injected retained fallback unwind");
                    if n >= stop_at {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let mut stats = EngineStats::default();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solve_retained_with_fallback(&next, &control, &mut stats, Some(owner))
        }));
        if result.is_ok() {
            RETAINED_EMITTED.with(|emitted| assert_eq!(stats.clauses, emitted.get()));
        }
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 1));
        match result {
            Ok(result) if stop_at == usize::MAX => {
                let EngineAnswer::Sat(candidate) = result.answer else {
                    panic!("retained replay failed");
                };
                retained_driver_model(&next, candidate);
                assert!(result.tentative_owner.is_some());
                assert_eq!(drops.load(Ordering::SeqCst), 0);
                drop(result.tentative_owner);
            }
            Ok(result) => {
                assert!(matches!(
                    result.answer,
                    EngineAnswer::Stopped(crate::check_control::StopReason::TimedOut)
                ));
                assert!(result.tentative_owner.is_none());
                assert!(!matches!(
                    result.preparation_error,
                    Some(super::super::retained::RetainedPreparationError::Rejected(
                        _
                    ))
                ));
            }
            Err(_) => assert_ne!(panic_at, usize::MAX),
        }
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        retained_driver_model(&first, old.unwrap());
        polls.get()
    };
    let polls = run(usize::MAX, usize::MAX);
    assert!(polls > 20);
    for stop in 1..=polls {
        run(stop, usize::MAX);
    }
    for panic in [1, polls / 2, polls - 1, polls] {
        run(usize::MAX, panic);
    }
}

#[test]
fn retained_fallback_keeps_stops_and_latched_failure_terminal() {
    use super::super::retained::{RetainedAbort, RetainedPreparationError};
    for cause in 0..5 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let (mut owner, old, _) = retained_driver_compare(
            &snapshot,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        owner.solver.corrupt_retained_binding_for_test(0);
        let token = crate::query::CancellationToken::new();
        if cause == 0 || cause == 4 {
            token.cancel();
        }
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                cancellation: Some(token),
                timeout: (cause == 1).then_some(Duration::ZERO),
            },
            || Duration::ZERO,
        );
        if cause == 2 {
            control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .unwrap_err();
        }
        if cause == 3 {
            control
                .exhaust(crate::check_control::ResourceKind::Steps)
                .unwrap_err();
        }
        if cause == 4 {
            let dag = Dag::build(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
            let metadata = ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::SingleQuery(dag.single_query_key()),
            )
            .unwrap();
            assert_eq!(
                owner.solver.admit_artifact(&snapshot, metadata),
                Err(super::super::artifact::ArtifactError::InvalidPhysicalGuard)
            );
        }
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let result = solve_retained_with_fallback(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            Some(owner),
        );
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 1));
        assert!(result.tentative_owner.is_none());
        if cause == 4 {
            assert!(matches!(result.answer, EngineAnswer::Incomplete));
            assert!(matches!(
                result.preparation_error,
                Some(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    _
                )))
            ));
        } else {
            assert!(matches!(result.answer, EngineAnswer::Stopped(_)));
            assert!(matches!(
                result.preparation_error,
                Some(RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)))
            ));
        }
        retained_driver_model(&snapshot, old.unwrap());
    }
}

#[test]
fn retained_fallback_rechecks_control_before_cold_allocation() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    for cause in 0..4 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut owner, old, _) =
            retained_driver_compare(&snapshot, &control, retained_driver_probed_owner(&drops));
        owner.solver.corrupt_retained_binding_for_test(0);
        let token = crate::query::CancellationToken::new();
        let expired = std::rc::Rc::new(std::cell::Cell::new(false));
        let control = std::rc::Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                cancellation: Some(token.clone()),
                timeout: Some(Duration::from_secs(1)),
            },
            {
                let expired = expired.clone();
                move || {
                    if expired.get() {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        ));
        BEFORE_RETAINED_COLD.with(|hook| {
            let control = control.clone();
            let drops = drops.clone();
            *hook.borrow_mut() = Some(Box::new(move |_| {
                assert_eq!(drops.load(Ordering::SeqCst), 1);
                match cause {
                    0 => token.cancel(),
                    1 => expired.set(true),
                    2 => {
                        control
                            .exhaust(crate::check_control::ResourceKind::Memory)
                            .unwrap_err();
                    }
                    _ => {
                        control
                            .exhaust(crate::check_control::ResourceKind::Conflicts)
                            .unwrap_err();
                    }
                }
            }));
        });
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let result = solve_retained_with_fallback(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            Some(owner),
        );
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 1));
        assert!(matches!(result.answer, EngineAnswer::Stopped(_)));
        assert!(result.tentative_owner.is_none());
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        assert!(control.poll().is_err());
        retained_driver_model(&snapshot, old.unwrap());
    }
}

#[test]
fn retained_fallback_cold_failure_and_final_stop_do_not_recurse() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    for fault in 0..6 {
        let (_session, snapshot, _) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
        let token = crate::query::CancellationToken::new();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        });
        let drops = Arc::new(AtomicUsize::new(0));
        RETAINED_COLD_OWNER.with(|hook| {
            let drops = drops.clone();
            *hook.borrow_mut() = Some(Box::new(move |owner| {
                owner.disposal_probe = Some(super::super::retained::DisposalProbe(drops));
                match fault {
                    0 => token.cancel(),
                    1 => {
                        token.cancel();
                        panic!("injected cold construction unwind");
                    }
                    2 => {
                        assert!(!owner.solver.add_clause(&[]));
                    }
                    3 => super::super::retained::COUNTER_FAULT.with(|fault| fault.set(Some(0))),
                    4 => BEFORE_RETAINED_RETURN
                        .with(|hook| *hook.borrow_mut() = Some(Box::new(move || token.cancel()))),
                    _ => {
                        let (_session, alien, control) =
                            prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
                        owner.solver.begin_retained_check(&alien, &control).unwrap();
                    }
                }
            }));
        });
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solve_retained_with_fallback(&snapshot, &control, &mut EngineStats::default(), None)
        }));
        super::super::retained::COUNTER_FAULT.with(|fault| fault.set(None));
        if fault == 1 {
            assert!(result.is_err());
        } else {
            let result = result.unwrap_or_else(|_| panic!("unexpected cold unwind"));
            assert!(result.tentative_owner.is_none());
            if fault == 5 {
                assert!(matches!(
                    result.preparation_error,
                    Some(super::super::retained::RetainedPreparationError::Rejected(
                        _
                    ))
                ));
            }
            assert!(!matches!(
                result.answer,
                EngineAnswer::Sat(_) | EngineAnswer::Unsat(_)
            ));
        }
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), usize::from(fault != 1)));
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
}

#[test]
fn retained_fallback_counts_rejected_preparation_and_final_gauges() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)");
    let (owner, old, _) = retained_driver_compare(
        &snapshot,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    let baseline = super::super::retained::RetainedCounters::capture(&owner);
    let expected = std::rc::Rc::new(std::cell::RefCell::new(EngineStats::default()));
    let activation = RETAINED_ASSUMPTIONS.with(|assumptions| assumptions.borrow().clone());
    BEFORE_RETAINED_PREPARE.with(|hook| {
        let expected = expected.clone();
        *hook.borrow_mut() = Some(Box::new(move |owner| {
            assert_eq!(
                owner.solver.solve(&activation, &mut || false),
                SolveResult::Sat
            );
            baseline.record(owner, &mut expected.borrow_mut()).unwrap();
            assert!(expected.borrow().sat.propagations > 0);
            owner.solver.corrupt_retained_binding_for_test(0);
        }));
    });
    let first = std::rc::Rc::new(std::cell::RefCell::new(EngineStats::default()));
    BEFORE_RETAINED_COLD.with(|hook| {
        let first = first.clone();
        *hook.borrow_mut() = Some(Box::new(move |stats| {
            *first.borrow_mut() = stats.clone();
            std::thread::sleep(Duration::from_millis(2));
        }));
    });
    let mut stats = EngineStats::default();
    let result = solve_retained_with_fallback(&snapshot, &control, &mut stats, Some(owner));
    let first = first.borrow();
    let expected = expected.borrow();
    let owner = result.tentative_owner.unwrap();
    assert_eq!(first.sat.propagations, expected.sat.propagations);
    assert!(first.encode_time > Duration::ZERO);
    assert_eq!(stats.vars, u64::from(owner.solver.num_vars()));
    assert_eq!(stats.dag_nodes, first.dag_nodes);
    assert_eq!(
        stats.sat.propagations,
        first.sat.propagations + owner.solver.stats().propagations
    );
    assert_eq!(
        stats.sat.decisions,
        first.sat.decisions + owner.solver.stats().decisions
    );
    assert_eq!(
        stats.euf.merges,
        first.euf.merges + owner.solver.theory().stats().merges
    );
    assert!(
        result.elapsed
            >= stats.dag_time
                + stats.encode_time
                + stats.symmetry_time
                + stats.eq_learn_time
                + stats.search_time
                + stats.model_time
                + Duration::from_millis(2)
    );
    retained_driver_model(&snapshot, old.unwrap());
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("cold reconstruction failed");
    };
    retained_driver_model(&snapshot, candidate);
}

#[test]
fn retained_fallback_early_counter_failure_and_sum_overflow_dispose_both_owners() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    for field in 0..20 {
        let (_session, snapshot, control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut owner, old, _) =
            retained_driver_compare(&snapshot, &control, retained_driver_probed_owner(&drops));
        owner.solver.corrupt_retained_binding_for_test(0);
        if field < 18 {
            super::super::retained::COUNTER_FAULT.with(|fault| fault.set(Some(field)));
        } else {
            BEFORE_RETAINED_COLD.with(|hook| {
                *hook.borrow_mut() = Some(Box::new(move |stats| {
                    if field == 18 {
                        stats.clauses = u64::MAX;
                    } else {
                        stats.dag_time = Duration::MAX;
                    }
                }))
            });
            RETAINED_COLD_OWNER.with(|hook| {
                let drops = drops.clone();
                *hook.borrow_mut() = Some(Box::new(move |owner| {
                    assert_eq!(drops.load(Ordering::SeqCst), 1);
                    owner.disposal_probe = Some(super::super::retained::DisposalProbe(drops));
                }));
            });
        }
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let mut stats = EngineStats::default();
        let result = solve_retained_with_fallback(&snapshot, &control, &mut stats, Some(owner));
        super::super::retained::COUNTER_FAULT.with(|fault| fault.set(None));
        assert!(matches!(result.answer, EngineAnswer::Incomplete));
        assert!(result.preparation_error.is_none());
        assert!(result.tentative_owner.is_none());
        assert!(result.accounting_failed);
        assert_eq!(stats.vars, 0);
        assert_eq!(stats.sat.propagations, 0);
        assert_eq!(stats.dag_time, Duration::ZERO);
        let count = if field < 18 { 1 } else { 2 };
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), count));
        assert_eq!(drops.load(Ordering::SeqCst), count);
        retained_driver_model(&snapshot, old.unwrap());
    }
}

#[test]
fn retained_fallback_all_additive_fields_reject_overflow_atomically() {
    let mutations: &[fn(&mut EngineStats, bool)] = &[
        |stats, maximum| {
            stats.dag_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| {
            stats.encode_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| {
            stats.symmetry_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| {
            stats.eq_learn_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| {
            stats.search_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| {
            stats.model_time = if maximum {
                Duration::MAX
            } else {
                Duration::from_nanos(1)
            }
        },
        |stats, maximum| stats.clauses = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.symmetry_clauses = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.learned_equalities = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.decisions = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.propagations = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.conflicts = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.restarts = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.learned_clauses = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.theory_propagations = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.theory_conflicts = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.theory_lemmas = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.reductions = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.mode_switches = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.rephases = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.explanations = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.sat.minimized_literals = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.euf.merges = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.euf.congruences = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.euf.propagations = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.euf.conflicts = if maximum { u64::MAX } else { 1 },
        |stats, maximum| stats.euf.explanations = if maximum { u64::MAX } else { 1 },
    ];
    for mutate in mutations {
        let mut first = EngineStats::default();
        let mut current = EngineStats {
            vars: 7,
            dag_nodes: 11,
            ..EngineStats::default()
        };
        mutate(&mut first, true);
        mutate(&mut current, false);
        assert!(current.checked_accumulate(&first).is_none());
        assert_eq!(current.vars, 7);
        assert_eq!(current.dag_nodes, 11);
    }
    let first = EngineStats {
        vars: u64::MAX,
        dag_nodes: u64::MAX,
        ..EngineStats::default()
    };
    let current = EngineStats {
        vars: 7,
        dag_nodes: 11,
        ..EngineStats::default()
    };
    let sum = current.checked_accumulate(&first).unwrap();
    assert_eq!(sum.vars, 7);
    assert_eq!(sum.dag_nodes, 11);
}

#[test]
fn retained_fallback_read_only_projection_rejections_rebuild() {
    use super::super::retained::{RetainedPreparationError, ReuseRejection};
    for corruption in 0..17 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun g (Bool) Bool)(assert (g (and p q)))(check-sat)");
        let (mut owner, old, _) = retained_driver_compare(
            &first,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        let dag = Dag::build(&first, &control).unwrap();
        let id = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::And)
            .unwrap();
        let key = dag.ir_id(id);
        let p = retained_literal(&dag, &first, &owner, "p");
        let gate = owner.projections[&key].gates.0;
        match corruption {
            0 => {
                owner.recipes.remove(&key);
            }
            1 => owner.projections.get_mut(&key).unwrap().lit = p,
            2 => {
                owner.projections.get_mut(&key).unwrap().lit =
                    Lit((owner.solver.num_vars() + 1) * 2)
            }
            3 => owner
                .solver
                .corrupt_frozen_variable_for_test(owner.projections[&key].lit.var()),
            4 => owner.projections.get_mut(&key).unwrap().gates.1 = owner.gates.len() + 1,
            5 => owner.gates[gate].output = p,
            6 => owner.gates[gate].operands[0] = !owner.gates[gate].operands[0],
            7 => owner
                .solver
                .corrupt_frozen_variable_for_test(owner.gates[gate].operands[0].var()),
            8 => owner.projections.get_mut(&key).unwrap().operator = Operator::Not,
            9 => {
                owner.projections.get_mut(&key).unwrap().sort =
                    session.declare_sort("Other").unwrap()
            }
            10 => owner.projections.get_mut(&key).unwrap().node = NodeId(u32::MAX - 1),
            11 => owner.projections.get_mut(&key).unwrap().proxy = NodeId(u32::MAX - 1),
            12 => owner.projections.get_mut(&key).unwrap().boolean_node = NodeId(u32::MAX - 1),
            13 => owner.recipes.get_mut(&key).unwrap().coverage = Some(ArtifactId::LOCAL),
            14 => owner.occurrences.values_mut().next().unwrap().coverage = ArtifactId::LOCAL,
            15 => {
                let (_alien_session, alien, alien_control) =
                    prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
                let alien_dag = Dag::build(&alien, &alien_control).unwrap();
                let stored = owner.projections.remove(&key).unwrap();
                owner.projections.insert(alien_dag.ir_id(0), stored);
            }
            _ => {
                owner.gates[gate].output = Lit((owner.solver.num_vars() + 1) * 2);
                let recipe = &mut owner.gates[gate];
                recipe.clauses =
                    GateRecipe::clauses(recipe.kind, recipe.output, &recipe.operands).unwrap();
            }
        }
        if (2..=12).contains(&corruption) {
            owner.recipes.get_mut(&key).unwrap().identity = owner.projections[&key];
        }
        let (next, control) = append_prepared(
            &mut session,
            "(assert true)(assert true)(check-sat-assuming (p q q))",
        );
        RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
        let result =
            solve_retained_with_fallback(&next, &control, &mut EngineStats::default(), Some(owner));
        assert_eq!(
            result.preparation_error,
            Some(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidRoot
            )),
            "corruption {corruption}"
        );
        RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 2));
        let EngineAnswer::Sat(candidate) = result.answer else {
            panic!("cold model failed");
        };
        retained_driver_model(&next, candidate);
        retained_driver_model(&first, old.unwrap());
        assert!(result.tentative_owner.is_some());
    }
}

#[test]
fn retained_fallback_unsupported_root_rebuilds_current_query() {
    use super::super::retained::{RetainedPreparationError, ReuseRejection};
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let (mut owner, old, _) = retained_driver_compare(
        &snapshot,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    let semantic = owner.solver.new_var();
    owner.solver.set_theory_var(semantic);
    assert!(owner.solver.add_clause(&[semantic.pos()]));
    RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
    let result = solve_retained_with_fallback(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        Some(owner),
    );
    assert_eq!(
        result.preparation_error,
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::UnsupportedRoot
        ))
    );
    RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 2));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("cold root recovery failed");
    };
    retained_driver_model(&snapshot, candidate);
    retained_driver_model(&snapshot, old.unwrap());
    assert!(result.tentative_owner.is_some());
}

#[test]
fn retained_fallback_coherent_boolean_atom_corruption_rejects_before_mutation() {
    use super::super::retained::{RetainedPreparationError, ReuseRejection};
    for negative in [false, true] {
        let (_session, snapshot, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)");
        let (mut owner, old, _) = retained_driver_compare(
            &snapshot,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let p = (0..dag.len() as u32).find(|&id| matches!(dag.node(id).operator, Operator::Apply(decl) if snapshot.declaration(decl).unwrap().name == "p")).unwrap();
        let key = dag.ir_id(p);
        let swapped = if negative {
            !owner.projections[&key].lit
        } else {
            retained_literal(&dag, &snapshot, &owner, "q")
        };
        owner.projections.get_mut(&key).unwrap().lit = swapped;
        owner.recipes.get_mut(&key).unwrap().identity = owner.projections[&key];
        let vars = owner.solver.num_vars();
        assert_eq!(
            validate_retained_projections(&snapshot, &control, &owner),
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidRoot
            ))
        );
        assert_eq!(owner.solver.num_vars(), vars);
        let result = solve_retained_with_fallback(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            Some(owner),
        );
        assert_eq!(
            result.preparation_error,
            Some(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidRoot
            ))
        );
        let EngineAnswer::Sat(candidate) = result.answer else {
            panic!("cold Boolean recovery failed");
        };
        retained_driver_model(&snapshot, candidate);
        retained_driver_model(&snapshot, old.unwrap());
        assert!(result.tentative_owner.is_some());
    }
}

#[test]
fn retained_fallback_exact_sat_occurrences_and_signed_assumptions() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(push 1)(assert p)(check-sat)");
    let (mut owner, old, _) = retained_driver_compare(
        &first,
        &control,
        RetainedEngine::new(DisabledCertificateSink),
    );
    let old_roots = owner
        .occurrences
        .values()
        .map(|occurrence| occurrence.artifact)
        .collect::<Vec<_>>();
    let old_export = owner
        .solver
        .export_checked_artifacts_controlled(&first, old_roots.clone(), &control)
        .unwrap();
    let old_id = old_export.ids.answer_id(old_roots[0]).unwrap();
    owner.solver.corrupt_retained_binding_for_test(0);
    let (next, control) = append_prepared(&mut session,
        "(pop 1)(push 2)(assert (not p))(assert (not p))(assert q)(assert true)(assert true)(check-sat-assuming ((not p) (not r) q (not r)))");
    let result =
        solve_retained_with_fallback(&next, &control, &mut EngineStats::default(), Some(owner));
    let mut owner = result.tentative_owner.unwrap();
    assert_eq!(owner.occurrences.len(), 5);
    assert_eq!(
        owner
            .occurrences
            .values()
            .filter(|occurrence| occurrence.clauses.is_empty())
            .count(),
        2
    );
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("exact-original recovery failed");
    };
    retained_driver_model(&next, candidate);
    let roots = owner
        .occurrences
        .values()
        .map(|occurrence| occurrence.artifact)
        .collect::<Vec<_>>();
    let export = owner
        .solver
        .export_checked_artifacts_controlled(&next, roots, &control)
        .unwrap();
    assert_ne!(export.ledger.identity(), old_export.ledger.identity());
    assert_eq!(
        export.ledger.try_get(old_id),
        Err(super::super::artifact::ArtifactError::AnswerContextMismatch)
    );
    for assertion in next.assertions() {
        let root = owner.occurrences[&assertion.id].artifact;
        let metadata = export
            .ledger
            .try_get(export.ids.answer_id(root).unwrap())
            .unwrap();
        assert_eq!(
            metadata.provenance(),
            &ProvenanceSet::for_snapshot([assertion.id], &next).unwrap()
        );
    }
    let dag = Dag::build(&next, &control).unwrap();
    let p = retained_literal(&dag, &next, &owner, "p");
    let q = retained_literal(&dag, &next, &owner, "q");
    let r = retained_literal(&dag, &next, &owner, "r");
    RETAINED_ASSUMPTIONS.with(|observed| {
        let observed = observed.borrow();
        assert_eq!(&observed[observed.len() - 4..], &[!p, !r, q, !r]);
    });
    let EngineAnswer::Sat(fresh) = solve(&next, &control, &mut EngineStats::default()) else {
        panic!("fresh parity failed");
    };
    retained_driver_model(&next, fresh);
    let activation = owner
        .solver
        .begin_retained_check(&next, &control)
        .map_err(sat::transport::RetainedTransportError::from)
        .and_then(|token| owner.prepare_transaction(&next, &token, &control))
        .unwrap();
    let mut pins = activation.clone();
    pins.push(p);
    assert_eq!(owner.solver.solve(&pins, &mut || false), SolveResult::Unsat);
    let mut pins = activation;
    pins.push(!q);
    assert_eq!(owner.solver.solve(&pins, &mut || false), SolveResult::Unsat);
    retained_driver_model(&first, old.unwrap());
}

#[test]
fn retained_fallback_observes_memory_pressure_before_owner_disposal() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let drops = Arc::new(AtomicUsize::new(0));
    let (owner, old, _) =
        retained_driver_compare(&snapshot, &control, retained_driver_probed_owner(&drops));
    let governor = crate::__runtime::MemoryGovernor::with_main_thread_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        || Ok(false),
    );
    let resources = governor.resources();
    let flag = resources.pressure_flag();
    flag.store(0, Ordering::Relaxed);
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources.clone()));
    BEFORE_RETAINED_PREPARE.with(|hook| {
        let flag = flag.clone();
        let drops = drops.clone();
        *hook.borrow_mut() = Some(Box::new(move |_| {
            assert_eq!(drops.load(Ordering::SeqCst), 0);
            flag.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
        }));
    });
    RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
    let result = solve_retained_with_fallback(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        Some(owner),
    );
    assert!(matches!(
        result.answer,
        EngineAnswer::Stopped(crate::check_control::StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        ))
    ));
    assert!(result.tentative_owner.is_none());
    RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 1));
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    flag.store(0, Ordering::Relaxed);
    assert!(control.poll().is_err());
    let next_control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources));
    RETAINED_ATTEMPTS.with(|attempts| attempts.set(0));
    let result =
        solve_retained_with_fallback(&snapshot, &next_control, &mut EngineStats::default(), None);
    RETAINED_ATTEMPTS.with(|attempts| assert_eq!(attempts.get(), 1));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("next cold check failed");
    };
    retained_driver_model(&snapshot, candidate);
    retained_driver_model(&snapshot, old.unwrap());
}

#[test]
fn retained_fallback_fixed_term_ite_corruption_rejects_before_mutation() {
    use super::super::retained::{RetainedPreparationError, ReuseRejection};
    for corruption in 0..7 {
        let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(declare-const p Bool)(declare-const q Bool)(assert (= (ite p a b) a))(assert (= (ite q c d) c))(check-sat)");
        let (mut owner, old, _) = retained_driver_compare(
            &snapshot,
            &control,
            RetainedEngine::new(DisabledCertificateSink),
        );
        let dag = Dag::build(&snapshot, &control).unwrap();
        let id = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::Ite && !dag.boolean(id))
            .unwrap();
        let key = dag.ir_id(id);
        let index = owner.fixed[&key];
        assert_eq!(owner.projections[&key].gates, (0, 0));
        assert!(!owner
            .projections
            .values()
            .any(|p| (p.gates.0..p.gates.1).contains(&index)));
        match corruption {
            0 => {
                let variable = owner.gates[index].operands[2].var();
                owner.solver.corrupt_frozen_variable_for_test(variable);
            }
            1 => {
                let bad_literal = Lit((owner.solver.num_vars() + 1) * 2);
                let gate = &mut owner.gates[index];
                gate.operands[2] = bad_literal;
                gate.clauses = GateRecipe::clauses(gate.kind, gate.output, &gate.operands).unwrap();
            }
            2 => {
                let bad_index = owner.gates.len() + 1;
                owner.fixed.insert(key, bad_index);
                owner.recipes.get_mut(&key).unwrap().fixed_gate = Some(bad_index);
            }
            3 => {
                let other = *owner.fixed.values().find(|&&other| other != index).unwrap();
                owner.fixed.insert(key, other);
            }
            4 => {
                owner.fixed.remove(&key);
            }
            _ => {
                let gate = &mut owner.gates[index];
                if corruption == 5 {
                    gate.operands[2] = NO_LIT;
                } else {
                    gate.output = NO_LIT;
                }
                gate.clauses = GateRecipe::clauses(gate.kind, gate.output, &gate.operands).unwrap();
            }
        }
        let rejection = RetainedPreparationError::Rejected(ReuseRejection::InvalidRoot);
        assert_eq!(
            validate_retained_projections(&snapshot, &control, &owner),
            Err(rejection)
        );
        RETAINED_ATTEMPTS.with(|a| a.set(0));
        let result = solve_retained_with_fallback(
            &snapshot,
            &control,
            &mut EngineStats::default(),
            Some(owner),
        );
        assert_eq!(result.preparation_error, Some(rejection));
        RETAINED_ATTEMPTS.with(|a| assert_eq!(a.get(), 2));
        let EngineAnswer::Sat(candidate) = result.answer else {
            panic!("fixed gate cold recovery failed");
        };
        assert!(result.tentative_owner.is_some());
        retained_driver_model(&snapshot, candidate);
        retained_driver_model(&snapshot, old.unwrap());
    }
}
