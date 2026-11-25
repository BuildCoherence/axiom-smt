use super::*;
use crate::engine::encode::retained_continuation::{
    continue_checked, symmetry_prepared_for_test, ContinuationRefusal, PopFailure, RetiredEngine,
};
use crate::engine::retained::{DisposalProbe, RetainedAbort};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

fn is_unsat<F>(answer: EngineAnswer<F>, snapshot: &QuerySnapshot) -> bool {
    match answer {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(snapshot, candidate);
            false
        }
        EngineAnswer::Unsat(artifacts) => {
            artifacts.validate_for(snapshot).unwrap();
            true
        }
        other => panic!("unexpected answer: {}", answer_kind(&other)),
    }
}

fn answer_kind<F>(answer: &EngineAnswer<F>) -> &'static str {
    match answer {
        EngineAnswer::Sat(_) => "SAT",
        EngineAnswer::Unsat(_) => "UNSAT",
        EngineAnswer::Stopped(_) => "stopped",
        _ => "internal error",
    }
}

fn cold_equal(snapshot: &QuerySnapshot, control: &CheckControl) -> bool {
    let checked = is_unsat(
        solve_checked(snapshot, control, &mut EngineStats::default()).0,
        snapshot,
    );
    let fresh = is_unsat(
        solve(snapshot, control, &mut EngineStats::default()),
        snapshot,
    );
    assert_eq!(checked, fresh);
    checked
}

const HELD_ORBIT_UNSAT_SCRIPT: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const x U)",
    "(assert (distinct a b))(assert (or (= x a) (= x b)))",
    "(push 1)(assert (not (= x a)))(assert (not (= x b)))(check-sat)",
);

fn orbit_count(owner: &RetainedEngine<RetainedCheckingCertificate<'_>>) -> usize {
    owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .filter(|recipe| matches!(recipe, structural_capture::IntroductionRecipe::Orbit(_)))
        .count()
}

fn sat_first_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut certificate = CheckingCertificate::<NoLrat, RetainedTables>::with_level(
        snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(control);
    let mut solver = sat::Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|_| panic!("first encoder refused"));
    encoder.encode(control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    assert_eq!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Sat
    );
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            (
                key,
                EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    owner
}

fn checked_current<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'_>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> RetiredEngine<'a, NoLrat> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    continue_checked(owner, sink, snapshot, control)
        .unwrap_or_else(|_| panic!("current replay refused"))
}

#[test]
fn deferred_three_repeats_appends_and_assumptions_preserve_pop() {
    for tail in [
        "(check-sat)",
        "(assert q)(check-sat)",
        "(check-sat-assuming (q (not q)))",
    ] {
        let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
        let dag = Dag::build(&first, &control).unwrap();
        let deferred =
            defer_checked_unsat(post_unsat_owner(&first, &control, &dag), &first, &control)
                .unwrap();
        let before = deferred.owner().solver.preview_readback_for_test();
        for _ in 0..3 {
            let (next, next_control) = append_prepared(&mut session, tail);
            assert_eq!(
                deferred.preview(&next, &next_control),
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
                ))
            );
            assert!(cold_equal(&next, &next_control));
            assert_eq!(deferred.owner().solver.preview_readback_for_test(), before);
        }
        let (next, next_control) =
            append_prepared(&mut session, "(pop 1)(push 1)(assert q)(check-sat)");
        let completed = deferred
            .complete_scope_change(&next, &next_control, &mut EngineStats::default())
            .unwrap_or_else(|_| panic!("pop after three cold answers refused"));
        assert!(!is_unsat(completed.answer, &next));
        assert!(!cold_equal(&next, &next_control));
    }
}

#[test]
fn deferred_new_control_ignores_a_stopped_original_control() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let deferred =
        defer_checked_unsat(post_unsat_owner(&first, &control, &dag), &first, &control).unwrap();
    control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    let (same, current_control) = append_prepared(&mut session, "(check-sat)");
    assert_eq!(
        deferred.preview(&same, &current_control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
        ))
    );
    let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed = deferred
        .complete_scope_change(&next, &current_control, &mut EngineStats::default())
        .unwrap_or_else(|_| panic!("healthy current control refused"));
    assert!(!is_unsat(completed.answer, &next));
    crate::check_control::finish_disposal();
}

fn deferred_ending(ending: u8) {
    let token = crate::query::CancellationToken::new();
    let (mut session, first, _) = prepared_script(POST_UNSAT_SCRIPT);
    let control = CheckControl::new(&crate::query::CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let drops = Arc::new(AtomicUsize::new(0));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    let events = Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "capture"));
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    assert_eq!(drops.load(Ordering::SeqCst), 0);
    match ending {
        0 | 1 => {
            let tail = if ending == 0 {
                "(pop 1)(check-sat)"
            } else {
                "(pop 1)(push 1)(assert q)(check-sat)"
            };
            let (next, next_control) = append_prepared(&mut session, tail);
            let completed = deferred
                .complete_scope_change(&next, &next_control, &mut EngineStats::default())
                .unwrap_or_else(|_| panic!("scope change refused"));
            assert_eq!(drops.load(Ordering::SeqCst), 0);
            assert!(!is_unsat(completed.answer, &next));
            drop(completed.retired);
        }
        2 => drop(deferred),
        3 | 4 => {
            let reason = if ending == 3 {
                token.cancel();
                control.poll().unwrap_err()
            } else {
                control
                    .exhaust(crate::check_control::ResourceKind::Steps)
                    .unwrap_err()
            };
            let (next, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
            assert!(
                matches!(deferred.complete_scope_change(&next, &control, &mut EngineStats::default()),
                Err(PopFailure::Continuation(ContinuationRefusal::Consumed(RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(actual)))))) if actual == reason)
            );
        }
        5 => {
            let (next, next_control) = append_prepared(&mut session, "(check-sat)");
            assert!(matches!(
                deferred.complete_scope_change(&next, &next_control, &mut EngineStats::default()),
                Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
                    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                        RetainedAbort::FailedOwner
                    ))
                )))
            ));
        }
        6 => {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                let _held = deferred;
                panic!("caller unwind");
            }));
            assert!(result.is_err());
        }
        7 => {
            token.cancel();
            drop(deferred);
        }
        8 => {
            use crate::engine::encode::retained_continuation::{Fault, FAULT, OBSERVATION};
            let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
            reset_observation();
            FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AttachMismatch));
            let result = deferred.complete_scope_change(
                &next,
                &current_control,
                &mut EngineStats::default(),
            );
            FAULT.with(|fault| *fault.borrow_mut() = None);
            OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
            assert!(matches!(
                result,
                Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
                    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                        RetainedAbort::FailedOwner
                    ))
                )))
            ));
        }
        _ => unreachable!(),
    }
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    let events = events.lock().unwrap();
    for label in ["encoding", "capture"] {
        assert_eq!(
            events.iter().filter(|event| event.label == label).count(),
            1
        );
    }
    assert_eq!(events.len(), 2);
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
}

#[test]
fn deferred_pop_disposes_once() {
    deferred_ending(0);
}
#[test]
fn deferred_replacement_disposes_once() {
    deferred_ending(1);
}
#[test]
fn deferred_unused_drop_disposes_once() {
    deferred_ending(2);
}
#[test]
fn deferred_cancellation_disposes_once() {
    deferred_ending(3);
}
#[test]
fn deferred_resource_limit_disposes_once() {
    deferred_ending(4);
}
#[test]
fn deferred_live_scope_consuming_attempt_disposes_once() {
    deferred_ending(5);
}
#[test]
fn deferred_caller_unwind_disposes_once() {
    deferred_ending(6);
}
#[test]
fn deferred_cancelled_unused_drop_disposes_once() {
    deferred_ending(7);
}

#[test]
fn deferred_attachment_failure_disposes_once() {
    deferred_ending(8);
}

#[test]
fn deferred_preview_refuses_foreign_stopped_and_pushed_queries() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let deferred =
        defer_checked_unsat(post_unsat_owner(&first, &control, &dag), &first, &control).unwrap();
    let before = deferred.owner().solver.preview_readback_for_test();
    let (_, foreign, foreign_control) = prepared_script(POST_UNSAT_SCRIPT);
    assert_eq!(
        deferred.preview(&foreign, &foreign_control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction)
        ))
    );
    let stopped = CheckControl::new(&crate::query::CheckLimits::default());
    let reason = stopped
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    assert_eq!(
        deferred.preview(&first, &stopped),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
        ))
    );
    let (pushed, pushed_control) = append_prepared(&mut session, "(push 1)(assert q)(check-sat)");
    assert_eq!(
        deferred.preview(&pushed, &pushed_control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
        ))
    );
    assert_eq!(deferred.owner().solver.preview_readback_for_test(), before);
}

#[test]
fn deferred_pop_census_and_answer_exclude_expired_evidence() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert (or q r))(push 1)(assert (or (not p) q))(assert (not q))(assert false)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let failed_ids: Vec<_> = first
        .assertions()
        .iter()
        .skip(2)
        .map(|assertion| assertion.id)
        .collect();
    let selector_reason = owner.solver.retired_selector_root_for_test(Var(1)).3;
    let failed_source = owner
        .solver
        .certificate
        .structural_capture
        .search_terminal()
        .unwrap()
        .source();
    let consumers = owner.solver.consumers_for_test();
    let roots: Vec<_> = consumers.iter().map(|consumer| consumer.artifact).collect();
    let expired: Vec<_> = roots
        .iter()
        .copied()
        .filter(|&id| {
            !id.is_local()
                && owner
                    .solver
                    .artifact_metadata(id)
                    .unwrap()
                    .provenance()
                    .as_slice()
                    .iter()
                    .any(|id| failed_ids.contains(id))
        })
        .collect();
    assert!(!expired.is_empty());
    let through: Vec<_> = roots
        .iter()
        .copied()
        .filter(|&id| {
            id != selector_reason
                && owner
                    .solver
                    .ancestry_for_test(id)
                    .contains(&selector_reason)
        })
        .collect();
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    let (next, next_control) = append_prepared(&mut session, "(pop 1)(assert (not q))(check-sat)");
    let completed = deferred
        .complete_scope_change(&next, &next_control, &mut EngineStats::default())
        .unwrap_or_else(|_| panic!("evidence census pop refused"));
    let solver = &completed.retired.owner().solver;
    let consumers = solver.consumers_for_test();
    let roots: Vec<_> = consumers.iter().map(|consumer| consumer.artifact).collect();
    for artifact in roots
        .iter()
        .chain(completed.export.answer_roots.iter().map(|(id, _)| id))
        .chain(
            completed
                .export
                .reconstruction_roots
                .iter()
                .map(|(id, _)| id),
        )
    {
        if artifact.is_local() {
            continue;
        }
        let metadata = solver.artifact_metadata(*artifact).unwrap();
        metadata.validate_for(&next).unwrap();
        assert!(!metadata
            .provenance()
            .as_slice()
            .iter()
            .any(|id| failed_ids.contains(id)));
        assert!(!solver
            .ancestry_for_test(*artifact)
            .contains(&selector_reason));
        assert_ne!(*artifact, failed_source);
        assert!(!solver.ancestry_for_test(*artifact).contains(&failed_source));
    }
    for id in expired.iter().chain(&through) {
        assert!(
            solver.artifact_metadata(*id).is_err(),
            "expired artifact {id:?} remains readable"
        );
    }
    let (_, level, unit, reason) = solver.retired_selector_root_for_test(Var(1));
    assert_eq!((level, unit, reason), (0, true, ArtifactId::LOCAL));
    let live_ids: Vec<_> = next
        .assertions()
        .iter()
        .map(|assertion| assertion.id)
        .collect();
    let supports: Vec<_> = completed
        .export
        .answer_roots
        .iter()
        .flat_map(|(id, _)| {
            solver
                .artifact_metadata(*id)
                .unwrap()
                .provenance()
                .as_slice()
                .to_vec()
        })
        .collect();
    assert!(live_ids.iter().all(|id| supports.contains(id)));
    eprintln!("expired={} through_before={} through_after=0 consumer_counts={:?} live_assertions={live_ids:?} answer_support={supports:?}", expired.len(), through.len(), consumers.len());
    assert!(!is_unsat(completed.answer, &next));
    assert!(!cold_equal(&next, &next_control));
}

#[test]
fn deferred_randomized_command_sequences_match_fresh() {
    let mut random = 0xd4a7_42f1_9c25_008du64;
    let mut draw = |limit: u64| {
        random ^= random << 13;
        random ^= random >> 7;
        random ^= random << 17;
        random % limit
    };
    let mut refusals = 0;
    let mut checks = 0;
    for sequence in 0..256 {
        let depth = 1 + draw(4);
        let mut script = String::from("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert (or q r))");
        for _ in 0..depth {
            script.push_str("(push 1)(assert (or p q))");
        }
        script.push_str("(assert false)(check-sat)");
        let (mut session, first, control) = prepared_script(&script);
        assert!(cold_equal(&first, &control));
        checks += 1;
        let dag = Dag::build(&first, &control).unwrap();
        let deferred =
            defer_checked_unsat(post_unsat_owner(&first, &control, &dag), &first, &control)
                .unwrap();
        let repeats = 1 + draw(5);
        for _ in 0..repeats {
            let tail = match draw(3) {
                0 => "(check-sat)",
                1 => "(assert (or q r))(check-sat)",
                _ => "(check-sat-assuming (p))",
            };
            let (next, next_control) = append_prepared(&mut session, tail);
            assert_eq!(
                deferred.preview(&next, &next_control),
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
                )),
                "sequence {sequence} tail {tail}"
            );
            refusals += 1;
            assert!(cold_equal(&next, &next_control));
            checks += 1;
        }
        let pop = 1 + draw(depth);
        let mut tail = format!("(pop {pop})");
        if draw(2) == 1 {
            tail.push_str("(push 1)(assert (not q))");
        }
        tail.push_str("(check-sat)");
        let (next, next_control) = append_prepared(&mut session, &tail);
        let completed = deferred
            .complete_scope_change(&next, &next_control, &mut EngineStats::default())
            .unwrap_or_else(|_| {
                panic!("sequence {sequence} scope change refused: {script} {tail}")
            });
        assert_eq!(
            is_unsat(completed.answer, &next),
            cold_equal(&next, &next_control),
            "sequence {sequence}"
        );
        checks += 1;
    }
    eprintln!(
        "randomized sequences=256 checks={checks} mismatches=0 refusals InvalidSelector={refusals}"
    );
}

#[test]
fn deferred_final_publication_stop_keeps_its_typed_reason() {
    let polls = Arc::new(AtomicUsize::new(0));
    let cutoff = Arc::new(AtomicUsize::new(usize::MAX));
    let clock_polls = polls.clone();
    let clock_cutoff = cutoff.clone();
    let control = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            let n = clock_polls.fetch_add(1, Ordering::SeqCst) + 1;
            if n >= clock_cutoff.load(Ordering::SeqCst) {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    let (_, first, _) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    polls.store(0, Ordering::SeqCst);
    let held = defer_checked_unsat(owner, &first, &control).unwrap();
    let final_poll = polls.load(Ordering::SeqCst);
    let final_steps = held.owner().solver.certificate.checker.emitted_step_count();
    drop(held);

    let polls = Arc::new(AtomicUsize::new(0));
    let armed = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let clock_polls = polls.clone();
    let clock_armed = armed.clone();
    let control = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            let n = clock_polls.fetch_add(1, Ordering::SeqCst) + 1;
            if clock_armed.load(Ordering::SeqCst) && n >= final_poll {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    let (_, first, _) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let events = Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "first"));
    polls.store(0, Ordering::SeqCst);
    armed.store(true, Ordering::SeqCst);
    let result = defer_checked_unsat(owner, &first, &control);
    crate::check_control::finish_disposal();
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 1);
    assert_eq!(
        events[0].steps, final_steps as usize,
        "the final certificate step was accepted before the stop"
    );
    eprintln!(
        "final_publication stop_poll={final_poll} accepted_steps={final_steps} result={:?}",
        result.as_ref().err()
    );
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ))
    ));
}

#[test]
fn deferred_rejected_final_preserves_certificate_failure() {
    let (_, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    owner.solver.certificate.fault = CertificateFault::FinalConflict;
    assert!(matches!(defer_checked_unsat(owner, &first, &control),
        Err(RetainedTransportError::Certificate(error)) if error == TransientCertificateFailure::rejected(
            crate::certify::CertificateError::FinalConflictExpected)));
}

#[test]
fn deferred_missing_original_roots_preserves_missing_payload() {
    let (_, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    owner.solver.certificate.roots.clear();
    assert!(matches!(defer_checked_unsat(owner, &first, &control),
        Err(RetainedTransportError::Certificate(error)) if error == TransientCertificateFailure::MISSING_PAYLOAD));
}

#[test]
fn deferred_initial_user_assumptions_are_checked_before_scope_retirement() {
    for script in [
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(check-sat-assuming ((not p)))",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat-assuming ((not p) (not q)))",
    ] {
        let (mut session, first, control) = prepared_script(script);
        assert!(cold_equal(&first, &control));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = post_unsat_owner(&first, &control, &dag);
        let failed_source = owner.solver.certificate.structural_capture.search_terminal().unwrap().source();
        let held = defer_checked_unsat(owner, &first, &control).unwrap();
        let (same, current_control) = append_prepared(&mut session, "(check-sat)");
        assert_eq!(held.preview(&same, &current_control), Err(RetainedTransportError::Preparation(RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction))));
        assert!(!cold_equal(&same, &current_control));
        let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
        assert_eq!(held.preview(&next, &current_control), Ok(()));
        let completed = held.complete_scope_change(&next, &current_control, &mut EngineStats::default())
            .unwrap_or_else(|_| panic!("user assumption pop refused"));
        let solver = &completed.retired.owner().solver;
        for consumer in solver.consumers_for_test() {
            if consumer.artifact.is_local() { continue; }
            solver.artifact_metadata(consumer.artifact).unwrap().validate_for(&next).unwrap();
            assert_ne!(consumer.artifact, failed_source);
            assert!(!solver.ancestry_for_test(consumer.artifact).contains(&failed_source));
        }
        assert!(!is_unsat(completed.answer, &next));
        assert!(!cold_equal(&next, &current_control));
    }
}

#[test]
fn deferred_preview_accepts_only_the_retired_scope() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let held =
        defer_checked_unsat(post_unsat_owner(&first, &control, &dag), &first, &control).unwrap();
    assert!(held.preview(&first, &control).is_err());
    let (next, current_control) =
        append_prepared(&mut session, "(pop 1)(push 1)(assert q)(check-sat)");
    assert_eq!(held.preview(&next, &current_control), Ok(()));
    let completed = held
        .complete_scope_change(&next, &current_control, &mut EngineStats::default())
        .unwrap_or_else(|_| panic!("previewed replacement refused"));
    assert!(!is_unsat(completed.answer, &next));
}

#[test]
fn deferred_capture_failure_preserves_the_owned_first_answer_and_cold_next_check() {
    use crate::engine::encode::retained_continuation::{Fault, FAULT, OBSERVATION};
    let script = "(set-logic QF_UF)(declare-fun im.p1_ctl_2 () Bool)(declare-fun im.reset () Bool)(declare-fun z$78 () Bool)(assert (= z$78 (ite im.reset false im.p1_ctl_2)))(push 1)(assert false)(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let (first_answer, evidence) = solve_checked(&first, &control, &mut EngineStats::default());
    assert_eq!(evidence, Some(UnsatEvidenceLevel::Lemma));
    let EngineAnswer::Unsat(first_ledger) = first_answer else {
        panic!("first answer must be checked UNSAT")
    };
    first_ledger.validate_for(&first).unwrap();
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let drops = Arc::new(AtomicUsize::new(0));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    owner.solver.certificate.fault = CertificateFault::FinalConflict;
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::NormalizationAdmission(1)));
    let result = defer_checked_unsat(owner, &first, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::InvalidRecipe
            ))
        ))
    ));
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    first_ledger.validate_for(&first).unwrap();
    let (next, current_control) =
        append_prepared(&mut session, "(pop 1)(assert im.reset)(check-sat)");
    assert!(!cold_equal(&next, &current_control));
}

#[test]
fn deferred_reusable_preparation_failure_keeps_payloads_until_caller_drop() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let drops = Arc::new(AtomicUsize::new(0));
    let events = Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "capture"));
    let mut deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    deferred
        .owner_mut()
        .solver
        .certificate
        .structural_capture
        .set_capture_binding_for_test(CheckBinding::for_snapshot(&next).unwrap());
    let before = deferred.owner().solver.preview_readback_for_test();
    reset_observation();
    let result =
        deferred.complete_scope_change(&next, &current_control, &mut EngineStats::default());
    assert_eq!(drops.load(Ordering::SeqCst), 0);
    assert!(events.lock().unwrap().is_empty());
    let (owner, mut sink) = match result {
        Err(PopFailure::Continuation(ContinuationRefusal::Reusable {
            owner,
            sink,
            reason: ReplayIncompatibility::AlienRecipe,
        })) => (owner, sink),
        _ => panic!("capture binding mismatch did not return reusable payloads"),
    };
    assert_eq!(owner.solver.preview_readback_for_test(), before);
    assert!(!owner.solver.certificate.failed.get());
    assert!(!sink.failed.get());
    assert!(sink.compatibility_sink_unused());
    assert_eq!(sink.checker.emitted_step_count(), 0);
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "fresh capture"));
    drop(owner);
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    assert_eq!(events.lock().unwrap().len(), 2);
    drop(sink);
    crate::check_control::finish_disposal();
    let events = events.lock().unwrap();
    for label in ["encoding", "capture", "fresh capture"] {
        assert_eq!(
            events.iter().filter(|event| event.label == label).count(),
            1
        );
    }
    assert_eq!(events.len(), 3);
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    assert!(!cold_equal(&next, &current_control));
}

#[test]
fn deferred_native_first_ledger_survives_scope_completion_and_failure() {
    use crate::engine::encode::retained_continuation::{Fault, FAULT, OBSERVATION};
    for fail in [false, true] {
        let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = post_unsat_owner(&first, &control, &dag);
        let mut deferred = defer_checked_unsat(owner, &first, &control).unwrap();
        assert_eq!(
            deferred
                .owner()
                .solver
                .certificate
                .checker
                .certified_level(),
            Some(UnsatEvidenceLevel::Lemma)
        );
        let source = deferred
            .owner()
            .solver
            .certificate
            .structural_capture
            .search_terminal()
            .unwrap()
            .source();
        let metadata = deferred.owner().solver.artifact_metadata(source).unwrap();
        let exported = deferred
            .owner_mut()
            .solver
            .export_checked_artifacts_controlled(&first, [source], &control)
            .unwrap();
        let answer_id = exported.ids.answer_id(source).unwrap();
        assert_eq!(exported.ledger.try_get(answer_id).unwrap(), &metadata);
        exported.ledger.validate_for(&first).unwrap();
        assert!(metadata
            .provenance()
            .as_slice()
            .contains(&first.assertions().last().unwrap().id));
        let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
        assert!(exported.ledger.validate_for(&next).is_err());
        reset_observation();
        if fail {
            FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AttachMismatch));
        }
        let completed =
            deferred.complete_scope_change(&next, &current_control, &mut EngineStats::default());
        FAULT.with(|fault| *fault.borrow_mut() = None);
        if fail {
            OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
            assert!(matches!(
                completed,
                Err(PopFailure::Continuation(ContinuationRefusal::Consumed(_)))
            ));
        } else {
            let completed = completed.unwrap_or_else(|_| panic!("native ledger pop refused"));
            assert!(!is_unsat(completed.answer, &next));
            assert!(completed
                .retired
                .owner()
                .solver
                .artifact_metadata(source)
                .is_err());
            drop(completed.retired);
        }
        crate::check_control::finish_disposal();
        exported.ledger.validate_for(&first).unwrap();
        assert_eq!(exported.ledger.try_get(answer_id).unwrap(), &metadata);
        assert!(!cold_equal(&next, &current_control));
    }
}

#[test]
fn deferred_entry_cancellation_disposes_once_and_keeps_its_reason() {
    let token = crate::query::CancellationToken::new();
    let (mut session, first, _) = prepared_script(POST_UNSAT_SCRIPT);
    let control = CheckControl::new(&crate::query::CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let drops = Arc::new(AtomicUsize::new(0));
    let events = Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.disposal_probe = Some(DisposalProbe(drops.clone()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "capture"));
    token.cancel();
    let reason = control.poll().unwrap_err();
    assert_eq!(reason, crate::check_control::StopReason::Cancelled);
    assert!(matches!(defer_checked_unsat(owner, &first, &control),
        Err(RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Stopped(actual)))) if actual == reason));
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    assert_eq!(events.lock().unwrap().len(), 2);
    for label in ["encoding", "capture"] {
        assert_eq!(
            events
                .lock()
                .unwrap()
                .iter()
                .filter(|event| event.label == label)
                .count(),
            1
        );
    }
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(Ordering::SeqCst), 1);
    let (next, current_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(!cold_equal(&next, &current_control));
}

#[test]
fn held_symmetric_unsat_scope_pop_reuses_the_engine_and_prepares_the_new_orbit() {
    let (mut session, first, control) = prepared_script(HELD_ORBIT_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let held = defer_checked_unsat(owner, &first, &control).unwrap();
    assert_eq!(orbit_count(held.owner()), 0);
    assert!(!held.symmetry_prepared());
    assert_eq!(
        held.symmetry_prepared(),
        symmetry_prepared_for_test(held.owner())
    );
    let (next, next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut stats = EngineStats::default();
    let completed = held
        .complete_scope_change(&next, &next_control, &mut stats)
        .unwrap_or_else(|_| panic!("pop after held symmetric scope refused"));
    assert!(stats.symmetry_clauses >= 1);
    assert_eq!(orbit_count(completed.retired.owner()), 1);
    assert!(!is_unsat(completed.answer, &next));
    assert!(!cold_equal(&next, &next_control));
}

#[test]
fn held_unsymmetric_unsat_scope_pop_reuses_the_engine_without_an_orbit() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let held = defer_checked_unsat(owner, &first, &control).unwrap();
    assert_eq!(orbit_count(held.owner()), 0);
    assert!(!held.symmetry_prepared());
    assert_eq!(
        held.symmetry_prepared(),
        symmetry_prepared_for_test(held.owner())
    );
    let (next, next_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed = held
        .complete_scope_change(&next, &next_control, &mut EngineStats::default())
        .unwrap_or_else(|_| panic!("pop after held asymmetric scope refused"));
    assert_eq!(orbit_count(completed.retired.owner()), 0);
    assert!(!is_unsat(completed.answer, &next));
    assert!(!cold_equal(&next, &next_control));
}

#[test]
fn held_and_retired_flags_follow_their_captures() {
    // The helper's two callers agree: each stored flag equals the helper's value
    // on the capture its engine carries, on one capture with an orbit and one
    // without.
    let (_session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let held = defer_checked_unsat(owner, &first, &control).unwrap();
    assert_eq!(orbit_count(held.owner()), 0);
    assert!(!held.symmetry_prepared());
    assert_eq!(
        held.symmetry_prepared(),
        symmetry_prepared_for_test(held.owner())
    );

    let (_session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = sat_first_owner(&first, &control, &dag);
    assert_eq!(orbit_count(&owner), 0);
    assert!(!symmetry_prepared_for_test(&owner));
    let retired = checked_current(owner, &first, &control);
    assert_eq!(orbit_count(retired.owner()), 0);
    assert!(!retired.symmetry_prepared());
    assert_eq!(
        retired.symmetry_prepared(),
        symmetry_prepared_for_test(retired.owner())
    );

    let (_session, first, control) = prepared_script(concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-const a U)(declare-const b U)(declare-const x U)",
        "(assert (distinct a b))(assert (or (= x a) (= x b)))",
        "(check-sat)",
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = sat_first_owner(&first, &control, &dag);
    assert_eq!(orbit_count(&owner), 1);
    assert!(symmetry_prepared_for_test(&owner));
    let retired = checked_current(owner, &first, &control);
    assert_eq!(orbit_count(retired.owner()), 0);
    assert!(!retired.symmetry_prepared());
    assert_eq!(
        retired.symmetry_prepared(),
        symmetry_prepared_for_test(retired.owner())
    );
}
