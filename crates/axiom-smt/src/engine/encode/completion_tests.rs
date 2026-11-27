use super::super::super::super::retained_continuation::{complete_repeat, SearchDeficit};
use super::*;
use crate::engine::sat::retained::CheckedOccurrenceSource;

include!("induction_tests.rs");
include!("memo_sequence_tests.rs");

#[test]
fn inspection_pass_matches_fresh_on_completed_repeat_append_and_recaptured_pop() {
    let comparison = crate::engine::artifact::inspection_differential::Guard::start();
    checked_completion_repeat_answers_and_removes_only_completed_deficit();
    OBSERVATION.with(|state| assert_eq!(state.borrow().readiness_copies, 0));
    checked_completion_append_then_pop_replays_and_finishes_a_third_search();
    OBSERVATION.with(|state| assert_eq!(state.borrow().readiness_copies, 0));
    checked_completion_reasoned_normalizations_and_recap_of_second_delta_finish_third_search();
    OBSERVATION.with(|state| assert_eq!(state.borrow().readiness_copies, 0));
    let counts = comparison.counts();
    assert!(counts.passes >= 20);
    assert!(counts.roots > 100);
}

#[test]
fn checked_completion_repeat_answers_and_removes_only_completed_deficit() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    assert!(owner.solver.stats().conflicts > 0);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("populated repeat retires"),
    };
    assert!(retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let completed =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(!completed
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed SAT")
    };
    retained_driver_model(&second, candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh SAT")
    };
    retained_driver_model(&second, candidate);
}

use crate::engine::encode::retained_continuation::{
    complete_append, complete_pop, CompletionFailure, Fault, RepeatFailure, FAULT,
};

#[test]
fn checked_completion_original_root_requires_scope_with_correct_provenance() {
    completion_refusal(false, 33, |error| {
        matches!(
            error,
            RepeatFailure::Completion(CompletionFailure::AnswerRoots)
        )
    });
}

#[test]
fn checked_completion_original_root_requires_provenance_with_correct_scope() {
    completion_refusal(false, 34, |error| {
        matches!(
            error,
            RepeatFailure::Completion(CompletionFailure::AnswerRoots)
        )
    });
}

#[test]
fn checked_completion_root_metadata_is_rebound_at_seal_and_finish() {
    for case in [35, 36] {
        completion_refusal(false, case, |error| {
            matches!(
                error,
                RepeatFailure::Completion(CompletionFailure::AnswerRoots)
            )
        });
    }
}

#[test]
fn checked_completion_finish_requires_export_issuer_with_matching_ledger() {
    completion_refusal(false, 37, |error| {
        matches!(error, RepeatFailure::Completion(CompletionFailure::Issuer))
    });
}

#[test]
fn checked_completion_finish_requires_ledger_issuer_with_matching_export() {
    completion_refusal(false, 38, |error| {
        matches!(error, RepeatFailure::Completion(CompletionFailure::Issuer))
    });
}

fn completion_refusal(unsat: bool, case: u8, expected: impl FnOnce(&RepeatFailure) -> bool) {
    let script = if unsat {
        diag15_script(3).replace(
            "(check-sat)",
            "(declare-const a U)(declare-const b U)(declare-fun f (U) U)(check-sat)",
        )
    } else {
        COMBINED_FIRST.to_owned()
    };
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = if unsat {
        checked_append_owner(&first, &control, &dag)
    } else {
        combined_checked_owner(&first, &control, &dag)
    };
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "completion"));
    let suffix = if unsat {
        "(assert true)(assert true)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)"
    } else {
        "(assert true)(assert true)(check-sat)"
    };
    let (second, _) = append_prepared(&mut session, suffix);
    assert_eq!(
        second
            .assertions()
            .iter()
            .filter(|a| matches!(
                second.term(a.term).unwrap().operator,
                Operator::BoolConst(true)
            ))
            .count(),
        2
    );
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("completion fixture retires"),
    };
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::Completion(case)));
    let result = complete_append(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|fault| *fault.borrow_mut() = None);
    match result {
        Err(error) => assert!(
            expected(&error),
            "case={case}, unsat={unsat}, error={error:?}"
        ),
        Ok(_) => panic!("completion omission returned an answer and owner"),
    }
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        if (20..=25).contains(&case) || case == 28 || (32..=35).contains(&case) {
            assert!(
                !state.completion_sealed,
                "invalid export cannot mint a completion seal"
            );
        }
        if (36..=38).contains(&case) {
            assert!(state.completion_sealed, "finish fault follows a real seal");
        }
        assert_eq!(
            state.search_result,
            Some(if unsat { "UNSAT" } else { "SAT" })
        );
    });
    crate::check_control::finish_disposal();
    assert_eq!(
        disposals.lock().unwrap().len(),
        1,
        "consumed once; no retry owner"
    );
}

#[test]
fn checked_completion_valid_default_term_retarget_cannot_reuse_another_binding() {
    completion_refusal(false, 32, |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        )
    });
}

#[test]
fn checked_retirement_conflict_cannot_return_before_current_completion() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(
        disposals.clone(),
        "retirement conflict",
    ));
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let events = sat::observe::Observation::start();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::RetirementConflict));
    let result = continue_checked(owner, fresh(&second, &control), &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    let Err(ContinuationRefusal::Consumed(error)) = result else {
        panic!("retirement conflict returned an owner");
    };
    eprintln!("retirement conflict refusal={error:?}");
    assert!(matches!(
        error,
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    ));
    let observed = events.take();
    OBSERVATION.with(|state| {
        let state = state.borrow();
        let (query, failed) = state.forced_retirement_conflict.unwrap();
        assert!(failed);
        assert!(state.fault_hit);
        assert!(!state.completion_sealed);
        assert!(state.search_result.is_none());
        assert!(observed.iter().any(|event| matches!(event,
            sat::observe::Event::Normalized(source, output, raw, normalized)
            if *source == ArtifactId::LOCAL && *output == ArtifactId::LOCAL
                && *raw == [query.neg()] && normalized.is_empty()
        )));
    });
    crate::check_control::finish_disposal();
    assert_eq!(disposals.lock().unwrap().len(), 1);
}

#[test]
fn checked_completion_sat_and_unsat_require_actual_export_issuer_and_answer_roots() {
    for unsat in [false, true] {
        for (case, reason) in [
            (0, CompletionFailure::MissingSeal),
            (1, CompletionFailure::Issuer),
            (2, CompletionFailure::AnswerRoots),
        ] {
            completion_refusal(
                unsat,
                case,
                |error| matches!(error, RepeatFailure::Completion(actual) if *actual == reason),
            );
        }
    }
}

#[test]
fn checked_completion_sat_requires_all_reconstruction_roots() {
    completion_refusal(false, 3, |error| {
        matches!(
            error,
            RepeatFailure::Completion(CompletionFailure::ReconstructionRoots)
        )
    });
}

#[test]
fn checked_completion_rejects_unqueued_binary_long_reason_omissions_on_sat_and_unsat() {
    for unsat in [false, true] {
        for case in 4..=6 {
            completion_refusal(unsat, case, |error| {
                matches!(
                    error,
                    RepeatFailure::Readiness(
                        crate::engine::encode::retained_continuation::ReadinessFailure::Consumers
                    )
                )
            });
        }
    }
}

#[test]
fn checked_completion_rejects_zero_clause_and_duplicate_original_omissions() {
    for unsat in [false, true] {
        for case in 7..=8 {
            completion_refusal(unsat, case, |error| {
                matches!(
                    error,
                    RepeatFailure::Readiness(
                        crate::engine::encode::retained_continuation::ReadinessFailure::Originals
                    )
                )
            });
        }
    }
}

#[test]
fn checked_completion_rejects_stale_epoch_occurrence_selector_identity_and_checker_revision() {
    for case in [9, 13, 14, 15] {
        completion_refusal(false, case, |error| {
            matches!(
                error,
                RepeatFailure::Readiness(
                    crate::engine::encode::retained_continuation::ReadinessFailure::Epoch
                        | crate::engine::encode::retained_continuation::ReadinessFailure::Manifest
                        | crate::engine::encode::retained_continuation::ReadinessFailure::Consumers
                )
            )
        });
    }
}

#[test]
fn checked_completion_preserves_failure_and_stop_causes_without_retry() {
    completion_refusal(
        false,
        10,
        |error| matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(f)) if *f == TransientCertificateFailure::MISSING_PAYLOAD),
    );
    completion_refusal(false, 11, |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory)
                ))
            ))
        )
    });
    completion_refusal(
        false,
        16,
        |error| matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(f)) if *f == TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidDefinition)),
    );
    completion_refusal(false, 19, |error| {
        matches!(error,
            RepeatFailure::Execution(RetainedTransportError::Certificate(f))
                if *f == TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidDefinition)
        )
    });
    completion_refusal(false, 29, |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory)
                ))
            ))
        )
    });
}

#[test]
fn checked_completion_unsat_requires_current_terminal_until_attached_finish() {
    completion_refusal(true, 12, |error| {
        matches!(
            error,
            RepeatFailure::Completion(CompletionFailure::Terminal)
        )
    });
}

#[test]
fn checked_completion_last_stop_and_missing_model_projection_veto_attached_return() {
    completion_refusal(false, 17, |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory)
                ))
            ))
        )
    });
    completion_refusal(false, 18, |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::MissingReconstruction(_)
                ))
            ))
        )
    });
}

#[test]
fn checked_completion_appended_theory_unsat_finishes_attached_and_matches_fresh() {
    let script = diag15_script(3).replace(
        "(check-sat)",
        "(declare-const a U)(declare-const b U)(declare-fun f (U) U)(check-sat)",
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let before = owner.solver.stats().clone();
    let (second, _) = append_prepared(
        &mut session,
        "(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)",
    );
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("theory append retires"),
    };
    let result = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let after = result.retired.owner().solver.stats();
    assert!(
        after.conflicts > before.conflicts
            && after.theory_conflicts > before.theory_conflicts
            && after.learned_clauses > before.learned_clauses
    );
    assert!(!result.retired.deficits().iter().any(|(d, _)| matches!(
        d,
        SearchDeficit::CompletionEvidence
            | SearchDeficit::TerminalEvidence
            | SearchDeficit::ExportEvidence
    )));
    let EngineAnswer::Unsat(ledger) = result.answer else {
        panic!("completed UNSAT")
    };
    assert_eq!(ledger.identity(), result.export.issuer);
    assert_eq!(
        result
            .retired
            .owner()
            .solver
            .certificate
            .checker
            .certified_level(),
        Some(UnsatEvidenceLevel::Lemma)
    );
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
}

#[test]
fn checked_completion_appended_false_finishes_an_actual_insertion_terminal() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let before = owner.solver.stats().clone();
    let (second, _) = append_prepared(&mut session, "(assert false)(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("false append retires"),
    };
    reset_observation();
    let result = complete_append(retired, &second, &control, &mut EngineStats::default());
    let result = result.unwrap();
    assert!(matches!(result.answer, EngineAnswer::Unsat(_)));
    let after = result.retired.owner().solver.stats();
    assert_eq!(after.conflicts, before.conflicts);
    assert_eq!(after.decisions, before.decisions);
    assert_eq!(after.learned_clauses, before.learned_clauses);
    let roots = result.retired.owner().solver.root_sources_for_test();
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.search_result, Some("UNSAT"));
        assert!(state.completion_sealed);
        let event = state.insertion_terminal.as_ref().unwrap();
        assert!(event.issuer.matches_consuming_issuer(
            result
                .retired
                .owner()
                .solver
                .certificate
                .current_map
                .as_ref()
                .unwrap()
                .transaction()
        ));
        assert_eq!(event.raw.len(), 1);
        assert!(event.assumptions.contains(&!event.raw[0]));
        assert!(roots.iter().any(|(literal, source, raw)| {
            *literal == event.raw[0] && *source == event.source && *raw == event.raw
        }));
        assert!(result
            .export
            .answer_roots
            .iter()
            .any(|(source, _)| *source == event.source));
        eprintln!(
            "insertion terminal issuer={:?} source={:?} raw={:?} ordered assumptions={:?}",
            event.issuer, event.source, event.raw, event.assumptions
        );
    });
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
}

#[test]
fn checked_completion_insertion_terminal_requires_the_exact_unit_root_witness() {
    for case in 0..3 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(
            disposals.clone(),
            "insertion witness",
        ));
        let (second, _) = append_prepared(&mut session, "(assert false)(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(r) => r,
            Err(_) => panic!("false append retires"),
        };
        reset_observation();
        FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::InsertionTerminal(case)));
        let result = complete_append(retired, &second, &control, &mut EngineStats::default());
        FAULT.with(|fault| *fault.borrow_mut() = None);
        let Err(error) = result else {
            panic!("invalid witness completed");
        };
        eprintln!("insertion witness case={case}, refusal={error:?}");
        assert!(matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::InvalidPhysicalGuard
                ))
            ))
        ));
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert!(state.fault_hit);
            assert!(state.insertion_terminal.is_none());
            assert!(!state.completion_sealed);
        });
        crate::check_control::finish_disposal();
        assert_eq!(disposals.lock().unwrap().len(), 1);
    }
}

#[test]
fn checked_completion_insertion_terminal_refuses_a_matching_non_unit_root() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "non-unit root"));
    let (second, _) = append_prepared(&mut session, "(assert false)(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("false append retires"),
    };
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::InsertionTerminal(3)));
    let result = complete_append(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|fault| *fault.borrow_mut() = None);
    let Err(error) = result else {
        panic!("non-unit insertion witness completed");
    };
    eprintln!("non-unit insertion witness refusal={error:?}");
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert!(state.insertion_terminal.is_none());
        assert!(!state.completion_sealed);
    });
    assert!(matches!(
        error,
        RepeatFailure::Execution(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                crate::engine::artifact::ArtifactError::InvalidPhysicalGuard
            ))
        ))
    ));
    crate::check_control::finish_disposal();
    assert_eq!(disposals.lock().unwrap().len(), 1);
}

#[test]
fn checked_completion_append_then_pop_replays_and_finishes_a_third_search() {
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(push 1)(assert p)(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("append retires"),
    };
    let result = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("completed append SAT")
    };
    let model = retained_driver_model(&second, candidate);
    assert_eq!(
        model.value(second.assertions().last().unwrap().term),
        Some(model.boolean(true))
    );
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming ((not p)))");
    let decisions = result.retired.owner().solver.stats().decisions;
    let result = match complete_pop(
        result.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ) {
        Ok(r) => r,
        Err(_) => panic!("completed pop"),
    };
    assert!(result.retired.owner().solver.stats().decisions > decisions);
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("completed pop SAT")
    };
    let model = retained_driver_model(&third, candidate);
    assert_eq!(
        model.value(third.assumptions()[0].atom),
        Some(model.boolean(false))
    );
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh pop SAT")
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn checked_completion_native_root_terminal_is_typed_unsupported_until_reached() {
    current_terminal_tests::current_terminal_refusal(true, Fault::Terminal(9), |error| {
        matches!(error, RepeatFailure::UnsupportedRootTerminal)
    });
}

#[test]
fn checked_completion_independently_censuses_original_and_export_roots() {
    for (case, expected) in [
        (20, CompletionFailure::AnswerRoots),
        (21, CompletionFailure::AnswerRoots),
        (22, CompletionFailure::Issuer),
        (23, CompletionFailure::AnswerRoots),
        (24, CompletionFailure::ReconstructionRoots),
        (28, CompletionFailure::Issuer),
    ] {
        completion_refusal(
            false,
            case,
            |error| matches!(error, RepeatFailure::Completion(actual) if *actual == expected),
        );
    }
    completion_refusal(true, 25, |error| {
        matches!(
            error,
            RepeatFailure::Completion(CompletionFailure::Terminal)
        )
    });
}

#[test]
fn checked_completion_real_deletion_after_sealing_invalidates_completion() {
    completion_refusal(false, 26, |error| {
        matches!(
            error,
            RepeatFailure::Readiness(
                crate::engine::encode::retained_continuation::ReadinessFailure::Epoch
            )
        )
    });
}

#[test]
fn checked_completion_reauthenticated_current_census_after_real_deletion_finishes() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("repeat retires"),
    };
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::Completion(27)));
    let result = complete_repeat(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|fault| *fault.borrow_mut() = None);
    let result = result.unwrap();
    OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("completed SAT")
    };
    retained_driver_model(&second, candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_completion_search_deletes_a_linked_normalized_original_and_balances_its_store() {
    use crate::engine::encode::retained_continuation::{SEARCH_PHASES, SEARCH_PRIORITY};
    let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const x Bool)(declare-const y Bool)(declare-const z Bool)(declare-const escape Bool)(declare-const keep Bool)(assert (or escape {POP_GATE_ONE}))(assert (or keep {POP_GATE_TWO}))(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let one = dag.args(dag.assertions[0])[1];
    let one_literal = encoder.lit(one);
    let two = (0..dag.len() as u32).find(|&id| {
        let data = dag.node(id);
        matches!(data.operator, Operator::And) && dag.args(id).len() == 2 && first.term(dag.node(dag.args(id)[0]).term).is_some_and(|child| matches!(child.operator, Operator::Apply(d) if first.declaration(d).unwrap().name == "u"))
    }).expect("second contradictory gate");
    let two_term = TermRef::Original(dag.node(two).term);
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), false);
    }
    encoder
        .solver
        .set_phase(one_literal.var(), !one_literal.is_negated());
    encoder
        .solver
        .prioritize_decision_for_test(one_literal.var());
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    let before = encoder.solver.stats().clone();
    let truth = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    let (second, _) = append_prepared(&mut session, &format!("(assert (or keep (and (or {POP_GATE_ONE} (not {POP_GATE_TWO}) (and r s) (and x y)) z)))(check-sat)"));
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("probe retires"),
    };
    assert_eq!(before.conflicts, 1);
    retired
        .owner_mut()
        .solver
        .reduction_interval_for_test(before.conflicts + 1);
    let two_literal = retired
        .owner()
        .solver
        .certificate
        .current_literal(two_term)
        .expect("current gate binding");
    retired
        .owner_mut()
        .solver
        .set_phase(two_literal.var(), !two_literal.is_negated());
    SEARCH_PRIORITY.with(|terms| *terms.borrow_mut() = vec![two_term]);
    reset_observation();
    crate::engine::encode::retained_continuation::OBSERVE_NORMALIZATION_STORES
        .with(|observe| observe.set(true));
    let events = crate::engine::sat::observe::Observation::start();
    let reductions = crate::engine::sat::observe::ReductionProbe::start();
    let result = complete_append(retired, &second, &control, &mut EngineStats::default());
    SEARCH_PHASES.with(|phases| phases.borrow_mut().clear());
    SEARCH_PRIORITY.with(|terms| terms.borrow_mut().clear());
    crate::engine::encode::retained_continuation::OBSERVE_NORMALIZATION_STORES
        .with(|observe| observe.set(false));
    let learned = events
        .take()
        .into_iter()
        .filter(|event| matches!(event, crate::engine::sat::observe::Event::Learned(..)))
        .count();
    let deleted = reductions.take();
    let result = result.unwrap();
    eprintln!(
        "natural deletion second={:?} deleted={deleted:?}",
        result.retired.owner().solver.stats()
    );
    let graph = &result.retired.owner().solver.certificate.structural_capture;
    OBSERVATION.with(|state| {
        let state = state.borrow();
        let reached: Vec<_> = state.normalized_originals.iter().filter(|(_, artifact, raw, _)| deleted.iter().any(|row| row.lane == "root-satisfied" && row.artifact == *artifact && canonical_clause(&row.clause) == *raw)).collect();
        assert_eq!(reached.len(), 1, "one real Original linked before search is naturally deleted");
        let (reference, artifact, raw, record) = reached[0];
        assert!(graph.accepted_step(*record).is_some());
        assert!(!graph.has_transient_store(raw, *artifact));
        assert_eq!(learned, 1);
        assert_eq!(graph.live_store_events(), state.stores_before_search + learned - reached.len());
        eprintln!("normalized Original ref={reference} artifact={artifact:?} raw={raw:?} record={record} store events {} -> {} learned={learned}", state.stores_before_search, graph.live_store_events());
    });
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("completed SAT")
    };
    retained_driver_model(&second, candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_completion_folded_provider_needs_exact_checked_pair_and_truth() {
    for case in [30, 31] {
        let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe =
            Some(PayloadDropProbe::new(disposals.clone(), "folded-provider"));
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(r) => r,
            Err(_) => panic!("folded replay retires"),
        };
        reset_observation();
        FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::Completion(case)));
        let result = complete_repeat(retired, &second, &control, &mut EngineStats::default());
        FAULT.with(|fault| *fault.borrow_mut() = None);
        assert!(matches!(
            result,
            Err(RepeatFailure::Readiness(
                crate::engine::encode::retained_continuation::ReadinessFailure::Providers
            ))
        ));
        OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
        crate::check_control::finish_disposal();
        assert_eq!(disposals.lock().unwrap().len(), 1);
    }
}

fn completed_sat_repeat(script: &str, reduce: bool) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = if reduce {
        let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        encoder.solver.reduction_interval_for_test(100);
        let assumptions = encoder.solver.certificate.activation_prefix();
        assert!(matches!(
            encoder.solver.solve(&assumptions, &mut || false),
            SolveResult::Sat
        ));
        assert_eq!(
            (
                encoder.solver.stats().conflicts,
                encoder.solver.stats().reductions
            ),
            (401, 2)
        );
        let truth = encoder.true_lit;
        RetainedEngine::from_solver(encoder.engine.0.solver, truth)
    } else {
        checked_append_owner(&first, &control, &dag)
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(r) => r,
        Err(_) => panic!("repeat retires"),
    };
    let result = complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let (_, census, _) = result
        .retired
        .owner()
        .solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    assert!(census
        .iter()
        .any(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Reason { .. })));
    for (source, _, _) in &census {
        if matches!(source, CheckedOccurrenceSource::Reason { .. }) {
            assert!(!replay_approval::is_physical_store(*source));
        }
    }
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("completed SAT")
    };
    retained_driver_model(&second, candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_completion_reduced_and_original_searched_theory_repeat_models() {
    completed_sat_repeat(&diag15_script(3), false);
    completed_sat_repeat(include_str!("searched_theory_original.smt2"), true);
}

#[test]
fn checked_completion_folded_nonboolean_ite_proxy_and_flattened_parents_replay() {
    for script in [
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (ite true a c) b))(assert (= (ite true a c) a))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= (and p q) r))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and (or p q) (or p q)) r))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(assert (or (= a b c) p))(check-sat)",
    ] { completed_sat_repeat(script, false); }
}

#[test]
fn checked_completion_opposite_boolean_direction_families_finish_current_receipts() {
    for expression in ["(and p q)", "(xor p q)", "(ite p q t)", "(=> p q)"] {
        let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const t Bool)(declare-const r Bool)(declare-const s Bool)(assert (or {expression} r))(check-sat)");
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(
            &mut session,
            &format!("(assert (or (not {expression}) s))(check-sat)"),
        );
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(r) => r,
            Err(_) => panic!("directional append retires"),
        };
        let result =
            complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
        assert!(!result
            .retired
            .deficits()
            .iter()
            .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
        let EngineAnswer::Sat(candidate) = result.answer else {
            panic!("completed SAT")
        };
        retained_driver_model(&second, candidate);
        let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default())
        else {
            panic!("fresh SAT")
        };
        retained_driver_model(&second, candidate);
    }
}

#[test]
fn checked_completion_warm_searched_unsat_finishes_current_terminal() {
    let mut script = diag15_script(3);
    let final_assertion = script.rfind("(assert (or (and").unwrap();
    script.truncate(final_assertion);
    script.push_str("(declare-fun warm_marker (U) Bool)(assert (warm_marker Ph0))");
    script.push_str("(declare-const escape2 Bool)(declare-const escape3 Bool)");
    for (ordinal, (a, b)) in (0..4)
        .flat_map(|a| (a + 1..4).map(move |b| (a, b)))
        .enumerate()
    {
        let escape = ["escape", "escape2", "escape3"][ordinal % 3];
        script.push_str(&format!("(assert (or (not (= Pp{a} Pp{b})) {escape}))"));
    }
    script.push_str("(check-sat-assuming ((not escape) (not escape2) (not escape3)))");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    ));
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
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    owner.solver.transient_backtrack_for_test();
    owner.solver.age_long_learned_clauses_for_test();
    let reductions = crate::engine::sat::observe::ReductionProbe::start();
    owner.solver.reduce_all_unlocked_for_test();
    let deleted = reductions.take();
    assert!(
        !deleted.is_empty(),
        "real reduction removes previously learned long clauses"
    );
    drop(reductions);
    let before = owner.solver.stats().clone();
    assert!(before.conflicts > 0 && before.theory_conflicts > 0);
    let (second, _) = append_prepared(
        &mut session,
        "(check-sat-assuming ((not escape) (not escape2) (not escape3)))",
    );
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("warm UNSAT reusable {reason:?}")
        }
        Err(ContinuationRefusal::Consumed(cause)) => panic!("warm UNSAT consumed {cause:?}"),
    };
    reset_observation();
    let result = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let after = result.retired.owner().solver.stats();
    assert!(matches!(result.answer, EngineAnswer::Unsat(_)));
    assert!(
        after.conflicts > before.conflicts
            && after.learned_clauses > before.learned_clauses
            && after.decisions > before.decisions,
        "warm repeat must search and learn again: before={before:?}, after={after:?}"
    );
    assert!(result.export.terminal.is_some());
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(deficit, _)| matches!(
            deficit,
            SearchDeficit::TerminalEvidence | SearchDeficit::ExportEvidence
        )));
    assert!(result
        .retired
        .deficits()
        .iter()
        .all(|(deficit, _)| *deficit != SearchDeficit::CompletionEvidence));
    assert_eq!(
        match &result.answer {
            EngineAnswer::Unsat(ledger) => ledger.identity(),
            _ => panic!("completed UNSAT"),
        },
        result.export.issuer
    );
    assert!(result
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .search_terminal()
        .is_none());
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
    eprintln!(
        "terminal warm searched UNSAT conflicts={} theory={} learned={}",
        after.conflicts - before.conflicts,
        after.theory_conflicts - before.theory_conflicts,
        after.learned_clauses - before.learned_clauses
    );
}

#[test]
fn checked_completion_reasoned_normalizations_and_recap_of_second_delta_finish_third_search() {
    use super::super::super::retained_continuation::complete_append;
    let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const x Bool)(declare-const y Bool)(declare-const escape2 Bool)(declare-const escape Bool)(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(push 1)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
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
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    let (second, _) = append_prepared(&mut session, &format!("(pop 1)(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (or escape2 {POP_GATE_THREE}))(push 1)(assert escape)(check-sat)"));
    reset_observation();
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("first retirement {reason:?}"),
        Err(ContinuationRefusal::Consumed(cause)) => panic!("first retirement {cause:?}"),
    };
    let before = retired.owner().solver.stats().clone();
    let added = second
        .term(second.assertions()[second.assertions().len() - 2].term)
        .unwrap();
    let phase_terms = added
        .arguments
        .iter()
        .enumerate()
        .map(|(index, &term)| (TermRef::Original(term), index != 0))
        .collect::<Vec<_>>();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| *phases.borrow_mut() = phase_terms);
    let result = complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| phases.borrow_mut().clear());
    assert!(
        result.retired.owner().solver.stats().learned_clauses > before.learned_clauses,
        "check2 must genuinely learn"
    );
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
    let capture = &result.retired.owner().solver.certificate.structural_capture;
    capture.audit_structure(&second, &control).unwrap();
    let genuine: Vec<_> = capture
        .normalizations()
        .iter()
        .filter(|event| event.reasons.len() == 2)
        .collect();
    assert_eq!(genuine.len(), 2);
    assert!(genuine
        .iter()
        .all(|event| event.source.len() == event.output.len() + 2));
    assert!(!result.retired.owner().solver.certificate.roots.is_empty());
    assert!(result.retired.deficits().contains(&(
        super::super::super::retained_continuation::SearchDeficit::Roots,
        super::super::super::retained_continuation::DeficitState::Incomplete
    )));
    assert!(result.retired.owner().projections.is_empty());
    assert!(result.retired.owner().recipes.is_empty());
    assert!(result.retired.deficits().iter().any(|(deficit, _)| *deficit
        == super::super::super::retained_continuation::SearchDeficit::BooleanAtoms));
    let new_definitions: Vec<_> = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| {
            use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
            match recipe {
                IntroductionRecipe::Definition {
                    term: CapturedTerm::Original(id),
                    ..
                }
                | IntroductionRecipe::DefaultEncoding {
                    term: CapturedTerm::Original(id),
                    ..
                } if first.ir_term(*id).is_none() => Some(index),
                _ => None,
            }
        })
        .collect();
    assert!(!new_definitions.is_empty());
    let (_, consumers, _) = result
        .retired
        .owner()
        .solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    let mut asserting_binaries = 0;
    for (source, reason, administrative) in &consumers {
        if *administrative
            || !matches!(
                source,
                sat::retained::CheckedOccurrenceSource::Reason { .. }
            )
        {
            continue;
        }
        for link in capture.links() {
            use super::super::super::structural_capture::{
                IntroductionRecipe, TransientLinkTarget,
            };
            let TransientLinkTarget::Clause(raw) = &link.target else {
                continue;
            };
            if !matches!(
                capture.introductions()[link.record],
                IntroductionRecipe::TrustedLearned { .. }
            ) || canonical_clause(raw) != canonical_clause(reason.raw())
            {
                continue;
            }
            if let Some((_, stored, _)) = consumers.iter().find(|(source, emission, _)| {
                matches!(
                    source,
                    sat::retained::CheckedOccurrenceSource::Binary { .. }
                ) && canonical_clause(emission.raw()) == canonical_clause(reason.raw())
            }) {
                assert_eq!(reason.artifact(), stored.artifact());
                assert_eq!(reason.artifact(), link.artifact);
                assert!(link.artifact.is_local());
                asserting_binaries += 1;
            }
        }
    }
    assert!(asserting_binaries > 0);
    let learned = result.retired.owner().solver.stats().learned_clauses;
    let decisions = result.retired.owner().solver.stats().decisions;
    eprintln!("pop chain check1=2 conflicts/2 learned check2={:?} genuine={genuine:?} delta-definitions={new_definitions:?}",result.retired.owner().solver.stats());
    let mut fresh_stats = EngineStats::default();
    let (fresh_answer, _) = solve_with_certificate(
        &second,
        &control,
        &mut fresh_stats,
        CheckingCertificate::<NoLrat>::with_level(&second, UnsatEvidenceLevel::Lemma),
    );
    let EngineAnswer::Sat(candidate) = fresh_answer else {
        panic!("fresh second SAT")
    };
    retained_driver_model(&second, candidate);
    assert!(capture
        .normalizations()
        .iter()
        .any(|event| !event.reasons.is_empty()));
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("SAT")
    };
    retained_driver_model(&second, candidate);
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = super::super::super::retained_continuation::complete_pop(
        result.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    );
    match result {
        Ok(result) => {
            assert!(!result
                .retired
                .deficits()
                .iter()
                .any(|(d, _)| *d == SearchDeficit::CompletionEvidence));
            assert!(result.retired.owner().solver.stats().decisions > decisions);
            assert_eq!(
                result.retired.owner().solver.stats().learned_clauses,
                learned
            );
            result
                .retired
                .owner()
                .solver
                .certificate
                .structural_capture
                .audit_structure(&third, &control)
                .unwrap();
            OBSERVATION.with(|state| {
                let state = state.borrow();
                assert!(
                    new_definitions
                        .iter()
                        .all(|record| state.needed.contains(record)),
                    "current delta not replayed: {:?}",
                    state.needed
                );
                assert_eq!(state.replay_only_mutations, (0, 0));
            });
            eprintln!(
                "pop chain check3={:?} replay-insertions/store-hooks=0/0",
                result.retired.owner().solver.stats()
            );
            let EngineAnswer::Sat(candidate) = result.answer else {
                panic!("third SAT")
            };
            retained_driver_model(&third, candidate);
            let (fresh_answer, _) = solve_with_certificate(
                &third,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::<NoLrat>::with_level(&third, UnsatEvidenceLevel::Lemma),
            );
            let EngineAnswer::Sat(candidate) = fresh_answer else {
                panic!("fresh third SAT")
            };
            retained_driver_model(&third, candidate);
        }
        Err(super::super::super::retained_continuation::PopFailure::Search(cause)) => {
            panic!("third search {cause:?}")
        }
        Err(super::super::super::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Reusable { reason, .. },
        )) => panic!("third reusable {reason:?}"),
        Err(super::super::super::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Consumed(cause),
        )) => panic!("third consumed {cause:?}"),
    }
}
