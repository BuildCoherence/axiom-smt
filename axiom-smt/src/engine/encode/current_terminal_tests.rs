use super::*;
use crate::engine::encode::retained_continuation::{
    search_append, ExportFailure, Fault, RepeatFailure, SearchDeficit, UnsealedAnswer, FAULT,
};

pub(super) fn current_terminal_refusal(
    unsat: bool,
    fault: Fault,
    expected: impl FnOnce(&RepeatFailure) -> bool,
) {
    let script = if unsat {
        diag15_script(3).replace(
            "(check-sat)",
            "(declare-const a U)(declare-const b U)(declare-fun f (U) U)(check-sat)",
        )
    } else {
        APPEND_DELTA_FIRST.to_owned()
    };
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "terminal-export"));
    let suffix = if unsat {
        "(assert true)(assert true)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)"
    } else {
        "(assert true)(assert true)(define-fun gate () Bool (xor p q))(assert (or gate q))(check-sat-assuming (gate gate (not q)))"
    };
    let (second, _) = append_prepared(&mut session, suffix);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("terminal/export fault fixture must retire"),
    };
    reset_observation();
    FAULT.with(|selected| *selected.borrow_mut() = Some(fault));
    let result = search_append(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|selected| *selected.borrow_mut() = None);
    match result {
        Err(error) => assert!(expected(&error), "fault={fault:?}, cause={error:?}"),
        Ok(_) => panic!("fault={fault:?} returned a conclusive answer"),
    }
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(
            state.search_result,
            Some(if unsat { "UNSAT" } else { "SAT" })
        );
    });
    crate::check_control::finish_disposal();
    assert_eq!(
        disposals.lock().unwrap().len(),
        1,
        "one consuming failure, no retry owner"
    );
}

#[test]
fn current_terminal_missing_notification_refuses_despite_nonempty_roots() {
    current_terminal_refusal(true, Fault::Terminal(0), |error| {
        matches!(
            error,
            RepeatFailure::MissingBinding(SearchDeficit::TerminalEvidence)
        )
    });
}

#[test]
fn current_terminal_foreign_issuer_refuses() {
    current_terminal_terminal_binding_refusal(1);
}
#[test]
fn current_terminal_changed_ordered_activation_refuses() {
    current_terminal_terminal_binding_refusal(2);
}
#[test]
fn current_terminal_non_assumption_body_refuses() {
    current_terminal_terminal_binding_refusal(3);
}
fn current_terminal_terminal_binding_refusal(case: u8) {
    current_terminal_refusal(true, Fault::Terminal(case), |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::InvalidRetainedContext
                ))
            ))
        )
    });
}
#[test]
fn current_terminal_selector_only_administration_refuses() {
    current_terminal_refusal(true, Fault::Terminal(4), |error| {
        matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::InvalidPhysicalGuard
                ))
            ))
        )
    });
}

#[test]
fn controlled_export_sat_and_unsat_omissions_refuse() {
    for unsat in [false, true] {
        current_terminal_refusal(unsat, Fault::Export(0), |error| {
            matches!(error, RepeatFailure::Export(ExportFailure::AnswerRoots))
        });
    }
}
#[test]
fn controlled_export_sat_reconstruction_omission_refuses() {
    current_terminal_refusal(false, Fault::Export(1), |error| {
        matches!(
            error,
            RepeatFailure::Export(ExportFailure::ReconstructionRoots)
        )
    });
}
#[test]
fn controlled_export_sat_and_unsat_foreign_issuers_refuse() {
    for unsat in [false, true] {
        current_terminal_refusal(unsat, Fault::Export(2), |error| {
            matches!(error, RepeatFailure::Export(ExportFailure::Issuer))
        });
    }
}
#[test]
fn controlled_export_sat_and_unsat_root_swaps_refuse() {
    for unsat in [false, true] {
        current_terminal_refusal(unsat, Fault::Export(3), |error| {
            matches!(error, RepeatFailure::Export(ExportFailure::AnswerRoots))
        });
    }
}

#[test]
fn current_terminal_consumed_empty_premise_refuses() {
    current_terminal_refusal(
        true,
        Fault::Terminal(5),
        |error| matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(actual)) if *actual == TransientCertificateFailure::rejected(crate::certify::CertificateError::DeletedPremise)),
    );
}
#[test]
fn current_terminal_nonempty_referenceable_premise_refuses() {
    current_terminal_refusal(
        true,
        Fault::Terminal(6),
        |error| matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(actual)) if *actual == TransientCertificateFailure::rejected(crate::certify::CertificateError::FinalConflictExpected)),
    );
}

#[test]
fn controlled_export_sat_binds_current_issuer_and_exact_roots_before_model_move() {
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert true)(assert true)(define-fun gate () Bool (xor p q))(assert (or gate q))(check-sat-assuming (gate gate (not q)))");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("SAT export must retire"),
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert_eq!(
        result.export.answer_roots.len(),
        second.assertions().len() + 1
    );
    assert_eq!(
        result.export.reconstruction_roots.len(),
        Dag::build(&second, &control).unwrap().len()
    );
    assert!(result.export.terminal.is_none() && result.export.unsat_ledger.is_none());
    assert!(result
        .retired
        .deficits()
        .iter()
        .any(|(deficit, _)| *deficit == SearchDeficit::TerminalEvidence));
    for &(_, id) in result
        .export
        .answer_roots
        .iter()
        .chain(&result.export.reconstruction_roots)
    {
        assert_eq!(id.identity(), result.export.issuer);
    }
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(deficit, _)| *deficit == SearchDeficit::ExportEvidence));
    assert!(result
        .retired
        .deficits()
        .iter()
        .any(|(deficit, _)| *deficit == SearchDeficit::CompletionEvidence));
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("expected SAT")
    };
    retained_driver_model(&second, *candidate);
    let EngineAnswer::Sat(candidate) = solve(&second, &control, &mut EngineStats::default()) else {
        panic!("fresh SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn warm_searched_assumption_unsat_repeat_returns_current_terminal() {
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
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let after = result.retired.owner().solver.stats();
    assert!(matches!(result.answer, UnsealedAnswer::Unsat));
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
        .any(|(deficit, _)| *deficit == SearchDeficit::CompletionEvidence));
    assert_eq!(
        result.export.unsat_ledger.as_ref().unwrap().identity(),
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
fn normalized_original_physical_deletion_retires_its_counted_store() {
    reasoned_normalization_pin(4);
}

#[test]
fn normalization_admission_counts_duplicate_outputs_then_preserves_survivor() {
    reasoned_normalization_pin(9);
}

#[test]
fn current_terminal_semantic_user_conflict_needs_no_assertion_support() {
    let (mut session, first, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p (not p)))");
    assert!(second.assertions().is_empty());
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("user contradiction must retire"),
    };
    let mut result =
        search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(result.answer, UnsealedAnswer::Unsat));
    let terminal = result
        .export
        .terminal
        .expect("referenceable current empty premise");
    let sink = &mut result.retired.owner_mut().solver.certificate;
    assert_eq!(sink.terminal, Some(terminal));
    let ledger = result.export.unsat_ledger.take().unwrap();
    let (answer, level) = sink.finish_answer(EngineAnswer::Unsat(ledger));
    assert!(matches!(answer, EngineAnswer::Unsat(_)));
    assert_eq!(level, Some(UnsatEvidenceLevel::Lemma));
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
}

fn current_terminal_repeat_after_first_check(
    script: &str,
    tail: &str,
) -> (SolveResult, String, String) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let (second, _second_control) = append_prepared(&mut session, tail);
    let mut fresh = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    fresh.control = Some(&control);
    let preview = owner.preview_compatibility(&fresh, &second, &control);
    let preview = match preview {
        Ok(_) => "ACCEPT".to_string(),
        Err(error) => format!("{error:?}"),
    };
    let continuation = match continue_checked(owner, fresh, &second, &control) {
        Ok(_) => "RETIRED".to_string(),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            format!("Reusable({reason:?})")
        }
        Err(ContinuationRefusal::Consumed(error)) => format!("Consumed({error:?})"),
    };
    (answer, preview, continuation)
}

#[test]
fn current_terminal_preserves_first_unsat_live_scope_consumption() {
    let unsat_root = current_terminal_repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= a b)))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(unsat_root.0, SolveResult::Unsat));
    assert_eq!(unsat_root.1, "Preparation(Rejected(InvalidSelector))");
    assert_eq!(unsat_root.2, "Consumed(Preparation(Aborted(FailedOwner)))");
    let unsat_push_pop = current_terminal_repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(push 1)(assert (= a b))(assert (not (= a b)))(check-sat)",
        "(pop 1)(check-sat)",
    );
    assert!(matches!(unsat_push_pop.0, SolveResult::Unsat));
    assert_eq!(unsat_push_pop.1, "ACCEPT");
    assert_eq!(unsat_push_pop.2, "RETIRED");
    let sat_root = current_terminal_repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(sat_root.0, SolveResult::Sat));
    assert_eq!(sat_root.1, "ACCEPT");
    assert_eq!(sat_root.2, "RETIRED");
    let eq_diamond1 = current_terminal_repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x0 () U)(declare-fun y0 () U)(declare-fun z0 () U)(assert (not (= x0 x0)))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(eq_diamond1.0, SolveResult::Unsat));
    assert_eq!(eq_diamond1.1, "Preparation(Rejected(InvalidSelector))");
    assert_eq!(eq_diamond1.2, "Consumed(Preparation(Aborted(FailedOwner)))");
}

#[test]
fn normalization_bridge_selects_only_physical_census_sources() {
    use crate::engine::encode::replay_approval::is_physical_store;
    use sat::retained::CheckedOccurrenceSource;
    let (_, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (_, records, _) = owner
        .solver
        .current_occurrence_records(&first, &control)
        .unwrap();
    let mut kinds = [false; 4];
    for (source, _, _) in records {
        let kind = match source {
            CheckedOccurrenceSource::Unit { .. } => 0,
            CheckedOccurrenceSource::Binary { .. } => 1,
            CheckedOccurrenceSource::Long { .. } => 2,
            CheckedOccurrenceSource::Reason { .. } => 3,
        };
        kinds[kind] = true;
        assert_eq!(is_physical_store(source), kind != 3);
    }
    assert!(kinds[0] && kinds[3]);
}

#[test]
fn recaptured_reason_link_does_not_register_a_physical_store() {
    reasoned_normalization_pin(8);
}

#[test]
fn current_terminal_notification_requires_the_armed_issuer_and_ordered_assumptions() {
    for case in 7..=8 {
        current_terminal_refusal(true, Fault::Terminal(case), |error| {
            matches!(
                error,
                RepeatFailure::MissingBinding(SearchDeficit::TerminalEvidence)
            )
        });
    }
}

#[test]
fn current_terminal_rearming_discards_an_unconsumed_native_report() {
    current_terminal_refusal(true, Fault::Terminal(10), |error| {
        matches!(
            error,
            RepeatFailure::MissingBinding(SearchDeficit::TerminalEvidence)
        )
    });
}

#[test]
fn current_terminal_clear_disarms_the_old_native_report() {
    current_terminal_refusal(true, Fault::Terminal(11), |error| {
        matches!(
            error,
            RepeatFailure::MissingBinding(SearchDeficit::TerminalEvidence)
        )
    });
}

#[test]
fn controlled_export_equal_metadata_root_ids_cannot_be_swapped() {
    for unsat in [false, true] {
        current_terminal_refusal(unsat, Fault::Export(4), |error| {
            matches!(error, RepeatFailure::Export(ExportFailure::AnswerRoots))
        });
    }
}

#[test]
fn controlled_export_right_root_id_requires_the_exact_ledger_entry() {
    for unsat in [false, true] {
        current_terminal_refusal(unsat, Fault::Export(5), |error| {
            matches!(error, RepeatFailure::Export(ExportFailure::AnswerRoots))
        });
    }
}
