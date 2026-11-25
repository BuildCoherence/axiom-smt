use super::super::retained_continuation::{complete_append, continue_checked, ContinuationRefusal};
use super::*;
use crate::certify::CheckBinding;
use crate::engine::retained::ReplayIncompatibility;
use crate::engine::sat::certificate::AttachmentSink;
const NORMALIZED_SCRIPT: &str = "(set-logic QF_UF)(declare-fun im.p1_ctl_2 () Bool)(declare-fun im.reset () Bool)(declare-fun z$78 () Bool)(declare-fun p$2 () Bool)(assert (= z$78 (ite im.reset false im.p1_ctl_2)))(check-sat)";
fn normalization_buffers(sink: &RetainedCheckingCertificate<'_>) {
    let counts = [
        sink.raw_emissions.len(),
        sink.consumed.len(),
        sink.sources.len(),
        sink.rewrite_ids.len(),
        sink.aliases.len(),
        sink.definition_trace.len(),
        sink.transient_sites.len(),
        sink.transient_raw.len(),
        sink.transient_theory_payloads.len(),
    ];
    eprintln!(
        "normalization buffers recording={} counts={counts:?}",
        sink.record_history.is_on()
    );
    assert!(!sink.record_history.is_on());
    assert_eq!(counts, [0; 9]);
}
fn normalization_sink<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> RetainedCheckingCertificate<'a> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    sink
}
fn normalization_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut solver = Solver::new_with_certificate(
        TheoryHub::new_uf_only(),
        normalization_sink(snapshot, control),
    );
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    encoder.encode(control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert_eq!(
        encoder
            .solver
            .solve(&activation, &mut || control.poll().is_err()),
        SolveResult::Sat
    );
    assert!(encoder.solver.certificate.ready_for_search());
    assert!(!encoder.solver.certificate.failed());
    normalization_buffers(&encoder.solver.certificate);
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
            let a = dag.ir_id(value.terms.0);
            let b = dag.ir_id(value.terms.1);
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: if a < b { (a, b) } else { (b, a) },
                },
            )
        })
        .collect();
    owner
}
fn normalization_sat(
    snapshot: &QuerySnapshot,
    answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
) {
    match answer {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(snapshot, candidate);
        }
        _ => panic!("expected checked SAT"),
    }
}
fn normalized_later(suffix: &str) {
    let (mut session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = normalization_owner(&first, &control, &dag);
    assert!(owner
        .solver
        .certificate
        .structural_capture
        .normalizations()
        .iter()
        .any(|event| !event.reasons.is_empty() && event.source.len() > event.output.len()));
    let retired = continue_checked(
        owner,
        normalization_sink(&first, &control),
        &first,
        &control,
    )
    .unwrap_or_else(|refusal| match refusal {
        ContinuationRefusal::Reusable { reason, .. } => {
            panic!("initial normalization continuation refused: {reason:?}")
        }
        ContinuationRefusal::Consumed(error) => {
            panic!("initial normalization continuation consumed: {error:?}")
        }
    });
    let (second, _) = append_prepared(&mut session, suffix);
    let retired = continue_checked(
        retired.into_owner(),
        normalization_sink(&second, &control),
        &second,
        &control,
    )
    .unwrap_or_else(|refusal| match refusal {
        ContinuationRefusal::Reusable { reason, .. } => {
            panic!("later normalization continuation refused: {reason:?}")
        }
        ContinuationRefusal::Consumed(error) => {
            panic!("later normalization continuation consumed: {error:?}")
        }
    });
    let completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    normalization_sat(&second, completed.answer);
    normalization_sat(
        &second,
        solve_checked(&second, &control, &mut EngineStats::default()).0,
    );
    normalization_buffers(&completed.retired.owner().solver.certificate);
}
#[test]
fn checked_initial_normalization_survives_append() {
    normalized_later("(assert p$2)(check-sat)");
}
#[test]
fn checked_initial_normalization_survives_repeat() {
    normalized_later("(check-sat)");
}
#[test]
fn normalization_capture_requires_current_graph_binding() {
    let (mut session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = normalization_owner(&first, &control, &dag);
    assert!(owner
        .solver
        .certificate
        .structural_capture
        .normalizations()
        .iter()
        .any(|event| !event.reasons.is_empty() && event.source.len() > event.output.len()));
    let (second, _) = append_prepared(&mut session, "(assert p$2)(check-sat)");
    owner
        .solver
        .certificate
        .structural_capture
        .set_capture_binding_for_test(CheckBinding::for_snapshot(&second).unwrap());
    let sink = normalization_sink(&first, &control);
    let storage = owner.solver.preview_readback_for_test();
    let previous = normalization_state(&owner.solver.certificate);
    let unused = normalization_state(&sink);
    match continue_checked(owner, sink, &first, &control) {
        Err(ContinuationRefusal::Reusable {
            owner,
            sink,
            reason,
        }) => {
            assert_eq!(reason, ReplayIncompatibility::AlienRecipe);
            assert_eq!(owner.solver.preview_readback_for_test(), storage);
            assert_eq!(normalization_state(&owner.solver.certificate), previous);
            assert_eq!(normalization_state(&sink), unused);
            assert!(sink.compatibility_sink_unused());
            assert!(!owner.solver.certificate.failed.get());
            assert!(!sink.failed.get());
        }
        _ => panic!("alien normalization capture did not return reusable ownership"),
    };
}
fn normalization_state(sink: &RetainedCheckingCertificate<'_>) -> String {
    format!(
        "{:?}",
        (
            (
                sink.checker.emitted_step_count(),
                sink.failed.get(),
                sink.stopped,
                sink.current_map.is_some(),
                sink.replay_stream.is_some(),
                sink.raw_pending.clone()
            ),
            sink.structural_capture.capture_binding(),
            sink.structural_capture.introductions(),
            sink.structural_capture.clauses(),
            sink.structural_capture.metadata(),
            sink.structural_capture.normalizations(),
            sink.structural_capture.links(),
            sink.structural_capture.record_counts(),
        )
    )
}
#[test]
fn normalization_capture_requires_current_map() {
    let (_session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = normalization_owner(&first, &control, &dag);
    owner.solver.certificate.current_map = None;
    let result = continue_checked(
        owner,
        normalization_sink(&first, &control),
        &first,
        &control,
    );
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Reusable {
            reason: ReplayIncompatibility::MissingRecipe,
            ..
        })
    ));
}
#[test]
fn normalization_capture_uses_only_current_control() {
    let (_session, first, old_control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let dag = Dag::build(&first, &old_control).unwrap();
    let owner = normalization_owner(&first, &old_control, &dag);
    assert!(old_control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .is_err());
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: None,
    });
    let result = continue_checked(
        owner,
        normalization_sink(&first, &control),
        &first,
        &control,
    );
    assert!(result.is_ok());
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn normalization_capture_requires_current_builder_binding() {
    let (mut session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = normalization_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert p$2)(check-sat)");
    owner
        .solver
        .certificate
        .structural_capture
        .set_capture_binding_for_test(CheckBinding::for_snapshot(&second).unwrap());
    let result = continue_checked(
        owner,
        normalization_sink(&second, &control),
        &second,
        &control,
    );
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Reusable {
            reason: ReplayIncompatibility::AlienRecipe,
            ..
        })
    ));
}

#[test]
fn initial_normalization_failure_consumes_both_checking_payloads() {
    normalization_failure_disposes(3);
}

#[test]
fn initial_normalization_missing_receipt_consumes_both_checking_payloads() {
    normalization_failure_disposes(1);
}

fn normalization_failure_disposes(fault: u8) {
    use super::super::retained_continuation::{Fault, FAULT, OBSERVATION};
    use crate::engine::retained::PayloadDropProbe;
    use crate::engine::sat::transport::RetainedTransportError;
    let (mut session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = normalization_owner(&first, &control, &dag);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = normalization_sink(&first, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    let causes = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    crate::engine::sat::transport::DISPOSAL_CAUSES
        .with(|probe| *probe.borrow_mut() = Some(causes.clone()));
    FAULT.with(|state| *state.borrow_mut() = Some(Fault::NormalizationAdmission(fault)));
    let result = continue_checked(owner, sink, &first, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    let raw = if fault == 3 {
        RetainedTransportError::Certificate(crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition,
        ))
    } else {
        RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Rejected(
                crate::engine::retained::ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::InvalidRecipe,
                ),
            ),
        )
    };
    let expected = if fault == 3 {
        raw
    } else {
        RetainedTransportError::Preparation(
            crate::engine::retained::RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::FailedOwner,
            ),
        )
    };
    assert!(matches!(result, Err(ContinuationRefusal::Consumed(error)) if error == expected));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.compatibility_passes, 0);
    });
    crate::check_control::finish_disposal();
    crate::engine::sat::transport::DISPOSAL_CAUSES.with(|probe| *probe.borrow_mut() = None);
    assert!(
        causes
            .lock()
            .unwrap()
            .iter()
            .filter(|cause| **cause == format!("{raw:?}"))
            .count()
            >= 2
    );
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 3);
    for event in events.iter() {
        assert_eq!(event.thread, std::thread::current().id());
        if event.label == "new" {
            assert_eq!(event.cause.as_deref(), Some(format!("{raw:?}").as_str()));
        }
        if event.label != "encoding" {
            assert_eq!(event.failed, Some(true));
        }
    }
    drop(events);
    let (next, _) = append_prepared(&mut session, "(assert p$2)(check-sat)");
    let next_dag = Dag::build(&next, &control).unwrap();
    let cold_owner = normalization_owner(&next, &control, &next_dag);
    assert!(!cold_owner
        .solver
        .certificate
        .replay_approval
        .has_replayed_clauses());
    let cold = match continue_checked(
        cold_owner,
        normalization_sink(&next, &control),
        &next,
        &control,
    ) {
        Ok(cold) => cold,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("next cold capture {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("next cold capture {error:?}"),
    };
    let completed = complete_append(cold, &next, &control, &mut EngineStats::default()).unwrap();
    normalization_sat(&next, completed.answer);
    normalization_sat(
        &next,
        solve_checked(&next, &control, &mut EngineStats::default()).0,
    );
}

#[test]
fn checked_initial_normalization_pop_does_not_keep_scoped_equation() {
    use crate::engine::encode::retained_continuation::complete_pop;
    use crate::engine::encode::structural_capture::{IntroductionRecipe, TransientLinkTarget};
    let script = "(set-logic QF_UF)(declare-fun im.p1_ctl_2 () Bool)(declare-fun im.reset () Bool)(declare-fun z$78 () Bool)(declare-fun p$2 () Bool)(declare-const keep Bool)(assert (or keep (= z$78 (ite im.reset false im.p1_ctl_2))))(push 1)(assert (= z$78 (ite im.reset false im.p1_ctl_2)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let scoped = first.assertions()[1].id;
    let dag = Dag::build(&first, &control).unwrap();
    let owner = normalization_owner(&first, &control, &dag);
    let outputs = owner
        .solver
        .certificate
        .structural_capture
        .normalizations()
        .iter()
        .filter(|event| {
            matches!(
                event.outcome,
                sat::certificate::RootNormalizationOutcome::Simplified(_)
            )
        })
        .filter(|event| !event.reasons.is_empty() && event.source.len() > event.output.len())
        .map(|event| canonical_clause(&event.output))
        .collect::<Vec<_>>();
    assert!(!outputs.is_empty(), "initial check actually normalizes");
    let retired = match continue_checked(
        owner,
        normalization_sink(&first, &control),
        &first,
        &control,
    ) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("initial capture {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("initial capture {error:?}"),
    };
    let graph = &retired.owner().solver.certificate.structural_capture;
    assert!(
        graph.links().iter().any(|link| {
            matches!(
                graph.introductions()[link.record],
                IntroductionRecipe::TrustedLearned { .. }
            ) && matches!(&link.target, TransientLinkTarget::Clause(body)
                if outputs.contains(&canonical_clause(body)))
        }),
        "initial normalization producer was captured"
    );
    let (_, before, _) = retired
        .owner()
        .solver
        .current_occurrence_records(&first, &control)
        .unwrap();
    let dependent = before
        .iter()
        .filter_map(|(_, emission, _)| {
            retired
                .owner()
                .solver
                .artifact_metadata(emission.artifact())
                .ok()
                .filter(|meta| meta.provenance().as_slice().contains(&scoped))
                .map(|_| emission.artifact())
        })
        .collect::<Vec<_>>();
    assert!(
        !dependent.is_empty(),
        "scoped equation has native consumers"
    );
    drop(before);
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(check-sat-assuming (im.reset (not im.p1_ctl_2) z$78))",
    );
    assert_eq!(second.assertions().len(), 1);
    let completed = match complete_pop(retired, &second, &control, &mut EngineStats::default()) {
        Ok(completed) => completed,
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Reusable { reason, .. },
        )) => panic!("checked pop {reason:?}"),
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Consumed(error),
        )) => panic!("checked pop {error:?}"),
        Err(crate::engine::encode::retained_continuation::PopFailure::Search(error)) => {
            panic!("checked pop search {error:?}")
        }
    };
    let (_, after, _) = completed
        .retired
        .owner()
        .solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    assert!(
        after
            .iter()
            .all(|(_, emission, _)| !dependent.contains(&emission.artifact())),
        "all popped scoped consumers disappear"
    );
    drop(after);
    normalization_sat(&second, completed.answer);
    normalization_sat(
        &second,
        solve_checked(&second, &control, &mut EngineStats::default()).0,
    );
    // Keeping the old scoped equation would make these assumptions UNSAT.
    let (mut contradictory, before_pop, contradictory_control) = prepared_script(script);
    drop(before_pop);
    let (retained_equation, _) = append_prepared(
        &mut contradictory,
        "(check-sat-assuming (im.reset (not im.p1_ctl_2) z$78))",
    );
    assert!(matches!(
        solve_checked(
            &retained_equation,
            &contradictory_control,
            &mut EngineStats::default()
        )
        .0,
        EngineAnswer::Unsat(_)
    ));
}

// Same snapshot + same physical mappings, different retained transaction/issuer.
fn normalization_stale_present_map(inject: bool) {
    use super::super::retained_continuation::{Fault, FAULT, OBSERVATION};
    use crate::engine::retained::PayloadDropProbe;
    let (_session, first, control) = prepared_script(NORMALIZED_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = normalization_owner(&first, &control, &dag);
    let mut other = normalization_owner(&first, &control, &dag);
    let (view, records, _) = owner
        .solver
        .current_occurrence_records(&first, &control)
        .unwrap();
    assert!(owner
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .matches_issuer(&view));
    assert!(!other
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .matches_issuer(&view));
    drop(records);
    drop(view);
    // Preserve the map/receipt stream pair; only its retained issuer is stale for this owner.
    owner.solver.certificate.current_map = other.solver.certificate.current_map.take();
    owner.solver.certificate.replay_stream = other.solver.certificate.replay_stream.take();
    assert!(owner
        .solver
        .certificate
        .builder
        .binding()
        .matches_snapshot(&first));
    assert!(owner
        .solver
        .certificate
        .structural_capture
        .capture_binding()
        .unwrap()
        .matches_snapshot(&first));
    assert!(owner.solver.certificate.current_map.is_some());
    assert!(std::ptr::eq(
        owner.solver.certificate.control.unwrap(),
        &control
    ));
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = normalization_sink(&first, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    if inject {
        FAULT.with(|state| *state.borrow_mut() = Some(Fault::NormalizationAdmission(3)));
    }
    let result = continue_checked(owner, sink, &first, &control);
    FAULT.with(|state| *state.borrow_mut() = None);
    assert!(
        matches!(result, Err(ContinuationRefusal::Consumed(crate::engine::sat::transport::RetainedTransportError::Certificate(error))) if error == crate::certify::TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidDefinition))
    );
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.fault_hit, inject);
        assert_eq!(state.compatibility_passes, 0);
    });
    crate::check_control::finish_disposal();
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 3);
    assert!(events
        .iter()
        .filter(|event| event.label != "encoding")
        .all(|event| event.failed == Some(true)));
}

#[test]
fn initial_normalization_stale_present_map_enters_then_consumes() {
    normalization_stale_present_map(true);
}

#[test]
fn initial_normalization_stale_present_map_rejects_actual_issuer() {
    normalization_stale_present_map(false);
}
