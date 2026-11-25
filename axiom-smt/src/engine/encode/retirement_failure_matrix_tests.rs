use super::super::super::super::retained_continuation::{Fault, FAULT};
use super::*;

fn run_failure(fault: Fault) -> RetainedTransportError<TransientCertificateFailure> {
    let unused = fault == Fault::OmitZeroApprovalFinish;
    let administrative = fault == Fault::OmitRole(7);
    let script = if administrative {
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(assert (not p))(check-sat)"
    } else if unused {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)"
    } else {
        COMBINED_FIRST
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = if administrative {
        checked_search_owner(&first, &control, &dag, false)
    } else if unused {
        checked_sat_owner(&first, &control, &dag)
    } else {
        combined_checked_owner(&first, &control, &dag)
    };
    if unused {
        let reference = owner
            .solver
            .consumers_for_test()
            .iter()
            .find(|consumer| {
                consumer.location.0 == "original"
                    && consumer.artifact.is_local()
                    && consumer.lits.len() >= 3
            })
            .unwrap()
            .location
            .1 as u32;
        owner.solver.delete_clause_for_test(reference);
    }
    let original_count = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    assert!(original_count > 0);
    let old_steps = owner.solver.certificate.checker.emitted_step_count();
    assert!(old_steps > 0);
    let (second, _) = append_prepared(
        &mut session,
        if unused {
            "(check-sat)"
        } else {
            "(pop 1)(check-sat)"
        },
    );
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    let causes = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    crate::engine::sat::transport::DISPOSAL_CAUSES
        .with(|events| *events.borrow_mut() = Some(causes.clone()));
    let has_carrier = !matches!(
        fault,
        Fault::DetachFailure | Fault::IssueCapacity | Fault::ResetStop
    );
    if has_carrier {
        super::super::super::super::retained_continuation::CARRIER_PROBE.with(|probe| {
            *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "first carrier"))
        });
    }
    FAULT.with(|selected| *selected.borrow_mut() = Some(fault));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|selected| *selected.borrow_mut() = None);
    let error = match result {
        Err(ContinuationRefusal::Consumed(error)) => error,
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("{fault:?} reusable: {reason:?}")
        }
        Ok(_) => panic!("{fault:?} retired"),
    };
    crate::check_control::finish_disposal();
    crate::engine::sat::transport::DISPOSAL_CAUSES.with(|events| *events.borrow_mut() = None);
    let causes = causes.lock().unwrap();
    let expected_causes = if fault == Fault::SealFailure { 1 } else { 2 };
    assert!(
        causes.len() >= expected_causes,
        "{fault:?}: disposed causes {causes:?}"
    );
    let original = match fault {
        Fault::AttachMismatch | Fault::PurgeMismatch => RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction),
        ),
        Fault::AtomPrepare
        | Fault::LoseParentAfterAcceptance
        | Fault::CaptureAudit
        | Fault::FinalCaptureAudit => {
            RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe),
            ))
        }
        Fault::SealFailure | Fault::PlanDifference | Fault::NeededDifference => {
            RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe),
            ))
        }
        Fault::DescriptorDifference | Fault::ReplayBinding | Fault::FinalBinding => {
            RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::AlienRecipe),
            ))
        }
        _ => error,
    };
    assert!(
        causes.contains(&format!("{original:?}")),
        "{fault:?}: original cause {original:?} absent from owned disposal {causes:?}"
    );
    eprintln!("DISPOSE {fault:?}: {causes:?}");
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit, "{fault:?} not reached");
        assert_eq!(state.compatibility_passes, 1);
        if fault == Fault::NeededDifference {
            assert!(state.needed_only_difference);
        }
        eprintln!("FAILURE {fault:?} phase={} cause={error:?}", state.phase);
    });
    let events = events.lock().unwrap();
    assert_eq!(
        events.len(),
        if has_carrier { 4 } else { 3 },
        "{fault:?}: {events:?}"
    );
    for label in ["old", "new"] {
        let event = events.iter().find(|event| event.label == label).unwrap();
        assert_eq!(event.failed, Some(true), "{fault:?}: {event:?}");
    }
    let old = events.iter().find(|event| event.label == "old").unwrap();
    assert_eq!(old.steps, old_steps as usize);
    if has_carrier {
        let carrier = events
            .iter()
            .find(|event| event.label == "first carrier")
            .unwrap();
        assert_eq!(carrier.introductions, original_count);
        assert_eq!(old.introductions, 0);
        assert!(
            old.cause.is_some(),
            "{fault:?}: original disposal cause absent"
        );
    } else {
        assert_eq!(old.introductions, original_count);
    }
    let new = events.iter().find(|event| event.label == "new").unwrap();
    if fault == Fault::MetadataDuplicate {
        assert_eq!(
            new.capture_failure,
            Some(ReplayIncompatibility::InvalidRecipe)
        );
        assert!(new.steps > 0 && new.introductions > 0);
    }
    if fault == Fault::LoseParentAfterAcceptance {
        OBSERVATION.with(|state| {
            assert!(state.borrow().accepted_before_damage > 0);
            assert!(new.steps as u64 >= state.borrow().accepted_before_damage);
        });
    }
    if fault == Fault::OmitZeroApprovalFinish {
        OBSERVATION.with(|state| assert_eq!(state.borrow().omitted_receipt_approvals, Some(0)));
    }
    if fault == Fault::CaptureFailure {
        OBSERVATION.with(|state| assert!(new.steps as u64 > state.borrow().accepted_before_damage));
        assert_eq!(new.checked_atoms, new.mapped_atoms + 1);
        assert_eq!(
            new.capture_failure,
            Some(ReplayIncompatibility::InvalidRecipe)
        );
    }
    if matches!(
        fault,
        Fault::FinalContextArtifact | Fault::ApprovalCaptureFailure
    ) {
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert_eq!(state.immediate_revocation, Some(true));
            if fault == Fault::ApprovalCaptureFailure {
                assert!(state.accepted_approval_before_failure > 0);
            }
        });
    }
    if fault == Fault::SealFailure {
        assert_eq!(
            events
                .iter()
                .find(|event| event.label == "first carrier")
                .unwrap()
                .capture_failure,
            Some(ReplayIncompatibility::InvalidRecipe)
        );
    }
    if let Fault::OmitRole(role) = fault {
        OBSERVATION.with(|state| {
            let state = state.borrow();
            let (ordinal, source, raw, administrative) = state.omitted_role.as_ref().unwrap();
            assert!(!state.approved_ordinals.contains(ordinal));
            assert_eq!(*administrative, role == 7);
            if role == 2 {
                assert!(state.approved_ordinals.contains(&state.omitted_mirror_peer.unwrap()));
            }
            eprintln!("OMISSION role={role} ordinal={ordinal} source={source} raw={raw:?} administrative={administrative}");
        });
    }
    assert_eq!(
        events
            .iter()
            .filter(|event| event.label == "encoding")
            .count(),
        1
    );
    error
}

fn failed_owner() -> RetainedTransportError<TransientCertificateFailure> {
    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
        RetainedAbort::FailedOwner,
    ))
}
fn invalid() -> RetainedTransportError<TransientCertificateFailure> {
    RetainedTransportError::Certificate(TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    ))
}

#[test]
fn continuation_omits_real_unit_token() {
    assert_eq!(run_failure(Fault::OmitRole(0)), failed_owner());
}
#[test]
fn continuation_omits_real_binary_token() {
    assert_eq!(run_failure(Fault::OmitRole(1)), failed_owner());
}
#[test]
fn continuation_omits_real_binary_mirror_token() {
    assert_eq!(run_failure(Fault::OmitRole(2)), failed_owner());
}
#[test]
fn continuation_omits_real_original_long_token() {
    assert_eq!(run_failure(Fault::OmitRole(3)), failed_owner());
}
#[test]
fn continuation_omits_real_learned_long_token() {
    assert_eq!(run_failure(Fault::OmitRole(4)), failed_owner());
}
#[test]
fn continuation_omits_real_root_reason_token() {
    assert_eq!(run_failure(Fault::OmitRole(5)), failed_owner());
}
#[test]
fn continuation_omits_real_administrative_reason_token() {
    assert_eq!(run_failure(Fault::OmitRole(7)), failed_owner());
}

#[test]
fn continuation_stale_retirement_revision() {
    assert_eq!(run_failure(Fault::RetirementStamp(0)), failed_owner());
}
#[test]
fn continuation_stale_retirement_issuer() {
    assert_eq!(run_failure(Fault::RetirementStamp(1)), failed_owner());
}
#[test]
fn continuation_stale_retirement_epoch() {
    assert_eq!(run_failure(Fault::RetirementStamp(2)), failed_owner());
}
#[test]
fn continuation_stale_retirement_stream() {
    assert_eq!(run_failure(Fault::RetirementStamp(3)), failed_owner());
}
#[test]
fn continuation_stale_retirement_ancestry() {
    assert_eq!(run_failure(Fault::RetirementStamp(4)), failed_owner());
}
#[test]
fn continuation_retirement_rejects_body_replacement() {
    assert_eq!(run_failure(Fault::RetirementStorage(0)), failed_owner());
}
#[test]
fn continuation_retirement_rejects_deletion() {
    assert_eq!(run_failure(Fault::RetirementStorage(1)), failed_owner());
}
#[test]
fn continuation_retirement_rejects_compaction() {
    assert_eq!(run_failure(Fault::RetirementStorage(2)), failed_owner());
}
#[test]
fn continuation_retirement_rejects_same_body_replacement() {
    assert_eq!(run_failure(Fault::RetirementStorage(3)), failed_owner());
}

#[test]
fn continuation_failure_detach_health() {
    assert_eq!(run_failure(Fault::DetachFailure), failed_owner());
}
#[test]
fn continuation_failure_attach_preserves_original_transaction_cause() {
    assert_eq!(run_failure(Fault::AttachMismatch), failed_owner());
}
#[test]
fn continuation_failure_purge_preserves_original_census_cause() {
    assert_eq!(
        run_failure(Fault::PurgeCensus),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    );
}
#[test]
fn continuation_failure_purge_preserves_original_transaction_cause() {
    assert_eq!(run_failure(Fault::PurgeMismatch), failed_owner());
}
#[test]
fn continuation_failure_issue_capacity() {
    assert_eq!(
        run_failure(Fault::IssueCapacity),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::IdentityCapacity
        ))
    );
}
#[test]
fn continuation_failure_reset_exact_stop() {
    assert_eq!(
        run_failure(Fault::ResetStop),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Stopped(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Steps
            ))
        ))
    );
}
#[test]
fn continuation_failure_capture_seal() {
    assert_eq!(run_failure(Fault::SealFailure), failed_owner());
}
#[test]
fn continuation_failure_atom_prepare() {
    assert_eq!(run_failure(Fault::AtomPrepare), failed_owner());
}
#[test]
fn continuation_failure_translation_inverse() {
    assert_eq!(run_failure(Fault::TranslationInverse), invalid());
}
#[test]
fn continuation_failure_real_checker_submission() {
    assert_eq!(run_failure(Fault::SubmissionVeto), invalid());
}
#[test]
fn continuation_failure_capture_after_acceptance() {
    assert_eq!(
        run_failure(Fault::CaptureFailure),
        RetainedTransportError::Certificate(TransientCertificateFailure::MISSING_PAYLOAD)
    );
}
#[test]
fn continuation_failure_metadata_duplicate() {
    assert_eq!(run_failure(Fault::MetadataDuplicate), failed_owner());
}
#[test]
fn continuation_failure_approval_artifact() {
    assert_eq!(
        run_failure(Fault::ApprovalDamage(0)),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::UnknownArtifactId(
                u32::MAX - 1
            ))
        ))
    );
}
#[test]
fn continuation_failure_approval_guard() {
    assert_eq!(run_failure(Fault::ApprovalDamage(1)), invalid());
}
#[test]
fn continuation_failure_approval_projection() {
    assert_eq!(run_failure(Fault::ApprovalDamage(2)), invalid());
}
#[test]
fn continuation_failure_approval_issuer() {
    assert_eq!(run_failure(Fault::ApprovalDamage(3)), invalid());
}
#[test]
fn continuation_failure_approval_source() {
    assert_eq!(run_failure(Fault::ApprovalSource), invalid());
}
#[test]
fn continuation_failure_approval_revision() {
    assert_eq!(
        run_failure(Fault::ApprovalRevision),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    );
}
#[test]
fn continuation_failure_approval_sign() {
    assert_eq!(run_failure(Fault::ApprovalSign), invalid());
}
#[test]
fn continuation_failure_retirement_revalidation() {
    assert_eq!(run_failure(Fault::RetirementRecord), failed_owner());
}
#[test]
fn continuation_failure_retirement_transition() {
    assert_eq!(
        run_failure(Fault::RetirementTransition),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    );
}
#[test]
fn continuation_failure_retirement_map_refresh() {
    assert_eq!(
        run_failure(Fault::RetirementMapRefresh),
        RetainedTransportError::Certificate(TransientCertificateFailure::MISSING_PAYLOAD)
    );
}

#[test]
fn continuation_populated_full_rup_fence_revokes_without_compatibility_or_reset() {
    use crate::engine::sat::certificate::ProofIds;
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut old = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
        &first,
        UnsatEvidenceLevel::Full,
    );
    old.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&first, &dag, old)
        .unwrap_or_else(|_| panic!("Full fixture construction failed"));
    encoder.encode(&control).unwrap();
    assert!(encoder.solver.proof_clause_count() > 0);
    assert!(!encoder
        .solver
        .certificate
        .structural_capture
        .introductions()
        .is_empty());
    assert!(!encoder
        .solver
        .certificate
        .structural_capture
        .clauses()
        .is_empty());
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    assert_eq!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Sat
    );
    let true_lit = encoder.true_lit;
    let mut owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    assert!(owner
        .solver
        .consumers_for_test()
        .iter()
        .any(|consumer| !consumer.artifact.is_local()));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut sink = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
        &second,
        UnsatEvidenceLevel::Full,
    );
    sink.control = Some(&control);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    assert!(
        matches!(continue_checked(owner, sink, &second, &control), Err(ContinuationRefusal::Consumed(error)) if error == failed_owner())
    );
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.compatibility_passes, 0);
        assert!(state.revoked_sinks.iter().any(|(_, cause)| *cause
            == Some(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::UnsupportedPolicy
                ))
            ))));
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 3);
    for label in ["old", "new"] {
        let event = events.iter().find(|event| event.label == label).unwrap();
        assert_eq!(event.failed, Some(true));
    }
    let old = events.iter().find(|event| event.label == "old").unwrap();
    assert!(old.steps > 0 && old.introductions > 0);
    let new = events.iter().find(|event| event.label == "new").unwrap();
    assert_eq!(new.steps, 0);
}

#[test]
fn continuation_link_and_normalization_family_every_poll_preserves_exact_stop() {
    use std::{cell::Cell, rc::Rc};
    // Partition traversal can change the number of parent-walk polls. Cover every
    // poll of an unstopped run; a shorter unlatched run covers no stop.
    let mut total = None;
    let mut stop_at = usize::MAX;
    let mut short_runs = 0;
    loop {
        let (mut session, first, initial_control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &initial_control).unwrap();
        let mut owner = combined_checked_owner(&first, &initial_control, &dag);
        assert!(!owner
            .solver
            .certificate
            .structural_capture
            .links()
            .is_empty());
        assert!(!owner
            .solver
            .certificate
            .structural_capture
            .normalizations()
            .is_empty());
        let original_count = owner
            .solver
            .certificate
            .structural_capture
            .introductions()
            .len();
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let ticks = Rc::new(Cell::new(0usize));
        let count = ticks.clone();
        let deadline = Rc::new(Cell::new(stop_at));
        let stop_deadline = deadline.clone();
        let stopped = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_state = stopped.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..CheckLimits::default()
            },
            move || {
                let tick = count.get() + 1;
                count.set(tick);
                if tick >= stop_deadline.get() {
                    stop_state.store(true, std::sync::atomic::Ordering::SeqCst);
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(
            PayloadDropProbe::new(events.clone(), "encoding").with_stop_state(stopped.clone()),
        );
        owner.solver.certificate.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "old").with_stop_state(stopped.clone()));
        let mut sink = fresh(&second, &control);
        sink.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "new").with_stop_state(stopped.clone()));
        reset_observation();
        let result = continue_checked(owner, sink, &second, &control);
        if let Ok(result) = result {
            let polls = ticks.get();
            assert!(polls < stop_at);
            assert!(!stopped.load(std::sync::atomic::Ordering::SeqCst));
            deadline.set(usize::MAX);
            let graph = &result.owner().solver.certificate.structural_capture;
            assert!(!graph.links().is_empty(), "no actual reapproved link");
            assert!(
                !graph.normalizations().is_empty(),
                "no actual replayed normalization"
            );
            if total.is_none() {
                assert!(polls > 0);
                eprintln!(
                    "FAMILY links={} normalizations={} unstopped_polls={} final_capture_introductions={}",
                    graph.links().len(),
                    graph.normalizations().len(),
                    polls,
                    graph.introductions().len()
                );
                total = Some(polls);
                stop_at = 1;
            } else {
                short_runs += 1;
                assert!(short_runs < 256, "no stopped trace reached poll {stop_at}");
            }
            drop(result);
            continue;
        }
        assert!(
            matches!(result, Err(ContinuationRefusal::Consumed(error)) if error == RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut)))),
            "tick {stop_at}"
        );
        assert_eq!(ticks.get(), stop_at);
        assert!(stopped.load(std::sync::atomic::Ordering::SeqCst));
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        crate::check_control::finish_disposal();
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 3, "tick {stop_at}: {events:?}");
        for event in events.iter() {
            assert_eq!(
                event.thread != std::thread::current().id(),
                event.stopped.unwrap(),
                "tick {stop_at}: {event:?}"
            );
            if event.failed.is_some() {
                assert_eq!(event.failed, Some(true), "tick {stop_at}: {event:?}");
            }
        }
        let old = events.iter().find(|event| event.label == "old").unwrap();
        assert!(old.steps > 0);
        if old.introductions != 0 {
            assert_eq!(old.introductions, original_count);
        }
        if stop_at == 1 {
            assert_eq!(ticks.get(), 1);
            TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
            OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 0));
        }
        if stop_at == total.expect("the unstopped continuation completes") {
            eprintln!("FAMILY stopped_polls={stop_at} every_baseline_poll_observed=true");
            break;
        }
        stop_at += 1;
        short_runs = 0;
    }
}

#[test]
fn continuation_failure_metadata_authority() {
    assert_eq!(
        run_failure(Fault::MetadataForeign),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::AlienProvenanceOwner)
        ))
    );
}
#[test]
fn continuation_failure_post_purge_plan_difference() {
    assert_eq!(run_failure(Fault::PlanDifference), failed_owner());
}
#[test]
fn continuation_failure_duplicate_approval() {
    assert_eq!(
        run_failure(Fault::DuplicateApproval(1)),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    );
}

#[test]
fn continuation_failure_unfinished_zero_approval_receipt() {
    assert_eq!(run_failure(Fault::OmitZeroApprovalFinish), failed_owner());
}
#[test]
fn continuation_failure_unmodified_capture_audit() {
    assert_eq!(run_failure(Fault::CaptureAudit), failed_owner());
}
#[test]
fn continuation_failure_omitted_unit_seal() {
    assert_eq!(run_failure(Fault::OmitApproval(0)), failed_owner());
}
#[test]
fn continuation_failure_parent_missing_after_acceptance() {
    assert_eq!(
        run_failure(Fault::LoseParentAfterAcceptance),
        failed_owner()
    );
}

#[test]
fn continuation_final_context_refusal_revokes_before_outer_disposal() {
    assert_eq!(
        run_failure(Fault::FinalContextArtifact),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::UnknownArtifactId(
                u32::MAX - 1
            ))
        ))
    );
}

#[test]
fn continuation_accepted_approval_capture_refusal_revokes_before_outer_disposal() {
    assert_eq!(
        run_failure(Fault::ApprovalCaptureFailure),
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::InvalidRetainedContext)
        ))
    );
}

#[test]
fn continuation_needed_record_difference_with_equal_survivors() {
    assert_eq!(run_failure(Fault::NeededDifference), failed_owner());
}
#[test]
fn continuation_issued_descriptor_differs_from_preview() {
    assert_eq!(run_failure(Fault::DescriptorDifference), failed_owner());
}
#[test]
fn continuation_replay_binding_rejects_another_check() {
    assert_eq!(run_failure(Fault::ReplayBinding), failed_owner());
}
#[test]
fn continuation_final_capture_audit_refuses_after_retirement() {
    assert_eq!(run_failure(Fault::FinalCaptureAudit), failed_owner());
}
#[test]
fn continuation_final_binding_rejects_another_check() {
    assert_eq!(run_failure(Fault::FinalBinding), failed_owner());
}

#[test]
fn continuation_retirement_issuer_refusal_revokes_at_stamp_validation() {
    assert_eq!(run_failure(Fault::RetirementStamp(1)), failed_owner());
    OBSERVATION.with(|state| assert_eq!(state.borrow().immediate_revocation, Some(true)));
}
