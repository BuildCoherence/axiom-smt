use super::*;
use crate::engine::artifact::ArtifactError;

fn getter_failure_invalidates_retirement(getter: usize, recensus: bool, invalid_ordinal: bool) {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let (mut foreign, _) = retirement_barrier_fixture(&snapshot, &control);
    let foreign_occurrence = {
        let mut other = foreign.checked_occurrences(&snapshot).unwrap();
        other.occurrence(0).unwrap()
    };
    let mut census = owner.checked_occurrences(&snapshot).unwrap();
    let prior = census.occurrence(0).unwrap();
    let body = census.emission(&prior).unwrap().semantic().to_vec();
    let invalid = if invalid_ordinal {
        census.invalid_occurrence_for_test()
    } else {
        foreign_occurrence
    };
    retained_checked_definition(census.certificate(), &snapshot, &body, artifact);
    let receipt = census.certificate().raw_pending.clone();
    match getter {
        0 => assert!(matches!(
            census.source(&invalid),
            Err(ArtifactError::InvalidRetainedContext)
        )),
        1 => assert!(matches!(
            census.emission(&invalid),
            Err(ArtifactError::InvalidRetainedContext)
        )),
        2 => assert!(census.occurrence(census.len()).is_none()),
        _ => unreachable!(),
    }
    let completion = if recensus {
        drop(census);
        owner.checked_occurrences(&snapshot).and_then(|mut fresh| {
            accept_retirement_occurrences(&mut fresh, &snapshot, artifact);
            fresh.seal_retirement()
        })
    } else {
        let result = census.approve_checked(prior);
        assert_eq!(census.certificate().raw_pending, receipt);
        result.and_then(|()| census.seal_retirement())
    };
    assert!(matches!(
        completion.and_then(|completion| owner
            .retire_after_replay(&snapshot, &control, completion)
            .map(|_| ())),
        Err(sat::transport::CheckedExecutionError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
}

#[test]
fn retained_retirement_source_foreign_revokes_prior_occurrence() {
    getter_failure_invalidates_retirement(0, false, false);
}
#[test]
fn retained_retirement_source_foreign_revokes_fresh_census() {
    getter_failure_invalidates_retirement(0, true, false);
}
#[test]
fn retained_retirement_emission_foreign_revokes_prior_occurrence() {
    getter_failure_invalidates_retirement(1, false, false);
}
#[test]
fn retained_retirement_emission_foreign_revokes_fresh_census() {
    getter_failure_invalidates_retirement(1, true, false);
}
#[test]
fn retained_retirement_source_invalid_ordinal_revokes_authority() {
    for recensus in [false, true] {
        getter_failure_invalidates_retirement(0, recensus, true);
    }
}
#[test]
fn retained_retirement_emission_invalid_ordinal_revokes_authority() {
    for recensus in [false, true] {
        getter_failure_invalidates_retirement(1, recensus, true);
    }
}
#[test]
fn retained_retirement_occurrence_invalid_ordinal_revokes_authority() {
    for recensus in [false, true] {
        getter_failure_invalidates_retirement(2, recensus, true);
    }
}

#[test]
fn retained_retirement_disabled_getter_errors_preserve_owner() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    for getter in 0..3 {
        let fixture = || {
            let mut solver = Solver::new_with_certificate(
                crate::engine::theory::NoTheory,
                DisabledCertificateSink,
            );
            for _ in 0..3 {
                solver.new_var();
            }
            solver.add_clause(&[Var(0).neg(), Var(1).pos(), Var(2).pos()]);
            let (detached, _) = solver
                .detach_retained_for_check(&snapshot, &control, &[])
                .unwrap();
            detached
                .attach(DisabledCertificateSink, &snapshot, &control)
                .unwrap()
                .purge(&snapshot, &control, |_| Ok(vec![]))
                .unwrap()
        };
        let mut owner = fixture();
        let mut foreign = fixture();
        let occurrence = foreign
            .checked_occurrences(&snapshot)
            .unwrap()
            .occurrence(0)
            .unwrap();
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        match getter {
            0 => assert!(matches!(
                census.source(&occurrence),
                Err(ArtifactError::InvalidRetainedContext)
            )),
            1 => assert!(matches!(
                census.emission(&occurrence),
                Err(ArtifactError::InvalidRetainedContext)
            )),
            2 => assert!(census.occurrence(census.len()).is_none()),
            _ => unreachable!(),
        }
        drop(census);
        assert!(owner.finish_disabled(&snapshot, &control).is_ok());
    }
}

fn borrowed_sink_failure_invalidates_retirement(operation: usize) {
    use sat::certificate::AttachmentSink;
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    for issued in [false, true] {
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let (mut foreign, _) = retirement_barrier_fixture(&snapshot, &control);
        let view = owner.checked_selector_view(&snapshot).unwrap();
        let foreign_view = foreign.checked_selector_view(&snapshot).unwrap();
        let completion = if issued {
            let mut census = owner.checked_occurrences(&snapshot).unwrap();
            accept_retirement_occurrences(&mut census, &snapshot, artifact);
            Some(census.seal_retirement().unwrap())
        } else {
            None
        };
        match operation {
            0 => assert!(owner.certificate().bind_retained_map(view).is_err()),
            1 => assert!(owner
                .certificate()
                .refresh_retained_map(foreign_view)
                .is_err()),
            2 => assert!(owner
                .certificate()
                .schedule_retained_variable(Var(3))
                .is_err()),
            3 => assert!(owner
                .certificate()
                .check_retained_raw(&foreign_view, &[], &[])
                .is_err()),
            4 => assert!(owner.certificate().check_projection_issuer(None).is_err()),
            5 => assert!(owner
                .certificate()
                .project_literal(Var(3).pos().into())
                .is_err()),
            6 => assert!(owner
                .certificate()
                .checked_replay_stamp(&foreign_view)
                .is_none()),
            7 => assert!(owner
                .certificate()
                .check_transient(crate::certify::TransientEvidence {
                    site: crate::certify::TransientSite::TheoryConflict,
                    clause: Box::new([]),
                    payload: crate::certify::TransientPayload::Theory(None),
                })
                .is_err()),
            8 => assert!(owner
                .certificate()
                .check_transient(crate::certify::TransientEvidence {
                    site: crate::certify::TransientSite::ChoiceConflict,
                    clause: Box::new([]),
                    payload: crate::certify::TransientPayload::ExactChoice(None),
                })
                .is_err()),
            9 => {
                owner.certificate().sat_terms[1] = None;
                assert!(owner
                    .certificate()
                    .check_transient(crate::certify::TransientEvidence {
                        site: crate::certify::TransientSite::LearnedClause,
                        clause: sat_clause(&[Var(1).pos()]),
                        payload: crate::certify::TransientPayload::TrustedLearnedClause,
                    })
                    .is_err());
            }
            _ => unreachable!(),
        }
        if let Some(completion) = completion {
            assert!(matches!(
                owner.retire_after_replay(&snapshot, &control, completion),
                Err(sat::transport::CheckedExecutionError::Certificate(_))
            ));
        } else {
            assert!(matches!(
                owner.checked_occurrences(&snapshot),
                Err(sat::transport::CheckedExecutionError::Certificate(_))
            ));
        }
    }
}

#[test]
fn retained_retirement_borrowed_sink_bind_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(0);
}
#[test]
fn retained_retirement_borrowed_sink_refresh_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(1);
}
#[test]
fn retained_retirement_borrowed_sink_schedule_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(2);
}
#[test]
fn retained_retirement_borrowed_sink_raw_issuer_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(3);
}

#[test]
fn retained_retirement_borrowed_sink_projection_issuer_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(4);
}
#[test]
fn retained_retirement_borrowed_sink_projection_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(5);
}

#[test]
fn retained_retirement_borrowed_sink_stamp_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(6);
}

#[test]
fn retained_retirement_borrowed_sink_missing_theory_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(7);
}
#[test]
fn retained_retirement_borrowed_sink_missing_choice_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(8);
}

#[test]
fn retained_retirement_borrowed_sink_missing_alias_revokes_authority() {
    borrowed_sink_failure_invalidates_retirement(9);
}

fn failed_replay_operation_invalidates_owner(operation: usize) {
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";
    let (_session, snapshot, control) = prepared_script(script);
    let (_alien_session, alien, _) = prepared_script(script);
    for issued in [false, true] {
        let (mut purged, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let body = [Var(0).neg(), Var(1).pos(), Var(2).pos()];
        let emission = purged
            .bind_checked_raw_emission(&snapshot, &body, artifact)
            .unwrap();
        let completion = if issued {
            let mut census = purged.checked_occurrences(&snapshot).unwrap();
            accept_retirement_occurrences(&mut census, &snapshot, artifact);
            Some(census.seal_retirement().unwrap())
        } else {
            None
        };
        let storage = purged.replay_storage_for_test();
        match operation {
            0 => assert!(matches!(
                purged.add_checked_raw_emission(&snapshot, emission),
                Err(sat::transport::RetainedTransportError::Preparation(
                    super::super::super::retained::RetainedPreparationError::Aborted(
                        super::super::super::retained::RetainedAbort::FailedOwner
                    )
                ))
            )),
            1 => assert!(purged.bind_certificate_map(&alien).is_err()),
            2 => assert!(purged.refresh_certificate_map(&alien).is_err()),
            3 => assert!(purged.schedule_certificate_variable(Var(3)).is_err()),
            4 => assert!(purged
                .bind_checked_raw_emission(&snapshot, &[Var(3).pos()], artifact)
                .is_err()),
            5 => assert!(purged.bind_certificate_map(&snapshot).is_err()),
            6 => {
                let map = purged.certificate().current_map.take();
                assert!(purged.refresh_certificate_map(&snapshot).is_err());
                purged.certificate().current_map = map;
            }
            7 => assert!(purged.checked_selector_view(&alien).is_err()),
            _ => unreachable!(),
        }
        assert_eq!(purged.replay_storage_for_test(), storage);
        if let Some(completion) = completion {
            let error = purged
                .retire_after_replay(&snapshot, &control, completion)
                .err()
                .unwrap();
            assert!(
                matches!(error, sat::transport::CheckedExecutionError::Certificate(error)
                    if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
            );
        } else {
            let error = purged.checked_occurrences(&snapshot).err().unwrap();
            assert!(
                matches!(error, sat::transport::CheckedExecutionError::Certificate(error)
                    if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
            );
        }
    }
}

#[test]
fn retained_retirement_owner_rejects_after_raw_insertion_failure() {
    failed_replay_operation_invalidates_owner(0);
}

#[test]
fn retained_retirement_owner_rejects_after_map_binding_failure() {
    failed_replay_operation_invalidates_owner(1);
}

#[test]
fn retained_retirement_owner_rejects_after_map_refresh_failure() {
    failed_replay_operation_invalidates_owner(2);
}

#[test]
fn retained_retirement_owner_rejects_after_scheduling_failure() {
    failed_replay_operation_invalidates_owner(3);
}

#[test]
fn retained_retirement_owner_rejects_after_raw_binding_failure() {
    failed_replay_operation_invalidates_owner(4);
}

#[test]
fn retained_retirement_owner_rejects_after_sink_map_binding_failure() {
    failed_replay_operation_invalidates_owner(5);
}

#[test]
fn retained_retirement_owner_rejects_after_sink_map_refresh_failure() {
    failed_replay_operation_invalidates_owner(6);
}

#[test]
fn retained_retirement_owner_rejects_after_selector_view_failure() {
    failed_replay_operation_invalidates_owner(7);
}

type RetirementOwner<'a> = sat::transport::PurgedRetainedSolver<
    'a,
    crate::engine::theory::NoTheory,
    CheckingCertificate<'a>,
>;

fn second_retirement_fixture<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> (RetirementOwner<'a>, ArtifactId, Var) {
    let (mut first, artifact) = retirement_barrier_fixture(snapshot, control);
    let completion = {
        let mut census = first.checked_occurrences(snapshot).unwrap();
        accept_retirement_occurrences(&mut census, snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (solver, activation) = first
        .retire_after_replay(snapshot, control, completion)
        .unwrap();
    let retired = activation.last().unwrap().var();
    let (detached, old) = solver
        .detach_retained_for_check(snapshot, control, &[artifact])
        .unwrap();
    drop(old);
    let mut sink = CheckingCertificate::new(snapshot);
    sink.control = Some(control);
    let mut attached = detached.attach(sink, snapshot, control).unwrap();
    attached.bind_certificate_map(snapshot).unwrap();
    let root = snapshot.assertions()[0].term;
    let args = &snapshot.term(root).unwrap().arguments;
    for (i, term) in [root, args[0], args[1]].into_iter().enumerate() {
        assert!(attached
            .certificate()
            .atom(TermRef::Original(term), Var(i as u32).pos()));
    }
    let purged = attached
        .purge(snapshot, control, |_| Ok(vec![artifact]))
        .unwrap();
    (purged, artifact, retired)
}

#[test]
fn retained_retirement_current_map_refresh_exposes_new_activation() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let (mut purged, artifact, retired) = second_retirement_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (solver, activation) = purged
        .retire_after_replay(&snapshot, &control, completion)
        .unwrap();
    assert_eq!(
        solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .activation(),
        activation
    );
    assert_ne!(activation.last().unwrap().var(), retired);
    for guard in activation {
        assert_eq!(
            solver.certificate.project_literal((!guard).into()),
            Ok(None)
        );
    }
    assert_eq!(
        solver.retired_selector_root_for_test(retired),
        (LBool::True, 0, true, ArtifactId::LOCAL)
    );
}

#[test]
fn retained_retirement_post_continuation_veto_precedes_stop() {
    let (_session, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut purged, artifact, retired) = second_retirement_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    purged.before_retirement_for_test(move |solver| {
        solver.certificate.failure = Some(CertificateOutcome::Rejected(
            crate::certify::CertificateError::InvalidDefinition,
        ));
        cancellation.cancel();
    });
    let observed = std::rc::Rc::new(std::cell::Cell::new(false));
    let witness = observed.clone();
    purged.after_retirement_for_test(move |solver| {
        assert_eq!(
            solver.retired_selector_root_for_test(retired),
            (LBool::True, 0, true, ArtifactId::LOCAL)
        );
        witness.set(true);
    });
    assert!(matches!(
        purged.retire_after_replay(&snapshot, &control, completion),
        Err(sat::transport::CheckedExecutionError::Certificate(failure))
            if failure == crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            )
    ));
    assert!(observed.get());
}

#[test]
fn retained_retirement_post_continuation_stop_refuses_solver() {
    let (_session, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut purged, artifact, retired) = second_retirement_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let observed = std::rc::Rc::new(std::cell::Cell::new(false));
    let witness = observed.clone();
    purged.after_retirement_for_test(move |solver| {
        assert_eq!(
            solver.retired_selector_root_for_test(retired),
            (LBool::True, 0, true, ArtifactId::LOCAL)
        );
        witness.set(true);
        cancellation.cancel();
    });
    assert!(matches!(
        purged.retire_after_replay(&snapshot, &control, completion),
        Err(sat::transport::CheckedExecutionError::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    ));
    assert!(observed.get());
}

#[test]
fn retained_retirement_post_continuation_pending_veto_precedes_stop() {
    let (_session, snapshot, _) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut purged, artifact, retired) = second_retirement_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let failure = crate::certify::TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    );
    let observed = std::rc::Rc::new(std::cell::Cell::new(false));
    let witness = observed.clone();
    purged.after_retirement_for_test(move |solver| {
        assert_eq!(
            solver.retired_selector_root_for_test(retired),
            (LBool::True, 0, true, ArtifactId::LOCAL)
        );
        witness.set(true);
        solver.latch_retirement_failure_for_test(failure);
        cancellation.cancel();
    });
    assert!(matches!(
        purged.retire_after_replay(&snapshot, &control, completion),
        Err(sat::transport::CheckedExecutionError::Certificate(error)) if error == failure
    ));
    assert!(observed.get());
}

#[test]
fn retained_retirement_disabled_map_error_preserves_owner() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)",
    );
    let mut solver =
        Solver::new_with_certificate(crate::engine::theory::NoTheory, DisabledCertificateSink);
    for _ in 0..3 {
        solver.new_var();
    }
    solver.add_clause(&[Var(0).neg(), Var(1).pos(), Var(2).pos()]);
    let (detached, _) = solver
        .detach_retained_for_check(&snapshot, &control, &[])
        .unwrap();
    let mut attached = detached
        .attach(DisabledCertificateSink, &snapshot, &control)
        .unwrap();
    assert!(attached.bind_certificate_map(&snapshot).is_err());
    assert!(attached.refresh_certificate_map(&snapshot).is_err());
    assert!(attached.schedule_certificate_variable(Var(0)).is_err());
    assert!(attached
        .bind_checked_raw_emission(&snapshot, &[Var(3).pos()], ArtifactId::LOCAL)
        .is_err());
    let purged = attached.purge(&snapshot, &control, |_| Ok(vec![])).unwrap();
    let (_, activation) = purged.finish_disabled(&snapshot, &control).unwrap();
    assert!(!activation.is_empty());
}
