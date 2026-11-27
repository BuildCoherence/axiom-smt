use super::*;
use crate::engine::retained::{
    ReplayIncompatibility, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::transport::RetainedTransportError;

#[test]
fn retained_checked_prepare_checker_veto_precedes_graph_and_stop() {
    for cancel in [false, true] {
        let (_session, snapshot, _) = prepared_script(RETAINED_GRAPH_SCRIPT);
        let cancellation = crate::query::CancellationToken::new();
        let control = CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(cancellation.clone()),
            ..crate::query::CheckLimits::default()
        });
        let mut producer = retained_graph_producer(&snapshot, &control);
        let key = retained_graph_key(&producer, Operator::And);
        producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
        let mut certificate = CheckingCertificate::new(&snapshot);
        certificate.control = Some(&control);
        assert!(!certificate.atom(
            TermRef::Original(snapshot.assertions()[0].term),
            Var(1).pos(),
        ));
        let veto = crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition,
        );
        assert_eq!(
            sat::certificate::AttachmentSink::attachment_failure(&certificate),
            Some(veto),
        );
        let mut owner = retained_graph_owner_with_certificate(certificate, producer);
        let transaction = owner
            .solver
            .initialize_empty_retained_for_test(&snapshot)
            .unwrap();
        let before = owner.solver.replay_storage_for_test();
        let steps = owner.solver.certificate.checker.emitted_step_count();
        if cancel {
            cancellation.cancel();
        }
        assert_eq!(
            owner.prepare_transaction(&snapshot, &transaction, &control),
            Err(RetainedTransportError::Certificate(veto)),
        );
        assert_eq!(owner.solver.replay_storage_for_test(), before);
        assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
        let live = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            owner.prepare_transaction(&snapshot, &transaction, &live),
            Err(RetainedTransportError::Certificate(veto)),
        );
    }
}

#[test]
fn retained_checked_prepare_checker_veto_precedes_full_policy() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let producer = retained_graph_producer(&snapshot, &control);
    let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    certificate.control = Some(&control);
    assert!(!certificate.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(1).pos(),
    ));
    let veto = crate::certify::TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    );
    assert_eq!(
        sat::certificate::AttachmentSink::attachment_failure(&certificate),
        Some(veto)
    );
    let mut owner = retained_graph_owner_with_certificate(certificate, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let before = owner.solver.replay_storage_for_test();
    let steps = owner.solver.certificate.checker.emitted_step_count();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Certificate(veto)),
    );
    assert_eq!(owner.solver.replay_storage_for_test(), before);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
}

#[test]
fn retained_checked_prepare_pending_producer_precedes_graph() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.control = Some(&control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    assert!(certificate.local_truth(&snapshot, Var(0).pos(), &metadata));
    assert!(!certificate.ready_for_search());
    assert_eq!(
        sat::certificate::AttachmentSink::attachment_latched_failure(&certificate),
        None
    );
    assert_eq!(
        sat::certificate::AttachmentSink::attachment_failure(&certificate),
        Some(crate::certify::TransientCertificateFailure::MISSING_PAYLOAD)
    );
    let mut owner = retained_graph_owner_with_certificate(certificate, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let before = owner.solver.replay_storage_for_test();
    let steps = owner.solver.certificate.checker.emitted_step_count();
    let pending_count = owner.solver.certificate.pending.len();
    let pending_id = owner.solver.certificate.pending.front().unwrap().0;
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Certificate(
            crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
        )),
    );
    assert_eq!(owner.solver.replay_storage_for_test(), before);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
    assert!(!owner.solver.certificate.before_clause(
        &[Var(0).pos()],
        ClauseSource::LocalTruth,
        ArtifactId::LOCAL
    ));
    assert!(!owner.solver.certificate.ready_for_search());
    assert_eq!(owner.solver.certificate.pending.len(), pending_count);
    let pending = owner.solver.certificate.pending.front().unwrap();
    assert_eq!(pending.0, pending_id);
    assert_eq!(pending.1, ClauseSource::LocalTruth);
    assert!(pending.2.matches(&[Var(0).pos()]));
    assert!(matches!(
        owner.solver.transport_health(&control),
        Err(RetainedTransportError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
}

#[test]
fn retained_checked_prepare_stored_checker_stop_precedes_graph() {
    let (_session, snapshot, live) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let old_control = CheckControl::new(&crate::query::CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..crate::query::CheckLimits::default()
    });
    let mut producer = retained_graph_producer(&snapshot, &live);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.control = Some(&old_control);
    cancellation.cancel();
    assert!(!certificate.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos(),
    ));
    assert_eq!(
        sat::certificate::AttachmentSink::attachment_stop(&certificate),
        Some(StopReason::Cancelled)
    );
    let mut owner = retained_graph_owner_with_certificate(certificate, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let before = owner.solver.replay_storage_for_test();
    let steps = owner.solver.certificate.checker.emitted_step_count();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &live),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::Cancelled))
        )),
    );
    assert_eq!(owner.solver.replay_storage_for_test(), before);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
    assert!(matches!(
        owner.solver.transport_health(&live),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::Cancelled))
        ))
    ));
}

#[test]
fn retained_checked_detach_full_policy_precedes_graph() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    let owner = retained_graph_owner_with_certificate(certificate, producer);
    assert!(matches!(
        owner.detach_for_check(&snapshot, &control),
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::UnsupportedPolicy
            ))
        ))
    ));
}

#[test]
fn retained_checked_prepare_graph_rejects_before_mutation_and_revokes_owner() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let mut owner = retained_graph_checked_owner(&snapshot, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let before = owner.solver.replay_storage_for_test();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::InvalidRecipe,
            ))
        ))
    );
    assert_eq!(owner.solver.replay_storage_for_test(), before);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
    assert!(matches!(
        owner.solver.transport_health(&control),
        Err(sat::transport::RetainedTransportError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Certificate(
            crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
        ))
    );
}

#[test]
fn retained_checked_prepare_existing_failure_revokes_owner() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let solver = Solver::new_with_certificate(
        TheoryHub::new_uf_only(),
        CheckingCertificate::new(&snapshot),
    );
    let mut owner: RetainedEngine<CheckingCertificate<'_>> =
        RetainedEngine::from_solver(solver, Var(0).pos());
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    );
    assert!(matches!(
        owner.solver.transport_health(&control),
        Err(sat::transport::RetainedTransportError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
}

#[test]
fn retained_checked_prepare_full_policy_rejects_before_mutation() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    let solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let mut owner: RetainedEngine<CheckingCertificate<'_, sat::certificate::ProofIds>> =
        RetainedEngine::from_solver(solver, Var(0).pos());
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let before = owner.solver.replay_storage_for_test();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::UnsupportedPolicy,
            ))
        ))
    );
    assert_eq!(owner.solver.replay_storage_for_test(), before);
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
    assert!(owner.solver.transport_health(&control).is_err());
}

#[test]
fn retained_disabled_prepare_graph_preserves_owner() {
    let (_session, snapshot, control) =
        prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let mut owner: RetainedEngine = RetainedEngine::new(DisabledCertificateSink);
    let transaction = owner
        .solver
        .begin_retained_check(&snapshot, &control)
        .unwrap();
    assert!(owner
        .prepare_transaction(&snapshot, &transaction, &control)
        .is_ok());
    assert!(owner.solver.transport_health(&control).is_ok());
}

#[test]
fn retained_checked_prepare_stop_revokes_owner() {
    let (_session, snapshot, _) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let cancellation = crate::query::CancellationToken::new();
    let limits = crate::query::CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..crate::query::CheckLimits::default()
    };
    let control = CheckControl::new(&limits);
    let solver = Solver::new_with_certificate(
        TheoryHub::new_uf_only(),
        CheckingCertificate::new(&snapshot),
    );
    let mut owner: RetainedEngine<CheckingCertificate<'_>> =
        RetainedEngine::from_solver(solver, Var(0).pos());
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    cancellation.cancel();
    assert!(matches!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
        ))
    ));
    let live = CheckControl::new(&crate::query::CheckLimits::default());
    assert!(matches!(
        owner.solver.transport_health(&live),
        Err(sat::transport::RetainedTransportError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
}

#[test]
fn retained_disabled_prepare_graph_rejection_preserves_owner() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut owner = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&owner, Operator::And);
    let original = owner.recipes[&key].prerequisites.clone();
    owner.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let transaction = owner
        .solver
        .begin_retained_check(&snapshot, &control)
        .unwrap();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidRoot)
        ))
    );
    assert!(owner.solver.transport_health(&control).is_ok());
    owner.recipes.get_mut(&key).unwrap().prerequisites = original;
    assert!(owner
        .prepare_transaction(&snapshot, &transaction, &control)
        .is_ok());
}

#[test]
fn retained_checked_prepare_revocation_precedes_later_stop() {
    let (_session, snapshot, live) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let solver = Solver::new_with_certificate(
        TheoryHub::new_uf_only(),
        CheckingCertificate::new(&snapshot),
    );
    let mut owner: RetainedEngine<CheckingCertificate<'_>> =
        RetainedEngine::from_solver(solver, Var(0).pos());
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &live),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    );
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&crate::query::CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..crate::query::CheckLimits::default()
    });
    cancellation.cancel();
    assert!(matches!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Certificate(error))
            if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
    ));
}

#[test]
fn retained_checked_prepare_graph_rejection_revokes_checker_and_owner() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let mut certificate = CheckingCertificate::new(&snapshot);
    certificate.control = Some(&control);
    let mut owner = retained_graph_owner_with_certificate(certificate, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let storage = owner.solver.replay_storage_for_test();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::InvalidRecipe
            ))
        ))
    );
    let emitted = owner.solver.certificate.checker.emitted_step_count();
    let issued = owner.solver.certificate.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos(),
    );
    assert!(
        !issued,
        "borrowed preparation rejection left real checker issuance live"
    );
    assert_eq!(
        owner.solver.certificate.checker.emitted_step_count(),
        emitted
    );
    assert_eq!(owner.solver.replay_storage_for_test(), storage);
    // Replace only the sink to isolate the owner's latch from the sink veto.
    let mut replacement = CheckingCertificate::new(&snapshot);
    replacement.control = Some(&control);
    assert!(replacement.ready_for_search());
    owner.solver.certificate = replacement;
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    );
    assert_eq!(owner.solver.replay_storage_for_test(), storage);
}

#[test]
fn retained_checked_prepare_full_malformed_graph_policy_first() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    let mut owner = retained_graph_owner_with_certificate(certificate, producer);
    let transaction = owner
        .solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let storage = owner.solver.replay_storage_for_test();
    let emitted = owner.solver.certificate.checker.emitted_step_count();
    assert_eq!(
        owner.prepare_transaction(&snapshot, &transaction, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::UnsupportedPolicy
            ))
        ))
    );
    assert_eq!(owner.solver.replay_storage_for_test(), storage);
    assert_eq!(
        owner.solver.certificate.checker.emitted_step_count(),
        emitted
    );
    assert!(owner.solver.certificate.failed());
}
