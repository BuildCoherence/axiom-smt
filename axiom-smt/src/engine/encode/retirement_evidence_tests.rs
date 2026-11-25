use super::*;
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use sat::certificate::AttachmentSink;
use sat::transport::CheckedExecutionError;

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn completion(
    owner: &mut sat::transport::PurgedRetainedSolver<
        '_,
        crate::engine::theory::NoTheory,
        CheckingCertificate<'_>,
    >,
    snapshot: &QuerySnapshot,
    artifact: ArtifactId,
) -> sat::retained::RetirementCompletion {
    let mut census = owner.checked_occurrences(snapshot).unwrap();
    assert_eq!(census.len(), 1);
    accept_retirement_occurrences(&mut census, snapshot, artifact);
    census.seal_retirement().unwrap()
}

#[test]
fn retained_retirement_exact_record_fields_reject_sealed_evidence_corruption() {
    for field in 0..6 {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let before = owner.replay_storage_for_test();
        let mut seal = completion(&mut owner, &snapshot, artifact);
        seal.corrupt_record_for_test(field);
        assert!(
            matches!(
                owner.retire_after_replay(&snapshot, &control, seal),
                Err(CheckedExecutionError::FailedOwner)
            ),
            "field={field}, storage={before:?}"
        );
    }
}

#[test]
fn retained_retirement_exact_record_ancestry_rejects_foreign_support() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_other_session, other_snapshot, other_control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let (mut other, other_artifact) = retirement_barrier_fixture(&other_snapshot, &other_control);
    let mut seal = completion(&mut owner, &snapshot, artifact);
    let alien = completion(&mut other, &other_snapshot, other_artifact);
    seal.replace_ancestry_for_test(alien);
    assert!(matches!(
        owner.retire_after_replay(&snapshot, &control, seal),
        Err(CheckedExecutionError::FailedOwner)
    ));
}

#[test]
fn retained_retirement_exact_census_and_record_views_reject_corruption() {
    for field in 0..3 {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let seal = completion(&mut owner, &snapshot, artifact);
        let mut actual = owner.checked_occurrences(&snapshot).unwrap();
        actual.corrupt_view_for_test(field);
        assert_eq!(
            seal.validate_for_test(&mut actual),
            Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            )),
            "field={field}"
        );
    }
}

#[test]
fn retained_retirement_record_poll_precedes_mismatched_evidence() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let mut seal = completion(&mut owner, &snapshot, artifact);
    seal.corrupt_record_for_test(0);
    let mut actual = owner.checked_occurrences(&snapshot).unwrap();
    cancellation.cancel();
    assert_eq!(
        seal.validate_for_test(&mut actual),
        Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
            StopReason::Cancelled
        )))
    );
}

#[test]
fn retained_retirement_validate_requires_current_checker_stamp() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let seal = completion(&mut owner, &snapshot, artifact);
    let mut actual = owner.checked_occurrences(&snapshot).unwrap();
    actual.certificate().current_map = None;
    assert_eq!(
        seal.validate_for_test(&mut actual),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    );
}

#[test]
fn retained_retirement_stamp_rejects_failure_stop_receipt_and_foreign_issuer() {
    for state in 0..5 {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let _seal = completion(&mut owner, &snapshot, artifact);
        let (mut other, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut view = owner.checked_selector_view(&snapshot).unwrap();
        match state {
            0 => {
                owner.certificate().failure = Some(CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition,
                ))
            }
            1 => owner.certificate().stopped = Some(StopReason::Cancelled),
            2 => owner.certificate().raw_pending = Some(vec![Var(0).pos()]),
            3 => view = other.checked_selector_view(&snapshot).unwrap(),
            4 => owner.certificate().current_map = None,
            _ => unreachable!(),
        }
        assert!(
            owner.certificate().checked_replay_stamp(&view).is_none(),
            "state={state}"
        );
    }
}

#[test]
fn retained_retirement_seal_preserves_certificate_and_stop_causes() {
    for state in 0..3 {
        let (_session, snapshot, _) = prepared_script(SCRIPT);
        let cancellation = crate::query::CancellationToken::new();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation.clone()),
            ..CheckLimits::default()
        });
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let mut actual = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut actual, &snapshot, artifact);
        let failure = crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition,
        );
        match state {
            0 => {
                actual.certificate().failure = Some(CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition,
                ))
            }
            1 => actual.certificate().stopped = Some(StopReason::Cancelled),
            2 => cancellation.cancel(),
            _ => unreachable!(),
        }
        let error = actual.seal_retirement().err().unwrap();
        assert_eq!(
            error,
            if state == 0 {
                CheckedExecutionError::Certificate(failure)
            } else {
                CheckedExecutionError::Stopped(StopReason::Cancelled)
            },
            "state={state}"
        );
    }
}

#[test]
fn retained_retirement_seal_requires_healthy_owner_and_current_stamp() {
    for missing_stamp in [false, true] {
        let (_session, snapshot, control) = prepared_script(SCRIPT);
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let mut actual = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut actual, &snapshot, artifact);
        if missing_stamp {
            actual.certificate().current_map = None;
        } else {
            actual.invalidate_owner_for_test();
        }
        assert!(matches!(
            actual.seal_retirement(),
            Err(CheckedExecutionError::FailedOwner)
        ));
    }
}

#[test]
fn retained_retirement_foreign_transaction_owner_already_has_census_revision() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let seal = completion(&mut owner, &snapshot, artifact);
    let (mut other, other_artifact) = retirement_barrier_fixture(&snapshot, &control);
    let _other_seal = completion(&mut other, &snapshot, other_artifact);
    assert!(matches!(
        other.retire_after_replay(&snapshot, &control, seal),
        Err(CheckedExecutionError::FailedOwner)
    ));
}

#[test]
fn retained_retirement_full_policy_rejects_populated_bound_storage_before_reset() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let mut certificate = CheckingCertificate::<sat::certificate::ProofIds>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Full,
    );
    certificate.control = Some(&control);
    let mut solver = Solver::new_with_certificate(crate::engine::theory::NoTheory, certificate);
    for _ in 0..3 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    let root = snapshot.assertions()[0].term;
    let arguments = &snapshot.term(root).unwrap().arguments;
    for (variable, term) in [root, arguments[0], arguments[1]].into_iter().enumerate() {
        assert!(solver
            .certificate
            .atom(TermRef::Original(term), Var(variable as u32).pos()));
    }
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let artifact = solver.admit_artifact(&snapshot, metadata.clone()).unwrap();
    let body = [Var(0).neg(), Var(1).pos(), Var(2).pos()];
    let scope = solver.certificate.scope(&snapshot, &metadata).unwrap();
    let step = solver
        .certificate
        .builder
        .step(CertificateRule::SatDefinition {
            term: TermRef::Original(root),
            variable: 0,
            direction: DefinitionDirection::Forward,
            auxiliaries: Box::new([]),
            clauses: Box::new([sat_clause(&body)]),
            scope,
        });
    assert!(solver
        .certificate
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_some());
    assert!(solver
        .certificate
        .before_clause(&body, ClauseSource::BooleanDefinition, artifact));
    solver.add_clause_with_artifact(&body, artifact).unwrap();
    assert!(solver.certificate.ready_for_search());
    let before = solver.consumers_for_test();
    let epoch = solver.certificate.checker.emitted_step_count();
    let terms = solver.certificate.sat_terms.clone();
    let accepted = solver.certificate.accepted_clause_keys.clone();
    assert!(epoch > 0);
    assert!(!accepted.is_empty());
    assert_eq!(
        solver.certificate.preflight_replay_policy(),
        Err(super::super::super::retained::ReplayIncompatibility::UnsupportedPolicy)
    );
    assert_eq!(solver.consumers_for_test(), before);
    assert_eq!(solver.certificate.checker.emitted_step_count(), epoch);
    assert_eq!(solver.certificate.sat_terms, terms);
    assert_eq!(solver.certificate.accepted_clause_keys, accepted);
    assert!(solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .same_check(&view));
    assert!(matches!(
        solver.detach_retained_for_check(&snapshot, &control, &[artifact]),
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(
                super::super::super::retained::ReuseRejection::CheckedReplay(
                    super::super::super::retained::ReplayIncompatibility::UnsupportedPolicy
                )
            )
        ))
    ));
}
