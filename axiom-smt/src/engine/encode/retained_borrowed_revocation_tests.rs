use super::*;
use crate::engine::sat::certificate::AttachmentSink;

const BORROWED_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn borrowed_definition(
    sink: &mut CheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
) -> crate::certify::CertificateStep {
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let scope = sink.scope(snapshot, &metadata).unwrap();
    sink.builder.step(CertificateRule::SatDefinition {
        term: TermRef::Original(snapshot.assertions()[0].term),
        variable: 0,
        direction: DefinitionDirection::Forward,
        auxiliaries: Box::new([]),
        clauses: Box::new([sat_clause(&borrowed_body())]),
        scope,
    })
}

fn borrowed_body() -> [Lit; 3] {
    [Var(0).neg(), Var(1).pos(), Var(2).pos()]
}

fn borrowed_issuance(
    sink: &mut CheckingCertificate<'_>,
    view: &sat::retained::CheckedSelectorView,
    step: crate::certify::CertificateStep,
    artifact: ArtifactId,
) -> (bool, bool, bool) {
    let stamp = sink.checked_replay_stamp(view).is_some();
    let accepted = sink
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_some();
    let consumed = sink.before_clause(&borrowed_body(), ClauseSource::BooleanDefinition, artifact);
    let receipt = sink
        .check_raw_clause(&sat_clause(&borrowed_body()), &sat_clause(&borrowed_body()))
        .is_ok();
    (stamp, accepted, consumed && receipt)
}

fn borrowed_attached<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> (
    sat::transport::AttachedRetainedSolver<
        'a,
        crate::engine::theory::NoTheory,
        CheckingCertificate<'a>,
    >,
    ArtifactId,
) {
    let (mut attached, artifact) = retained_checked_attachment_fixture(snapshot, control);
    attached.bind_certificate_map(snapshot).unwrap();
    let root = snapshot.assertions()[0].term;
    let args = &snapshot.term(root).unwrap().arguments;
    for (index, term) in [root, args[0], args[1]].into_iter().enumerate() {
        assert!(attached
            .certificate()
            .atom(TermRef::Original(term), Var(index as u32).pos()));
    }
    (attached, artifact)
}

fn borrowed_getter_rejection(operation: usize) {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let (mut foreign, _) = retirement_barrier_fixture(&snapshot, &control);
    let foreign_occurrence = foreign
        .checked_occurrences(&snapshot)
        .unwrap()
        .occurrence(0)
        .unwrap();
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    let storage = owner.replay_storage_for_test();
    {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        assert!(census.len() > 0);
        match operation {
            0 => assert!(census.occurrence(census.len()).is_none()),
            1 => assert!(census.source(&foreign_occurrence).is_err()),
            2 => assert!(census.emission(&foreign_occurrence).is_err()),
            _ => unreachable!(),
        }
    }
    let issued = borrowed_issuance(owner.certificate(), &view, step, artifact);
    assert_eq!(owner.replay_storage_for_test(), storage);
    assert_eq!(issued, (false, false, false));
}

#[test]
fn retained_borrowed_occurrence_none_revokes_checker_issuance() {
    borrowed_getter_rejection(0);
}

#[test]
fn retained_borrowed_source_foreign_revokes_checker_issuance() {
    borrowed_getter_rejection(1);
}

#[test]
fn retained_borrowed_emission_foreign_revokes_checker_issuance() {
    borrowed_getter_rejection(2);
}

#[test]
fn retained_borrowed_unconsumed_seal_revokes_checker_issuance() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    let storage = owner.replay_storage_for_test();
    let census = owner.checked_occurrences(&snapshot).unwrap();
    assert!(census.len() > 0);
    assert!(matches!(
        census.seal_retirement(),
        Err(sat::transport::CheckedExecutionError::FailedOwner)
    ));
    let issued = borrowed_issuance(owner.certificate(), &view, step, artifact);
    assert_eq!(owner.replay_storage_for_test(), storage);
    assert_eq!(issued, (false, false, false));
}

#[test]
fn retained_borrowed_direct_census_foreign_capture_revokes_checker_issuance() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (_foreign_session, foreign, _) = prepared_script(BORROWED_SCRIPT);
    let mut certificate = CheckingCertificate::new(&snapshot);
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
    solver.certificate.bind_current_map(view.clone()).unwrap();
    let root = snapshot.assertions()[0].term;
    let args = &snapshot.term(root).unwrap().arguments;
    for (index, term) in [root, args[0], args[1]].into_iter().enumerate() {
        assert!(solver
            .certificate
            .atom(TermRef::Original(term), Var(index as u32).pos()));
    }
    let step = borrowed_definition(&mut solver.certificate, &snapshot);
    let storage = solver.replay_storage_for_test();
    assert!(matches!(
        solver.checked_occurrences(&foreign, &transaction, &control),
        Err(
            super::super::super::retained::RetainedPreparationError::Aborted(
                super::super::super::retained::RetainedAbort::FailedOwner
            )
        )
    ));
    let issued = borrowed_issuance(&mut solver.certificate, &view, step, ArtifactId::LOCAL);
    assert_eq!(solver.replay_storage_for_test(), storage);
    assert_eq!(issued, (false, false, false));
    // The failed owner must also revoke a replacement sink on its direct early return.
    let mut replacement = CheckingCertificate::new(&snapshot);
    replacement.control = Some(&control);
    replacement.bind_current_map(view.clone()).unwrap();
    for (index, term) in [root, args[0], args[1]].into_iter().enumerate() {
        assert!(replacement.atom(TermRef::Original(term), Var(index as u32).pos()));
    }
    assert!(replacement.ready_for_search());
    solver.certificate = replacement;
    let step = borrowed_definition(&mut solver.certificate, &snapshot);
    assert!(matches!(
        solver.checked_occurrences(&snapshot, &transaction, &control),
        Err(
            super::super::super::retained::RetainedPreparationError::Aborted(
                super::super::super::retained::RetainedAbort::FailedOwner
            )
        )
    ));
    assert_eq!(
        borrowed_issuance(&mut solver.certificate, &view, step, ArtifactId::LOCAL),
        (false, false, false)
    );
}

#[test]
fn retained_borrowed_attached_census_stop_revokes_checker_issuance() {
    let (_session, snapshot, _) = prepared_script(BORROWED_SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut owner, artifact) = borrowed_attached(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    cancellation.cancel();
    assert!(matches!(
        owner.checked_occurrences(&snapshot),
        Err(sat::transport::CheckedExecutionError::Stopped(
            StopReason::Cancelled
        ))
    ));
    assert_eq!(
        borrowed_issuance(owner.certificate(), &view, step, artifact),
        (false, false, false)
    );
}

#[test]
fn retained_borrowed_purged_census_stop_revokes_checker_issuance() {
    let (_session, snapshot, _) = prepared_script(BORROWED_SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    cancellation.cancel();
    assert!(matches!(
        owner.checked_occurrences(&snapshot),
        Err(sat::transport::CheckedExecutionError::Stopped(
            StopReason::Cancelled
        ))
    ));
    assert_eq!(
        borrowed_issuance(owner.certificate(), &view, step, artifact),
        (false, false, false)
    );
}

fn borrowed_replay_rejection(operation: usize) {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (_foreign_session, foreign, _) = prepared_script(BORROWED_SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    let storage = owner.replay_storage_for_test();
    match operation {
        0 => assert!(owner.checked_selector_view(&foreign).is_err()),
        1 => assert!(owner
            .bind_checked_raw_emission(&snapshot, &[Var(3).pos()], artifact)
            .is_err()),
        _ => unreachable!(),
    }
    let issued = borrowed_issuance(owner.certificate(), &view, step, artifact);
    assert_eq!(owner.replay_storage_for_test(), storage);
    assert_eq!(issued, (false, false, false));
}

#[test]
fn retained_borrowed_invalid_descriptor_revokes_checker_issuance() {
    borrowed_replay_rejection(0);
}

#[test]
fn retained_borrowed_invalid_raw_emission_revokes_checker_issuance() {
    borrowed_replay_rejection(1);
}

#[test]
fn retained_borrowed_positive_checker_issuance_uses_real_definition_and_receipt() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    let step = borrowed_definition(owner.certificate(), &snapshot);
    let storage = owner.replay_storage_for_test();
    assert_eq!(
        borrowed_issuance(owner.certificate(), &view, step, artifact),
        (true, true, true)
    );
    assert!(owner.certificate().ready_for_search());
    assert_eq!(owner.replay_storage_for_test(), storage);
}

fn borrowed_disabled<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> sat::transport::PurgedRetainedSolver<
    'a,
    crate::engine::theory::NoTheory,
    DisabledCertificateSink,
> {
    let mut solver =
        Solver::new_with_certificate(crate::engine::theory::NoTheory, DisabledCertificateSink);
    for _ in 0..3 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    solver.add_clause(&borrowed_body());
    let (detached, _) = solver
        .detach_retained_for_check(snapshot, control, &[])
        .unwrap();
    detached
        .attach(DisabledCertificateSink, snapshot, control)
        .unwrap()
        .purge(snapshot, control, |_| Ok(vec![]))
        .unwrap()
}

#[test]
fn retained_borrowed_disabled_getter_rejection_preserves_actual_owner() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    for operation in 0..3 {
        let mut owner = borrowed_disabled(&snapshot, &control);
        let mut foreign = borrowed_disabled(&snapshot, &control);
        let foreign_occurrence = foreign
            .checked_occurrences(&snapshot)
            .unwrap()
            .occurrence(0)
            .unwrap();
        {
            let mut census = owner.checked_occurrences(&snapshot).unwrap();
            match operation {
                0 => assert!(census.occurrence(census.len()).is_none()),
                1 => assert!(census.source(&foreign_occurrence).is_err()),
                2 => assert!(census.emission(&foreign_occurrence).is_err()),
                _ => unreachable!(),
            }
        }
        assert!(owner.finish_disabled(&snapshot, &control).is_ok());
    }
}

#[test]
fn retained_borrowed_disabled_descriptor_rejection_preserves_actual_owner() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    let (_foreign_session, foreign, _) = prepared_script(BORROWED_SCRIPT);
    let mut owner = borrowed_disabled(&snapshot, &control);
    assert!(owner.checked_selector_view(&foreign).is_err());
    assert!(owner.finish_disabled(&snapshot, &control).is_ok());
}

#[test]
fn retained_borrowed_disabled_approval_rejection_preserves_actual_owner() {
    let (_session, snapshot, control) = prepared_script(BORROWED_SCRIPT);
    for checked in [false, true] {
        for duplicate in [false, true] {
            let mut owner = borrowed_disabled(&snapshot, &control);
            {
                let mut census = owner.checked_occurrences(&snapshot).unwrap();
                let rejected = if duplicate {
                    let first = census.occurrence(0).unwrap();
                    let duplicate = census.occurrence(0).unwrap();
                    census.approve(first).unwrap();
                    duplicate
                } else {
                    census.invalid_occurrence_for_test()
                };
                if checked {
                    assert!(matches!(
                        census.approve_checked(rejected),
                        Err(sat::transport::CheckedExecutionError::Artifact(
                            crate::engine::artifact::ArtifactError::InvalidRetainedContext
                        ))
                    ));
                } else {
                    assert!(matches!(
                        census.approve(rejected),
                        Err(sat::retained::CheckedOccurrenceError::Preparation(
                            crate::engine::retained::RetainedPreparationError::Rejected(
                                crate::engine::retained::ReuseRejection::Artifact(
                                    crate::engine::artifact::ArtifactError::InvalidRetainedContext
                                )
                            )
                        ))
                    ));
                }
            }
            assert!(owner.finish_disabled(&snapshot, &control).is_ok());
        }
    }
}
