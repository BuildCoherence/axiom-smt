use super::*;
use crate::engine::artifact::ArtifactError;
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use sat::transport::CheckedExecutionError;

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

#[test]
fn retained_retirement_census_preserves_artifact_failure() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut purged, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (mut solver, _) = purged
        .retire_after_replay(&snapshot, &control, completion)
        .unwrap();
    let transaction = solver.consuming_retained_transaction_for_test();
    solver.corrupt_retained_consumer_artifact_for_test();
    let result = solver
        .checked_occurrences(&snapshot, &transaction, &control)
        .map_err(CheckedExecutionError::<crate::certify::TransientCertificateFailure>::from);
    assert_eq!(
        result.err(),
        Some(CheckedExecutionError::Artifact(
            ArtifactError::UnknownArtifactId(u32::MAX - 1)
        ))
    );
}

#[test]
fn retained_retirement_capacity_failure_preserves_checked_abort() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut purged, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (mut solver, _) = purged
        .retire_after_replay(&snapshot, &control, completion)
        .unwrap();
    solver.exhaust_retained_ordinals_for_test();
    let result = solver
        .detach_retained_for_check(&snapshot, &control, &[artifact])
        .map_err(CheckedExecutionError::from);
    assert!(matches!(
        result,
        Err(CheckedExecutionError::IdentityCapacity)
    ));
}

#[test]
fn retained_retirement_direct_census_refuses_failed_owner() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut purged, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (mut solver, _) = purged
        .retire_after_replay(&snapshot, &control, completion)
        .unwrap();
    let transaction = solver.consuming_retained_transaction_for_test();
    solver.invalidate_retained_owner_for_test();
    assert!(matches!(
        solver.checked_occurrences(&snapshot, &transaction, &control),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
}

#[test]
fn retained_retirement_direct_census_reports_consumed_abort() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut purged, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = purged.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (mut solver, _) = purged
        .retire_after_replay(&snapshot, &control, completion)
        .unwrap();
    let transaction = solver.consuming_retained_transaction_for_test();
    solver.corrupt_retained_consumer_artifact_for_test();
    let result = solver.checked_occurrences(&snapshot, &transaction, &control);
    assert_eq!(
        result.err(),
        Some(RetainedPreparationError::Aborted(RetainedAbort::Artifact(
            ArtifactError::UnknownArtifactId(u32::MAX - 1)
        )))
    );
}
