use super::*;
use sat::certificate::ConsumptionError;
use sat::retained::CheckedOccurrenceError;
use sat::transport::CheckedExecutionError;

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn injected_failure() -> crate::certify::TransientCertificateFailure {
    crate::certify::TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    )
}

#[test]
fn retained_retirement_approval_veto_precedes_bound_cancel_and_keeps_receipt() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let before = owner.replay_storage_for_test();
    {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        let occurrence = census.occurrence(0).unwrap();
        let body = census.emission(&occurrence).unwrap().semantic().to_vec();
        retained_checked_definition(census.certificate(), &snapshot, &body, artifact);
        let pending = census.certificate().raw_pending.clone();
        assert!(pending.is_some());
        census.certificate().failure = Some(CertificateOutcome::Rejected(
            crate::certify::CertificateError::InvalidDefinition,
        ));
        cancellation.cancel();
        assert!(matches!(
            census.approve(occurrence),
            Err(CheckedOccurrenceError::Consumption(ConsumptionError::Certificate(failure)))
                if failure == injected_failure()
        ));
        assert_eq!(census.certificate().raw_pending, pending);
    }
    assert_eq!(owner.replay_storage_for_test(), before);
}

#[test]
fn retained_retirement_census_veto_precedes_bound_cancel() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (mut owner, _) = retirement_barrier_fixture(&snapshot, &control);
    owner.certificate().failure = Some(CertificateOutcome::Rejected(
        crate::certify::CertificateError::InvalidDefinition,
    ));
    cancellation.cancel();
    assert!(matches!(
        owner.checked_occurrences(&snapshot),
        Err(CheckedExecutionError::Certificate(failure)) if failure == injected_failure()
    ));
}

#[test]
fn retained_retirement_census_failure_poisons_new_and_previously_issued_authority() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    for issued in [false, true] {
        for veto in [false, true] {
            let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
            let completion = if issued {
                let mut census = owner.checked_occurrences(&snapshot).unwrap();
                accept_retirement_occurrences(&mut census, &snapshot, artifact);
                Some(census.seal_retirement().unwrap())
            } else {
                None
            };
            let before = owner.replay_storage_for_test();
            if veto {
                owner.certificate().failure = Some(CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition,
                ));
            }
            owner.certificate().stopped = Some(StopReason::Cancelled);
            let failure = owner.checked_occurrences(&snapshot).err().unwrap();
            assert_eq!(
                failure,
                if veto {
                    CheckedExecutionError::Certificate(injected_failure())
                } else {
                    CheckedExecutionError::Stopped(StopReason::Cancelled)
                }
            );
            owner.certificate().failure = None;
            owner.certificate().stopped = None;
            assert_eq!(owner.replay_storage_for_test(), before);
            assert!(matches!(
                owner.checked_occurrences(&snapshot),
                Err(CheckedExecutionError::Certificate(error))
                    if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
            ));
            if let Some(completion) = completion {
                assert!(matches!(
                    owner.retire_after_replay(&snapshot, &control, completion),
                    Err(CheckedExecutionError::Certificate(error))
                    if error == crate::certify::TransientCertificateFailure::MISSING_PAYLOAD
                ));
            }
        }
    }
}

#[test]
fn retained_retirement_genuine_completion_rejects_foreign_capture_argument() {
    let (mut session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (foreign_capture, _) = append_prepared(&mut session, "(assert true)(check-sat)");
    assert!(matches!(
        owner.retire_after_replay(&foreign_capture, &control, completion),
        Err(CheckedExecutionError::FailedOwner)
    ));
}

#[test]
fn retained_retirement_genuine_completion_rejects_scope_popped_after_sealing() {
    let (mut session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat)");
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (_after_pop, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(!snapshot.scope().is_live());
    assert!(matches!(
        owner.retire_after_replay(&snapshot, &control, completion),
        Err(CheckedExecutionError::FailedOwner)
    ));
}

fn completion_authentication_precedes_next_audit_deadline(pop_scope: bool) {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let script = if pop_scope {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat)"
    } else {
        SCRIPT
    };
    let (mut session, snapshot, _) = prepared_script(script);
    let calls = Rc::new(Cell::new(None));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        },
        {
            let calls = Rc::clone(&calls);
            move || match calls.get() {
                None => Duration::ZERO,
                Some(count) => {
                    calls.set(Some(count + 1));
                    if count == 0 {
                        Duration::ZERO
                    } else {
                        Duration::from_nanos(1)
                    }
                }
            }
        },
    );
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let completion = {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        census.seal_retirement().unwrap()
    };
    let (next, _) = append_prepared(
        &mut session,
        if pop_scope {
            "(pop 1)(check-sat)"
        } else {
            "(assert true)(check-sat)"
        },
    );
    let retirement_snapshot = if pop_scope { &snapshot } else { &next };
    calls.set(Some(0));
    assert!(matches!(
        owner.retire_after_replay(retirement_snapshot, &control, completion),
        Err(CheckedExecutionError::FailedOwner)
    ));
}

#[test]
fn retained_retirement_foreign_capture_rejects_before_next_audit_deadline() {
    completion_authentication_precedes_next_audit_deadline(false);
}

#[test]
fn retained_retirement_dead_scope_rejects_before_next_audit_deadline() {
    completion_authentication_precedes_next_audit_deadline(true);
}
