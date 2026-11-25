use super::*;
use crate::engine::artifact::ArtifactError;
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use sat::certificate::AttachmentSink;
use sat::transport::CheckedExecutionError;

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn rejection_revokes_issuance(checked: bool, duplicate: bool, pending: bool) {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let storage = owner.replay_storage_for_test();
    let view = owner.checked_selector_view(&snapshot).unwrap();
    {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        let occurrence = census.occurrence(0).unwrap();
        let body = census.emission(&occurrence).unwrap().semantic().to_vec();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        let scope = census.certificate().scope(&snapshot, &metadata).unwrap();
        let rejected = if duplicate {
            let duplicate = census.occurrence(0).unwrap();
            retained_checked_definition(census.certificate(), &snapshot, &body, artifact);
            census.approve(occurrence).unwrap();
            assert!(census.certificate().ready_for_search());
            duplicate
        } else {
            census.invalid_occurrence_for_test()
        };
        if pending {
            retained_checked_definition(census.certificate(), &snapshot, &body, artifact);
            assert!(census.certificate().raw_pending.is_some());
        }
        let payload = census.certificate().raw_pending.clone();
        if checked {
            assert!(matches!(
                census.approve_checked(rejected),
                Err(CheckedExecutionError::Artifact(
                    ArtifactError::InvalidRetainedContext
                ))
            ));
        } else {
            assert!(matches!(
                census.approve(rejected),
                Err(sat::retained::CheckedOccurrenceError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                        ArtifactError::InvalidRetainedContext
                    ))
                ))
            ));
        }
        let sink = census.certificate();
        let emitted = sink.checker.emitted_step_count();
        // A stamp request with a pending receipt would itself reject on the old code.
        let stamp_issued = !pending && sink.checked_replay_stamp(&view).is_some();
        let step = sink.builder.step(CertificateRule::SatDefinition {
            term: TermRef::Original(snapshot.assertions()[0].term),
            variable: 0,
            direction: DefinitionDirection::Forward,
            auxiliaries: Box::new([]),
            clauses: Box::new([sat_clause(&body)]),
            scope,
        });
        let accepted = sink
            .submit_clauses(step, ClauseSource::BooleanDefinition)
            .is_some();
        let raw = sink.before_clause(&body, ClauseSource::BooleanDefinition, artifact);
        let receipt = sink
            .check_raw_clause(&sat_clause(&body), &sat_clause(&body))
            .is_ok();
        assert!(!stamp_issued && !accepted && !raw && !receipt,
            "checked={checked} duplicate={duplicate} pending={pending}: stamp={stamp_issued}, step={accepted}, raw={raw}, receipt={receipt}");
        assert_eq!(sink.checker.emitted_step_count(), emitted);
        assert_eq!(
            sink.raw_pending, payload,
            "revocation must preserve existing genuine receipts"
        );
    }
    assert_eq!(owner.replay_storage_for_test(), storage);
}

#[test]
fn retained_approval_generic_invalid_revokes_issuance() {
    rejection_revokes_issuance(false, false, false);
}
#[test]
fn retained_approval_checked_invalid_revokes_issuance() {
    rejection_revokes_issuance(true, false, false);
}
#[test]
fn retained_approval_generic_duplicate_revokes_issuance() {
    rejection_revokes_issuance(false, true, false);
}
#[test]
fn retained_approval_checked_duplicate_revokes_issuance() {
    rejection_revokes_issuance(true, true, false);
}
#[test]
fn retained_approval_abort_preserves_genuine_receipts() {
    for checked in [false, true] {
        rejection_revokes_issuance(checked, true, true);
    }
}

#[test]
fn retained_approval_duplicate_revokes_fresh_live_census() {
    duplicate_revokes_owner(false);
}
#[test]
fn retained_approval_duplicate_owner_latch_survives_healthy_sink_replacement() {
    duplicate_revokes_owner(true);
}

fn duplicate_revokes_owner(replace: bool) {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        let occurrence = census.occurrence(0).unwrap();
        let duplicate = census.occurrence(0).unwrap();
        let body = census.emission(&occurrence).unwrap().semantic().to_vec();
        retained_checked_definition(census.certificate(), &snapshot, &body, artifact);
        census.approve(occurrence).unwrap();
        assert!(census.certificate().ready_for_search());
        assert!(matches!(
            census.approve(duplicate),
            Err(sat::retained::CheckedOccurrenceError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    ArtifactError::InvalidRetainedContext
                ))
            ))
        ));
    }
    assert!(snapshot.scope().is_live());
    assert!(control.poll().is_ok());
    if replace {
        // Only replace the exposed checker. Never write the owner's flag or receipt fields.
        let mut replacement = CheckingCertificate::new(&snapshot);
        replacement.control = Some(&control);
        replacement.bind_current_map(view).unwrap();
        let root = snapshot.assertions()[0].term;
        let args = &snapshot.term(root).unwrap().arguments;
        for (var, term) in [root, args[0], args[1]].into_iter().enumerate() {
            assert!(replacement.atom(TermRef::Original(term), Var(var as u32).pos()));
        }
        assert!(replacement.ready_for_search());
        *owner.certificate() = replacement;
        assert!(matches!(
            owner.checked_occurrences(&snapshot),
            Err(CheckedExecutionError::FailedOwner)
        ));
    } else {
        assert!(owner.checked_occurrences(&snapshot).is_err());
    }
}

#[test]
fn retained_approval_valid_issuance_control() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let view = owner.checked_selector_view(&snapshot).unwrap();
    {
        let mut census = owner.checked_occurrences(&snapshot).unwrap();
        accept_retirement_occurrences(&mut census, &snapshot, artifact);
        assert!(census.certificate().checked_replay_stamp(&view).is_some());
        census.seal_retirement().unwrap();
    }
    assert!(owner.checked_occurrences(&snapshot).is_ok());
}
