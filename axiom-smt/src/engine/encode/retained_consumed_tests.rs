use super::*;
use crate::engine::retained::{RetainedAbort, RetainedPreparationError, ReuseRejection};

const SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";

fn checked_disabled_finish_aborts(foreign_control: bool) {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_other_session, other, other_control) = prepared_script(SCRIPT);
    let (owner, _) = retirement_barrier_fixture(&snapshot, &control);
    let result = if foreign_control {
        owner.finish_disabled(&snapshot, &other_control)
    } else {
        owner.finish_disabled(&other, &control)
    };
    assert!(matches!(
        result,
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    ));
}

#[test]
fn retained_consumed_checked_disabled_finish_aborts_foreign_control() {
    checked_disabled_finish_aborts(true);
}

#[test]
fn retained_consumed_checked_disabled_finish_aborts_foreign_capture() {
    checked_disabled_finish_aborts(false);
}

#[test]
fn retained_consumed_disabled_finish_preserves_rejection() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_other_session, other, other_control) = prepared_script(SCRIPT);
    for foreign_control in [false, true] {
        let mut solver =
            Solver::new_with_certificate(crate::engine::theory::NoTheory, DisabledCertificateSink);
        for _ in 0..3 {
            let variable = solver.new_var();
            solver.freeze_var(variable);
        }
        solver.add_clause(&[Var(0).neg(), Var(1).pos(), Var(2).pos()]);
        let (detached, _) = solver
            .detach_retained_for_check(&snapshot, &control, &[])
            .unwrap();
        let owner = detached
            .attach(DisabledCertificateSink, &snapshot, &control)
            .unwrap()
            .purge(&snapshot, &control, |_| Ok(vec![]))
            .unwrap();
        let result = if foreign_control {
            owner.finish_disabled(&snapshot, &other_control)
        } else {
            owner.finish_disabled(&other, &control)
        };
        assert!(matches!(
            result,
            Err(sat::transport::RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction)
            ))
        ));
    }
}

#[test]
fn retained_consumed_attachment_source_policy_survives_downgrade() {
    struct Silent;
    impl sat::certificate::ProofPolicy for Silent {
        type ProofClauses = sat::certificate::NoLrat;
    }
    impl TransientCertificateSink for Silent {
        type Failure = crate::certify::TransientCertificateFailure;
        const CHECK_TRANSIENT: bool = false;
        fn check_transient(
            &mut self,
            _: crate::certify::TransientEvidence,
        ) -> Result<(), Self::Failure> {
            Ok(())
        }
    }
    impl sat::certificate::AttachmentSink for Silent {
        fn revoke_retained_authority(&mut self) {}
        fn attachment_failure(&self) -> Option<Self::Failure> {
            None
        }
        fn attachment_matches(&self, _: &QuerySnapshot, _: &CheckControl) -> bool {
            true
        }
    }
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (_other_session, other, other_control) = prepared_script(SCRIPT);
    for foreign_control in [false, true] {
        let (mut owner, artifact) = retirement_barrier_fixture(&snapshot, &control);
        let completion = {
            let mut census = owner.checked_occurrences(&snapshot).unwrap();
            accept_retirement_occurrences(&mut census, &snapshot, artifact);
            census.seal_retirement().unwrap()
        };
        let (solver, _) = owner
            .retire_after_replay(&snapshot, &control, completion)
            .unwrap();
        let (detached, old) = solver
            .detach_retained_for_check(&snapshot, &control, &[artifact])
            .unwrap();
        drop(old);
        let result = if foreign_control {
            detached.attach(Silent, &snapshot, &other_control)
        } else {
            detached.attach(Silent, &other, &control)
        };
        assert!(matches!(
            result,
            Err(sat::transport::RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        ));
    }
}

#[test]
fn retained_consumed_expired_approval_preserves_artifact_cause() {
    let (mut session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_retained_producer(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    let artifact = encoder.assertion_artifacts[0];
    let assertion = snapshot.assertions()[0].id;
    let transaction = encoder
        .solver
        .certificate
        .current_map
        .as_ref()
        .unwrap()
        .transaction()
        .clone();
    let storage = encoder.solver.replay_storage_for_test();
    let next;
    {
        let mut census = encoder
            .solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .unwrap();
        let occurrence = (0..census.len())
            .find_map(|ordinal| {
                let occurrence = census.occurrence(ordinal).unwrap();
                (census.emission(&occurrence).unwrap().artifact() == artifact).then_some(occurrence)
            })
            .unwrap();
        let pending = census.certificate().pending.len();
        let emitted = census.certificate().checker.emitted_step_count();
        next = append_prepared(&mut session, "(pop 1)(check-sat)").0;
        assert!(next.scope().is_live());
        census.replace_query_for_test(&next);
        assert!(matches!(census.approve(occurrence),
            Err(sat::retained::CheckedOccurrenceError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::RetiredSupport(id)
                )))) if id == assertion));
        assert_eq!(census.certificate().pending.len(), pending);
        assert_eq!(census.certificate().checker.emitted_step_count(), emitted);
    }
    assert_eq!(encoder.solver.replay_storage_for_test(), storage);
    assert!(matches!(
        encoder
            .solver
            .checked_occurrences(&snapshot, &transaction, &control),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
}

#[test]
fn retained_consumed_purge_preserves_stop_after_mutation() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    });
    let (owner, artifact) = retained_checked_attachment_fixture(&snapshot, &control);
    let reached = std::cell::Cell::new(false);
    let result = owner.purge(&snapshot, &control, |_| {
        reached.set(true);
        cancellation.cancel();
        Ok(vec![artifact])
    });
    assert!(reached.get());
    assert!(matches!(
        result,
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::Cancelled))
        ))
    ));
}

use crate::engine::sat::certificate::AttachmentSink;

fn consumed_review_definition(
    sink: &mut CheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
    body: &[Lit],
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
        clauses: Box::new([sat_clause(body)]),
        scope,
    })
}

#[test]
fn retained_consumed_hook_preserves_real_accepted_queue() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = owner.checked_occurrences(&snapshot).unwrap();
    let token = census.occurrence(0).unwrap();
    let body = census.emission(&token).unwrap().semantic().to_vec();
    let step = consumed_review_definition(census.certificate(), &snapshot, &body);
    let sink = census.certificate();
    let accepted = sink
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .unwrap();
    assert_eq!(sink.pending.len(), 1);
    let receipt = sink.pending[0].0;
    assert_eq!(receipt.premise, accepted);
    sink.revoke_retained_authority();
    assert_eq!(sink.pending.len(), 1);
    assert_eq!(sink.pending[0].0, receipt);
    assert_eq!(sink.pending[0].1, ClauseSource::BooleanDefinition);
    assert!(sink.pending[0].2.matches(&body));
    assert!(sink.failed());
}

#[test]
fn retained_consumed_raw_failure_fidelity_and_no_map_observation() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = owner.checked_occurrences(&snapshot).unwrap();
    let token = census.occurrence(0).unwrap();
    let body = census.emission(&token).unwrap().semantic().to_vec();
    let mut step = consumed_review_definition(census.certificate(), &snapshot, &body);
    if let CertificateRule::SatDefinition { clauses, .. } = &mut step.rule {
        *clauses = Box::new([]);
    } else {
        unreachable!();
    }
    let sink = census.certificate();
    assert!(sink
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_none());
    let original = sink
        .symmetry_failure()
        .expect("natural checker rejection records detailed failure");
    assert!(original.is_rejected());
    let emitted = sink.checker.emitted_step_count();
    sink.revoke_retained_authority();
    assert_eq!(sink.symmetry_failure(), Some(original));
    let malformed = [SatLiteral {
        variable: u32::MAX,
        positive: true,
    }];
    assert_eq!(sink.check_raw_clause(&malformed, &[]), Err(original));
    assert_eq!(sink.checker.emitted_step_count(), emitted);
    let mut no_map = CheckingCertificate::new(&snapshot);
    no_map.revoke_retained_authority();
    assert_eq!(no_map.check_raw_clause(&malformed, &[]), Ok(()));
}

#[test]
fn retained_consumed_hook_preserves_natural_stop() {
    let (_session, snapshot, _) = prepared_script(SCRIPT);
    let cancellation = crate::query::CancellationToken::new();
    let control = CheckControl::new(&crate::query::CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..crate::query::CheckLimits::default()
    });
    let (mut owner, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = owner.checked_occurrences(&snapshot).unwrap();
    let token = census.occurrence(0).unwrap();
    let body = census.emission(&token).unwrap().semantic().to_vec();
    let step = consumed_review_definition(census.certificate(), &snapshot, &body);
    cancellation.cancel();
    let sink = census.certificate();
    assert!(sink
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_none());
    let stop = sink
        .stopped
        .expect("real checker polling must record cancellation");
    sink.revoke_retained_authority();
    assert_eq!(sink.stopped, Some(stop));
    assert!(
        matches!(census.approve_checked(token), Err(sat::transport::CheckedExecutionError::Stopped(reason)) if reason == stop)
    );
}

#[test]
fn retained_consumed_raw_preserves_different_original_error() {
    let (_session, snapshot, control) = prepared_script(SCRIPT);
    let (mut owner, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = owner.checked_occurrences(&snapshot).unwrap();
    let occurrence = census.occurrence(0).unwrap();
    let body = census.emission(&occurrence).unwrap().semantic().to_vec();
    // Dropping a built, unsubmitted step makes the real checker reject the next step's order.
    let _unsubmitted = consumed_review_definition(census.certificate(), &snapshot, &body);
    let step = consumed_review_definition(census.certificate(), &snapshot, &body);
    let sink = census.certificate();
    assert!(sink
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_none());
    let original = sink.symmetry_failure().expect("real step-order rejection");
    assert_ne!(
        original,
        crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition
        )
    );
    sink.revoke_retained_authority();
    let malformed = [SatLiteral {
        variable: u32::MAX,
        positive: true,
    }];
    assert_eq!(sink.check_raw_clause(&malformed, &[]), Err(original));
}
