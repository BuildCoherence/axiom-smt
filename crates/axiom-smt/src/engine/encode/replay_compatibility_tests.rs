use super::replay_plan_tests::*;
use super::*;
use crate::certify::CheckBinding;
use crate::engine::artifact::ArtifactError;
use crate::engine::encode::replay_plan::ReplayPlan;
use crate::engine::retained::{
    CompatibilityEvidence, RetainedAbort, RetainedPreparationError, ReuseRejection,
};
use crate::engine::sat::certificate::AttachmentSink;
use crate::engine::sat::retained::CheckedOccurrenceSource;
use crate::engine::sat::transport::RetainedTransportError;

const FIRST: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(push 1)(assert p)(check-sat)";

fn sink<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> RetainedCheckingCertificate<'a> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    sink
}

fn certificate_readback(certificate: &RetainedCheckingCertificate<'_>) -> String {
    let capture = &certificate.structural_capture;
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        (
            certificate.checker.emitted_step_count(),
            certificate.failed.get(),
            certificate.stopped,
            certificate.ready_for_search(),
            certificate.current_map.is_some(),
            certificate.replay_stream.is_some()
        ),
        capture.capture_binding(),
        capture.introductions(),
        capture.clauses(),
        capture.metadata(),
        capture.normalizations(),
        capture.links(),
        capture.record_counts()
    )
}

fn preview_unchanged(
    owner: &RetainedEngine<RetainedCheckingCertificate<'_>>,
    sink: &RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<
    CompatibilityEvidence,
    RetainedTransportError<crate::certify::TransientCertificateFailure>,
> {
    let storage = owner.solver.preview_readback_for_test();
    let old = certificate_readback(&owner.solver.certificate);
    let fresh = certificate_readback(sink);
    let result = owner.preview_compatibility(sink, snapshot, control);
    assert!(
        owner.solver.preview_readback_for_test() == storage,
        "owner storage read-back changed"
    );
    assert!(
        certificate_readback(&owner.solver.certificate) == old,
        "owner certificate read-back changed"
    );
    assert!(
        certificate_readback(sink) == fresh,
        "sink read-back changed"
    );
    result
}

fn survivor_key(
    source: CheckedOccurrenceSource,
    artifact: ArtifactId,
    raw: &[Lit],
) -> (u8, u32, Vec<Lit>) {
    let kind = match source {
        CheckedOccurrenceSource::Unit { role, .. } => role,
        CheckedOccurrenceSource::Binary { .. } => 10,
        CheckedOccurrenceSource::Long { role, .. } => 20 + role,
        CheckedOccurrenceSource::Reason { .. } => 30,
    };
    (kind, artifact.raw(), raw.to_vec())
}

fn needed_payload_multiset(
    graph: &structural_capture::StructuralCapture,
    records: &[usize],
) -> Vec<String> {
    let mut payloads: Vec<_> = records
        .iter()
        .map(|&record| format!("{:?}", graph.introductions()[record]))
        .collect();
    payloads.sort_unstable();
    payloads
}

fn equality_fixture(first_script: &str, second_script: &str, satisfiable: bool, combined: bool) {
    let (mut session, first, control) = prepared_script(first_script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = if combined {
        combined_checked_owner(&first, &control, &dag)
    } else {
        checked_search_owner(&first, &control, &dag, satisfiable)
    };
    let (second, _) = append_prepared(&mut session, second_script);
    let fresh = sink(&second, &control);
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let mut predicted: Vec<_> = evidence
        .seed
        .survivors
        .iter()
        .map(|(source, emission, administrative)| {
            assert!(!administrative);
            assert!(!evidence.seed.retirement.expires(emission.artifact()));
            survivor_key(*source, emission.artifact(), emission.raw())
        })
        .collect();
    predicted.sort_unstable();
    let needed_before = needed_payload_multiset(
        &owner.solver.certificate.structural_capture,
        &evidence.records,
    );
    let (mut detached, _) = owner.detach_for_check(&second, &control).unwrap();
    assert!(evidence
        .seed
        .descriptor
        .matches_issued(detached.preflight_transaction_for_test()));
    let capture = detached.take_structural_capture_for_test().unwrap();
    let attached = detached.attach(fresh, &second, &control).unwrap();
    let purged = attached.purge(&second, &control).unwrap();
    let mut solver = purged.into_solver_for_test();
    let census = solver.checked_occurrences(&second).unwrap();
    let mut actual: Vec<_> = census
        .planning_records()
        .filter(|(_, _, administrative)| !administrative)
        .map(|(source, emission, _)| survivor_key(source, emission.artifact(), emission.raw()))
        .collect();
    actual.sort_unstable();
    assert_eq!(predicted, actual);
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let needed_after = needed_payload_multiset(capture.graph(), &plan.records);
    assert_eq!(needed_before, needed_after);
}

#[test]
fn compatibility_preview_popped_assertion_equals_real_purge() {
    equality_fixture(FIRST, "(pop 1)(check-sat)", true, false);
}

#[test]
fn compatibility_preview_obsolete_boolean_argument_equals_real_purge() {
    equality_fixture(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(push 1)(assert (f (or p q)))(check-sat)",
        "(pop 1)(check-sat)",
        true,
        false,
    );
}

#[test]
fn compatibility_preview_same_query_equals_real_purge() {
    equality_fixture(FIRST, "(check-sat)", true, false);
}

#[test]
fn compatibility_preview_scoped_learned_equals_real_purge() {
    equality_fixture(
        "(set-logic QF_UF)(declare-const a Bool)(push 1)(assert a)(assert (not a))(check-sat)",
        "(pop 1)(check-sat)",
        false,
        false,
    );
}

#[test]
fn compatibility_preview_preserved_expired_root_body_refuses_like_real_census() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const a Bool)(push 1)(assert a)(assert (not a))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    owner
        .solver
        .preview_extend_expired_root_source_for_test(&second);
    let fresh = sink(&second, &control);
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(preparation(RetainedPreparationError::Rejected(
            ReuseRejection::Artifact(ArtifactError::InvalidPhysicalGuard)
        )))
    );
    let (detached, _) = owner.detach_for_check(&second, &control).unwrap();
    let attached = detached.attach(fresh, &second, &control).unwrap();
    let purged = attached.purge(&second, &control).unwrap();
    let mut solver = purged.into_solver_for_test();
    assert_eq!(
        solver.checked_occurrences(&second).err(),
        Some(
            crate::engine::sat::transport::CheckedExecutionError::Artifact(
                ArtifactError::InvalidPhysicalGuard
            )
        )
    );
}

#[test]
fn compatibility_preview_simplified_root_equals_real_purge() {
    equality_fixture("(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)(declare-const c Bool)(assert (not a))(assert (or a b c))(check-sat)", "(check-sat)", true, false);
}

#[test]
fn compatibility_preview_orbit_two_blocks_equals_real_purge() {
    equality_fixture("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-const u U)(declare-const d U)(declare-const e U)(declare-const f U)(declare-const g U)(declare-const y U)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (or (= u a) (= u b) (= u c)))(push 1)(assert (distinct d e f g))(assert (or (= y d) (= y e) (= y f) (= y g)))(check-sat)", "(pop 1)(check-sat)", true, false);
}

#[test]
fn compatibility_preview_combined_seed_equals_real_purge() {
    equality_fixture(
        COMBINED_FIRST,
        "(pop 1)(check-sat-assuming (p))",
        true,
        true,
    );
}

#[test]
fn compatibility_preview_combined_recheck_equals_real_purge() {
    equality_fixture(COMBINED_FIRST, "(pop 1)(check-sat)", true, true);
}

fn preparation(
    error: RetainedPreparationError,
) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    RetainedTransportError::Preparation(error)
}

fn recipe(
    reason: ReplayIncompatibility,
) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    preparation(RetainedPreparationError::Rejected(
        ReuseRejection::CheckedReplay(reason),
    ))
}

#[test]
fn compatibility_preview_identity_queue_artifact_and_population_refusals_change_nothing() {
    for damage in 0..6 {
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let fresh = sink(&second, &control);
        let expected = match damage {
            0 => {
                owner.solver.remove_retained_context_for_test();
                preparation(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidTransaction,
                ))
            }
            1 => {
                owner.solver.exhaust_retained_ordinals_for_test();
                preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::IdentityCapacity,
                ))
            }
            2 => {
                owner.solver.corrupt_retained_driver_queue_for_test(false);
                preparation(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidQueue,
                ))
            }
            3 => {
                owner.solver.corrupt_retained_consumer_artifact_for_test();
                preparation(RetainedPreparationError::Rejected(
                    ReuseRejection::Artifact(ArtifactError::UnknownArtifactId(u32::MAX - 1)),
                ))
            }
            4 => {
                owner.solver.preview_mark_root_theory_for_test();
                preparation(RetainedPreparationError::Rejected(
                    ReuseRejection::UnsupportedRoot,
                ))
            }
            5 => {
                owner.solver.invalidate_retained_owner_for_test();
                preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner,
                ))
            }
            _ => unreachable!(),
        };
        assert_eq!(
            preview_unchanged(&owner, &fresh, &second, &control).err(),
            Some(expected),
            "damage {damage}"
        );
    }
}

#[test]
fn compatibility_preview_policy_and_unused_sink_identity_refusals_change_nothing() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let mut map_owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut fresh = sink(&second, &control);
    fresh.evidence_level = UnsatEvidenceLevel::Trusted;
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(recipe(ReplayIncompatibility::UnsupportedPolicy))
    );
    fresh.evidence_level = UnsatEvidenceLevel::Lemma;
    fresh.control = None;
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidTransaction
        )))
    );
    fresh.control = Some(&control);
    fresh.current_map = map_owner.solver.certificate.current_map.take();
    assert!(fresh.current_map.is_some());
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidTransaction
        )))
    );
    fresh.current_map = None;
    fresh.replay_stream = Some(std::sync::Arc::new(()));
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(preparation(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidTransaction
        )))
    );
}

#[test]
fn compatibility_preview_missing_cyclic_and_changed_capture_are_read_only_refusals() {
    for damage in 0..3 {
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let fresh = sink(&second, &control);
        let graph = &mut owner.solver.certificate.structural_capture;
        let expected = match damage {
            0 => {
                for record in graph.introductions_mut_for_test() {
                    if let IntroductionRecipe::Atom { variable, .. } = record {
                        *variable = Var(u32::MAX);
                    }
                }
                ReplayIncompatibility::MissingRecipe
            }
            1 => {
                let (index, record) = graph
                    .introductions_mut_for_test()
                    .iter_mut()
                    .enumerate()
                    .find(|(_, record)| matches!(record, IntroductionRecipe::Atom { .. }))
                    .unwrap();
                if let IntroductionRecipe::Atom { term, .. } = record {
                    *term = CapturedTerm::Derived(index);
                }
                ReplayIncompatibility::CyclicRecipe
            }
            2 => {
                graph.set_capture_binding_for_test(CheckBinding::for_snapshot(&second).unwrap());
                ReplayIncompatibility::AlienRecipe
            }
            _ => unreachable!(),
        };
        assert_eq!(
            preview_unchanged(&owner, &fresh, &second, &control).err(),
            Some(recipe(expected))
        );
    }
}

#[test]
fn compatibility_preview_every_poll_reports_the_latched_stop_without_mutation() {
    use std::cell::Cell;
    use std::rc::Rc;
    for stop_at in 1.. {
        let (mut session, first, first_control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &first_control).unwrap();
        let owner = checked_sat_owner(&first, &first_control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let ticks = Rc::new(Cell::new(0usize));
        let count = Rc::clone(&ticks);
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..CheckLimits::default()
            },
            move || {
                let n = count.get() + 1;
                count.set(n);
                if n >= stop_at {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let fresh = sink(&second, &control);
        let result = preview_unchanged(&owner, &fresh, &second, &control);
        if result.is_ok() {
            assert_eq!(ticks.get() + 1, stop_at);
            break;
        }
        assert_eq!(
            result.err(),
            Some(preparation(RetainedPreparationError::Aborted(
                RetainedAbort::Stopped(StopReason::TimedOut)
            )))
        );
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        assert_eq!(
            preview_unchanged(&owner, &fresh, &second, &control).err(),
            Some(preparation(RetainedPreparationError::Aborted(
                RetainedAbort::Stopped(StopReason::TimedOut)
            )))
        );
    }
}

#[test]
fn compatibility_preview_ambiguous_discovery_is_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let fresh = sink(&second, &control);
    owner
        .solver
        .certificate
        .structural_capture
        .duplicate_root_origin_for_test();
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(recipe(ReplayIncompatibility::InvalidRecipe))
    );
}

#[test]
fn compatibility_preview_needed_named_artifact_pruned_by_real_purge_is_missing() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (xor p q))(assert (or p q))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    assert!(owner.solver.delete_sources_for_test(ArtifactId::LOCAL) > 0);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let fresh = sink(&second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot(first.assertions().iter().map(|a| a.id), &first).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let named = owner.solver.admit_artifact(&first, metadata).unwrap();
    owner.solver.capture_preview_artifact_for_test(named);
    let graph = &mut owner.solver.certificate.structural_capture;
    let clause = graph
        .clauses()
        .iter()
        .position(|clause| {
            matches!(
                graph.introductions()[clause.record],
                IntroductionRecipe::DefaultEncoding { .. }
            )
        })
        .unwrap();
    graph.set_clause_artifact_to(clause, named);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();
    let seed = owner
        .solver
        .preview_compatibility_seed(&second, &control, &[])
        .unwrap();
    assert!(!seed.retirement.expires(named));
    assert!(owner.solver.artifact_metadata(named).is_ok());
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(recipe(ReplayIncompatibility::MissingRecipe))
    );
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert!(!census.planning_context().2.contains(named));
    assert_eq!(
        ReplayPlan::build(&capture, &census).err(),
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    );
}

fn selector_body_fixture(positive: bool) {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor p q r))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let fresh = sink(&second, &control);
    let baseline = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let selector = baseline.seed.projection.activation()[0].var();
    let graph = &mut owner.solver.certificate.structural_capture;
    let target = graph
        .clauses()
        .iter()
        .position(|clause| {
            baseline.records.contains(&clause.record)
                && matches!(
                    graph.introductions()[clause.record],
                    IntroductionRecipe::DefaultEncoding { .. }
                )
        })
        .unwrap();
    graph.append_selector_body_for_test(target, selector, positive);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();
    let result = preview_unchanged(&owner, &fresh, &second, &control);
    if positive {
        assert_eq!(
            result.err(),
            Some(recipe(ReplayIncompatibility::MissingRecipe))
        );
    } else {
        assert!(
            result.is_ok(),
            "negative selector projects from the captured body: {:?}",
            result.err()
        );
    }
}

#[test]
fn compatibility_preview_negative_selector_projection_is_independent() {
    selector_body_fixture(false);
}

#[test]
fn compatibility_preview_positive_selector_refusal_is_independent() {
    selector_body_fixture(true);
}

#[test]
fn compatibility_preview_uses_indexed_assertion_membership() {
    let _on = crate::engine::recompute_switch::set_off_for_test(false);
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, true);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let fresh = sink(&second, &control);
    let before = crate::engine::recompute_switch::assertion_memberships();
    preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    assert_eq!(
        crate::engine::recompute_switch::assertion_memberships(),
        before + 1
    );
}
