// Pin tests for the recapture chain's normalization checks: the reason
// authentication in `recapture_normalization` and the owned-metadata
// comparison in `authentic_artifact`.

use super::replay_plan_tests::*;
use super::*;
use crate::engine::encode::replay_approval::{recapture_approvals, recapture_records};
use crate::engine::encode::replay_plan::ReplayPlan;
#[cfg(any(feature = "certify", feature = "proofs"))]
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
#[cfg(any(feature = "certify", feature = "proofs"))]
use crate::engine::sat::transport::RetainedTransportError;

const XOR_FIRST: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)";

fn record_actual_context(
    solver: &mut sat::transport::PurgedRetainedSolver<
        '_,
        TheoryHub<UfOnly>,
        RetainedCheckingCertificate<'_>,
    >,
) {
    solver
        .recapture_context(|sink, actual, registry| {
            assert!(sink.recapture_local_context(actual, actual, registry)?);
            Ok(())
        })
        .unwrap();
}

/// The XOR assertion row's normalization event names a reason whose pair
/// (literal, artifact) no frozen root-reason occurrence carries; the event
/// with no such reason is recaptured, the damaged one is not.
#[test]
fn recapture_normalization_refuses_unfrozen_reason_artifact() {
    for damage in 0..2 {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let (_, _, registry, _) = census.planning_context();
        let index = capture
            .graph()
            .clauses()
            .iter()
            .position(|row| {
                matches!(row.source, ClauseSource::OriginalAssertion) && !row.artifact.is_local()
            })
            .expect("the fixture replays one assertion row");
        let source_artifact = capture.graph().clauses()[index].artifact;
        let event_index = capture
            .graph()
            .normalizations()
            .iter()
            .position(|event| event.source_artifact == source_artifact)
            .expect("an event names the assertion artifact");
        assert_eq!(
            capture
                .graph()
                .normalizations()
                .iter()
                .filter(|event| event.source_artifact == source_artifact)
                .count(),
            1,
            "exactly one event names the assertion artifact"
        );
        let guard = registry.guards(source_artifact).unwrap();
        assert_eq!(guard.len(), 1);
        if damage == 1 {
            capture.graph_mut_for_test().normalizations_mut_for_test()[event_index].reasons =
                Box::new([(guard[0], ArtifactId::LOCAL)]);
        }
        let source = capture.graph().normalizations()[event_index]
            .source
            .to_vec();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
        let recorded = census
            .certificate()
            .structural_capture
            .normalizations()
            .iter()
            .any(|event| {
                event.source_artifact == source_artifact && {
                    let mut a = event.source.to_vec();
                    let mut b = source.clone();
                    a.sort_unstable();
                    b.sort_unstable();
                    a == b
                }
            });
        assert_eq!(recorded, damage == 0);
    }
}

/// A clause row whose owned artifact carries metadata the live registry no
/// longer agrees with is refused; the row with the matching metadata is
/// written.
#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn recapture_records_refuses_foreign_owned_metadata() {
    for damage in 0..2 {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let record = plan
            .records
            .iter()
            .copied()
            .find(|&record| {
                capture
                    .graph()
                    .clauses()
                    .iter()
                    .filter(|row| row.record == record)
                    .count()
                    == 1
            })
            .expect("a selected record with a single clause row");
        let index = capture
            .graph()
            .clauses()
            .iter()
            .position(|row| row.record == record)
            .unwrap();
        let artifact = capture.graph().clauses()[index].artifact;
        assert!(!artifact.is_local());
        let artifact_index = capture
            .graph()
            .artifacts()
            .iter()
            .position(|owned| owned.id == artifact)
            .unwrap();
        if damage == 1 {
            capture
                .graph_mut_for_test()
                .damage_owned_artifact_metadata_for_test(artifact_index, 0xDEAD_BEEF);
        }
        let result = recapture_records(&mut census, capture.graph(), &plan, &second, &control);
        match result {
            Ok(_) => assert_eq!(damage, 0),
            Err(error) => {
                assert_eq!(damage, 1);
                assert!(matches!(
                    error,
                    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                        RetainedAbort::FailedOwner
                    ))
                ));
            }
        }
    }
}

#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn recapture_records_uses_the_owned_artifact_index() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(false);
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let before = crate::engine::recompute_switch::artifact_lookups();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    assert!(crate::engine::recompute_switch::artifact_lookups() > before);
}
