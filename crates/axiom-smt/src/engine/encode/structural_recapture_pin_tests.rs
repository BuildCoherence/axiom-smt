use super::replay_plan_tests::*;
use super::*;
use crate::certify::{AcceptedStepId, StepId};
use crate::engine::encode::replay_approval::recapture_records;
use crate::engine::encode::replay_plan::{ClauseDiscovery, ReplayPlan};
use crate::engine::encode::structural_capture::{CapturedTransientLink, TransientLinkTarget};
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use std::cell::Cell;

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

/// A selected insertion whose only stored clause row no longer matches the
/// emitted ordinal is refused; the undamaged capture writes it.
#[test]
fn recapture_records_refuses_missing_selected_row() {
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
        if damage == 1 {
            capture
                .graph_mut_for_test()
                .set_clause_ordinal_to(index, 99);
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

/// A clause row whose owned artifact no longer matches the live registry's
/// ancestry is refused; the row with the matching ancestry is written.
#[cfg(any(feature = "certify", feature = "proofs"))]
#[test]
fn recapture_records_refuses_foreign_ancestry() {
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
        let artifact_index = capture
            .graph()
            .artifacts()
            .iter()
            .position(|owned| owned.id == artifact)
            .unwrap();
        if damage == 1 {
            capture
                .graph_mut_for_test()
                .set_artifact_ancestry_owner_for_test(artifact_index, 0xDEAD_BEEF);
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

/// A transient link naming another record (same artifact and body) writes no
/// link row; the link naming its own record is written.
#[test]
fn recapture_link_rejects_foreign_record() {
    for damage in 0..2 {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        let ordinal = plan
            .discoveries
            .iter()
            .position(|discovery| *discovery == ClauseDiscovery::Transient)
            .unwrap();
        let origin = plan.occurrences[ordinal].unwrap();
        let pair = receipts
            .iter()
            .find(|(emitted, _)| *emitted == origin)
            .unwrap();
        let receipt = &pair.1;
        let occ = census.occurrence(ordinal).unwrap();
        let entry_record = origin.record;
        let link_record = if damage == 0 {
            entry_record
        } else {
            entry_record + 1
        };
        let recorded = Cell::new(false);
        census
            .approve_replay_and_capture(occ, receipt, |sink, source, emission, registry| {
                let target = TransientLinkTarget::Clause(emission.raw().to_vec().into());
                let inherited = CapturedTransientLink {
                    artifact: emission.artifact(),
                    handle: AcceptedStepId::new(0, StepId::new(0)),
                    record: link_record,
                    target,
                };
                recorded.set(sink.recapture_link(
                    receipt,
                    source,
                    emission,
                    &inherited,
                    super::replay_approval::owns_physical_store(source, emission.raw()),
                    registry,
                )?);
                Ok(())
            })
            .unwrap();
        assert_eq!(recorded.get(), damage == 0);
    }
}
