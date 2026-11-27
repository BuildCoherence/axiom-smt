use super::*;
use crate::engine::encode::structural_capture::{CaptureStorage, StructuralCapture};
use crate::engine::encode::structural_transfer::RecordCounts;
use crate::engine::retained::{
    DisposalProbe, ReplayIncompatibility, RetainedAbort, RetainedEngine, RetainedPreparationError,
    RetainedTables, ReuseRejection,
};
use crate::engine::sat::certificate::AttachmentSink;
use crate::engine::sat::retained::RetainedCheckId;
use crate::engine::sat::transport::RetainedTransportError;

const RECORDING_SCRIPT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-fun f (U U) U)(assert (= (f a b) c))(assert (= (ite p a b) c))(assert (or (not p) (= a b)))(check-sat)";

/// A retained checking owner whose certificate recorded a real capture
/// through the real producer boundaries of one full encode and answer.
/// The dag stays in the caller's scope because the producer encoder's
/// borrow of it is part of the certificate's nominal lifetime.
macro_rules! recorded_owner {
    ($snapshot:expr, $control:expr, $dag:expr) => {{
        let encoder = checked_producer_with_retention::<RetainedTables>($snapshot, $control, $dag);
        let (answer, certificate) = super::super::solve_with_encoder(
            $snapshot,
            $control,
            &mut EngineStats::default(),
            encoder,
            &mut std::time::Instant::now(),
        );
        assert!(
            matches!(answer, EngineAnswer::Sat(_) | EngineAnswer::Unsat(_)),
            "the recording producer must answer"
        );
        let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
        let true_lit = solver.new_var().pos();
        RetainedEngine::from_solver(solver, true_lit)
    }};
}

/// Record-for-record identity of the owned record tables a test can see.
fn graph_fingerprint(graph: &StructuralCapture) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let _ = writeln!(out, "intros:{:?}", graph.introductions());
    let _ = writeln!(out, "clauses:{:?}", graph.clauses());
    let _ = writeln!(out, "links:{:?}", graph.links());
    let mut metadata: Vec<_> = graph.metadata().iter().collect();
    metadata.sort_by_key(|(record, _)| **record);
    let _ = writeln!(out, "metadata:{metadata:?}");
    let artifacts: Vec<_> = graph.artifacts().iter().map(|owned| owned.id).collect();
    let _ = writeln!(out, "artifacts:{artifacts:?}");
    let _ = writeln!(out, "normalizations:{:?}", graph.normalizations());
    out
}

#[test]
fn retained_transfer_seal_moves_graph_exclusively() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let capture = &owner.solver.certificate.structural_capture;
    assert!(
        !capture.introductions().is_empty(),
        "the recording producer captures introductions"
    );
    assert!(!capture.clauses().is_empty());
    assert!(capture
        .binding()
        .matches_capture(&snapshot.capture_identity()));
    let counts = capture.record_counts();
    assert_eq!(counts.introductions, capture.introductions().len());
    assert_eq!(counts.clauses, capture.clauses().len());
    assert_eq!(counts.metadata, capture.metadata().len());
    assert_eq!(counts.artifacts, capture.artifacts().len());
    assert_eq!(counts.normalizations, capture.normalizations().len());
    let fingerprint = graph_fingerprint(capture);
    let (detached, mut old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let carrier = detached
        .structural_capture()
        .expect("detach seals the owned graph");
    assert_eq!(*carrier.counts(), counts);
    assert_eq!(graph_fingerprint(carrier.graph()), fingerprint);
    // The source no longer owns the graph.
    assert!(old.structural_capture.introductions().is_empty());
    assert!(old.structural_capture.clauses().is_empty());
    assert_eq!(
        old.structural_capture.record_counts(),
        RecordCounts {
            introductions: 0,
            clauses: 0,
            metadata: 0,
            local_context: None,
            links: 0,
            artifacts: 0,
            normalizations: 0,
        }
    );
    // A record submitted after the move lands only in the new live capture.
    let step = old.builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        term: TermRef::Original(snapshot.assertions()[0].term),
    });
    let _ = old.submit(step);
    assert_eq!(*carrier.counts(), counts);
    assert_eq!(graph_fingerprint(carrier.graph()), fingerprint);
}

#[test]
fn retained_transfer_carrier_survives_detach_attach_purge() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let capture = &owner.solver.certificate.structural_capture;
    let counts = capture.record_counts();
    let fingerprint = graph_fingerprint(capture);
    let (detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let ordinal = detached.structural_capture().unwrap().stamp().ordinal;
    drop(old);
    let mut sink = CheckingCertificate::new(&snapshot);
    sink.control = Some(&control);
    let attached = detached.attach(sink, &snapshot, &control).unwrap();
    let carrier = attached.structural_capture().unwrap();
    assert_eq!(*carrier.counts(), counts);
    assert_eq!(carrier.stamp().ordinal, ordinal);
    assert_eq!(graph_fingerprint(carrier.graph()), fingerprint);
    let purged = attached.purge(&snapshot, &control).unwrap();
    let carrier = purged.structural_capture().unwrap();
    assert_eq!(*carrier.counts(), counts);
    assert_eq!(carrier.stamp().ordinal, ordinal);
    assert_eq!(graph_fingerprint(carrier.graph()), fingerprint);
    // The retained checked finish fence still refuses a checked attachment.
    assert!(matches!(
        purged.finish_disabled(&snapshot, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    ));
}

#[test]
fn retained_transfer_next_detach_seals_the_current_certificate_graph() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (detached, mut old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let stamp = detached.structural_capture().unwrap().stamp().clone();
    drop(detached);
    // The old certificate's live capture is what the next detach seals:
    // after the move it is the empty live capture, not the moved graph.
    let resealed = old.seal_structural_capture(stamp.clone()).unwrap();
    assert_eq!(
        resealed.counts().introductions,
        old.structural_capture.introductions().len()
    );
    assert_eq!(resealed.counts().clauses, 0);
    assert_eq!(
        graph_fingerprint(resealed.graph()),
        graph_fingerprint(&StructuralCapture::default())
    );
    // A fresh certificate seals its own empty graph under the same stamp.
    let mut fresh = RetainedCheckingCertificate::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    fresh.control = Some(&control);
    assert!(fresh.structural_capture.introductions().is_empty());
    let fresh_carrier = fresh.seal_structural_capture(stamp).unwrap();
    assert_eq!(fresh_carrier.counts().introductions, 0);
    assert_eq!(fresh_carrier.counts().clauses, 0);
}

#[test]
fn retained_transfer_rejects_foreign_carrier() {
    let (_session_a, snapshot_a, control_a) = prepared_script(RECORDING_SCRIPT);
    let (_session_b, snapshot_b, control_b) = prepared_script(RECORDING_SCRIPT);
    assert_ne!(snapshot_a.owner(), snapshot_b.owner());
    // A real carrier from owner A.
    let dag_a = Dag::build(&snapshot_a, &control_a).unwrap();
    let owner_a = recorded_owner!(&snapshot_a, &control_a, &dag_a);
    let (mut detached_a, old_a) = owner_a.detach_for_check(&snapshot_a, &control_a).unwrap();
    let foreign = detached_a
        .take_structural_capture_for_test()
        .expect("owner A sealed its graph");
    drop(old_a);
    drop(detached_a);
    // Owner B, a different session, plants the foreign carrier and attaches.
    let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut owner_b = RetainedEngine::new(DisabledCertificateSink);
    owner_b.disposal_probe = Some(DisposalProbe(drops.clone()));
    let (mut detached_b, _old_b) = owner_b.detach_for_check(&snapshot_b, &control_b).unwrap();
    detached_b.plant_structural_capture_for_test(foreign);
    let result = detached_b.attach(DisabledCertificateSink, &snapshot_b, &control_b);
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::AlienRecipe
            ))
        ))
    ));
    assert_eq!(
        drops.load(std::sync::atomic::Ordering::SeqCst),
        1,
        "the owner carrying the foreign carrier is consumed"
    );
}

#[test]
fn retained_transfer_rejects_same_owner_later_incarnation() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (mut detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let foreign = detached
        .take_structural_capture_for_test()
        .expect("detach seals the graph");
    drop(old);
    drop(detached);
    // The same owner under a later incarnation is foreign, not stale: the
    // incarnation, not the owner alone, is what the stamp binds.
    let later_incarnation = RetainedCheckId {
        incarnation: foreign.stamp().incarnation + 1,
        ..foreign.stamp().clone()
    };
    assert_eq!(
        foreign.validate(&later_incarnation),
        Err(ReplayIncompatibility::AlienRecipe)
    );
}

#[test]
fn retained_transfer_rejects_stale_carrier() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (mut detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let stale = detached
        .take_structural_capture_for_test()
        .expect("detach seals the graph");
    drop(old);
    drop(detached);
    // A carrier still validates against the transaction that owns it.
    assert!(stale.validate(stale.stamp()).is_ok());
    // A reissued transaction of the same owner (a later ordinal) is stale.
    let reissued = RetainedCheckId {
        ordinal: stale.stamp().ordinal + 1,
        ..stale.stamp().clone()
    };
    assert_eq!(
        stale.validate(&reissued),
        Err(ReplayIncompatibility::MissingRecipe)
    );
    // A recaptured query (a different capture identity) is stale too.
    let (_session2, snapshot2, _control2) = prepared_script(RECORDING_SCRIPT);
    let recaptured = RetainedCheckId {
        capture: snapshot2.capture_identity(),
        ..stale.stamp().clone()
    };
    assert_eq!(
        stale.validate(&recaptured),
        Err(ReplayIncompatibility::MissingRecipe)
    );
}

#[test]
fn retained_transfer_rejects_partial_carrier() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (mut detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let mut partial = detached
        .take_structural_capture_for_test()
        .expect("detach seals the graph");
    let full = partial.counts().introductions;
    assert!(full > 0);
    partial.truncate_introductions_for_test(full - 1);
    drop(old);
    detached.plant_structural_capture_for_test(partial);
    let mut sink = CheckingCertificate::new(&snapshot);
    sink.control = Some(&control);
    let result = detached.attach(sink, &snapshot, &control);
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::InvalidRecipe
            ))
        ))
    ));
}

const LINKING_SCRIPT: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun g (U) U)(define-fun ab () Bool (= a b))(define-fun bc () Bool (= b c))(assert (not (and (= (f a) (f c)) (= (g a) (g c)))))(check-sat-assuming (ab bc))";

#[test]
fn retained_transfer_rejects_truncated_link_table() {
    let (_session, snapshot, control) = prepared_script(LINKING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (mut detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let mut truncated = detached
        .take_structural_capture_for_test()
        .expect("detach seals the graph");
    let links = truncated.counts().links;
    assert!(links > 0, "the search stored a transient clause");
    truncated.truncate_links_for_test(links - 1);
    drop(old);
    detached.plant_structural_capture_for_test(truncated);
    let mut sink = CheckingCertificate::new(&snapshot);
    sink.control = Some(&control);
    let result = detached.attach(sink, &snapshot, &control);
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::InvalidRecipe
            ))
        ))
    ));
}

#[test]
fn retained_transfer_rejects_tainted_carrier() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = recorded_owner!(&snapshot, &control, &dag);
    let (mut detached, old) = owner.detach_for_check(&snapshot, &control).unwrap();
    let mut tainted = detached
        .take_structural_capture_for_test()
        .expect("detach seals the graph");
    tainted.latch_failure_for_test(ReplayIncompatibility::MissingRecipe);
    drop(old);
    detached.plant_structural_capture_for_test(tainted);
    let mut sink = CheckingCertificate::new(&snapshot);
    sink.control = Some(&control);
    let result = detached.attach(sink, &snapshot, &control);
    assert!(matches!(
        result,
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::MissingRecipe
            ))
        ))
    ));
}

#[test]
fn retained_transfer_carrier_survives_finish_and_the_next_detach_replaces_it() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut recorded: RetainedEngine<_> = recorded_owner!(&snapshot, &control, &dag);
    let fingerprint = graph_fingerprint(&recorded.solver.certificate.structural_capture);
    let owner = RetainedEngine::new(DisabledCertificateSink);
    let (mut detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    detached.seal_structural_capture_for_test(&mut recorded.solver.certificate);
    let attached = detached
        .attach(DisabledCertificateSink, &snapshot, &control)
        .unwrap();
    let purged = attached.purge(&snapshot, &control).unwrap();
    let (owner, _activation) = purged.finish_disabled(&snapshot, &control).unwrap();
    let carrier = owner
        .structural_capture()
        .expect("the carrier survives finish");
    assert_eq!(graph_fingerprint(carrier.graph()), fingerprint);
    // The outgoing disabled certificate has no graph: the next detach leaves none.
    let (detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    assert!(detached.structural_capture().is_none());
}

#[test]
fn retained_transfer_rejects_a_carrier_sealed_for_an_earlier_check() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut recorded: RetainedEngine<_> = recorded_owner!(&snapshot, &control, &dag);
    let owner = RetainedEngine::new(DisabledCertificateSink);
    let (mut detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    detached.seal_structural_capture_for_test(&mut recorded.solver.certificate);
    let earlier = detached
        .take_structural_capture_for_test()
        .expect("sealed for the first check");
    let attached = detached
        .attach(DisabledCertificateSink, &snapshot, &control)
        .unwrap();
    let purged = attached.purge(&snapshot, &control).unwrap();
    let (owner, _activation) = purged.finish_disabled(&snapshot, &control).unwrap();
    let (mut detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    detached.plant_structural_capture_for_test(earlier);
    assert!(matches!(
        detached.attach(DisabledCertificateSink, &snapshot, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                ReplayIncompatibility::MissingRecipe
            ))
        ))
    ));
}

#[test]
fn retained_transfer_disabled_owner_carries_nothing() {
    let (_session, snapshot, control) = prepared_script(RECORDING_SCRIPT);
    let owner = RetainedEngine::new(DisabledCertificateSink);
    assert!(owner.structural_capture().is_none());
    let (detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    assert!(detached.structural_capture().is_none());
    let attached = detached
        .attach(DisabledCertificateSink, &snapshot, &control)
        .unwrap();
    assert!(attached.structural_capture().is_none());
    let purged = attached.purge(&snapshot, &control).unwrap();
    assert!(purged.structural_capture().is_none());
    let (owner, activation) = purged.finish_disabled(&snapshot, &control).unwrap();
    assert!(!activation.is_empty());
    assert!(owner.structural_capture().is_none());
    // The next detach seals the disabled certificate: still nothing.
    let (detached, _old) = owner.detach_for_check(&snapshot, &control).unwrap();
    assert!(detached.structural_capture().is_none());
    let _ = detached
        .attach(DisabledCertificateSink, &snapshot, &control)
        .unwrap();
}

#[test]
fn retained_transfer_noncapturing_capture_storage_seals_nothing() {
    let (_session, snapshot, _control) = prepared_script(RECORDING_SCRIPT);
    let mut certificate = CheckingCertificate::new(&snapshot);
    let stamp = RetainedCheckId {
        owner: snapshot.owner(),
        incarnation: 1,
        ordinal: 0,
        capture: snapshot.capture_identity(),
    };
    assert!(
        certificate.seal_structural_capture(stamp).is_none(),
        "a non-capturing certificate owns no graph to seal"
    );
}
