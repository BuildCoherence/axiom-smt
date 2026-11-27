// Pin tests for the read-only compatibility preview.

use super::replay_plan_tests::*;
use super::*;
use crate::engine::encode::replay_plan::ReplayPlan;
use crate::engine::encode::structural_capture::{
    CapturedTransientLink, StructuralCapture, TransientLinkTarget,
};
use crate::engine::retained::{
    CompatibilityEvidence, ReplayIncompatibility, RetainedAbort, RetainedPreparationError,
    ReuseRejection,
};
use crate::engine::sat::certificate::{AttachmentSink, RootNormalizationOutcome};
use crate::engine::sat::transport::RetainedTransportError;

/// The retained owner the prepared fixture first reaches: a pushed assertion under
/// the initial scope, so popping it later is a recheck, not a fresh check.
const FIRST: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)\
     (assert (or p q r))(push 1)(assert p)(check-sat)";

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
    fresh: &RetainedCheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<
    CompatibilityEvidence,
    RetainedTransportError<crate::certify::TransientCertificateFailure>,
> {
    let storage = owner.solver.preview_readback_for_test();
    let old = certificate_readback(&owner.solver.certificate);
    let fresh_readback = certificate_readback(fresh);
    let result = owner.preview_compatibility(fresh, snapshot, control);
    assert!(
        owner.solver.preview_readback_for_test() == storage,
        "owner storage read-back changed"
    );
    assert!(
        certificate_readback(&owner.solver.certificate) == old,
        "owner certificate read-back changed"
    );
    assert!(
        certificate_readback(fresh) == fresh_readback,
        "sink read-back changed"
    );
    result
}

fn preparation(
    error: RetainedPreparationError,
) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    RetainedTransportError::Preparation(error)
}

fn refused_recipe() -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    preparation(RetainedPreparationError::Rejected(
        ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe),
    ))
}

/// Admit an owned artifact into the retained store and the capture's preview closure.
fn admitted_local(
    owner: &mut RetainedEngine<RetainedCheckingCertificate<'_>>,
    first: &QuerySnapshot,
) -> ArtifactId {
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([first.assertions()[0].id], first).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let named = owner.solver.admit_artifact(first, metadata).unwrap();
    owner.solver.capture_preview_artifact_for_test(named);
    named
}

/// Find the normalization event whose source a needed clause names, so its
/// source stays in the named set no matter which field is retargeted.
fn needed_event_source(
    evidence: &CompatibilityEvidence,
    capture: &StructuralCapture,
) -> ArtifactId {
    let event = capture
        .normalizations()
        .iter()
        .find(|event| {
            evidence.records.iter().any(|&record| {
                capture.clauses().iter().any(|clause| {
                    clause.record == record && clause.artifact == event.source_artifact
                })
            })
        })
        .expect("a needed clause names the event source");
    event.source_artifact
}

/// A needed transient link whose stored artifact the predicted purge does not
/// keep is refused as MissingRecipe, and the owner and sink read back unchanged.
#[test]
fn compatibility_preview_needed_transient_link_artifact_pruned_by_real_purge_is_missing() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    // The undamaged state previews as kept, and a needed record holds a stored link.
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let graph = &owner.solver.certificate.structural_capture;
    let index = graph
        .links()
        .iter()
        .position(|link| {
            evidence.records.contains(&link.record)
                && matches!(
                    &graph.introductions()[link.record],
                    structural_capture::IntroductionRecipe::TrustedLearned { .. }
                )
        })
        .expect("a needed record holds a stored transient link");

    let record = graph.links()[index].record;
    let handle = graph.links()[index].handle;
    let named = admitted_local(&mut owner, &first);
    owner
        .solver
        .certificate
        .structural_capture
        .push_link_for_test(CapturedTransientLink {
            record,
            handle,
            artifact: named,
            target: TransientLinkTarget::Clause(Box::new([])),
        });
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(refused_recipe())
    );
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert_eq!(
        ReplayPlan::build(&capture, &census).err(),
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    );
}

/// A needed normalization event whose source is named and whose reason
/// artifact the predicted purge does not keep is refused as MissingRecipe, and
/// the owner and sink read back unchanged.
#[test]
fn compatibility_preview_needed_normalization_reason_artifact_pruned_by_real_purge_is_missing() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    // The undamaged state previews as kept, before any reason is named.
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let graph = &owner.solver.certificate.structural_capture;
    let source = needed_event_source(&evidence, graph);
    assert!(
        graph
            .normalizations()
            .iter()
            .any(|event| event.source_artifact == source && event.reasons.is_empty()),
        "the event is a genuine state before the reason is named"
    );

    let named = admitted_local(&mut owner, &first);
    let event = owner
        .solver
        .certificate
        .structural_capture
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| event.source_artifact == source)
        .unwrap();
    event.reasons = Box::from([(event.source[0], named)]);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(refused_recipe())
    );
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert_eq!(
        ReplayPlan::build(&capture, &census).err(),
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    );
}

/// A needed normalization event whose simplified result the predicted purge
/// does not keep is refused as MissingRecipe, and the owner and sink read back
/// unchanged.
#[test]
fn compatibility_preview_needed_normalization_result_artifact_pruned_by_real_purge_is_missing() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    // The undamaged state previews as kept.
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let source = needed_event_source(&evidence, &owner.solver.certificate.structural_capture);

    let named = admitted_local(&mut owner, &first);
    let event = owner
        .solver
        .certificate
        .structural_capture
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| event.source_artifact == source)
        .unwrap();
    event.outcome = RootNormalizationOutcome::Simplified(named);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(refused_recipe())
    );
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    assert_eq!(
        ReplayPlan::build(&capture, &census).err(),
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    );
}

/// An occurrence of a popped assertion is not a kept root, so an artifact kept
/// only through that occurrence's coverage is pruned and a needed record
/// naming it is refused as MissingRecipe.
#[test]
fn compatibility_preview_artifact_kept_only_through_a_popped_assertion_occurrence_is_missing() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    // The undamaged state, with an empty occurrence table, previews as kept.
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let source = needed_event_source(&evidence, &owner.solver.certificate.structural_capture);

    let popped = first.assertions()[1].id;
    let kept = admitted_local(&mut owner, &first);
    owner.insert_occurrence_for_test(
        popped,
        dag.ir_id(dag.assertions[1]),
        ScopeToken::for_snapshot(&second),
        kept,
    );
    let event = owner
        .solver
        .certificate
        .structural_capture
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| event.source_artifact == source)
        .unwrap();
    event.outcome = RootNormalizationOutcome::Simplified(kept);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(refused_recipe())
    );
}

/// An occurrence of an active assertion is a kept root, so an artifact kept
/// only through the retention table's root stays readable and the needed
/// record naming it previews as kept.
#[test]
fn compatibility_preview_artifact_kept_only_through_the_retention_table_is_readable() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    // The undamaged state, with an empty occurrence table, previews as kept.
    let undamaged = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let source = needed_event_source(&undamaged, &owner.solver.certificate.structural_capture);

    let active = second.assertions()[0].id;
    let kept = admitted_local(&mut owner, &first);
    owner.insert_occurrence_for_test(
        active,
        dag.ir_id(dag.assertions[0]),
        ScopeToken::for_snapshot(&second),
        kept,
    );
    let event = owner
        .solver
        .certificate
        .structural_capture
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| event.source_artifact == source)
        .unwrap();
    event.outcome = RootNormalizationOutcome::Simplified(kept);
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    // The damaged state still previews as kept, with the same needed records.
    let kept_evidence = preview_unchanged(&owner, &fresh, &second, &control)
        .expect("the retention table's kept root stays readable");
    assert_eq!(kept_evidence.records, undamaged.records);
}

/// The preview polls every boundary of the retained seed at its full depth, and
/// a stop already latched when the preview is entered is reported at the first
/// poll tick with no further polls of the shared walk.
#[test]
fn compatibility_preview_polls_pinned_and_latched_stop_reported_at_the_first_poll() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");

    // A full preview of the undamaged state consumes exactly the pinned poll
    // ticks and leaves the owner and sink read back unchanged.
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..crate::query::CheckLimits::default()
        },
        move || {
            counter.set(counter.get() + 1);
            Duration::ZERO
        },
    );
    let fresh = sink(&second, &counting);
    let storage = owner.solver.preview_readback_for_test();
    let owner_certificate = certificate_readback(&owner.solver.certificate);
    let fresh_readback = certificate_readback(&fresh);
    owner
        .preview_compatibility(&fresh, &second, &counting)
        .expect("the undamaged state previews as kept");
    assert!(
        owner.solver.preview_readback_for_test() == storage,
        "owner storage read-back changed"
    );
    assert!(
        certificate_readback(&owner.solver.certificate) == owner_certificate,
        "owner certificate read-back changed"
    );
    assert!(
        certificate_readback(&fresh) == fresh_readback,
        "sink read-back changed"
    );
    assert_eq!(ticks.get(), 453);

    // A stop latched before the preview is entered is reported at the first
    // poll tick, with no further polls of the shared walk.
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let latched = CheckControl::with_test_clock(
        &crate::query::CheckLimits {
            timeout: Some(Duration::from_millis(500)),
            ..crate::query::CheckLimits::default()
        },
        move || {
            let n = counter.get() + 1;
            counter.set(n);
            if n == 1 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    assert!(
        latched.poll().is_err(),
        "the stop latches before the preview enters"
    );
    assert_eq!(ticks.get(), 1);
    let fresh = sink(&second, &latched);
    assert_eq!(
        owner.preview_compatibility(&fresh, &second, &latched).err(),
        Some(preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Stopped(crate::check_control::StopReason::TimedOut)
        )))
    );
    assert_eq!(ticks.get(), 1, "no further polls reach the shared walk");
}
// ---------------------------------------------------------------------------
// over-naming: the read-only preview names every clause
// row, link, and same-source normalization event of a needed record, but the
// consuming continuation reads only the rows and the one selected link. The
// over-named extras are retained roots, so on every real fixture the preview's
// answer is unchanged; it changes only when an over-named needed link is
// pruned, which no real fixture produces.

/// The exact post-purge read set of the consuming continuation: every clause
/// row of a needed record (the recapture re-validates all rows), the transient
/// link each surviving occurrence selects, every normalization event whose
/// source is a read clause row, and the local context.
fn continuation_read_set(
    capture: &StructuralCapture,
    census: &crate::engine::sat::retained::CheckedOccurrenceSnapshot<
        '_,
        RetainedCheckingCertificate<'_>,
    >,
    plan: &ReplayPlan,
) -> std::collections::HashSet<ArtifactId> {
    let mut read = std::collections::HashSet::default();
    for clause in capture.clauses() {
        if plan.records.contains(&clause.record) {
            read.insert(clause.artifact);
        }
    }
    for (index, origin) in plan.occurrences.iter().enumerate() {
        if let Some(origin) = origin {
            let (_, emission, _) = census.planning_records().nth(index).unwrap();
            for link in capture.links() {
                if link.record == origin.record && link.artifact == emission.artifact() {
                    read.insert(link.artifact);
                }
            }
        }
    }
    let read_sources = read.clone();
    for event in capture.normalizations() {
        if read_sources.contains(&event.source_artifact) {
            read.insert(event.source_artifact);
            for &(_, artifact) in event.reasons.iter() {
                read.insert(artifact);
            }
            if let RootNormalizationOutcome::Simplified(artifact) = event.outcome {
                read.insert(artifact);
            }
        }
    }
    if let Some(local) = capture.local_context() {
        read.insert(local);
    }
    read
}

/// On the populated combined fixture no named artifact is pruned by the real
/// purge, so the preview's over-naming (naming every clause row, link, and
/// same-source event of a needed record) never changes the preview's answer; it
/// changes only when an over-named needed link is pruned (the next two tests).
#[test]
fn over_naming_is_inert_on_the_populated_combined_fixture() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, _, registry, view) = census.planning_context();

    let named = std::cell::RefCell::new(Vec::new());
    let plan = ReplayPlan::from_survivors(
        capture.graph(),
        &second,
        &control,
        view,
        census
            .planning_records()
            .map(|(source, emission, administrative)| (source, &**emission, administrative)),
        |artifact| {
            named.borrow_mut().push(artifact);
            true
        },
    )
    .unwrap();
    let named: std::collections::HashSet<_> = named.into_inner().into_iter().collect();
    let read = continuation_read_set(capture.graph(), &census, &plan);

    // Safety: the preview never names less than the continuation reads.
    assert!(
        read.is_subset(&named),
        "read but not named: {read:?} not among {named:?}"
    );
    // Inert on a real fixture: no named artifact is pruned, so the preview's
    // answer is unchanged even though it over-names.
    let pruned_named: Vec<_> = named
        .iter()
        .filter(|artifact| !registry.contains(**artifact))
        .collect();
    assert!(
        pruned_named.is_empty(),
        "a named artifact was pruned on a real fixture: {pruned_named:?}"
    );
    let over_named = named.difference(&read).count();
    eprintln!(
        "combined: named={} read={} over_named={}",
        named.len(),
        read.len(),
        over_named
    );
}

/// Step 3(b): the present conservative answer on the state where the over-naming
/// changes an answer. A needed record is extended with a transient link to a
/// fresh artifact the real purge prunes and the replay never reads. The preview
/// names the link (needed record) and refuses read-only; the owner and sink
/// read back unchanged, so the refusal is reusable and the owner untouched.
#[test]
fn conservative_over_naming_of_a_pruned_needed_link_refuses_read_only() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let fresh = sink(&second, &control);

    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let graph = &owner.solver.certificate.structural_capture;
    let (record, handle) = graph
        .links()
        .iter()
        .find(|link| {
            evidence.records.contains(&link.record)
                && matches!(
                    &graph.introductions()[link.record],
                    structural_capture::IntroductionRecipe::TrustedLearned { .. }
                )
        })
        .map(|link| (link.record, link.handle))
        .expect("a needed record holds a stored transient link");
    let pruned = admitted_local(&mut owner, &first);
    owner
        .solver
        .certificate
        .structural_capture
        .push_link_for_test(CapturedTransientLink {
            record,
            handle,
            artifact: pruned,
            target: TransientLinkTarget::Clause(Box::new([])),
        });
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &control).err(),
        Some(refused_recipe()),
        "the conservative preview names the pruned needed link and refuses read-only"
    );
}

/// Step 2: on the same state, the consuming continuation reads exactly the read
/// set, which does not include the pruned over-named link. With the naming check
/// bypassed (readability forced true) the plan builds and the recapture
/// succeeds, so the over-naming was the only thing that refused.
#[test]
fn pruned_needed_link_is_not_read_by_the_continuation() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");

    let fresh = sink(&second, &control);
    let evidence = preview_unchanged(&owner, &fresh, &second, &control).unwrap();
    let graph = &owner.solver.certificate.structural_capture;
    let (record, handle) = graph
        .links()
        .iter()
        .find(|link| {
            evidence.records.contains(&link.record)
                && matches!(
                    &graph.introductions()[link.record],
                    structural_capture::IntroductionRecipe::TrustedLearned { .. }
                )
        })
        .map(|link| (link.record, link.handle))
        .expect("a needed record holds a stored transient link");
    let pruned = admitted_local(&mut owner, &first);
    owner
        .solver
        .certificate
        .structural_capture
        .push_link_for_test(CapturedTransientLink {
            record,
            handle,
            artifact: pruned,
            target: TransientLinkTarget::Clause(Box::new([])),
        });
    owner
        .solver
        .certificate
        .audit_structural_capture(&second, &control)
        .unwrap();

    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let (_, _, _, view) = census.planning_context();

    // The post-purge plan (real readability) refuses at the expensive error
    // location; the bypassed plan (readability forced true) names the same set,
    // including the pruned link.
    assert_eq!(
        ReplayPlan::build(&capture, &census).err(),
        Some(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        )),
        "the post-purge plan refuses, at the expensive error location"
    );
    let named = std::cell::RefCell::new(Vec::new());
    let plan = ReplayPlan::from_survivors(
        capture.graph(),
        &second,
        &control,
        view,
        census
            .planning_records()
            .map(|(source, emission, administrative)| (source, &**emission, administrative)),
        |artifact| {
            named.borrow_mut().push(artifact);
            true
        },
    )
    .expect("the naming check is bypassed");
    let named: std::collections::HashSet<_> = named.into_inner().into_iter().collect();
    assert!(named.contains(&pruned), "the over-named link must be named");
    let read = continuation_read_set(capture.graph(), &census, &plan);
    assert!(
        !read.contains(&pruned),
        "the pruned over-named link is not in the continuation's read set"
    );

    // The actual reading succeeds with the naming check bypassed.
    let receipts = crate::engine::encode::replay_approval::recapture_records(
        &mut census,
        capture.graph(),
        &plan,
        &second,
        &control,
    )
    .expect("recapture records succeeds");
    crate::engine::encode::replay_approval::recapture_approvals(
        &mut census,
        capture.graph(),
        &plan,
        &receipts,
    )
    .expect("recapture approvals succeed");
}

#[test]
fn compatibility_preview_stops_at_the_first_semantic_retirement_poll_read_only() {
    use crate::engine::encode::replay_plan::{NeededRecords, ReplayPlan};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let clock = |ticks: Rc<Cell<usize>>, stop: usize| {
        CheckControl::with_test_clock(
            &crate::query::CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..Default::default()
            },
            move || {
                let tick = ticks.get() + 1;
                ticks.set(tick);
                if tick == stop {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        )
    };
    let seed_ticks = Rc::new(Cell::new(0));
    let seed_control = clock(seed_ticks.clone(), usize::MAX);
    let seed = owner
        .solver
        .preview_compatibility_seed(&second, &seed_control, &[])
        .unwrap();
    let capture = &owner.solver.certificate.structural_capture;
    let audit_ticks = Rc::new(Cell::new(0));
    capture
        .audit_structure(&second, &clock(audit_ticks.clone(), usize::MAX))
        .unwrap();
    let index_ticks = Rc::new(Cell::new(0));
    NeededRecords::new(capture, &second, &clock(index_ticks.clone(), usize::MAX)).unwrap();
    let selection_ticks = Rc::new(Cell::new(0));
    ReplayPlan::obsolete_occurrences(
        capture,
        &second,
        &clock(selection_ticks.clone(), usize::MAX),
        &seed.projection,
        &seed.survivors,
    )
    .unwrap();
    let records = capture.introductions().len();
    let clauses = capture.clauses().len();
    let links = capture.links().len();
    let normalizations = capture.normalizations().len();
    let audit_polls = records
        + clauses
        + links
        + normalizations
        + capture.metadata().len()
        + capture.artifacts().len()
        + 1;
    let index_polls = records + clauses + links + normalizations;
    let record_polls = 2 * records;
    let candidate_polls = seed.survivors.len();
    let nonadministrative = seed.survivors.iter().filter(|(_, _, admin)| !admin).count();
    let exact_rows = capture
        .clauses()
        .iter()
        .filter(|clause| {
            seed.survivors
                .iter()
                .any(|(_, emission, admin)| !admin && emission.artifact() == clause.artifact)
        })
        .count();
    let resolver_polls = nonadministrative + exact_rows;
    assert_eq!(audit_ticks.get(), audit_polls);
    assert_eq!(index_ticks.get(), index_polls);
    assert_eq!(
        selection_ticks.get(),
        audit_polls + index_polls + record_polls + candidate_polls + resolver_polls
    );
    assert_eq!(
        (
            audit_polls,
            index_polls,
            record_polls,
            candidate_polls,
            resolver_polls
        ),
        (23, 15, 18, 3, 5)
    );
    assert_eq!(selection_ticks.get(), 64);
    let first_new_poll = seed_ticks.get() - selection_ticks.get() + 1;
    assert_eq!(first_new_poll, 278);
    eprintln!("semantic polls: audit={audit_polls} index={index_polls} record={record_polls} candidate={candidate_polls} resolver={resolver_polls} total=64 first=278");
    let stopped_ticks = Rc::new(Cell::new(0));
    let stopped = clock(stopped_ticks.clone(), first_new_poll);
    let fresh = sink(&second, &stopped);
    assert_eq!(
        preview_unchanged(&owner, &fresh, &second, &stopped).err(),
        Some(preparation(RetainedPreparationError::Aborted(
            RetainedAbort::Stopped(crate::check_control::StopReason::TimedOut)
        )))
    );
    assert_eq!(stopped_ticks.get(), first_new_poll);
}
