use super::replay_plan_tests::{
    checked_sat_owner, combined_checked_owner, replay_pair, COMBINED_FIRST,
};
use super::*;
use crate::engine::encode::replay_plan::{ClauseDiscovery, ReplayPlan};
use crate::engine::encode::structural_transfer::CaptureCarrier;
use crate::engine::retained::ReplayIncompatibility;
use crate::engine::sat::certificate::RootNormalizationOutcome;
use crate::engine::sat::retained::{CheckedOccurrenceSnapshot, CheckedRawEmission};

const XOR_PIN: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)";

fn assert_missing(
    capture: &CaptureCarrier,
    census: &mut CheckedOccurrenceSnapshot<'_, RetainedCheckingCertificate<'_>>,
) {
    assert!(matches!(
        ReplayPlan::build(capture, census),
        Err(crate::engine::retained::RetainedPreparationError::Rejected(
            crate::engine::retained::ReuseRejection::CheckedReplay(
                ReplayIncompatibility::MissingRecipe
            )
        ))
    ));
    assert!(census.certificate().failure.is_none());
    assert!(census.certificate().ready_for_search());
}

/// A needed record whose normalization names a reason artifact that the
/// registry no longer holds: the plan refuses read-only as MissingRecipe.
#[test]
fn replay_plan_missing_normalization_reason_is_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(XOR_PIN);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot([second.assertions()[0].id], &second).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let source = solver.admit_replay_artifact_for_test(&second, &metadata);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let before = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = census
        .planning_records()
        .enumerate()
        .position(|(index, (role, _, _))| {
            matches!(
                role,
                crate::engine::sat::retained::CheckedOccurrenceSource::Long { .. }
            ) && before.discoveries[index] == ClauseDiscovery::Local
        })
        .expect("local long survives");
    let origin = before.occurrences[ordinal].unwrap();
    let body = match &capture.graph().introductions()[origin.record] {
        IntroductionRecipe::DefaultEncoding { clauses, .. } => {
            clauses[origin.ordinal as usize].to_vec()
        }
        other => panic!("local gate expected: {other:?}"),
    };
    let clause_index = capture
        .graph()
        .clauses()
        .iter()
        .position(|clause| clause.record == origin.record && clause.ordinal == origin.ordinal)
        .unwrap();
    capture
        .graph_mut_for_test()
        .set_clause_artifact_to(clause_index, source);
    let event = capture
        .graph_mut_for_test()
        .normalizations_mut_for_test()
        .iter_mut()
        .find(|event| {
            let mut left = event.source.to_vec();
            left.sort_unstable();
            let mut right = body.clone();
            right.sort_unstable();
            left == right
        })
        .unwrap();
    event.source_artifact = source;
    event.outcome = RootNormalizationOutcome::Simplified(ArtifactId::LOCAL);
    // A reason whose witnessing artifact is not present in the registry.
    event.reasons = Box::from([(body[0], crate::engine::artifact::ArtifactId::from_raw(9999))]);
    capture
        .graph_mut_for_test()
        .capture_artifact(source, census.planning_context().2, &mut || control.poll())
        .unwrap();
    capture.reseal_counts_for_test();
    assert_missing(&capture, &mut census);
}

/// A needed record whose metadata no longer validates against the second
/// snapshot (its provenance owner is a foreign revision): the plan refuses
/// read-only as MissingRecipe. No real script reaches the state: on the combined
/// fixture after the pop, every needed record's metadata still validates, so the
/// single-field provenance damage is the producer the hook names.
#[test]
fn replay_plan_stale_needed_metadata_is_a_read_only_refusal() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p))");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    let mut census = solver.checked_occurrences(&second).unwrap();
    // Unmutated: the plan builds and every needed record's metadata validates.
    let before = ReplayPlan::build(&capture, &census).unwrap();
    assert!(before.records.iter().all(|&index| {
        capture
            .graph()
            .metadata()
            .get(&index)
            .is_none_or(|meta| meta.validate_for(&second).is_ok())
    }));
    // Damage one field (the provenance owner) of one needed record's metadata.
    let damaged = before
        .records
        .iter()
        .copied()
        .find(|&index| capture.graph().metadata().get(&index).is_some())
        .expect("a needed record carries metadata");
    capture
        .graph_mut_for_test()
        .damage_metadata_provenance_for_test(damaged, u64::MAX);
    assert_missing(&capture, &mut census);
}

/// A census occurrence whose raw body carries a selector literal (an ite branch
/// clause kept alive in a pushed scope) resolves to the record whose stored body
/// carries that selector: the projection drops it before the semantic bodies are
/// compared.
#[test]
fn replay_plan_selector_literal_occurrence_resolves_to_true_record() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const x U)(declare-const a U)(declare-const b U)(declare-const p Bool)(push 1)(assert (= x (ite p a b)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert (= x a))(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    let (_, _, _, view) = census.planning_context();
    let sel_occ = census
        .planning_records()
        .enumerate()
        .find(|(_, (_, emission, _))| {
            let emission: &CheckedRawEmission = emission;
            emission
                .raw()
                .iter()
                .any(|literal| view.is_selector(literal.var()))
        })
        .map(|(ordinal, _)| ordinal)
        .expect("a census occurrence carries a selector literal");
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    // The ite branch clause (record 15, ordinal 0) carries the selector literal;
    // the projection drops it so the semantic body matches and the occurrence
    // resolves to its true producer.
    assert_eq!(
        plan.occurrences[sel_occ],
        Some(crate::engine::encode::replay_plan::ClauseOrigin {
            record: 15,
            ordinal: 0
        })
    );
}
