use super::*;
use crate::engine::recompute_switch;
use crate::engine::sat::certificate::{RootNormalization, RootNormalizationOutcome};

fn event() -> RootNormalization {
    RootNormalization {
        source_artifact: ArtifactId::from_raw(11),
        source: Box::new([Lit(0), Lit(2), Lit(2)]),
        output: Box::new([Lit(0), Lit(4)]),
        outcome: RootNormalizationOutcome::Simplified(ArtifactId::from_raw(12)),
        reasons: Box::new([
            (Lit(6), ArtifactId::from_raw(13)),
            (Lit(8), ArtifactId::from_raw(14)),
        ]),
    }
}

fn changed(field: usize) -> RootNormalization {
    let mut record = event();
    match field {
        0 => record.source_artifact = ArtifactId::from_raw(21),
        1 => record.source[0] = Lit(1),
        2 => record.source = Box::new([Lit(0), Lit(2)]),
        3 => record.source.swap(0, 1),
        4 => record.output[0] = Lit(1),
        5 => record.output = Box::new([Lit(0), Lit(4), Lit(4)]),
        6 => record.output.swap(0, 1),
        7 => record.outcome = RootNormalizationOutcome::Tautology,
        8 => record.outcome = RootNormalizationOutcome::Satisfied(Lit(0)),
        9 => record.outcome = RootNormalizationOutcome::Simplified(ArtifactId::from_raw(22)),
        10 => record.reasons[0].0 = Lit(7),
        11 => record.reasons[0].1 = ArtifactId::from_raw(23),
        12 => record.reasons = Box::new([(Lit(6), ArtifactId::from_raw(13))]),
        13 => record.reasons.swap(0, 1),
        14 => {
            record.reasons = Box::new([
                (Lit(6), ArtifactId::from_raw(13)),
                (Lit(6), ArtifactId::from_raw(13)),
                (Lit(8), ArtifactId::from_raw(14)),
            ])
        }
        _ => unreachable!(),
    }
    record
}

#[test]
fn normalization_membership_preserves_order_and_duplicates() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    assert!(!capture.contains_normalization(&event()));
    capture.record_normalization(event());
    capture.record_normalization(event());
    assert!(capture.contains_normalization(&event()));
    assert_eq!(capture.normalizations(), &[event(), event()]);
    assert_eq!(
        capture.normalization_indices[&normalization_hash(&event())],
        [0, 1]
    );
    assert_eq!(
        capture.normalization_index_revision,
        capture.normalizations.revision
    );
}

#[test]
fn normalization_hash_includes_each_equality_field() {
    for field in 0..15 {
        assert_ne!(
            normalization_hash(&event()),
            normalization_hash(&changed(field)),
            "field {field}"
        );
    }
    let mut satisfied = event();
    satisfied.outcome = RootNormalizationOutcome::Satisfied(Lit(0));
    let before = normalization_hash(&satisfied);
    satisfied.outcome = RootNormalizationOutcome::Satisfied(Lit(1));
    assert_ne!(before, normalization_hash(&satisfied));
}

#[test]
fn normalization_membership_compares_full_records_on_hash_collisions() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    for field in 0..15 {
        let query = changed(field);
        capture
            .normalization_indices
            .insert(normalization_hash(&query), vec![0]);
        assert!(!capture.contains_normalization(&query), "field {field}");
    }
}

#[test]
fn normalization_membership_searches_all_candidates_and_checks_positions() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(changed(1));
    capture.record_normalization(event());
    capture
        .normalization_indices
        .insert(normalization_hash(&event()), vec![usize::MAX, 0, 1]);
    assert!(capture.contains_normalization(&event()));
}

#[test]
fn normalization_membership_falls_back_after_clear_and_append() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    capture.clear_normalizations_for_test();
    assert!(!capture.contains_normalization(&event()));
    capture.record_normalization(changed(1));
    assert!(capture.contains_normalization(&changed(1)));
    assert!(!capture.contains_normalization(&event()));
    assert_ne!(
        capture.normalization_index_revision,
        capture.normalizations.revision
    );
}

#[test]
fn normalization_membership_falls_back_after_mutable_access_and_reordering() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    capture.record_normalization(changed(1));
    capture.normalizations_mut_for_test().swap(0, 1);
    assert!(capture.contains_normalization(&event()));
    capture.normalizations_mut_for_test()[1].source[0] = Lit(3);
    assert!(!capture.contains_normalization(&event()));
    let mut current = event();
    current.source[0] = Lit(3);
    assert!(capture.contains_normalization(&current));
}

#[test]
fn normalization_membership_falls_back_when_revision_is_exhausted() {
    let _switch = recompute_switch::set_off_for_test(true);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    capture.normalizations.revision = u64::MAX;
    capture.normalization_index_revision = u64::MAX;
    capture.normalization_indices.clear();
    assert!(capture.contains_normalization(&event()));
    capture.record_normalization(changed(1));
    assert!(capture.contains_normalization(&changed(1)));
    assert_eq!(capture.normalizations.revision, u64::MAX);
    assert!(capture.normalization_indices.is_empty());
}

#[test]
fn normalization_membership_index_moves_and_resets_with_capture() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    let moved = capture.seal().unwrap();
    assert!(moved.contains_normalization(&event()));
    assert!(!capture.contains_normalization(&event()));
    assert!(capture.normalization_indices.is_empty());
    assert_eq!(capture.normalization_index_revision, 0);
}

#[test]
fn normalization_membership_reference_counts_each_lookup_and_obeys_switch() {
    let other_counts = || {
        [
            recompute_switch::reference_walks(),
            recompute_switch::differential_seals(),
            recompute_switch::plan_recomputes(),
            recompute_switch::census_recaptures(),
            recompute_switch::admission_references(),
            recompute_switch::structural_audits(),
            recompute_switch::plan_inputs(),
            recompute_switch::readiness_consumptions(),
            recompute_switch::preview_handoffs(),
            recompute_switch::replay_records(),
            recompute_switch::introduction_indexes(),
            recompute_switch::query_dags(),
            recompute_switch::detach_comparisons(),
            recompute_switch::artifact_lookups(),
            recompute_switch::assertion_memberships(),
        ]
    };
    let others = other_counts();
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    let before = recompute_switch::normalization_memberships();
    {
        let _switch = recompute_switch::set_off_for_test(false);
        assert!(capture.contains_normalization(&event()));
        assert!(!capture.contains_normalization(&changed(1)));
        capture.clear_normalizations_for_test();
        assert!(!capture.contains_normalization(&event()));
    }
    assert_eq!(recompute_switch::normalization_memberships() - before, 3);
    let before = recompute_switch::normalization_memberships();
    let _switch = recompute_switch::set_off_for_test(true);
    assert!(!capture.contains_normalization(&event()));
    assert_eq!(recompute_switch::normalization_memberships(), before);
    assert_eq!(other_counts(), others);
}

#[test]
fn normalization_membership_reference_detects_equal_revision_corruption() {
    let _switch = recompute_switch::set_off_for_test(false);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    capture.normalization_indices.clear();
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        capture.contains_normalization(&event());
    }))
    .is_err());
}

#[test]
fn normalization_membership_uses_its_index_with_the_reference_off() {
    let _switch = recompute_switch::set_off_for_test(true);
    let mut capture = StructuralCapture::default();
    capture.record_normalization(event());
    capture.normalization_indices.clear();
    assert!(!capture.contains_normalization(&event()));
    assert!(capture.normalizations().contains(&event()));
}
