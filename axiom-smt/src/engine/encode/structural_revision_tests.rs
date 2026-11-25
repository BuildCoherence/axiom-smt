use super::*;
use crate::engine::encode::structural_capture::{CaptureStorage, CapturedTerm, IntroductionRecipe};
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};

fn with_capture(
    f: impl FnOnce(&mut structural_capture::StructuralCapture, &QuerySnapshot, &CheckControl),
) {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (and p (or p q)))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<crate::engine::retained::RetainedTables>(
        &snapshot, &control, &dag,
    );
    encoder.encode(&control).unwrap();
    f(
        &mut encoder.solver.certificate.structural_capture,
        &snapshot,
        &control,
    );
}

#[test]
fn structural_audit_reuses_unchanged_capture_with_reference_off() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(true);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let before = structural_audit::AUDIT_WALKS.get();
        let references = crate::engine::recompute_switch::structural_audits();
        capture.audit_structure(snapshot, control).unwrap();
        assert_eq!(structural_audit::AUDIT_WALKS.get(), before);
        assert_eq!(
            crate::engine::recompute_switch::structural_audits(),
            references
        );
        let stopped = control
            .exhaust(crate::check_control::ResourceKind::Steps)
            .unwrap_err();
        assert_eq!(
            capture.audit_structure(snapshot, control),
            Err(RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                stopped
            )))
        );
    });
}

#[test]
fn structural_audit_reference_runs_and_counts_on_every_cached_hit() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(false);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let walks = structural_audit::AUDIT_WALKS.get();
        let references = crate::engine::recompute_switch::structural_audits();
        capture.audit_structure(snapshot, control).unwrap();
        assert_eq!(structural_audit::AUDIT_WALKS.get(), walks + 1);
        assert_eq!(
            crate::engine::recompute_switch::structural_audits(),
            references + 1
        );
    });
}

#[test]
fn structural_audit_rejects_changed_recipe_with_reference_off() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(true);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let before = structural_audit::AUDIT_WALKS.get();
        capture.introductions_mut_for_test()[0] = IntroductionRecipe::Alias {
            term: CapturedTerm::Derived(usize::MAX),
            literal: Lit(0),
        };
        assert!(capture.audit_structure(snapshot, control).is_err());
        assert_eq!(structural_audit::AUDIT_WALKS.get(), before + 1);
    });
}

#[test]
fn structural_audit_rejects_a_foreign_owner_after_caching() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(true);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let (_session, foreign, foreign_control) =
            prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
        assert_ne!(snapshot.owner(), foreign.owner());
        assert!(capture.audit_structure(&foreign, &foreign_control).is_err());
    });
}

#[test]
#[should_panic(expected = "cached structural audit differs from full audit")]
fn structural_audit_reference_rejects_unstamped_corruption() {
    with_capture(|capture, snapshot, control| {
        let _reference = crate::engine::recompute_switch::set_off_for_test(false);
        capture.audit_structure(snapshot, control).unwrap();
        capture.damage_introduction_without_revision_for_test();
        capture.audit_structure(snapshot, control).unwrap();
    });
}

#[test]
fn structural_audit_reference_preserves_a_stopped_control() {
    with_capture(|capture, snapshot, control| {
        let _reference = crate::engine::recompute_switch::set_off_for_test(false);
        capture.audit_structure(snapshot, control).unwrap();
        control
            .exhaust(crate::check_control::ResourceKind::Steps)
            .unwrap_err();
        assert!(matches!(
            capture.audit_structure(snapshot, control),
            Err(crate::engine::retained::RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::Stopped(_)
            ))
        ));
    });
}

#[test]
fn structural_audit_rechecks_a_stale_owner_key() {
    let _reference = crate::engine::recompute_switch::set_off_for_test(true);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let walks = structural_audit::AUDIT_WALKS.get();
        capture.damage_audited_owner_for_test();
        capture.audit_structure(snapshot, control).unwrap();
        assert_eq!(structural_audit::AUDIT_WALKS.get(), walks + 1);
    });
}

#[test]
fn structural_audit_rechecks_a_stale_arena_key() {
    let _reference = crate::engine::recompute_switch::set_off_for_test(true);
    with_capture(|capture, snapshot, control| {
        capture.audit_structure(snapshot, control).unwrap();
        let walks = structural_audit::AUDIT_WALKS.get();
        capture.damage_audited_arena_for_test();
        capture.audit_structure(snapshot, control).unwrap();
        assert_eq!(structural_audit::AUDIT_WALKS.get(), walks + 1);
    });
}

#[test]
fn structural_audit_reference_counter_is_independent() {
    use crate::engine::recompute_switch as sw;
    let _reference = sw::set_off_for_test(false);
    let before = [
        sw::reference_walks(),
        sw::differential_seals(),
        sw::plan_recomputes(),
        sw::census_recaptures(),
    ];
    let structural = sw::structural_audits();
    assert!(sw::gate_structural_audit());
    assert_eq!(sw::structural_audits(), structural + 1);
    assert_eq!(
        [
            sw::reference_walks(),
            sw::differential_seals(),
            sw::plan_recomputes(),
            sw::census_recaptures()
        ],
        before
    );
}
