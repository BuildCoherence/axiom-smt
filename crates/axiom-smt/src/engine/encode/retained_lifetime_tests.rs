use super::*;
use crate::engine::artifact::{AncestryStore, ArtifactAncestry};
use crate::engine::encode::retained_continuation::{
    complete_append, complete_repeat, search_append, search_repeat, CompletedRepeat, Fault,
    RepeatFailure, RetiredEngine, UnsealedAnswer, FAULT,
};
use crate::engine::sat::certificate::{NoLrat, ProofIds};

fn with_full_search(
    inspect: impl FnOnce(
        RetainedEngine<CheckingCertificate<'_, ProofIds, RetainedTables>>,
        &QuerySnapshot,
        &CheckControl,
    ),
) {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut certificate = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
        &first,
        UnsatEvidenceLevel::Full,
    );
    certificate.control = Some(&control);
    let mut encoder = Encoder::new_with_certificate(&first, &dag, certificate)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let truth = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    inspect(owner, &second, &control);
}

#[test]
fn retained_lifetime_full_first_search_has_referenceable_proofs() {
    with_full_search(|mut owner, _, _| {
        assert!(owner.solver.proof_clause_count() > 0);
    });
}

#[test]
#[ignore = "Full checking rejects retained replay before proof consumers can be preserved"]
fn retained_lifetime_full_later_replay_accepts_searched_owner() {
    with_full_search(|owner, second, control| {
        let mut sink = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
            second,
            UnsatEvidenceLevel::Full,
        );
        sink.control = Some(control);
        assert!(continue_checked(owner, sink, second, control).is_ok());
    });
}

fn with_lemma_searches(inspect: impl FnOnce(&mut CompletedRepeat<'_>)) {
    let script = diag15_script(3).replace(
        "(check-sat)",
        "(declare-const a U)(declare-const b U)(declare-fun f (U) U)(check-sat)",
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)",
    );
    let retired = continue_checked(owner, fresh(&second, &control), &second, &control)
        .unwrap_or_else(|_| panic!("searched owner must replay"));
    let mut completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(completed.answer, EngineAnswer::Unsat(_)));
    inspect(&mut completed);
}

#[test]
fn retained_lifetime_lemma_ordered_theory_admissions_are_real() {
    with_lemma_searches(|completed| {
        assert!(completed
            .retired
            .owner()
            .solver
            .certificate
            .structural_capture
            .introductions()
            .iter()
            .any(|recipe| matches!(recipe, IntroductionRecipe::Theory(theory) if !theory.steps.is_empty() && !theory.literals.is_empty())));
    });
}

#[test]
fn retained_lifetime_lemma_trusted_admissions_are_real() {
    with_lemma_searches(|completed| {
        assert!(completed
            .retired
            .owner()
            .solver
            .certificate
            .structural_capture
            .introductions()
            .iter()
            .any(|recipe| matches!(recipe, IntroductionRecipe::TrustedLearned { .. })));
    });
}

#[test]
fn retained_lifetime_lemma_searches_allocate_no_lrat_records() {
    with_lemma_searches(|completed| {
        assert_eq!(completed.retired.owner_mut().solver.proof_clause_count(), 0);
    });
}

#[test]
fn retained_lifetime_lemma_transients_allocate_no_accepted_clause_keys() {
    with_lemma_searches(|completed| {
        let certificate = &completed.retired.owner().solver.certificate;
        assert_eq!(
            (
                certificate.accepted_clauses.len(),
                certificate.accepted_clause_keys.len()
            ),
            (0, 0)
        );
    });
}

#[test]
#[ignore = "Consumed theory and trusted admissions retain receipt identities in the structural capture"]
fn retained_lifetime_lemma_consumed_recipes_have_no_persistent_receipts() {
    with_lemma_searches(|completed| {
        let capture = &completed
            .retired
            .owner()
            .solver
            .certificate
            .structural_capture;
        assert!(capture
            .introductions()
            .iter()
            .enumerate()
            .filter(|(_, recipe)| matches!(
                recipe,
                IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
            ))
            .all(|(index, _)| capture.accepted_step(index).is_none()));
    });
}

fn with_completed_repeat(inspect: impl FnOnce(&mut CompletedRepeat<'_>)) {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = continue_checked(owner, fresh(&second, &control), &second, &control)
        .unwrap_or_else(|_| panic!("searched owner must replay"));
    let mut completed =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    inspect(&mut completed);
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed repeat must be SAT");
    };
    retained_driver_model(&second, candidate);
}

#[test]
#[ignore = "Completed retained owners still hold the current checker namespace"]
fn retained_lifetime_completed_owner_releases_current_namespace() {
    with_completed_repeat(|completed| {
        assert!(completed
            .retired
            .owner()
            .solver
            .certificate
            .current_map
            .is_none());
    });
}

#[test]
fn retained_lifetime_completed_owner_releases_control() {
    with_completed_repeat(|completed| {
        assert!(completed
            .retired
            .owner()
            .solver
            .certificate
            .control
            .is_none());
    });
}

#[test]
#[ignore = "Completed retained owners still hold live checker records"]
fn retained_lifetime_completed_owner_releases_checker_records() {
    with_completed_repeat(|completed| {
        assert_eq!(
            completed
                .retired
                .owner()
                .solver
                .certificate
                .checker
                .live_step_count(),
            0
        );
    });
}

fn with_retired_repeat(
    control: &CheckControl,
    inspect: impl FnOnce(RetiredEngine<'_, NoLrat>, &QuerySnapshot),
) {
    let (mut session, first, _) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, control).unwrap();
    let owner = combined_checked_owner(&first, control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = continue_checked(owner, fresh(&second, control), &second, control)
        .unwrap_or_else(|_| panic!("searched owner must replay"));
    inspect(retired, &second);
}

fn bound_controls(retired: &RetiredEngine<'_, NoLrat>, control: &CheckControl) -> usize {
    retired
        .owner()
        .solver
        .certificate
        .control
        .iter()
        .filter(|bound| std::ptr::eq(**bound, control))
        .count()
}

#[test]
fn retained_lifetime_finish_releases_the_bound_control() {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    with_retired_repeat(&control, |retired, second| {
        assert_eq!(bound_controls(&retired, &control), 1);
        let completed =
            complete_repeat(retired, second, &control, &mut EngineStats::default()).unwrap();
        assert_eq!(bound_controls(&completed.retired, &control), 0);
    });
}

#[test]
fn retained_lifetime_unfinished_search_keeps_the_bound_control() {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    with_retired_repeat(&control, |retired, second| {
        let pending =
            search_repeat(retired, second, &control, &mut EngineStats::default()).unwrap();
        assert_eq!(bound_controls(&pending.retired, &control), 1);
    });
}

#[test]
fn retained_lifetime_completed_owner_refuses_a_second_search() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    with_retired_repeat(&control, |retired, second| {
        let mut completed =
            complete_repeat(retired, second, &control, &mut EngineStats::default()).unwrap();
        let drops = std::sync::Arc::new(AtomicUsize::new(0));
        completed.retired.owner_mut().disposal_probe =
            Some(crate::engine::retained::DisposalProbe(drops.clone()));
        let again = complete_repeat(
            completed.retired,
            second,
            &control,
            &mut EngineStats::default(),
        );
        assert!(matches!(again, Err(RepeatFailure::ChangedQuery)));
        crate::check_control::finish_disposal();
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    });
}

fn current_ancestry(retired: &RetiredEngine<'_, NoLrat>) -> std::sync::Weak<AncestryStore> {
    let ancestry = retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .artifacts()
        .iter()
        .find_map(|artifact| match &artifact.ancestry {
            ArtifactAncestry::Shared { store, .. } => Some(std::sync::Arc::downgrade(store)),
            ArtifactAncestry::Owned { .. } => None,
        })
        .expect("current capture holds shared ancestry tables");
    assert!(ancestry.upgrade().unwrap().node_count() > 0);
    ancestry
}

fn with_pending_export(inspect: impl FnOnce(&std::sync::Weak<AncestryStore>)) {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert true)(assert true)(check-sat)");
    let retired = continue_checked(owner, fresh(&second, &control), &second, &control)
        .unwrap_or_else(|_| panic!("searched owner must replay"));
    let ancestry = current_ancestry(&retired);
    let pending = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(pending.answer, UnsealedAnswer::Sat(_)));
    inspect(&ancestry);
}

#[test]
fn retained_lifetime_export_pending_keeps_ancestry_store_live() {
    with_pending_export(|ancestry| {
        assert!(ancestry.upgrade().is_some());
    });
}

fn with_failed_completion(
    case: u8,
    inspect: impl FnOnce(&RepeatFailure, &std::sync::Weak<AncestryStore>),
) {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert true)(assert true)(check-sat)");
    let retired = continue_checked(owner, fresh(&second, &control), &second, &control)
        .unwrap_or_else(|_| panic!("searched owner must replay"));
    let ancestry = current_ancestry(&retired);
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::Completion(case)));
    let result = complete_append(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|fault| *fault.borrow_mut() = None);
    let error = result
        .err()
        .expect("failed completion must return no answer or owner");
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!((state.fault_hit, state.search_result), (true, Some("SAT")));
    });
    crate::check_control::finish_disposal();
    inspect(&error, &ancestry);
}

#[test]
fn retained_lifetime_finish_stop_releases_actual_ancestry_store() {
    with_failed_completion(29, |_, ancestry| {
        assert!(ancestry.upgrade().is_none());
    });
}

#[test]
fn retained_lifetime_finish_veto_releases_actual_ancestry_store() {
    with_failed_completion(19, |_, ancestry| {
        assert!(ancestry.upgrade().is_none());
    });
}

#[test]
fn retained_lifetime_completion_internal_error_releases_actual_ancestry_store() {
    with_failed_completion(18, |_, ancestry| {
        assert!(ancestry.upgrade().is_none());
    });
}

#[test]
fn retained_lifetime_finish_veto_preserves_cause_over_memory_stop() {
    with_failed_completion(19, |error, _| {
        assert!(
            matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(failure)) if *failure == TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidDefinition))
        );
    });
}

#[test]
fn retained_lifetime_finish_stop_keeps_memory_cause() {
    with_failed_completion(29, |error, _| {
        assert!(matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                    StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory)
                ))
            ))
        ));
    });
}

#[test]
fn retained_lifetime_completion_internal_error_keeps_reconstruction_cause() {
    with_failed_completion(18, |error, _| {
        assert!(matches!(
            error,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                    crate::engine::artifact::ArtifactError::MissingReconstruction(_)
                ))
            ))
        ));
    });
}
