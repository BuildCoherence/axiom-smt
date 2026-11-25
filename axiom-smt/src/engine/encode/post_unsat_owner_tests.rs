use super::*;
use crate::engine::encode::retained_continuation::{complete_scope_change, defer_checked_unsat};
use crate::engine::retained::{RetainedPreparationError, ReuseRejection};
use crate::engine::sat::transport::RetainedTransportError;

const POST_UNSAT_SCRIPT: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 1)(assert false)(check-sat)";

#[test]
fn checked_refuted_scope_drops_satisfied_inner_emissions_after_pop() {
    for after_check in [false, true] {
        let initial = if after_check {
            POST_UNSAT_SCRIPT
        } else {
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 1)(assert false)(assert q)(check-sat)"
        };
        let (mut session, first, control) = prepared_script(initial);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = post_unsat_owner(&first, &control, &dag);
        let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
        if after_check {
            let (second, _) = append_prepared(&mut session, "(assert q)(assert false)(check-sat)");
            let before = deferred.owner().solver.preview_readback_for_test();
            assert_eq!(
                deferred.preview(&second, &control),
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
                ))
            );
            assert_eq!(deferred.owner().solver.preview_readback_for_test(), before);
            assert!(matches!(
                solve_checked(&second, &control, &mut EngineStats::default()).0,
                EngineAnswer::Unsat(_)
            ));
        }
        let (popped, _) = append_prepared(&mut session, "(pop 1)(assert (not q))(check-sat)");
        let completed =
            match deferred.complete_scope_change(&popped, &control, &mut EngineStats::default()) {
                Ok(completed) => completed,
                Err(_) => panic!("refuted scope pop must complete"),
            };
        let EngineAnswer::Sat(candidate) = completed.answer else {
            panic!("retired inner q must not survive pop")
        };
        retained_driver_model(&popped, candidate);
        assert!(matches!(
            solve_checked(&popped, &control, &mut EngineStats::default()).0,
            EngineAnswer::Sat(_)
        ));
        let (contradiction, _) = append_prepared(&mut session, "(assert (not p))(check-sat)");
        let retired = match continue_checked(
            completed.retired.into_owner(),
            fresh(&contradiction, &control),
            &contradiction,
            &control,
        ) {
            Ok(retired) => retired,
            Err(_) => panic!("outer contradiction must prepare"),
        };
        let answer = super::super::super::retained_continuation::complete_append(
            retired,
            &contradiction,
            &control,
            &mut EngineStats::default(),
        )
        .unwrap();
        assert!(matches!(answer.answer, EngineAnswer::Unsat(_)));
        assert!(answer.export.terminal.is_some());
    }
}

fn post_unsat_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    let issuer = encoder.solver.consuming_retained_transaction_for_test();
    encoder
        .solver
        .certificate
        .structural_capture
        .arm_search_terminal(issuer, activation.clone());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    ));
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    owner
}

#[test]
fn checked_unsat_scope_is_preserved_until_pop() {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    assert_eq!(
        deferred
            .owner()
            .solver
            .certificate
            .checker
            .certified_level(),
        Some(UnsatEvidenceLevel::Lemma)
    );
    assert!(deferred.preview(&first, &control).is_err());
    let failed = first.assertions().last().unwrap().id;
    let failed_artifact = deferred
        .owner()
        .solver
        .retired_selector_root_for_test(Var(1))
        .3;
    assert!(!failed_artifact.is_local());
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert q)(check-sat)");
    let completed =
        match deferred.complete_scope_change(&second, &control, &mut EngineStats::default()) {
            Ok(completed) => completed,
            Err(_) => panic!("replacement refused"),
        };
    assert!(completed
        .retired
        .owner()
        .solver
        .artifact_metadata(failed_artifact)
        .is_err());
    for &(artifact, _) in &completed.export.answer_roots {
        assert!(!completed
            .retired
            .owner()
            .solver
            .artifact_metadata(artifact)
            .unwrap()
            .provenance()
            .as_slice()
            .contains(&failed));
    }
    let (_, level, unit, artifact) = completed
        .retired
        .owner()
        .solver
        .retired_selector_root_for_test(Var(1));
    assert_eq!(level, 0);
    assert!(unit);
    assert!(artifact.is_local());
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("replacement must be SAT");
    };
    retained_driver_model(&second, candidate);
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let parent = match complete_scope_change(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ) {
        Ok(parent) => parent,
        Err(_) => panic!("replacement pop refused"),
    };
    let EngineAnswer::Sat(candidate) = parent.answer else {
        panic!("parent must remain SAT")
    };
    retained_driver_model(&third, candidate);
    assert!(matches!(
        solve(&third, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

fn deferred_refusal_then_pop(tail: &str) {
    let (mut session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    let before = deferred.owner().solver.preview_readback_for_test();
    let (second, _) = append_prepared(&mut session, tail);
    assert_eq!(
        deferred.preview(&second, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
        ))
    );
    assert_eq!(deferred.owner().solver.preview_readback_for_test(), before);
    assert!(matches!(
        solve_checked(&second, &control, &mut EngineStats::default()).0,
        EngineAnswer::Unsat(_)
    ));
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
    let (repeat, _) = append_prepared(&mut session, "(check-sat)");
    assert_eq!(
        deferred.preview(&repeat, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidSelector)
        ))
    );
    assert_eq!(deferred.owner().solver.preview_readback_for_test(), before);
    assert!(matches!(
        solve_checked(&repeat, &control, &mut EngineStats::default()).0,
        EngineAnswer::Unsat(_)
    ));
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed =
        match deferred.complete_scope_change(&third, &control, &mut EngineStats::default()) {
            Ok(completed) => completed,
            Err(_) => panic!("pop after fallback refused"),
        };
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("parent must remain SAT")
    };
    retained_driver_model(&third, candidate);
    assert!(matches!(
        solve(&third, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

#[test]
fn checked_unsat_scope_repeat_refuses_without_consuming_the_pop_owner() {
    deferred_refusal_then_pop("(check-sat)");
}

#[test]
fn checked_unsat_scope_append_refuses_without_consuming_the_pop_owner() {
    deferred_refusal_then_pop("(assert q)(check-sat)");
}

#[test]
fn checked_unsat_scope_assumptions_refuse_without_consuming_the_pop_owner() {
    deferred_refusal_then_pop("(check-sat-assuming (q (not q)))");
}

#[test]
fn checked_unsat_inner_scope_pop_preserves_outer_assertions_and_assumptions() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 1)(assert q)(push 1)(assert false)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming (p q))");
    let completed =
        match deferred.complete_scope_change(&second, &control, &mut EngineStats::default()) {
            Ok(completed) => completed,
            Err(_) => panic!("inner pop refused"),
        };
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("outer scope must be SAT")
    };
    retained_driver_model(&second, candidate);
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

#[test]
fn checked_unsat_deferral_requires_current_native_terminal_and_supported_policy() {
    for fault in 0..5 {
        let (_session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = post_unsat_owner(&first, &control, &dag);
        match fault {
            0 => owner
                .solver
                .certificate
                .structural_capture
                .clear_search_terminal(),
            1 => owner
                .solver
                .certificate
                .structural_capture
                .corrupt_search_terminal_for_test(9),
            2 => owner.solver.certificate.evidence_level = UnsatEvidenceLevel::Full,
            3 => owner.solver.certificate.fault = CertificateFault::FinalConflict,
            4 => {
                assert!(owner.solver.certificate.final_conflict());
            }
            _ => unreachable!(),
        }
        let result = defer_checked_unsat(owner, &first, &control);
        match fault {
            0 | 1 => assert!(matches!(
                result,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        crate::engine::retained::ReplayIncompatibility::InvalidRecipe
                    ))
                ))
            )),
            2 => assert!(matches!(
                result,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        crate::engine::retained::ReplayIncompatibility::UnsupportedPolicy
                    ))
                ))
            )),
            _ => assert!(result.is_err(), "fault {fault}"),
        }
    }
}

#[test]
fn checked_unsat_deferral_rejects_foreign_capture_and_control() {
    for foreign_capture in [false, true] {
        let (_session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
        let (_other, alien, alien_control) = prepared_script(POST_UNSAT_SCRIPT);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = post_unsat_owner(&first, &control, &dag);
        let result = if foreign_capture {
            defer_checked_unsat(owner, &alien, &control)
        } else {
            defer_checked_unsat(owner, &first, &alien_control)
        };
        assert!(matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction)
            ))
        ));
        let mut owner = post_unsat_owner(&first, &control, &dag);
        owner.solver.certificate.evidence_level = UnsatEvidenceLevel::Full;
        let result = if foreign_capture {
            defer_checked_unsat(owner, &alien, &control)
        } else {
            defer_checked_unsat(owner, &first, &alien_control)
        };
        assert!(matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    crate::engine::retained::ReplayIncompatibility::UnsupportedPolicy
                ))
            ))
        ));
    }
}

#[test]
fn checked_unsat_deferral_captures_normalized_survivors_before_final_conflict() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-fun im.p1_ctl_2 () Bool)(declare-fun im.reset () Bool)(declare-fun z$78 () Bool)(assert (= z$78 (ite im.reset false im.p1_ctl_2)))(push 1)(assert false)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = post_unsat_owner(&first, &control, &dag);
    assert!(owner
        .solver
        .certificate
        .structural_capture
        .normalizations()
        .iter()
        .any(|event| !event.reasons.is_empty() && event.source.len() > event.output.len()));
    let deferred = defer_checked_unsat(owner, &first, &control).unwrap();
    let (second, _) = append_prepared(&mut session, "(pop 1)(assert im.reset)(check-sat)");
    let completed =
        match deferred.complete_scope_change(&second, &control, &mut EngineStats::default()) {
            Ok(completed) => completed,
            Err(_) => panic!("normalized pop refused"),
        };
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("normalized parent must be SAT")
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn checked_unsat_deferral_preserves_stop_precedence_and_disposes_once() {
    let (_session, first, control) = prepared_script(POST_UNSAT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = post_unsat_owner(&first, &control, &dag);
    let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    owner.disposal_probe = Some(crate::engine::retained::DisposalProbe(drops.clone()));
    owner.solver.certificate.evidence_level = UnsatEvidenceLevel::Full;
    let reason = control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    assert!(
        matches!(defer_checked_unsat(owner, &first, &control), Err(RetainedTransportError::Preparation(RetainedPreparationError::Aborted(crate::engine::retained::RetainedAbort::Stopped(actual)))) if actual == reason)
    );
    crate::check_control::finish_disposal();
    assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
}

mod deferred_owner_tests {
    include!("deferred_owner_tests.rs");
}
