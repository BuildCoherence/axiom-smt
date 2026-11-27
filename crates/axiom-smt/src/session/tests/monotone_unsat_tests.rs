use super::*;
use crate::command::{CommandErrorKind, CommandOutcomeKind, CommandRequest};

fn transcript(session: &mut Session, script: &str) -> Vec<QuerySnapshot> {
    let mut reader = SExprReader::new("stack-unsat.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut snapshots = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            snapshots.push(prepared.snapshot().unwrap().clone());
            session.check_prepared(prepared).unwrap();
        }
    }
    snapshots
}

#[cfg(not(feature = "certify"))]
fn background_unsat() -> Session {
    let mut session = Session::new();
    transcript(&mut session, "(assert false)(check-sat)");
    assert_eq!(session.unsat_depth, Some(0));
    session
}

#[test]
fn unchanged_unsat_repeat_uses_build_appropriate_statistics() {
    let mut session = Session::new();
    transcript(&mut session, "(assert false)(check-sat)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    #[cfg(not(feature = "certify"))]
    {
        assert_eq!(session.search_calls, 1);
        assert!(session.check_stats().unwrap().engine.is_none());
    }
    #[cfg(feature = "certify")]
    {
        assert_eq!(session.search_calls, 2);
        assert!(session.check_stats().unwrap().engine.is_some());
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn grown_unsat_stack_skips_search_and_has_engine_free_statistics() {
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    transcript(&mut session, "(declare-const p Bool)(push 1)(assert p)(assert (not p))(check-sat)(assert true)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(1));
    assert!(session.check_stats().unwrap().engine.is_none());
    let keys = session.check_stats().unwrap().to_string();
    let keys = keys
        .split_whitespace()
        .filter(|word| word.starts_with(':'))
        .collect::<Vec<_>>();
    assert_eq!(keys, [":prepare-time"]);
    assert!(session.named_core_check().is_ok());
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.search_calls, 1);
}

#[cfg(not(feature = "certify"))]
#[test]
fn supporting_pop_restores_satisfiable_remainder() {
    let mut session = Session::new();
    transcript(&mut session, "(declare-const p Bool)(assert p)(push 1)(assert (not p))(check-sat)(assert true)(check-sat)(pop 1)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.search_calls, 2);
    assert_eq!(session.unsat_depth, None);
}

#[cfg(not(feature = "certify"))]
#[test]
fn inner_pop_preserves_earlier_supporting_depth() {
    let mut session = Session::new();
    transcript(
        &mut session,
        "(push 1)(assert false)(check-sat)(push 1)(assert true)(check-sat)(pop 1)(check-sat)",
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(1));
}

#[cfg(not(feature = "certify"))]
#[test]
fn empty_scopes_at_refutation_do_not_become_support() {
    let mut session = Session::new();
    transcript(
        &mut session,
        "(push 1)(assert false)(push 2)(check-sat)(pop 2)(check-sat)",
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(1));
}

#[cfg(not(feature = "certify"))]
#[test]
fn base_unsat_survives_push_and_pop() {
    let mut session = background_unsat();
    transcript(
        &mut session,
        "(push 1)(assert true)(check-sat)(pop 1)(check-sat)",
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(0));
}

#[cfg(not(feature = "certify"))]
#[test]
fn temporary_assumption_unsat_leaves_no_background_fact() {
    let mut session = Session::new();
    transcript(
        &mut session,
        "(declare-const p Bool)(assert p)(check-sat-assuming ((not p)))",
    );
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.unsat_depth, None);
    transcript(&mut session, "(assert true)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.search_calls, 2);
}

#[cfg(not(feature = "certify"))]
#[test]
fn background_fact_answers_validated_assumptions_and_new_names() {
    let mut session = background_unsat();
    transcript(&mut session, "(declare-const p Bool)(declare-sort U 0)(define-fun q () Bool p)(assert true)(check-sat-assuming ((not q)))");
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(0));
    assert_eq!(
        session.named_core_check(),
        Err(NamedCoreAccessError::Disabled)
    );
}

#[cfg(not(feature = "certify"))]
#[test]
fn rejected_commands_preserve_background_fact() {
    let mut session = background_unsat();
    transcript(&mut session, "(declare-const p Bool)");
    assert_eq!(
        session.pop(1),
        Err(SessionError::ScopeUnderflow {
            requested: 1,
            available: 0,
        })
    );
    assert_eq!(
        session.declare("p", &[], session.bool_sort()),
        Err(SessionError::DuplicateDeclaration("p".to_owned()))
    );
    let invalid = session.bool_const(true).unwrap();
    assert_eq!(
        session.check(&[invalid], CheckLimits::default()),
        Err(CheckError::Input(SessionError::InvalidAssumption(invalid)))
    );
    assert_eq!(session.unsat_depth, Some(0));
    transcript(&mut session, "(assert true)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
}

#[cfg(not(feature = "certify"))]
#[test]
fn resets_clear_background_fact() {
    for reset in ["(reset)", "(reset-assertions)"] {
        let mut session = background_unsat();
        transcript(
            &mut session,
            &format!("(assert true)(check-sat){reset}(check-sat)"),
        );
        assert_eq!(session.check_status(), Some(CheckStatus::Sat));
        assert_eq!(session.search_calls, 2);
        assert_eq!(session.unsat_depth, None);
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn stopped_and_incomplete_checks_do_not_establish_background_fact() {
    let mut session = Session::new();
    transcript(&mut session, "(assert false)");
    let token = CancellationToken::new();
    token.cancel();
    assert_eq!(
        session.check(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(token)
            }
        ),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    );
    assert_eq!(session.unsat_depth, None);
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    session
        .finalize_decision(
            tag,
            None,
            CheckStats::default(),
            Instant::now(),
            Ok(FinalDecision::Proposed(ProposedResult::new(
                ResultKind::Unknown(UnknownReason::IncompleteReasoning),
            ))),
            |_| {},
        )
        .unwrap();
    assert_eq!(session.unsat_depth, None);
    transcript(&mut session, "(assert true)(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
}

#[cfg(not(feature = "certify"))]
#[test]
fn final_stop_poll_vetoes_solved_and_cached_unsat() {
    let mut session = Session::new();
    transcript(&mut session, "(assert false)");
    let token = CancellationToken::new();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(token.clone()),
            },
        )
        .unwrap();
    let result = session.finalize_prepared_check_with_hook(
        prepared,
        #[cfg(feature = "proofs")]
        finalizer_limits(),
        |_| token.cancel(),
    );
    assert!(matches!(
        result,
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    ));
    assert_eq!(session.unsat_depth, None);
    transcript(&mut session, "(check-sat)(assert true)");
    let calls = session.search_calls;
    let token = CancellationToken::new();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(token.clone()),
            },
        )
        .unwrap();
    let result = session.finalize_prepared_check_with_hook(
        prepared,
        #[cfg(feature = "proofs")]
        finalizer_limits(),
        |_| token.cancel(),
    );
    assert!(matches!(
        result,
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    ));
    assert_eq!(session.unsat_depth, Some(0));
    assert_eq!(session.search_calls, calls);
}

#[cfg(not(feature = "certify"))]
#[test]
fn internal_fault_and_certificate_veto_clear_background_fact() {
    let mut session = background_unsat();
    session.record_internal_fault(CheckPhase::Search);
    assert_eq!(session.unsat_depth, None);
    transcript(&mut session, "(assert true)(check-sat)");
    assert_eq!(session.search_calls, 2);
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    session
        .finalize_decision(
            tag,
            None,
            CheckStats::default(),
            Instant::now(),
            Ok(FinalDecision::CertificateRejected),
            |_| {},
        )
        .unwrap();
    assert_eq!(session.unsat_depth, None);
}

#[cfg(not(feature = "certify"))]
#[test]
fn contained_check_panic_clears_background_fact() {
    let mut session = background_unsat();
    transcript(&mut session, "(assert true)");
    session.check_panic_site = Some("check");
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let (result, panicked) = session.check_prepared_competition(prepared);
    assert!(panicked);
    assert_eq!(
        result,
        Ok(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
    );
    assert_eq!(session.unsat_depth, None);
    session.rebuild_after_check_panic().unwrap();
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.search_calls, 2);
}

#[test]
fn public_proof_and_core_requests_remain_unsupported_after_growth() {
    let mut session = Session::new();
    transcript(
        &mut session,
        "(assert false)(check-sat)(assert true)(check-sat)",
    );
    for command in ["get-proof", "get-unsat-core"] {
        let mut reader = SExprReader::new("unsupported-evidence.smt2");
        reader.feed(format!("({command})").as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("missing command")
        };
        assert_eq!(
            execute(&mut session, form, CheckLimits::default())
                .unwrap_err()
                .kind,
            CommandErrorKind::UnsupportedCommand(command.to_owned())
        );
    }
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    #[cfg(feature = "proofs")]
    assert!(session.write_current_unsat_proof(&mut Vec::new()).is_err());
}

#[cfg(feature = "proofs")]
#[test]
fn legacy_proof_search_ignores_background_marker() {
    let mut session = Session::new();
    transcript(&mut session, "(assert false)(check-sat)");
    session.legacy_engine = true;
    transcript(&mut session, "(assert true)(check-sat)");
    assert_eq!(session.search_calls, 2);
    assert!(session.current_terminal().is_some());
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_proofs_solve_current_superset_and_export_current_terminal() {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    let snapshots = transcript(
        &mut session,
        "(assert false)(check-sat)(assert true)(check-sat)",
    );
    assert_eq!(session.search_calls, 2);
    let terminal = session.current_terminal().unwrap();
    assert!(terminal.same_capture(&snapshots[1]));
    assert!(!terminal.same_capture(&snapshots[0]));
    let mut proof = Vec::new();
    session.write_current_unsat_proof(&mut proof).unwrap();
    assert!(!proof.is_empty());
    #[cfg(not(feature = "certify"))]
    assert_eq!(session.unsat_depth, None);
}

#[cfg(feature = "certify")]
#[test]
fn certify_solves_and_validates_current_superset() {
    let mut session = Session::new();
    let snapshots = transcript(
        &mut session,
        "(assert false)(check-sat)(assert true)(check-sat)",
    );
    assert_eq!(session.search_calls, 2);
    let ResultKind::CertifiedUnsat(artifacts, level) = &session.current_result().unwrap().kind
    else {
        panic!("missing certified result")
    };
    assert_eq!(*level, crate::certify::UnsatEvidenceLevel::Lemma);
    artifacts.validate_for(&snapshots[1]).unwrap();
    assert!(artifacts.validate_for(&snapshots[0]).is_err());
    assert!(session.check_stats().unwrap().engine.is_some());
}

#[cfg(all(feature = "test-panic-injection", not(feature = "certify")))]
#[test]
fn pop_invalid_retention_hook_keeps_fact_only_when_site_selected() {
    const STALE_SITE: &str = "AXIOM_SMT_TEST_STALE_UNSAT_DEPTH";
    struct StaleEnvGuard;
    impl Drop for StaleEnvGuard {
        fn drop(&mut self) {
            unsafe {
                std::env::remove_var(STALE_SITE);
            }
        }
    }
    let setup = "(declare-const p Bool)(assert p)(push 1)(assert (not p))(check-sat)";
    let mut session = Session::new();
    transcript(&mut session, setup);
    assert_eq!(session.unsat_depth, Some(1));
    assert!(!crate::panic_injection::retain_unsat_depth("pop-invalid"));
    session.pop(1).unwrap();
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.unsat_depth, None);
    assert_eq!(session.search_calls, 2);
    let mut session = Session::new();
    transcript(&mut session, setup);
    assert_eq!(session.unsat_depth, Some(1));
    unsafe {
        std::env::set_var(STALE_SITE, "pop-invalid");
    }
    let _guard = StaleEnvGuard;
    assert!(crate::panic_injection::retain_unsat_depth("pop-invalid"));
    session.pop(1).unwrap();
    drop(_guard);
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.unsat_depth, None);
    assert_eq!(session.search_calls, 2);
}

#[test]
fn uf_binding_rejects_changed_boolean_clauses_before_publication() {
    for site in ["or-negation", "or-and", "dropped-clause"] {
        let mut session = Session::new();
        transcript(&mut session, "(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) Bool)(assert (f (or p q)))(assert (not (f (or p q))))");
        crate::engine::encode::set_certificate_fault(site);
        transcript(&mut session, "(check-sat)");
        assert_eq!(
            session.check_status(),
            Some(CheckStatus::Unknown(UnknownReason::CertificateRejected)),
            "{site}"
        );
        #[cfg(not(feature = "certify"))]
        assert_eq!(session.unsat_depth, None);
        transcript(&mut session, "(check-sat)");
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    }
}

#[test]
fn uf_binding_rejects_swapped_equality_arguments_under_function() {
    let mut session = Session::new();
    transcript(&mut session, "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U U) U)(assert (= (f a b) c))(assert (distinct (f a b) (f b a)))");
    crate::engine::encode::set_certificate_fault("uf-swapped-arguments");
    transcript(&mut session, "(check-sat)");
    assert_eq!(
        session.check_status(),
        Some(CheckStatus::Unknown(UnknownReason::CertificateRejected))
    );
    #[cfg(not(feature = "certify"))]
    assert_eq!(session.unsat_depth, None);
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
}

#[cfg(not(feature = "certify"))]
#[test]
fn uf_binding_rejects_retained_unsat_after_supporting_pop_and_repush() {
    let mut session = Session::new();
    transcript(
        &mut session,
        "(declare-const p Bool)(assert p)(push 1)(assert (not p))(check-sat)",
    );
    let depth = session.unsat_depth;
    let support = session.unsat_scope.clone();
    session.pop(1).unwrap();
    session.push(1).unwrap();
    session.unsat_depth = depth;
    session.unsat_scope = support;
    transcript(&mut session, "(check-sat)");
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.unsat_depth, None);
    assert!(session.unsat_scope.is_none());
    assert_eq!(session.search_calls, 2);
}
