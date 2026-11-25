use super::*;
use crate::command::{CommandOutcomeKind, CommandRequest};

fn run(session: &mut Session, script: &str, disable_state: bool) -> Vec<String> {
    let mut reader = SExprReader::new("differential.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut responses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        match execute(session, form, CheckLimits::default()) {
            Ok(outcome) => match outcome.kind {
                CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                    #[cfg(not(feature = "certify"))]
                    if disable_state {
                        session.unsat_depth = None;
                    }
                    #[cfg(feature = "certify")]
                    let _ = disable_state;
                    responses.push(format!("{:?}", session.check_prepared(prepared).unwrap()));
                }
                CommandOutcomeKind::Applied(_) => responses.push("success".to_owned()),
                CommandOutcomeKind::Request(_) => panic!("unexpected deferred request"),
            },
            Err(error) => responses.push(format!("error: {:?}", error.kind)),
        }
    }
    responses
}

const PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
    (declare-fun f (U) U)(declare-const p Bool)(declare-const q Bool)";

#[test]
fn assertion_and_symbol_transitions_match_fresh_search() {
    let scripts = [
        "(push 1)(assert p)(push 1)(assert (not p))(check-sat)(pop 0)(check-sat)(pop 1)(check-sat)",
        "(push 1)(assert p)(push 2)(assert (not p))(check-sat)(push 2)(check-sat)(pop 3)(check-sat)(pop 2)(check-sat)",
        "(assert false)(check-sat)(push 2)(declare-const inner U)(define-fun g () U inner)(check-sat)(pop 2)(declare-const inner U)(check-sat)",
        "(push 1)(assert false)(push 2)(declare-sort V 0)(declare-fun h (V) V)(check-sat)(pop 2)(check-sat)(pop 1)(check-sat)",
        "(assert p)(push 1)(assert (not p))(check-sat)(pop 1)(check-sat)(push 1)(assert q)(check-sat)",
        "(assert false)(check-sat)(define-fun g () Bool (not p))(assert g)(check-sat-assuming (p))(check-sat-assuming ((not p)))(check-sat)",
        "(assert p)(check-sat-assuming ((not p)))(check-sat)(push 1)(assert (not p))(check-sat-assuming ())(check-sat)",
        "(assert false)(check-sat)(reset-assertions)(declare-const p Bool)(assert p)(check-sat)",
        "(push 2)(assert false)(check-sat)(reset)(declare-const p Bool)(assert p)(check-sat)",
        "(assert false)(push 1)(assert true)(check-sat)(pop 1)(check-sat)",
    ];
    for script in scripts {
        let input = format!("{PRELUDE}{script}");
        assert_eq!(
            run(&mut Session::new(), &input, false),
            run(&mut Session::new(), &input, true),
            "{input}"
        );
    }
}

#[test]
fn fixed_seed_randomized_sequences_match_fresh_search() {
    let assertions = [
        "p",
        "(not p)",
        "q",
        "(not q)",
        "false",
        "true",
        "(= a b)",
        "(not (= a b))",
        "(= (f a) b)",
        "(= (f b) a)",
        "(or p q)",
        "(and p (not q))",
        "(=> p (= a b))",
    ];
    let mut seed = 0xb034_97ea_45c2_d118_u64;
    for sequence in 0..2_000 {
        let mut script = PRELUDE.to_owned();
        let mut depth = 0;
        for step in 0..40 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let choice = (seed % 12) as usize;
            match choice {
                0 if depth < 5 => {
                    script.push_str("(push 1)");
                    depth += 1;
                }
                1 => {
                    let count = (seed >> 8) as usize % (depth + 1);
                    script.push_str(&format!("(pop {count})"));
                    depth -= count;
                }
                2..=5 => script.push_str(&format!(
                    "(assert {})",
                    assertions[(seed >> 16) as usize % assertions.len()]
                )),
                6 | 7 => script.push_str("(check-sat)"),
                8 => script.push_str(if seed & 0x100 == 0 {
                    "(check-sat-assuming (p (not q)))"
                } else {
                    "(check-sat-assuming ((not p) q))"
                }),
                9 => {
                    script.push_str("(reset-assertions)");
                    script.push_str(PRELUDE);
                    depth = 0;
                }
                10 => script.push_str(&format!("(declare-const extra_{step} U)")),
                _ => script.push_str("(assert (= (f a) (f a)))(check-sat)"),
            }
        }
        script.push_str("(check-sat)");
        assert_eq!(
            run(&mut Session::new(), &script, false),
            run(&mut Session::new(), &script, true),
            "sequence {sequence}: {script}"
        );
    }
}

#[cfg(not(feature = "certify"))]
fn inconsistent_session() -> Session {
    let mut session = Session::new();
    assert_eq!(
        run(&mut session, "(assert false)(check-sat)", false)
            .last()
            .unwrap(),
        "Unsat"
    );
    assert_eq!(session.unsat_depth, Some(0));
    session
}

#[cfg(not(feature = "certify"))]
#[test]
fn initial_state_and_status_mapping_require_a_real_committed_refutation() {
    let mut session = Session::new();
    assert_eq!(session.unsat_depth, None);
    assert_eq!(
        run(&mut session, "(check-sat)", false).last().unwrap(),
        "Sat"
    );
    run(&mut session, "(assert false)(check-sat)(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::StackUnsat
    ));
    assert_eq!(session.search_calls, 2);
    assert!(session.check_stats().unwrap().engine.is_none());
}

#[cfg(not(feature = "certify"))]
#[test]
fn reasserting_a_popped_refutation_requires_a_new_search() {
    let mut session = Session::new();
    run(&mut session, "(push 1)(assert false)(check-sat)", false);
    assert_eq!(session.unsat_depth, Some(1));
    run(&mut session, "(pop 1)(push 1)(assert false)", false);
    assert_eq!(session.unsat_depth, None);
    run(&mut session, "(check-sat)", false);
    assert_eq!(session.search_calls, 2);
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::TrustedUnsat(_)
    ));
}

#[cfg(not(feature = "certify"))]
#[test]
#[ignore = "requires CORPUS_INPUT and CORPUS_TRACE paths"]
fn corpus_session_search_trace() {
    use std::fmt::Write;

    let input = std::env::var("CORPUS_INPUT").unwrap();
    let output = std::env::var("CORPUS_TRACE").unwrap();
    let disable_state = std::env::var_os("CORPUS_DISABLE_STATE").is_some();
    let script = std::fs::read(&input).unwrap();
    let mut reader = SExprReader::new(input.as_str());
    reader.feed(&script).unwrap();
    reader.finish();
    let mut session = Session::new();
    let mut trace = String::from("command\tscopes_before\tdepth_before\tscopes_after\tdepth_after\tsearch_delta\tstate_answer\tseconds\tresponse\n");
    let started = Instant::now();
    let mut command = 0;
    let mut checks = 0;
    let mut state_answers = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        command += 1;
        let scopes_before = session.scopes.len();
        let depth_before = session.unsat_depth;
        let searches_before = session.search_calls;
        let check_started = Instant::now();
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        let response = match outcome.kind {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                checks += 1;
                if disable_state {
                    session.unsat_depth = None;
                }
                format!("{:?}", session.check_prepared(prepared).unwrap())
            }
            CommandOutcomeKind::Request(CommandRequest::Exit) => break,
            CommandOutcomeKind::Request(CommandRequest::SetLogic(_))
            | CommandOutcomeKind::Request(CommandRequest::SetInfo(_)) => "metadata".to_owned(),
            CommandOutcomeKind::Applied(applied) => format!("{applied:?}"),
            CommandOutcomeKind::Request(request) => panic!("unexpected request: {request:?}"),
        };
        let seconds = check_started.elapsed().as_secs_f64();
        let state_answer = matches!(
            session.current_result().map(|result| &result.kind),
            Some(ResultKind::StackUnsat)
        ) && response == "Unsat";
        state_answers += usize::from(state_answer);
        writeln!(
            trace,
            "{command}\t{scopes_before}\t{depth_before:?}\t{}\t{:?}\t{}\t{state_answer}\t{seconds:.9}\t{response}",
            session.scopes.len(),
            session.unsat_depth,
            session.search_calls - searches_before,
        )
        .unwrap();
    }
    let seconds = started.elapsed().as_secs_f64();
    writeln!(
        trace,
        "total\tchecks={checks}\tstate_answers={state_answers}\tsearches={}\tseconds={seconds:.9}",
        session.search_calls
    )
    .unwrap();
    std::fs::write(output, trace).unwrap();
}

#[cfg(not(feature = "certify"))]
#[test]
fn supporting_depth_is_conservative_and_does_not_advance_on_cached_answers() {
    let mut session = Session::new();
    run(
        &mut session,
        "(push 1)(assert false)(push 1)(assert true)(push 1)(declare-const inner Bool)(check-sat)",
        false,
    );
    assert_eq!(session.unsat_depth, Some(2));
    run(
        &mut session,
        "(pop 1)(push 2)(assert true)(check-sat)",
        false,
    );
    assert_eq!(session.unsat_depth, Some(2));
    assert_eq!(session.search_calls, 1);
    run(&mut session, "(pop 3)(check-sat)", false);
    assert_eq!(session.search_calls, 2);
    assert_eq!(session.unsat_depth, Some(1));
    run(&mut session, "(pop 1)(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
    assert_eq!(session.unsat_depth, None);
}

#[cfg(not(feature = "certify"))]
#[test]
fn assumptions_and_incomplete_results_do_not_establish_state() {
    let mut session = Session::new();
    run(
        &mut session,
        "(declare-const p Bool)(assert p)(check-sat-assuming ((not p)))",
        false,
    );
    assert_eq!(session.unsat_depth, None);
    assert_eq!(
        run(&mut session, "(check-sat)", false).last().unwrap(),
        "Sat"
    );
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    session
        .finalize_decision(
            prepared.admission.result_tag(),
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
}

#[cfg(not(feature = "certify"))]
#[test]
fn a_later_validated_engine_refutation_keeps_the_earlier_support() {
    let mut session = inconsistent_session();
    run(&mut session, "(push 2)(assert true)", false);
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let tag = prepared.admission.result_tag();
    let (snapshot, control) = prepared.into_ready().unwrap();
    let answer = engine::encode::solve(&snapshot, &control, &mut EngineStats::default());
    assert_eq!(
        session
            .commit_engine_result(
                tag,
                snapshot,
                control,
                &mut CheckStats::default(),
                answer,
                |_| {},
            )
            .unwrap(),
        CheckStatus::Unsat
    );
    assert_eq!(session.unsat_depth, Some(0));
    run(&mut session, "(pop 2)(check-sat)", false);
    assert_eq!(session.search_calls, 1);
}

#[cfg(not(feature = "certify"))]
#[test]
fn pre_stopped_and_rejected_checks_preserve_only_an_earlier_refutation() {
    for established in [false, true] {
        let mut session = Session::new();
        run(&mut session, "(assert false)", false);
        if established {
            run(&mut session, "(check-sat)", false);
        }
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
        assert_eq!(session.unsat_depth, established.then_some(0));
        let invalid = session.bool_const(true).unwrap();
        assert!(session.check(&[invalid], CheckLimits::default()).is_err());
        assert_eq!(session.unsat_depth, established.then_some(0));
        run(&mut session, "(check-sat)", false);
        assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
        assert_eq!(session.search_calls, 1);
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn cached_answers_obey_admission_and_final_stop_poll() {
    let mut session = inconsistent_session();
    let cancellation = CancellationToken::new();
    let prepared = session
        .prepare_controlled_query(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(cancellation.clone()),
            },
        )
        .unwrap();
    assert_eq!(
        session
            .finalize_prepared_check_with_hook(
                prepared,
                #[cfg(feature = "proofs")]
                SearchLimits {
                    steps: usize::MAX,
                    conflicts: usize::MAX
                },
                |_| cancellation.cancel()
            )
            .unwrap(),
        CheckStatus::Unknown(UnknownReason::Stopped(StopReason::Cancelled))
    );
    assert_eq!(session.search_calls, 1);
    assert_eq!(session.unsat_depth, Some(0));
    run(&mut session, "(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    session.reset_assertions().unwrap();
    assert!(session.check_prepared(prepared).is_err());
    run(&mut session, "(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
}

#[cfg(not(feature = "certify"))]
#[test]
fn faults_vetoes_and_resets_remove_state() {
    for operation in 0..4 {
        let mut session = inconsistent_session();
        match operation {
            0 => session.record_internal_fault(CheckPhase::Search),
            1 => {
                let prepared = session
                    .prepare_controlled_query(&[], CheckLimits::default())
                    .unwrap();
                session
                    .finalize_decision(
                        prepared.admission.result_tag(),
                        None,
                        CheckStats::default(),
                        Instant::now(),
                        Ok(FinalDecision::CertificateRejected),
                        |_| {},
                    )
                    .unwrap();
            }
            2 => session.reset_assertions().unwrap(),
            _ => session.reset().unwrap(),
        }
        assert_eq!(session.unsat_depth, None, "operation {operation}");
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn contained_internal_error_removes_state_before_recovery() {
    let mut session = inconsistent_session();
    session.check_panic_site = Some("check");
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let (answer, panicked) = session.check_prepared_competition(prepared);
    assert!(panicked);
    assert_eq!(
        answer.unwrap(),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
    assert_eq!(session.unsat_depth, None);
    session.rebuild_after_check_panic().unwrap();
    run(&mut session, "(check-sat)", false);
    assert_eq!(session.search_calls, 2);
}

#[cfg(not(feature = "certify"))]
#[test]
fn memory_shed_preserves_originals_and_supporting_pop_clears_state() {
    let mut session = Session::new();
    run(&mut session, "(push 1)(assert false)(check-sat)", false);
    session.shed_check_caches();
    assert!(session.memory_shed);
    run(&mut session, "(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
    assert_eq!(session.search_calls, 1);
    assert!(!session.memory_shed);
    run(&mut session, "(pop 1)(check-sat)", false);
    assert_eq!(session.check_status(), Some(CheckStatus::Sat));
}

#[cfg(feature = "proofs")]
#[test]
fn proof_search_and_cached_proof_search_never_create_stack_state() {
    let mut session = Session::try_with_config(SessionConfig {
        proof_mode: ProofMode::Enabled,
        ..SessionConfig::default()
    })
    .unwrap();
    run(
        &mut session,
        "(assert false)(check-sat)(check-sat)(assert true)(check-sat)",
        false,
    );
    assert_eq!(session.search_calls, 3);
    assert!(session.current_terminal().is_some());
    #[cfg(not(feature = "certify"))]
    assert_eq!(session.unsat_depth, None);
    #[cfg(not(feature = "certify"))]
    {
        let mut session = inconsistent_session();
        session.legacy_engine = true;
        run(&mut session, "(check-sat)", false);
        assert_eq!(session.search_calls, 2);
        assert!(session.current_terminal().is_some());
    }
}

#[cfg(feature = "certify")]
#[test]
fn certify_repeats_have_current_checked_evidence() {
    let mut session = Session::new();
    run(
        &mut session,
        "(assert false)(check-sat)(assert true)(check-sat)",
        false,
    );
    assert_eq!(session.search_calls, 2);
    assert!(session.check_stats().unwrap().engine.is_some());
    assert!(matches!(
        session.current_result().unwrap().kind,
        ResultKind::CertifiedUnsat(_, _)
    ));
}
