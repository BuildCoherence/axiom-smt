use super::*;
use crate::DEFAULT_COMPETITION_TIME_LIMIT as TRACK_LIMIT;
use axiom_smt::command::{execute_node, CommandOutcomeKind, CommandRequest, SourceRecords};
use axiom_smt::query::SessionConfig;
use axiom_smt::reader::FormReader;

fn begin(track: Option<CompetitionTrack>, capture_cli: bool) {
    super::begin(track, capture_cli, Instant::now(), TRACK_LIMIT);
}

#[test]
fn track_preparation_uses_the_selected_total_and_process_origin() {
    let options = crate::arguments(
        [
            "--competition=unsat-core",
            "--competition-time-limit-ms=2000",
        ]
        .map(std::ffi::OsString::from),
    )
    .unwrap();
    let started = Instant::now() - Duration::from_secs(3);
    super::begin(
        options.track,
        false,
        started,
        options.competition_time_limit,
    );
    let state = ProtocolState::new(None);
    REQUEST.with_borrow(|request| {
        let request = request.as_ref().unwrap();
        assert_eq!(request.started, started);
        assert_eq!(request.limit, Duration::from_secs(2));
        assert_eq!(core_limits(request, &state).timeout, Some(Duration::ZERO));
    });
    assert_eq!(
        core_budget(Duration::from_secs(2), Duration::from_secs(1)),
        Duration::from_millis(950)
    );
    begin(None, true);
}

/// Whether a run with `track` and `capture_cli` serves the named-core commands.
fn serves(track: Option<CompetitionTrack>, capture_cli: bool) -> bool {
    begin(track, capture_cli);
    REQUEST.with_borrow(Option::is_some)
}

#[test]
fn plain_runs_and_the_unsat_core_track_serve_cores() {
    for track in [
        Some(CompetitionTrack::SingleQuery),
        Some(CompetitionTrack::Incremental),
        Some(CompetitionTrack::ModelValidation),
        Some(CompetitionTrack::Parallel),
    ] {
        assert!(!serves(track, false), "{track:?}");
    }
    assert!(!serves(None, true));
    assert!(!serves(Some(CompetitionTrack::UnsatCore), true));
    assert!(serves(None, false));
    assert!(serves(Some(CompetitionTrack::UnsatCore), false));
    begin(None, true);
}

/// Executes `script` with the option `enabled`, recording each accepted form as the CLI does and
/// capturing each check; returns the live script and whether the last capture is current.
fn live_after(enabled: bool, script: &str) -> (Vec<String>, bool) {
    begin(None, false);
    ENABLED.set(enabled);
    let mut session = Session::new();
    session.set_produce_unsat_cores(enabled).unwrap();
    let mut reader = FormReader::new("live-script.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        match execute_node(
            &mut session,
            form,
            CheckLimits::default(),
            SessionConfig::default(),
            SourceRecords::Omitted,
        )
        .unwrap()
        {
            CommandOutcomeKind::Applied(applied) => record(form, Some(applied)),
            CommandOutcomeKind::Request(CommandRequest::SetLogic(_)) => record(form, None),
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                capture(&prepared);
                session.check_prepared(prepared).unwrap();
            }
            CommandOutcomeKind::Request(_) => {}
        }
    }
    let live = REQUEST.with_borrow(|request| {
        let request = request.as_ref().unwrap();
        let current = request
            .query
            .as_ref()
            .is_some_and(|(_, version)| *version == request.script.version);
        (request.script.forms.clone(), current)
    });
    begin(None, true);
    live
}

#[test]
fn the_live_script_follows_push_pop_and_both_resets() {
    let (forms, current) = live_after(
        true,
        "(set-logic QF_UF)(declare-const p Bool)(assert (! p :named a))\
         (push 2)(declare-const q Bool)(assert (! q :named b))(pop 1)(assert (! (not p) :named c))\
         (pop 1)(assert (! (not p) :named d))(check-sat)",
    );
    assert_eq!(
        forms,
        [
            "(set-logic QF_UF)",
            "(declare-const p Bool)",
            "(assert (! p :named a))",
            "(assert (! (not p) :named d))",
        ]
    );
    assert!(current);
    let (forms, _) = live_after(
        true,
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(push 1)(assert p)(reset-assertions)\
         (declare-const q Bool)",
    );
    assert_eq!(forms, ["(set-logic QF_UF)", "(declare-const q Bool)"]);
    let (forms, _) = live_after(
        true,
        "(set-logic QF_UF)(declare-const p Bool)(reset)(set-logic QF_UF)(declare-const q Bool)",
    );
    assert!(forms.is_empty(), "{forms:?}");
}

#[test]
fn the_live_script_renders_quoted_names_that_read_back() {
    let (forms, _) = live_after(
        true,
        "(set-logic QF_UF)(declare-const |two words| Bool)\
         (assert (! (and |two words| (not false)) :named |a b|))",
    );
    assert_eq!(
        forms[1..],
        [
            "(declare-const |two words| Bool)",
            "(assert (! (and |two words| (not false)) :named |a b|))",
        ]
    );
}

#[test]
fn a_run_without_the_option_keeps_no_script_and_no_query() {
    let (forms, current) = live_after(
        false,
        "(set-logic QF_UF)(declare-const p Bool)(assert (! p :named a))(check-sat)",
    );
    assert!(forms.is_empty(), "{forms:?}");
    assert!(!current);
}

#[test]
fn a_stack_command_after_the_check_makes_its_capture_stale() {
    for after in [
        "(push 1)",
        "(pop 1)",
        "(assert p)",
        "(reset-assertions)",
        "(declare-const r Bool)",
    ] {
        let (_, current) = live_after(
            true,
            &format!("(set-logic QF_UF)(declare-const p Bool)(push 1)(assert (! p :named a))(check-sat){after}"),
        );
        assert!(!current, "{after}");
    }
}

#[test]
fn core_budget_keeps_the_answer_margin_inside_the_track_limit() {
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::ZERO),
        Duration::from_secs(1140)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(100)),
        Duration::from_secs(1045)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(1100)),
        Duration::from_secs(95)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(1110)),
        Duration::from_millis(85500)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(1139)),
        Duration::from_millis(57950)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(1150)),
        Duration::from_millis(47500)
    );
    assert_eq!(
        core_budget(TRACK_LIMIT, Duration::from_secs(5000)),
        Duration::ZERO
    );
}

#[test]
fn competition_core_preparation_leaves_time_for_shrinking() {
    begin(Some(CompetitionTrack::UnsatCore), false);
    ENABLED.set(true);
    let before = REQUEST.with_borrow(|request| {
        core_budget(TRACK_LIMIT, request.as_ref().unwrap().started.elapsed())
    });
    let limits = route_cores(&ProtocolState::default()).unwrap();
    let after = REQUEST.with_borrow(|request| {
        core_budget(TRACK_LIMIT, request.as_ref().unwrap().started.elapsed())
    });
    assert!((after..=before).contains(&limits.timeout.unwrap()));
    assert!(limits.timeout.unwrap() > Duration::from_secs(35));
    REQUEST.with_borrow_mut(|request| {
        request.as_mut().unwrap().started = Instant::now() - TRACK_LIMIT;
    });
    let limits = route_cores(&ProtocolState::default()).unwrap();
    assert_eq!(limits.timeout, Some(Duration::ZERO));
    begin(None, true);
}

#[test]
fn plain_core_requests_keep_the_configured_timeout() {
    begin(None, false);
    ENABLED.set(true);
    let state = ProtocolState {
        timeout_millis: 123,
        ..ProtocolState::default()
    };
    assert_eq!(
        route_cores(&state).unwrap().timeout,
        Some(Duration::from_millis(123))
    );
    REQUEST.with_borrow_mut(|request| {
        request.as_mut().unwrap().started = Instant::now() - TRACK_LIMIT;
    });
    assert_eq!(
        route_cores(&state).unwrap().timeout,
        Some(Duration::from_millis(123))
    );
    begin(None, true);
}

#[test]
fn selector_preparation_does_not_publish_a_core_truncated_by_the_first_slice() {
    for logic in [Logic::QfUf, Logic::QfAx] {
        for seconds in [1, 60, 300, 1_200] {
            let budget = core_budget(Duration::from_secs(seconds), Duration::ZERO);
            let mut budgets = Vec::new();
            let core: Result<_, ()> = prepare_native_with_budget(
                logic,
                CheckLimits {
                    timeout: Some(budget),
                    cancellation: None,
                },
                Duration::ZERO,
                |limits| {
                    budgets.push(limits.timeout);
                    Ok(if limits.timeout == Some(budget) {
                        vec!["needed"]
                    } else {
                        vec!["needed", "redundant"]
                    })
                },
            );
            assert_eq!(core, Ok(vec!["needed"]));
            assert_eq!(budgets, vec![Some(budget)]);
        }
    }
}

#[test]
fn selector_preparation_preserves_zero_unlimited_and_cancelled_limits() {
    for logic in [Logic::QfUf, Logic::QfAx] {
        for timeout in [None, Some(Duration::ZERO)] {
            let cancellation = axiom_smt::query::CancellationToken::new();
            let mut calls = 0;
            let core: Result<_, ()> = prepare_native_with_budget(
                logic,
                CheckLimits {
                    timeout,
                    cancellation: Some(cancellation.clone()),
                },
                Duration::ZERO,
                |limits| {
                    calls += 1;
                    assert_eq!(limits.timeout, timeout);
                    cancellation.cancel();
                    assert!(limits.cancellation.unwrap().is_cancelled());
                    Ok(vec!["needed"])
                },
            );
            assert_eq!(core, Ok(vec!["needed"]));
            assert_eq!(calls, 1);
        }
    }
}

#[test]
fn other_native_routes_keep_the_early_checked_core() {
    for logic in [Logic::QfBv, Logic::QfUfBv, Logic::Uf, Logic::Bv] {
        let mut budgets = Vec::new();
        let core: Result<_, ()> = prepare_native_with_budget(
            logic,
            CheckLimits {
                timeout: Some(Duration::from_secs(300)),
                cancellation: None,
            },
            Duration::ZERO,
            |limits| {
                budgets.push(limits.timeout);
                Ok(vec!["needed", "redundant"])
            },
        );
        assert_eq!(core, Ok(vec!["needed", "redundant"]));
        assert_eq!(budgets, vec![Some(Duration::from_millis(200))]);
    }
}

#[test]
fn core_preparation_keeps_an_early_checked_result() {
    let mut budgets = Vec::new();
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(120)),
        cancellation: None,
    };
    let core: Result<_, ()> = prepare_with_budget(limits, Duration::from_secs(1), |limits| {
        budgets.push(limits.timeout);
        Ok(vec!["a", "b"])
    });
    assert_eq!(core, Ok(vec!["a", "b"]));
    assert_eq!(budgets, vec![Some(Duration::from_secs(4))]);
}

#[test]
fn core_preparation_retries_only_within_the_remaining_share() {
    let mut budgets = Vec::new();
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(120)),
        cancellation: None,
    };
    let core = prepare_with_budget(limits, Duration::from_secs(1), |limits| {
        budgets.push(limits.timeout.unwrap());
        if budgets.len() < 4 {
            Err("inconclusive")
        } else {
            Ok(vec!["a", "b"])
        }
    });
    assert_eq!(core, Ok(vec!["a", "b"]));
    assert_eq!(budgets, [4, 8, 16, 32].map(Duration::from_secs));
}

#[test]
fn short_and_unlimited_preparation_do_not_retry() {
    for timeout in [None, Some(Duration::ZERO), Some(Duration::from_secs(35))] {
        let mut calls = 0;
        let result: Result<(), _> = prepare_with_budget(
            CheckLimits {
                timeout,
                cancellation: None,
            },
            Duration::from_secs(35),
            |limits| {
                calls += 1;
                assert_eq!(limits.timeout, timeout);
                Err("inconclusive")
            },
        );
        assert_eq!(result, Err("inconclusive"));
        assert_eq!(calls, 1);
    }
}

#[test]
fn preparation_stops_after_the_final_slice_and_zero_anchor_grows_from_the_replay_floor() {
    for anchor in [Duration::ZERO, Duration::from_secs(1), Duration::MAX] {
        let total = Duration::from_secs(20);
        let mut budgets = Vec::new();
        let result: Result<(), _> = prepare_with_budget(
            CheckLimits {
                timeout: Some(total),
                cancellation: None,
            },
            anchor,
            |limits| {
                budgets.push(limits.timeout.unwrap());
                Err("inconclusive")
            },
        );
        assert_eq!(result, Err("inconclusive"));
        if anchor == Duration::from_secs(1) {
            assert_eq!(&budgets[..3], &[4, 8, 16].map(Duration::from_secs));
            assert_eq!(budgets.len(), 4);
        } else if anchor.is_zero() {
            assert_eq!(budgets[0], Duration::from_millis(200));
            assert_eq!(budgets.len(), 8);
        } else {
            assert_eq!(budgets.len(), 1);
        }
        assert!(budgets.last().unwrap() <= &total);
    }
}

#[test]
fn route_core_preparation_refreshes_the_time_after_the_check() {
    begin(Some(CompetitionTrack::UnsatCore), false);
    ENABLED.set(true);
    let mut state = ProtocolState::default();
    let before = route_cores(&state).unwrap();
    assert!(before.timeout.unwrap() > Duration::from_secs(35));
    let mut reader = FormReader::new("route-core.smt2");
    reader
        .feed(
            b"(set-logic QF_UFLIA)(declare-fun f (Int) Int)\
        (assert (! (> (f 0) 0) :named a))(assert (! (<= (f 0) 0) :named b))(check-sat)",
        )
        .unwrap();
    reader.finish();
    let mut checked = false;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let reply = crate::script_route::serve_with_core_limits(
            &mut state.route,
            form,
            true,
            axiom_smt::query::ProofMode::Disabled,
            &CheckLimits::default(),
            None,
            Some(&before),
        )
        .unwrap();
        if let crate::script_route::Reply::Status(status) = reply {
            assert_eq!(status, CheckStatus::Unsat);
            checked = true;
        }
    }
    assert!(checked);
    REQUEST.with_borrow_mut(|request| {
        request.as_mut().unwrap().started = Instant::now() - TRACK_LIMIT;
    });
    assert_eq!(
        prepare_route(&mut state, None),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
    ENABLED.set(false);
    assert_eq!(
        prepare_route(&mut state, None),
        CheckStatus::Unknown(UnknownReason::IncompleteReasoning)
    );
    begin(None, true);
}

#[cfg(feature = "certify")]
#[test]
fn routed_preparation_retains_a_reduced_core_after_its_budget_expires() {
    for logic in ["UFDT", "AUFLIRA", "AUFNIRA"] {
        begin(Some(CompetitionTrack::UnsatCore), false);
        ENABLED.set(true);
        let mut state = ProtocolState::default();
        let limits = route_cores(&state).unwrap();
        let mut reader = FormReader::new("routed-core.smt2");
        reader
            .feed(
                format!(
                    "(set-logic {logic})(assert (! true :named spare))\
                     (assert (! false :named essential))(check-sat)"
                )
                .as_bytes(),
            )
            .unwrap();
        reader.finish();
        let mut status = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            if let Some(crate::script_route::Reply::Status(answer)) =
                crate::script_route::serve_with_core_limits(
                    &mut state.route,
                    form,
                    true,
                    axiom_smt::query::ProofMode::Disabled,
                    &CheckLimits::default(),
                    None,
                    Some(&limits),
                )
            {
                status = Some(answer);
            }
        }
        assert_eq!(status, Some(CheckStatus::Unsat), "{logic}");
        assert_eq!(prepare_route(&mut state, None), CheckStatus::Unsat);
        REQUEST.with_borrow_mut(|request| {
            request.as_mut().unwrap().started = Instant::now() - TRACK_LIMIT;
        });
        let mut reader = FormReader::new("retained-routed-core");
        reader.feed(b"(get-unsat-core)").unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("a core request")
        };
        let expired = route_cores(&state).unwrap();
        assert_eq!(
            crate::script_route::serve_with_core_limits(
                &mut state.route,
                form,
                false,
                axiom_smt::query::ProofMode::Disabled,
                &CheckLimits::default(),
                None,
                Some(&expired),
            ),
            Some(crate::script_route::Reply::Core(vec!["essential".into()])),
            "{logic}"
        );
        begin(None, true);
    }
}

#[test]
fn a_prepared_core_is_available_after_the_extraction_budget_expires() {
    begin(Some(CompetitionTrack::UnsatCore), false);
    ENABLED.set(true);
    let mut session = Session::new();
    session.set_produce_unsat_cores(true).unwrap();
    let mut reader = FormReader::new("cached-core.smt2");
    reader
        .feed(
            b"(set-logic QF_UF)(declare-const p Bool)(assert (! p :named a))\
                  (assert (! (not p) :named b))(check-sat)",
        )
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        match execute_node(
            &mut session,
            form,
            CheckLimits::default(),
            SessionConfig::default(),
            SourceRecords::Retained,
        )
        .unwrap()
        {
            CommandOutcomeKind::Applied(applied) => record(form, Some(applied)),
            CommandOutcomeKind::Request(CommandRequest::SetLogic(_)) => record(form, None),
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                capture(&prepared);
                session.check_prepared(prepared).unwrap();
            }
            CommandOutcomeKind::Request(_) => {}
        }
    }
    REQUEST.with_borrow_mut(|request| {
        let request = request.as_mut().unwrap();
        let mut attempts = 0;
        let recovered = prepare_with_budget(
            CheckLimits {
                timeout: Some(Duration::from_secs(120)),
                cancellation: None,
            },
            Duration::from_secs(1),
            |mut limits| {
                attempts += 1;
                if attempts == 1 {
                    limits.timeout = Some(Duration::ZERO);
                }
                let core = session.checked_named_core(
                    &request.query.as_ref().unwrap().0,
                    &request.script.forms.join("\n"),
                    limits,
                );
                if attempts == 1 {
                    assert!(core.is_err());
                }
                core
            },
        );
        assert_eq!(recovered, Ok(vec!["a".to_owned(), "b".to_owned()]));
        assert_eq!(attempts, 2);
        let first = answer(&session, request, &ProtocolState::default())
            .unwrap()
            .unwrap();
        request.started = Instant::now() - TRACK_LIMIT;
        assert_eq!(
            answer(&session, request, &ProtocolState::default()).unwrap(),
            Ok(first)
        );
    });
    begin(None, true);
}

#[test]
fn core_symbols_are_quoted_unless_simple() {
    for (name, written) in [
        ("a", "a"),
        ("x.y-z?", "x.y-z?"),
        ("two words", "|two words|"),
        ("assert", "|assert|"),
        ("1a", "|1a|"),
        ("", "||"),
        (":k", "|:k|"),
    ] {
        assert_eq!(core_symbol(name), written, "{name}");
    }
}

#[test]
fn string_track_preparation_keeps_the_full_core_when_its_deadline_expires() {
    for logic in ["QF_S", "QF_SLIA", "QF_SNIA"] {
        begin(Some(CompetitionTrack::UnsatCore), false);
        ENABLED.set(true);
        let mut state = ProtocolState::default();
        let before = route_cores(&state).unwrap();
        let mut reader = FormReader::new("string-core-deadline");
        reader.feed(format!("(set-logic {logic})(assert (! false :named essential))(assert (! true :named spare))(check-sat)").as_bytes()).unwrap();
        reader.finish();
        let mut status = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            if let Some(crate::script_route::Reply::Status(answer)) =
                crate::script_route::serve_with_core_limits(
                    &mut state.route,
                    form,
                    true,
                    axiom_smt::query::ProofMode::Disabled,
                    &CheckLimits::default(),
                    None,
                    Some(&before),
                )
            {
                status = Some(answer);
            }
        }
        assert_eq!(status, Some(CheckStatus::Unsat), "{logic}");
        REQUEST.with_borrow_mut(|request| {
            request.as_mut().unwrap().started = Instant::now() - TRACK_LIMIT;
        });
        let expired = route_cores(&state).unwrap();
        assert_eq!(expired.timeout, Some(Duration::ZERO));
        let started = Instant::now();
        assert_eq!(prepare_route(&mut state, None), CheckStatus::Unsat);
        assert!(started.elapsed() < TRACK_LIMIT / ANSWER_MARGIN_SHARE);
        let mut reader = FormReader::new("retained-string-core");
        reader.feed(b"(get-unsat-core)").unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("a core request")
        };
        assert_eq!(
            crate::script_route::serve_with_core_limits(
                &mut state.route,
                form,
                false,
                axiom_smt::query::ProofMode::Disabled,
                &CheckLimits::default(),
                None,
                Some(&expired),
            ),
            Some(crate::script_route::Reply::Core(vec![
                "essential".into(),
                "spare".into()
            ]))
        );
        begin(None, true);
    }
}
