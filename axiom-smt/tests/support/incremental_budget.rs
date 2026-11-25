use super::*;

#[test]
fn nonlinear_continuation_is_confined_to_single_query_and_model_validation() {
    let mut flags = vec![
        None,
        Some("--competition"),
        Some("--competition=single-query"),
        Some("--competition=model-validation"),
        Some("--competition=parallel"),
        Some("--competition=incremental"),
    ];
    if cfg!(feature = "certify") {
        flags.push(Some("--competition=unsat-core"));
    }
    for flag in flags {
        let options = arguments(flag.map(OsString::from)).unwrap();
        assert_eq!(
            ProtocolState::for_input(&options).nonlinear_continuation,
            matches!(
                flag,
                Some("--competition=single-query" | "--competition=model-validation")
            ),
            "{flag:?}"
        );
    }
}

#[test]
fn nonlinear_ground_refutations_use_the_matching_quantifier_free_lane() {
    fn run(script: &str, mode: &str) -> String {
        let options = arguments([OsString::from(mode)]).unwrap();
        #[cfg(feature = "certify")]
        unsat_core_track::begin(
            options.track,
            options.capture_cli,
            options.process_started,
            options.competition_time_limit,
        );
        let mut session = Session::try_with_config(options.config).unwrap();
        let mut state = ProtocolState::for_input(&options);
        state.timeout_millis = 10000;
        let mut output = Vec::new();
        let complete = run_stream(
            script.as_bytes(),
            "nonlinear.smt2",
            &mut session,
            options.config,
            &mut CompetitionOutput::new(&mut output),
            state,
        )
        .unwrap();
        assert!(complete, "{}", String::from_utf8_lossy(&output));
        String::from_utf8(output).unwrap()
    }

    for (logic, sort) in [("NIA", "Int"), ("NRA", "Real")] {
        for mode in ["--competition", "--competition=single-query"] {
            let contradiction =
                format!("(declare-fun x () {sort})(assert (< (* x x) 0))(assert (>= (* x x) 0))");
            assert_eq!(
                run(
                    &format!("(set-logic {logic}){contradiction}(check-sat)"),
                    mode
                ),
                "unsat\n",
                "{logic} {mode}"
            );
            for body in [
                format!("(declare-fun x () {sort})(assert (< (* x x) 0))"),
                format!("(declare-fun x () {sort})(define-fun p () Bool (< (* x x) 0))(assert p)(assert (not p))"),
                format!("(declare-fun x () {sort})(assert (= (* x x) 4))"),
            ] {
                let expected = run(&format!("(set-logic QF_{logic}){body}(check-sat)"), mode);
                if body.contains("(< (* x x) 0)") && logic == "NRA" {
                    assert_eq!(expected, "unsat\n");
                }
                if body.contains("(= (* x x) 4)") {
                    assert!(matches!(expected.as_str(), "sat\n" | "unknown\n"));
                }
                assert_eq!(
                    run(&format!("(set-logic {logic}){body}(check-sat)"), mode),
                    expected,
                    "{logic} {mode}: {body}"
                );
            }
        }
    }
}

#[test]
fn incremental_budget_scales_with_remaining_process_resource() {
    let started = Instant::now();
    let budget = IncrementalBudget::new(started, DEFAULT_COMPETITION_TIME_LIMIT);
    for (elapsed, millis) in [(0, 12000), (100, 11000), (1000, 2000), (1200, 0), (1300, 0)] {
        assert_eq!(
            budget.timeout_at(started + Duration::from_secs(elapsed)),
            Duration::from_millis(millis)
        );
    }
    let scaled = IncrementalBudget::new(started, DEFAULT_COMPETITION_TIME_LIMIT / 10);
    assert_eq!(scaled.script_limit, Duration::from_secs(120));
    assert_eq!(scaled.timeout_at(started), Duration::from_millis(1200));
    assert_eq!(
        scaled.timeout_at(started + Duration::from_secs(120)),
        Duration::ZERO
    );
}

#[test]
fn incremental_budget_only_caps_checks_and_keeps_smaller_limits() {
    let mut state = ProtocolState::new(None);
    state.incremental_budget = Some(IncrementalBudget {
        started: Instant::now(),
        script_limit: Duration::ZERO,
    });
    state.incremental_budget_enabled = true;
    for (command, check) in [
        ("(assert true)", false),
        ("(check-sat)", true),
        ("(check-sat-assuming ())", true),
        ("(|check-sat|)", true),
        ("(\"check-sat\")", false),
        ("()", false),
        ("true", false),
    ] {
        let mut reader = FormReader::new("limits.smt2");
        reader.feed(command.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("command")
        };
        state.timeout_millis = 0;
        assert_eq!(
            state.limits_for(form).timeout,
            check.then_some(Duration::ZERO)
        );
        state.timeout_millis = 10;
        assert_eq!(
            state.limits_for(form).timeout,
            Some(if check {
                Duration::ZERO
            } else {
                Duration::from_millis(10)
            })
        );
        state.timeout_millis = 20000;
        assert_eq!(
            state.limits_for(form).timeout,
            Some(Duration::from_secs(if check { 0 } else { 20 }))
        );
    }
    let started = state.incremental_budget.as_ref().unwrap().started;
    state.reset_protocol();
    assert_eq!(state.incremental_budget.as_ref().unwrap().started, started);
    assert!(!state.incremental_budget_enabled);
}

#[test]
fn incremental_budget_reads_logic_tokens_before_their_names() {
    for logic in INCREMENTAL_BUDGET_LOGICS {
        for spelling in [logic.to_string(), format!("|{logic}|")] {
            let mut reader = FormReader::new("logic.smt2");
            reader
                .feed(format!("(set-logic {spelling})").as_bytes())
                .unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("command")
            };
            assert!(incremental_budget_logic(form), "{spelling}");
        }
    }
    for command in [
        "(set-logic QF_BV)",
        "(set-logic QF_LRA)",
        "(set-logic QF_UFLIA)",
        "(set-logic QF_UFLRA)",
        "(set-logic LRA)",
        "(set-logic QF_UFNRA)",
        "(set-logic QF_UF)",
        "(set-logic UFLRA)",
        "(set-logic UF)",
        "(set-logic UNKNOWN)",
        "(set-logic \"QF_LIA\")",
        "(set-logic :QF_LIA)",
        "(set-logic 1)",
        "(set-logic true)",
        "(set-logic ())",
        "(set-logic)",
        "(set-logic QF_LIA QF_NIA)",
        "(\"set-logic\" QF_LIA)",
        "(assert QF_LIA)",
        "()",
        "QF_LIA",
    ] {
        let mut reader = FormReader::new("logic.smt2");
        reader.feed(command.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("command")
        };
        assert!(!incremental_budget_logic(form), "{command}");
    }
}

#[test]
fn incremental_budget_is_off_before_logic_and_after_reset() {
    let mut stream = BudgetStream::new();
    stream.stop(true);
    assert_eq!(stream.feed("(assert true)(check-sat)"), "sat\n");
    assert_eq!(
        stream.feed("(reset)(set-logic QF_LIA)(assert true)(check-sat)"),
        "unknown\n"
    );
    assert_eq!(
        stream.feed("(reset-assertions)(assert true)(check-sat)"),
        "unknown\n"
    );
    assert_eq!(stream.feed("(reset)(assert true)(check-sat)"), "sat\n");
    assert_eq!(
        stream.feed("(reset)(set-logic QF_BV)(assert true)(check-sat)"),
        "sat\n"
    );
}

#[test]
fn incremental_budget_scale_requires_a_unique_positive_incremental_option() {
    let options = arguments([OsString::from("--competition=incremental")]).unwrap();
    assert_eq!(options.incremental_time_scale, NonZeroU32::MIN);
    let options =
        arguments(["--incremental-time-scale=10", "--competition=incremental"].map(OsString::from))
            .unwrap();
    assert_eq!(options.incremental_time_scale.get(), 10);
    for flags in [
        vec!["--incremental-time-scale=0", "--competition=incremental"],
        vec!["--incremental-time-scale=no", "--competition=incremental"],
        vec![
            "--incremental-time-scale=1",
            "--incremental-time-scale=10",
            "--competition=incremental",
        ],
        vec!["--incremental-time-scale=10"],
        vec!["--incremental-time-scale=10", "--competition"],
        vec!["--incremental-time-scale=10", "--competition=single-query"],
    ] {
        assert!(arguments(flags.into_iter().map(OsString::from)).is_err());
    }
}

#[test]
fn incremental_budget_never_applies_to_other_profiles() {
    let mut flags = vec![
        None,
        Some("--competition"),
        Some("--competition=single-query"),
        Some("--competition=model-validation"),
        Some("--competition=parallel"),
        Some("--competition=incremental"),
    ];
    if cfg!(feature = "certify") {
        flags.push(Some("--competition=unsat-core"));
    }
    for flag in flags {
        let mut options = arguments(flag.map(OsString::from)).unwrap();
        options.process_started = Instant::now() - Duration::from_secs(2400);
        options.incremental_time_scale = NonZeroU32::MAX;
        let mut session = Session::new();
        let mut output = Vec::new();
        let mut state = ProtocolState::for_input(&options);
        assert!(run_input_bytes(
            &options,
            &mut session,
            &mut output,
            &mut state
        ));
        assert_eq!(
            output,
            if flag == Some("--competition=incremental") {
                b"unknown\n".as_slice()
            } else {
                b"sat\n".as_slice()
            },
            "{flag:?}"
        );
    }
}

fn run_input_bytes(
    options: &Arguments,
    session: &mut Session,
    output: &mut Vec<u8>,
    state: &mut ProtocolState,
) -> bool {
    let mut reader = FormReader::new("profile.smt2");
    reader
        .feed(b"(set-logic QF_LIA)(assert true)(check-sat)")
        .unwrap();
    reader.finish();
    let mut had_error = false;
    matches!(
        drain(
            &mut reader,
            session,
            options.config,
            output,
            &mut had_error,
            state,
            None
        )
        .unwrap(),
        Drain::Eof
    ) && !had_error
}

struct BudgetStream {
    reader: FormReader,
    session: Session,
    state: ProtocolState,
    output: Vec<u8>,
    had_error: bool,
}

impl BudgetStream {
    fn new() -> Self {
        #[cfg(feature = "certify")]
        unsat_core_track::begin(None, false, Instant::now(), DEFAULT_COMPETITION_TIME_LIMIT);
        Self {
            reader: FormReader::new("budget.smt2"),
            session: Session::new(),
            state: ProtocolState::new(None),
            output: Vec::new(),
            had_error: false,
        }
    }

    fn stop(&mut self, stopped: bool) {
        self.state.incremental_budget = Some(if stopped {
            IncrementalBudget {
                started: Instant::now(),
                script_limit: Duration::ZERO,
            }
        } else {
            IncrementalBudget::new(Instant::now(), DEFAULT_COMPETITION_TIME_LIMIT)
        });
    }

    fn feed(&mut self, script: &str) -> String {
        self.reader.feed(script.as_bytes()).unwrap();
        assert!(matches!(
            drain(
                &mut self.reader,
                &mut self.session,
                SessionConfig::default(),
                &mut self.output,
                &mut self.had_error,
                &mut self.state,
                None
            )
            .unwrap(),
            Drain::NeedMore
        ));
        String::from_utf8(std::mem::take(&mut self.output)).unwrap()
    }
}

fn fixture(logic: &str) -> (String, &'static str) {
    let (sort, positive, negative) = if logic == "BV" {
        ("Bool", "x", "(not x)")
    } else if logic.ends_with("LRA") {
        ("Real", "(> x 0)", "(< x 0)")
    } else {
        ("Int", "(> x 0)", "(< x 0)")
    };
    (
        format!("(set-logic {logic})(declare-fun x () {sort})(assert {positive})"),
        negative,
    )
}

#[test]
fn incremental_budget_stopped_first_check_recovers_on_identical_input() {
    for logic in INCREMENTAL_BUDGET_LOGICS {
        let mut stream = BudgetStream::new();
        stream.stop(true);
        assert_eq!(
            stream.feed(&format!("{}(check-sat)", fixture(logic).0)),
            "unknown\n",
            "{logic}"
        );
        stream.stop(false);
        assert_eq!(stream.feed("(check-sat)"), "sat\n", "{logic}");
    }
}

#[test]
fn incremental_budget_stops_retire_models_and_preserve_scopes() {
    for logic in INCREMENTAL_BUDGET_LOGICS {
        let mut stream = BudgetStream::new();
        let (setup, negative) = fixture(logic);
        assert_eq!(
            stream.feed(&format!(
                "(set-option :produce-models true){setup}(check-sat)"
            )),
            "sat\n",
            "{logic}"
        );
        let model = stream.feed("(get-model)");
        assert!(model.contains("(define-fun"), "{logic}: {model}");
        stream.stop(true);
        assert_eq!(stream.feed("(check-sat)"), "unknown\n", "{logic}");
        let artifacts = stream.feed("(get-model)(get-unsat-core)");
        assert!(
            artifacts
                .lines()
                .all(|line| line.starts_with("(error ") || line == "unsupported"),
            "{logic}: {artifacts}"
        );
        assert_eq!(artifacts.lines().count(), 2, "{logic}: {artifacts}");
        stream.stop(false);
        assert_eq!(stream.feed("(check-sat)"), "sat\n", "{logic}");
        let model = stream.feed("(get-model)");
        assert!(model.contains("(define-fun"), "{logic}: {model}");
        stream.stop(true);
        assert_eq!(
            stream.feed(&format!("(push 1)(assert {negative})(check-sat)")),
            "unknown\n",
            "{logic}"
        );
        stream.stop(false);
        assert_eq!(
            stream.feed("(check-sat)(pop 1)(check-sat)"),
            "unsat\nsat\n",
            "{logic}"
        );
    }
}

#[test]
fn competition_total_override_reaches_incremental_checks() {
    for (millis, elapsed, expected) in [(3600000, 2400, "sat\n"), (1000, 2, "unknown\n")] {
        let mut options = arguments([
            "--competition=incremental".into(),
            format!("--competition-time-limit-ms={millis}").into(),
        ])
        .unwrap();
        options.process_started = Instant::now() - Duration::from_secs(elapsed);
        let mut session = Session::new();
        let mut state = ProtocolState::for_input(&options);
        let mut output = Vec::new();
        assert!(run_input_bytes(
            &options,
            &mut session,
            &mut output,
            &mut state
        ));
        assert_eq!(output, expected.as_bytes());
    }
    let options = arguments(
        [
            "--competition=incremental",
            "--competition-time-limit-ms=2000",
            "--incremental-time-scale=10",
        ]
        .map(OsString::from),
    )
    .unwrap();
    let budget = ProtocolState::for_input(&options)
        .incremental_budget
        .unwrap();
    assert_eq!(budget.script_limit, Duration::from_millis(200));
    assert_eq!(
        budget.timeout_at(options.process_started),
        Duration::from_millis(2)
    );
}

#[test]
fn incremental_resource_share_retains_smaller_explicit_limits() {
    let mut stream = BudgetStream::new();
    stream.stop(false);
    stream.state.incremental_budget_enabled = true;
    stream.state.timeout_millis = 1;
    let mut reader = FormReader::new("limit.smt2");
    reader.feed(b"(check-sat)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("command")
    };
    assert_eq!(
        stream.state.limits_for(form).timeout,
        Some(Duration::from_millis(1))
    );
}

#[test]
fn competition_total_override_requires_one_positive_budgeted_track_limit() {
    let options = arguments(["--competition=incremental"].map(OsString::from)).unwrap();
    assert_eq!(
        options.competition_time_limit,
        DEFAULT_COMPETITION_TIME_LIMIT
    );
    for flags in [
        vec!["--competition=incremental", "--competition-time-limit-ms=0"],
        vec![
            "--competition=incremental",
            "--competition-time-limit-ms=no",
        ],
        vec![
            "--competition=incremental",
            "--competition-time-limit-ms=18446744073709551616",
        ],
        vec![
            "--competition=incremental",
            "--competition-time-limit-ms=1",
            "--competition-time-limit-ms=2",
        ],
        vec!["--competition-time-limit-ms=1"],
        vec!["--competition", "--competition-time-limit-ms=1"],
        vec![
            "--competition=single-query",
            "--competition-time-limit-ms=1",
        ],
        vec![
            "--competition=model-validation",
            "--competition-time-limit-ms=1",
        ],
        vec!["--competition=parallel", "--competition-time-limit-ms=1"],
    ] {
        assert!(arguments(flags.into_iter().map(OsString::from)).is_err());
    }
    let options = arguments(
        [
            "--competition=incremental",
            "--competition-time-limit-ms=18446744073709551615",
        ]
        .map(OsString::from),
    )
    .unwrap();
    assert_eq!(
        options.competition_time_limit,
        Duration::from_millis(u64::MAX)
    );
}

#[cfg(feature = "certify")]
#[test]
fn incremental_budget_stops_retire_a_previous_named_core() {
    for logic in ["QF_LIA", "LIA"] {
        let mut stream = BudgetStream::new();
        let setup = format!("(set-option :produce-unsat-cores true)(set-logic {logic})(assert (! false :named bad))");
        assert_eq!(
            stream.feed(&format!("{setup}(check-sat)(get-unsat-core)")),
            "unsat\n(bad)\n",
            "{logic}"
        );
        stream.stop(true);
        assert_eq!(stream.feed("(check-sat)"), "unknown\n", "{logic}");
        let core = stream.feed("(get-unsat-core)");
        assert!(core.starts_with("(error "), "{logic}: {core}");
        assert_eq!(core.lines().count(), 1, "{logic}: {core}");
        stream.stop(false);
        assert_eq!(
            stream.feed("(check-sat)(get-unsat-core)"),
            "unsat\n(bad)\n",
            "{logic}"
        );
    }
}
