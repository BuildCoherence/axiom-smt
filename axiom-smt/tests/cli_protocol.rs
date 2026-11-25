use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

mod support;

#[path = "support/qf_uf.rs"]
mod qf_uf;

use support::transcript;

use axiom_smt::query::CheckLimits;
use axiom_smt::session::{CheckStatus, ModelAccessError, Session, SessionError, UnknownReason};
use axiom_smt::term::{Declaration, Operator, Term};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");

fn proof_choices() -> Vec<(&'static [&'static str], axiom_smt::query::SessionConfig)> {
    let modes = vec![(&[][..], axiom_smt::query::SessionConfig::default())];
    #[cfg(feature = "proofs")]
    {
        let mut modes = modes;
        modes.push((
            &["--proofs"],
            axiom_smt::query::SessionConfig {
                proof_mode: axiom_smt::query::ProofMode::Enabled,
                ..Default::default()
            },
        ));
        modes
    }
    #[cfg(not(feature = "proofs"))]
    {
        modes
    }
}

fn bounded_line(child: &mut Child, receiver: &Receiver<String>) -> String {
    match receiver.recv_timeout(Duration::from_secs(5)) {
        Ok(line) => line,
        Err(error) => {
            child.kill().ok();
            child.wait().ok();
            panic!("no flushed response before EOF: {error}");
        }
    }
}

#[test]
fn preprocessed_qf_uf_stream_matches_fresh_after_assumption_pop_and_reset() {
    for (args, config) in proof_choices() {
        let mut child = Command::new(BINARY)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let stdout = child.stdout.take().unwrap();
        let (sender, receiver) = mpsc::channel();
        let reader = std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                sender.send(line.unwrap()).unwrap();
            }
        });
        for (index, transition) in qf_uf::transitions().iter().enumerate() {
            writeln!(
                input,
                "{}{}(get-info :all-statistics)",
                transition.mutation,
                transition.check()
            )
            .unwrap();
            input.flush().unwrap();
            let status = bounded_line(&mut child, &receiver);
            let stats = bounded_line(&mut child, &receiver);
            if config.proof_mode == axiom_smt::query::ProofMode::Disabled {
                qf_uf::assert_passes(&stats, transition);
            } else {
                assert!(!stats.contains(":symmetry-clauses"), "{stats}");
                assert!(!stats.contains(":learned-equalities"), "{stats}");
            }
            let fresh = transcript(
                &format!("{}{}", transition.fresh_script(), transition.check()),
                args,
            );
            assert!(fresh.status.success(), "{index}: {fresh:?}");
            assert_eq!(
                status,
                std::str::from_utf8(&fresh.stdout).unwrap().trim(),
                "{index}"
            );
            assert_eq!(status, transition.status, "{index}");
        }
        drop(input);
        let output = child.wait_with_output().unwrap();
        reader.join().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(receiver.try_recv().is_err());
    }
}

#[test]
fn option_info_and_response_transcripts() {
    let cases = [
        (
            "print-success",
            "(get-option :print-success)(set-option :print-success true)(get-option :print-success)(set-option :print-success false)(get-option :print-success)(check-sat)(exit)",
            "false\nsuccess\ntrue\nfalse\nsat\n".to_owned(),
            true,
        ),
        (
            "metadata and identity",
            "(set-info :smt-lib-version 2.6)(set-info :source |generated|)(set-info :category \"crafted\")(set-info :license \"MIT\")(set-info :status unsat)(get-info :name)(get-info :version)(check-sat)",
            format!("(:name \"axiom-smt\")\n(:version \"{}\")\nsat\n", env!("CARGO_PKG_VERSION")),
            true,
        ),
        (
            "global declarations are start only",
            "(set-option :global-declarations false)(get-option :global-declarations)(declare-const p Bool)(set-option :global-declarations false)(check-sat)",
            "false\n(error \":global-declarations is a start-mode option\")\nsat\n".to_owned(),
            false,
        ),
        (
            "global declarations on an unavailable native route",
            "(set-option :global-declarations true)(get-option :global-declarations)(set-logic QF_UF)(check-sat)",
            "true\n(error \":global-declarations true is not available for this logic\")\nunknown\n".to_owned(),
            false,
        ),
        (
            "reset-assertions preserves start mode",
            "(reset-assertions)(set-option :produce-models true)(set-option :global-declarations false)(set-logic QF_UF)(assert true)(check-sat)(get-value (true))",
            "sat\n((true true))\n".to_owned(),
            true,
        ),
        (
            "reset-assertions does not restore start mode",
            "(set-logic QF_UF)(reset-assertions)(set-option :produce-models true)(set-logic QF_UF)(check-sat)",
            "(error \":produce-models is a start-mode option\")\n(error \"set-logic is a start-mode command\")\nsat\n".to_owned(),
            false,
        ),
        (
            "timeout default roundtrip and recovery",
            "(get-option :timeout)(set-option :timeout 0)(check-sat)(get-info :reason-unknown)(set-option :timeout 10000)(get-option :timeout)(set-option :timeout 0)(get-option :timeout)(check-sat)",
            "0\nsat\n(error \":reason-unknown requires a current unknown result\")\n10000\n0\nsat\n".to_owned(),
            false,
        ),
        (
            "reset modes",
            "(set-option :print-success true)(set-option :produce-models true)(set-logic QF_UF)(declare-const p Bool)(reset-assertions)(get-option :produce-models)(reset)(get-option :print-success)(get-option :produce-models)(check-sat)",
            "success\nsuccess\nsuccess\nsuccess\nsuccess\ntrue\nfalse\nfalse\nsat\n".to_owned(),
            true,
        ),
        (
            "proof exporter unsupported",
            "(set-option :produce-proofs true)(get-option :produce-proofs)(assert false)(check-sat)(get-proof)(check-sat)",
            "unsupported\nunsupported\nunsat\nunsupported\nunsat\n".to_owned(),
            false,
        ),
        (
            "print-success leaves statuses and failures alone",
            "(set-option :print-success true)(assert false)(check-sat)(get-proof)(get-info :reason-unknown)(set-option :print-success false)(check-sat)",
            "success\nsuccess\nunsat\nunsupported\n(error \":reason-unknown requires a current unknown result\")\nunsat\n".to_owned(),
            false,
        ),
        (
            "malformed command recovers",
            "(assert true false)(check-sat)(exit)",
            "(error \"<stdin>:0-19: input error: Malformed\")\nsat\n".to_owned(),
            false,
        ),
    ];
    for (name, script, expected, success) in cases {
        for (proof_args, _) in proof_choices() {
            let output = transcript(script, proof_args);
            assert_eq!(output.status.success(), success, "{name}: {output:?}");
            assert_eq!(
                std::str::from_utf8(&output.stdout).unwrap(),
                expected,
                "{name}"
            );

            let mut args = proof_args.to_vec();
            args.push("--competition");
            let competition = transcript(script, &args);
            assert_eq!(
                competition.status.success(),
                success,
                "{name}: {competition:?}"
            );
            assert_eq!(
                std::str::from_utf8(&competition.stdout).unwrap(),
                through_first_failure(&expected),
                "{name}"
            );
            assert!(competition.stderr.is_empty(), "{name}: {competition:?}");
        }
    }
}

fn through_first_failure(transcript: &str) -> String {
    let mut kept = String::new();
    for line in transcript.lines() {
        kept.push_str(if line.starts_with("(error ") {
            "(error \"command failed\")"
        } else {
            line
        });
        kept.push('\n');
        if line.starts_with("(error ") || line == "unsupported" {
            break;
        }
    }
    kept
}

/// Every key of a default-engine `:all-statistics` response, in order.
const ENGINE_STATISTICS: [&str; 32] = [
    ":time",
    ":prepare-time",
    ":dag-time",
    ":encode-time",
    ":symmetry-time",
    ":eq-learn-time",
    ":search-time",
    ":model-time",
    ":validate-time",
    ":dag-nodes",
    ":vars",
    ":clauses",
    ":symmetry-clauses",
    ":learned-equalities",
    ":decisions",
    ":propagations",
    ":conflicts",
    ":restarts",
    ":learned-clauses",
    ":theory-propagations",
    ":theory-conflicts",
    ":theory-lemmas",
    ":reductions",
    ":mode-switches",
    ":rephases",
    ":explanations",
    ":minimized-literals",
    ":euf-merges",
    ":euf-congruences",
    ":euf-propagations",
    ":euf-conflicts",
    ":euf-explanations",
];

/// The keys of one `get-info :all-statistics` response whose times are decimal seconds with six
/// fractional digits and whose counters are numerals.
fn statistics_keys(line: &str) -> Vec<&str> {
    let body = line
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_else(|| panic!("not an attribute list: {line}"));
    let words = body.split_whitespace().collect::<Vec<_>>();
    assert_eq!(words.len() % 2, 0, "{line}");
    words
        .chunks(2)
        .map(|pair| {
            let (key, value) = (pair[0], pair[1]);
            let numeral = |text: &str| {
                text == "0"
                    || (!text.starts_with('0')
                        && !text.is_empty()
                        && text.bytes().all(|b| b.is_ascii_digit()))
            };
            let well_formed = if key.ends_with("time") {
                value.split_once('.').is_some_and(|(whole, fraction)| {
                    numeral(whole)
                        && fraction.len() == 6
                        && fraction.bytes().all(|b| b.is_ascii_digit())
                })
            } else {
                numeral(value)
            };
            assert!(well_formed, "{key} {value}: {line}");
            key
        })
        .collect()
}

#[test]
fn all_statistics_answer_only_for_the_current_check() {
    let script = "(get-info :all-statistics)(declare-const p Bool)(assert p)(check-sat)(get-info :all-statistics)(check-sat-assuming ((not p)))(get-info :all-statistics)(push 1)(get-info :all-statistics)";
    let unavailable = "(error \":all-statistics requires a current check result\")";
    for (args, config) in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 6, "{stdout}");
        assert_eq!(lines[0], unavailable);
        assert_eq!(lines[1], "sat");
        assert_eq!(lines[3], "unsat");
        assert_eq!(lines[5], unavailable);
        let expected = if config.proof_mode == axiom_smt::query::ProofMode::Enabled {
            &ENGINE_STATISTICS[..2]
        } else {
            &ENGINE_STATISTICS[..]
        };
        for line in [lines[2], lines[4]] {
            assert_eq!(statistics_keys(line), expected, "{line}");
        }
    }
}

#[test]
fn monotone_unsat_repeated_and_grown_checks_have_engine_free_statistics() {
    let script = "(assert false)(check-sat)(get-info :all-statistics)(check-sat)(get-info :all-statistics)(assert true)(check-sat)(get-info :all-statistics)";
    for args in [&[][..], &["--competition"][..]] {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty());
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 6);
        for i in [0, 2, 4] {
            assert_eq!(lines[i], "unsat");
        }
        assert_eq!(statistics_keys(lines[1]), ENGINE_STATISTICS);
        for i in [3, 5] {
            let expected: &[&str] = if cfg!(feature = "certify") {
                &ENGINE_STATISTICS
            } else {
                &ENGINE_STATISTICS[..2]
            };
            assert_eq!(statistics_keys(lines[i]), expected);
        }
    }
}

#[test]
fn monotone_unsat_keeps_status_print_success_reason_and_evidence_responses() {
    let script = "(set-option :print-success true)(assert false)(check-sat)(check-sat)(assert true)(check-sat)(get-info :reason-unknown)(get-proof)(get-unsat-core)(set-option :print-success false)(check-sat)";
    let output = transcript(script, &[]);
    assert!(!output.status.success());
    let core = if cfg!(feature = "certify") {
        "(error \":produce-unsat-cores is false\")"
    } else {
        "unsupported"
    };
    assert_eq!(output.stdout, format!("success\nsuccess\nunsat\nunsat\nsuccess\nunsat\n(error \":reason-unknown requires a current unknown result\")\nunsupported\n{core}\nunsat\n").as_bytes());
    let output = transcript(
        "(assert false)(check-sat)(assert true)(check-sat)(get-info :reason-unknown)(check-sat)",
        &["--competition"],
    );
    assert!(!output.status.success());
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"unsat\nunsat\n(error \"command failed\")\n");
}

#[test]
fn stats_flag_echoes_each_check_on_stderr_and_leaves_stdout_alone() {
    let script = format!(
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const p Bool)\
         (assert (or p (= (f a) b)))(check-sat)(check-sat-assuming ((not p)))\
         (push 1)(assert (not (= (f a) b)))(check-sat-assuming ((not p)))(pop 1)\
         (set-option :timeout 1)(push 1){}(check-sat)(pop 1)",
        support::pigeonhole_script()
    );
    let plain = transcript(&script, &[]);
    assert!(plain.status.success(), "{plain:?}");
    assert_eq!(plain.stdout, b"sat\nsat\nunsat\nunknown\n");
    assert!(plain.stderr.is_empty(), "{plain:?}");
    for args in [&["--stats"][..]] {
        let output = transcript(&script, args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        assert_eq!(output.stdout, plain.stdout, "{args:?}");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        let lines = stderr.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 4, "{args:?}: {stderr}");
        for line in &lines[..3] {
            assert_eq!(statistics_keys(line), ENGINE_STATISTICS, "{args:?}: {line}");
        }
        // The timeout may stop the check before the engine starts.
        let timed_out = statistics_keys(lines[3]);
        assert!(
            timed_out == ENGINE_STATISTICS || timed_out == ENGINE_STATISTICS[..2],
            "{args:?}: {}",
            lines[3]
        );
    }

    let echoed = transcript(
        "(declare-const p Bool)(check-sat)(get-info :all-statistics)(check-sat-assuming ((not p)))(get-info :all-statistics)",
        &["--stats"],
    );
    assert!(echoed.status.success(), "{echoed:?}");
    let stdout = std::str::from_utf8(&echoed.stdout).unwrap();
    let responses = stdout
        .lines()
        .filter(|line| line.starts_with("(:"))
        .collect::<Vec<_>>();
    assert_eq!(responses.len(), 2, "{stdout}");
    assert_eq!(
        std::str::from_utf8(&echoed.stderr)
            .unwrap()
            .lines()
            .collect::<Vec<_>>(),
        responses
    );
}

#[test]
fn interactive_success_error_and_status_flush_before_eof() {
    for (args, _) in proof_choices() {
        let mut child = Command::new(BINARY)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        let stdout = child.stdout.take().unwrap();
        let (sender, receiver) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                if sender.send(line.unwrap()).is_err() {
                    break;
                }
            }
        });
        for (command, expected) in [
            ("(set-option :print-success true)", Some("success")),
            ("(set-option :timeout 0)", Some("success")),
            ("(check-sat)", Some("sat")),
            (
                "(get-info :reason-unknown)",
                Some("(error \":reason-unknown requires a current unknown result\")"),
            ),
            ("(set-option :print-success false)", None),
            ("(get-option :print-success)", Some("false")),
        ] {
            writeln!(input, "{command}").unwrap();
            input.flush().unwrap();
            if let Some(expected) = expected {
                assert_eq!(bounded_line(&mut child, &receiver), expected, "{command}");
            } else {
                assert!(
                    receiver.recv_timeout(Duration::from_millis(50)).is_err(),
                    "{command}"
                );
            }
        }
        writeln!(input, "(exit)(check-sat)").unwrap();
        input.flush().unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if Instant::now() >= deadline {
                child.kill().ok();
                child.wait().ok();
                panic!("exit did not terminate with stdin still open");
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        assert!(!status.success());
        assert!(matches!(
            receiver.recv_timeout(Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        ));
        drop(input);
    }
}

#[test]
fn quoted_named_identities_are_decoded_and_retire_with_scope() {
    let script = "(push 1)(assert (! true :named |goal mark|))(assert (! true :named |goal mark|))(pop 1)(assert (! true :named |goal mark|))(push 1)(assert (! true :named |goal|))(assert (! true :named goal))(pop 1)(assert (! true :named goal))(check-sat)";
    for (args, _) in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty());
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 3, "{stdout}");
        assert!(
            lines[0].contains("DuplicateName") && lines[0].contains("goal mark"),
            "{stdout}"
        );
        assert!(
            lines[1].contains("DuplicateName") && lines[1].contains("goal"),
            "{stdout}"
        );
        assert_eq!(lines[2], "sat");
    }
}

#[test]
fn typed_and_text_checks_agree_on_sat_and_unsat() {
    let cases = [
        ("(check-sat)", CheckStatus::Sat, "sat\n"),
        ("(assert false)(check-sat)", CheckStatus::Unsat, "unsat\n"),
    ];
    for (script, expected, stdout) in cases {
        for (args, config) in proof_choices() {
            let output = transcript(script, args);
            assert!(output.status.success(), "{output:?}");
            assert_eq!(output.stdout, stdout.as_bytes());
            let mut session = Session::try_with_config(config).unwrap();
            if script.contains("assert false") {
                let false_term = session.bool_const(false).unwrap();
                session.assert(false_term, None).unwrap();
            }
            let result = session.check(&[], CheckLimits::default()).unwrap();
            assert_eq!(result, expected);
        }
    }
}

fn assert_pigeonhole(session: &mut Session) {
    let bool_sort = session.bool_sort();
    let mut vars = Vec::new();
    for i in 0..=support::PIGEON_HOLES {
        let mut row = Vec::new();
        for j in 0..support::PIGEON_HOLES {
            let declaration = session
                .declare(support::pigeon(i, j), &[], bool_sort)
                .unwrap();
            row.push(session.apply(declaration, &[]).unwrap());
        }
        vars.push(row);
    }
    for row in &vars {
        let some_hole = native_term(session, Operator::Or, row);
        session.assert(some_hole, None).unwrap();
    }
    for hole in 0..support::PIGEON_HOLES {
        let column: Vec<Term> = vars.iter().map(|row| row[hole]).collect();
        for (i, &first) in column.iter().enumerate() {
            for &second in &column[i + 1..] {
                let first = native_term(session, Operator::Not, &[first]);
                let second = native_term(session, Operator::Not, &[second]);
                let apart = native_term(session, Operator::Or, &[first, second]);
                session.assert(apart, None).unwrap();
            }
        }
    }
}

#[test]
fn positive_timeout_returns_unknown_then_zero_restores_unlimited_checks() {
    let script = format!(
        "(set-option :timeout 1)(push 1){}(check-sat)(get-info :reason-unknown)(pop 1)\
         (set-option :timeout 0)(get-option :timeout)(check-sat)",
        support::pigeonhole_script()
    );
    for (args, config) in proof_choices() {
        let output = transcript(&script, args);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            output.stdout,
            b"unknown\n(:reason-unknown timeout)\n0\nsat\n"
        );

        let mut session = Session::try_with_config(config).unwrap();
        session.push(1).unwrap();
        assert_pigeonhole(&mut session);
        assert_eq!(
            session
                .check(
                    &[],
                    CheckLimits {
                        timeout: Some(Duration::from_millis(1)),
                        cancellation: None
                    }
                )
                .unwrap(),
            CheckStatus::Unknown(UnknownReason::Stopped(
                axiom_smt::check_control::StopReason::TimedOut
            )),
        );
        session.pop(1).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
}

fn native_term(session: &mut Session, operator: Operator, arguments: &[Term]) -> Term {
    session.construct(operator, arguments).unwrap()
}

struct Symbols {
    a: Declaration,
    b: Declaration,
    f: Declaration,
    p: Declaration,
    q: Declaration,
    r: Declaration,
}

enum Expr {
    True,
    False,
    A,
    B,
    App(&'static str, Vec<Expr>),
    Op(Operator, Vec<Expr>),
}

fn app(name: &'static str, arguments: Vec<Expr>) -> Expr {
    Expr::App(name, arguments)
}

fn op(operator: Operator, arguments: Vec<Expr>) -> Expr {
    Expr::Op(operator, arguments)
}

fn build(session: &mut Session, symbols: &Symbols, expr: &Expr) -> Term {
    match expr {
        Expr::True => session.bool_const(true).unwrap(),
        Expr::False => session.bool_const(false).unwrap(),
        Expr::A => session.apply(symbols.a, &[]).unwrap(),
        Expr::B => session.apply(symbols.b, &[]).unwrap(),
        Expr::App(name, arguments) => {
            let declaration = match *name {
                "f" => symbols.f,
                "p" => symbols.p,
                "q" => symbols.q,
                "r" => symbols.r,
                _ => panic!("unexpected function {name}"),
            };
            let terms = arguments
                .iter()
                .map(|argument| build(session, symbols, argument))
                .collect::<Vec<_>>();
            session.apply(declaration, &terms).unwrap()
        }
        Expr::Op(operator, arguments) => {
            let terms = arguments
                .iter()
                .map(|argument| build(session, symbols, argument))
                .collect::<Vec<_>>();
            native_term(session, *operator, &terms)
        }
    }
}

fn native_context(config: axiom_smt::query::SessionConfig) -> (Session, Symbols) {
    let mut session = Session::try_with_config(config).unwrap();
    let u = session.declare_sort("U").unwrap();
    let boolean = session.bool_sort();
    let symbols = Symbols {
        a: session.declare("a", &[], u).unwrap(),
        b: session.declare("b", &[], u).unwrap(),
        f: session.declare("f", &[u], u).unwrap(),
        p: session.declare("p", &[u], boolean).unwrap(),
        q: session.declare("q", &[boolean], boolean).unwrap(),
        r: session.declare("r", &[u, boolean], boolean).unwrap(),
    };
    for (expr, name) in [
        (
            op(Operator::Distinct, vec![Expr::A, Expr::B]),
            Some("goal mark"),
        ),
        (
            op(Operator::Equal, vec![app("f", vec![Expr::A]), Expr::B]),
            None,
        ),
        (app("p", vec![Expr::A]), None),
        (app("q", vec![Expr::True]), None),
        (op(Operator::Not, vec![app("q", vec![Expr::False])]), None),
        (app("r", vec![Expr::A, Expr::True]), None),
        (
            op(Operator::Not, vec![app("r", vec![Expr::B, Expr::False])]),
            None,
        ),
    ] {
        let term = build(&mut session, &symbols, &expr);
        session.assert(term, name.map(str::to_owned)).unwrap();
    }
    (session, symbols)
}

fn normalize_abstract(value: &str) -> String {
    let Some(start) = value.find("@m") else {
        return value.to_owned();
    };
    let Some(first) = value[start..].find('_').map(|offset| start + offset) else {
        return value.to_owned();
    };
    let Some(second) = value[first + 1..]
        .find('_')
        .map(|offset| first + 1 + offset)
    else {
        return value.to_owned();
    };
    if !value[start + 2..first]
        .chars()
        .all(|ch| ch.is_ascii_digit())
        || !value[first + 1..second]
            .chars()
            .all(|ch| ch.is_ascii_digit())
    {
        return value.to_owned();
    }
    format!("{}@m{}", &value[..start], &value[second..])
}

#[test]
fn operator_and_definition_values_match_typed_rust() {
    use Expr::{False, True, A, B};
    use Operator::{And, Distinct, Equal, Implies, Ite, Not, Or, Xor};

    let cases = vec![
        ("true", True),
        ("false", False),
        ("a", A),
        ("b", B),
        ("(f a)", app("f", vec![A])),
        ("(p a)", app("p", vec![A])),
        ("(q true)", app("q", vec![True])),
        ("(q false)", app("q", vec![False])),
        ("(r a true)", app("r", vec![A, True])),
        ("(r b false)", app("r", vec![B, False])),
        ("(q (p a))", app("q", vec![app("p", vec![A])])),
        ("(not (p a))", op(Not, vec![app("p", vec![A])])),
        (
            "(and (p a) (q true))",
            op(And, vec![app("p", vec![A]), app("q", vec![True])]),
        ),
        (
            "(and true (p a) (q true))",
            op(And, vec![True, app("p", vec![A]), app("q", vec![True])]),
        ),
        (
            "(or false (q false))",
            op(Or, vec![False, app("q", vec![False])]),
        ),
        (
            "(or false false (p a))",
            op(Or, vec![False, False, app("p", vec![A])]),
        ),
        (
            "(=> (p a) (q true))",
            op(Implies, vec![app("p", vec![A]), app("q", vec![True])]),
        ),
        (
            "(=> (p a) (q true) true)",
            op(
                Implies,
                vec![
                    app("p", vec![A]),
                    op(Implies, vec![app("q", vec![True]), True]),
                ],
            ),
        ),
        (
            "(xor (p a) (q false))",
            op(Xor, vec![app("p", vec![A]), app("q", vec![False])]),
        ),
        (
            "(xor (p a) (q true) (q false))",
            op(
                Xor,
                vec![
                    op(Xor, vec![app("p", vec![A]), app("q", vec![True])]),
                    app("q", vec![False]),
                ],
            ),
        ),
        ("(ite (p a) a b)", op(Ite, vec![app("p", vec![A]), A, B])),
        (
            "(ite (p a) true false)",
            op(Ite, vec![app("p", vec![A]), True, False]),
        ),
        ("(= a b)", op(Equal, vec![A, B])),
        (
            "(= a b (f a))",
            op(
                And,
                vec![op(Equal, vec![A, B]), op(Equal, vec![B, app("f", vec![A])])],
            ),
        ),
        ("(= (p a) true)", op(Equal, vec![app("p", vec![A]), True])),
        ("(distinct a b)", op(Distinct, vec![A, B])),
        (
            "(distinct a b (f b))",
            op(Distinct, vec![A, B, app("f", vec![B])]),
        ),
        (
            "(distinct true false (p a))",
            op(Distinct, vec![True, False, app("p", vec![A])]),
        ),
        (
            "(let ((x (f a)) (y b)) (= x y))",
            op(Equal, vec![app("f", vec![A]), B]),
        ),
        ("(same b)", op(Equal, vec![B, A])),
        ("fixed", app("f", vec![A])),
        (
            "flag",
            op(And, vec![app("p", vec![A]), app("q", vec![True])]),
        ),
    ];
    let mut script = String::from("(set-option :produce-models true)(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun p (U) Bool)(declare-fun q (Bool) Bool)(declare-fun r (U Bool) Bool)(define-fun same ((x U)) Bool (= x a))(define-fun fixed () U (f a))(define-fun flag () Bool (and (p a) (q true)))(assert (! (distinct a b) :named |goal mark|))(assert (= (f a) b))(assert (p a))(assert (q true))(assert (not (q false)))(assert (r a true))(assert (not (r b false)))(check-sat)");
    for (text, _) in &cases {
        script.push_str(&format!("(get-value ({text}))"));
    }
    for (args, config) in proof_choices() {
        let output = transcript(&script, args);
        assert!(output.status.success(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let mut lines = stdout.lines();
        assert_eq!(lines.next(), Some("sat"));

        let (mut session, symbols) = native_context(config);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let handle = session.current_model_handle().unwrap();
        for (text, expr) in &cases {
            let line = lines
                .next()
                .unwrap_or_else(|| panic!("missing value for {text}"));
            let prefix = format!("(({text} ");
            let textual_value = line
                .strip_prefix(&prefix)
                .unwrap_or_else(|| panic!("{text}: {line}"));
            let textual_value = textual_value.strip_suffix("))").unwrap();
            let term = build(&mut session, &symbols, expr);
            let native_value = session.get_value(handle, term).unwrap();
            let native_value = session.serialize_value(handle, native_value).unwrap();
            assert_eq!(
                normalize_abstract(textual_value),
                normalize_abstract(&native_value),
                "{text}"
            );
        }
        assert_eq!(lines.next(), None);
    }
}

#[derive(Clone, Copy)]
enum ExpandedAssumption {
    Compound(bool),
    Constant(bool),
    P(bool),
}

fn native_assumption(
    session: &mut Session,
    p: Declaration,
    q: Declaration,
    item: ExpandedAssumption,
) -> Term {
    let (term, positive) = match item {
        ExpandedAssumption::Compound(positive) => {
            let p = session.apply(p, &[]).unwrap();
            let q = session.apply(q, &[]).unwrap();
            (native_term(session, Operator::And, &[p, q]), positive)
        }
        ExpandedAssumption::Constant(positive) => (session.bool_const(true).unwrap(), positive),
        ExpandedAssumption::P(positive) => (session.apply(p, &[]).unwrap(), positive),
    };
    if positive {
        term
    } else {
        native_term(session, Operator::Not, &[term])
    }
}

#[test]
fn defined_literal_assumptions_match_native_expansion_in_temporary_scopes() {
    use ExpandedAssumption::{Compound, Constant, P};
    let cases: [(&str, &[ExpandedAssumption], &str); 7] = [
        ("compound", &[Compound(true)], "sat"),
        (
            "compound compound",
            &[Compound(true), Compound(true)],
            "sat",
        ),
        (
            "compound (not compound)",
            &[Compound(true), Compound(false)],
            "unsat",
        ),
        ("(not constant)", &[Constant(false)], "unsat"),
        (
            "constant (not constant)",
            &[Constant(true), Constant(false)],
            "unsat",
        ),
        ("p (not p)", &[P(true), P(false)], "unsat"),
        (
            "compound compound (not compound) (not constant)",
            &[
                Compound(true),
                Compound(true),
                Compound(false),
                Constant(false),
            ],
            "unsat",
        ),
    ];
    for (args, config) in proof_choices() {
        let mut session = Session::try_with_config(config).unwrap();
        let boolean = session.bool_sort();
        let p = session.declare("p", &[], boolean).unwrap();
        let q = session.declare("q", &[], boolean).unwrap();
        for (source, assumptions, expected) in cases {
            let script = format!("(declare-const p Bool)(declare-const q Bool)(define-fun compound () Bool (and p q))(define-fun constant () Bool true)(check-sat-assuming ({source}))");
            let output = transcript(&script, args);
            assert!(output.status.success(), "{source}: {output:?}");
            assert_eq!(
                std::str::from_utf8(&output.stdout).unwrap(),
                format!("{expected}\n"),
                "{source}"
            );

            session.push(1).unwrap();
            for &assumption in assumptions {
                let term = native_assumption(&mut session, p, q, assumption);
                session.assert(term, None).unwrap();
            }
            let actual = session.check(&[], CheckLimits::default()).unwrap();
            assert_eq!(
                actual,
                if expected == "sat" {
                    CheckStatus::Sat
                } else {
                    CheckStatus::Unsat
                },
                "{source}"
            );
            session.pop(1).unwrap();
        }
    }
}

#[test]
fn invalid_assumption_and_retired_names_recover_without_status_guessing() {
    let script = "(declare-const p Bool)(declare-const q Bool)(check-sat-assuming ((and p q)))(check-sat)(push 1)(declare-const |scoped name| Bool)(check-sat-assuming (|scoped name|))(pop 1)(check-sat-assuming (|scoped name|))(declare-const |scoped name| Bool)(check-sat-assuming ((not |scoped name|)))";
    let output = transcript(script, &[]);
    assert!(!output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let lines = std::str::from_utf8(&output.stdout)
        .unwrap()
        .lines()
        .collect::<Vec<_>>();
    assert_eq!(lines.len(), 5, "{lines:?}");
    assert!(
        lines[0].contains("Session(InvalidTextualAssumption)"),
        "{lines:?}"
    );
    assert_eq!(lines[1], "sat");
    assert_eq!(lines[2], "sat");
    assert!(lines[3].contains("UnknownSymbol"), "{lines:?}");
    assert_eq!(lines[4], "sat");
}

#[test]
fn scoped_mutations_and_resets_match_native_model_lifecycle() {
    let script = "(set-option :produce-models true)(declare-const p Bool)(assert p)(check-sat)(get-value (p))(get-value ((not p)))(push 1)(get-model)(declare-const q Bool)(assert (not q))(check-sat)(get-value (q))(pop 1)(get-value (p))(check-sat)(get-value (p))(reset-assertions)(get-option :produce-models)(check-sat)(get-value (p))(reset)(get-option :produce-models)(check-sat)";
    for (args, config) in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        let lines = std::str::from_utf8(&output.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>();
        assert_eq!(lines.len(), 14, "{lines:?}");
        assert_eq!(lines[0], "sat");
        assert_eq!(lines[1], "((p true))");
        assert_eq!(lines[2], "(((not p) false))");
        assert_eq!(lines[3], "(error \"no current sat model\")");
        assert_eq!(lines[4], "sat");
        assert_eq!(lines[5], "((q false))");
        assert_eq!(lines[6], "(error \"no current sat model\")");
        assert_eq!(lines[7], "sat");
        assert_eq!(lines[8], "((p true))");
        assert_eq!(lines[9], "true");
        assert_eq!(lines[10], "sat");
        assert!(lines[11].contains("UnknownSymbol"), "{lines:?}");
        assert_eq!(lines[12], "false");
        assert_eq!(lines[13], "sat");

        let mut session = Session::try_with_config(config).unwrap();
        let p = session.declare("p", &[], session.bool_sort()).unwrap();
        let p_term = session.apply(p, &[]).unwrap();
        session.assert(p_term, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let initial = session.current_model_handle().unwrap();
        let value = session.get_value(initial, p_term).unwrap();
        assert_eq!(session.serialize_value(initial, value).unwrap(), "true");
        let not_p = native_term(&mut session, Operator::Not, &[p_term]);
        let value = session.get_value(initial, not_p).unwrap();
        assert_eq!(session.serialize_value(initial, value).unwrap(), "false");
        assert_eq!(session.current_model_handle(), Some(initial));

        session.push(1).unwrap();
        assert_eq!(session.current_model_handle(), None);
        assert_eq!(
            session.get_value(initial, p_term),
            Err(ModelAccessError::StaleModel)
        );
        let q = session.declare("q", &[], session.bool_sort()).unwrap();
        let q_term = session.apply(q, &[]).unwrap();
        let not_q = native_term(&mut session, Operator::Not, &[q_term]);
        session.assert(not_q, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let scoped = session.current_model_handle().unwrap();
        let value = session.get_value(scoped, q_term).unwrap();
        assert_eq!(session.serialize_value(scoped, value).unwrap(), "false");

        session.pop(1).unwrap();
        assert_eq!(session.current_model_handle(), None);
        assert!(matches!(
            session.lookup_declaration("q"),
            Err(SessionError::UnknownDeclaration(_))
        ));
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let restored = session.current_model_handle().unwrap();
        let value = session.get_value(restored, p_term).unwrap();
        assert_eq!(session.serialize_value(restored, value).unwrap(), "true");

        session.reset_assertions().unwrap();
        assert_eq!(session.current_model_handle(), None);
        assert!(matches!(
            session.lookup_declaration("p"),
            Err(SessionError::UnknownDeclaration(_))
        ));
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        session.reset_with_config(config).unwrap();
        assert_eq!(session.config(), config);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
}

#[test]
fn total_model_output_matches_native_current_model() {
    let script =
        "(set-option :produce-models true)(declare-const p Bool)(assert p)(check-sat)(get-model)";
    for (args, config) in proof_choices() {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let model = stdout.strip_prefix("sat\n").expect("one sat check");

        let mut session = Session::try_with_config(config).unwrap();
        let p = session.declare("p", &[], session.bool_sort()).unwrap();
        let p_term = session.apply(p, &[]).unwrap();
        session.assert(p_term, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        let native = session
            .serialize_model(session.current_model_handle().unwrap())
            .unwrap();
        assert_eq!(model, format!("{native}\n"));
    }
}

#[cfg(not(feature = "proofs"))]
#[test]
fn proof_startup_is_rejected_without_feature() {
    let output = transcript("", &["--proofs", "--competition"]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_proof_choice_survives_reset_without_exporting_proofs() {
    let script = "(assert false)(check-sat)(get-proof)(reset)(declare-const p Bool)(assert (and p (not p)))(check-sat)(get-proof)";
    for args in [Vec::new(), vec!["--proofs"]] {
        let output = transcript(script, &args);
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"unsat\nunsupported\nunsat\nunsupported\n");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn rejected_check_preserves_statistics_and_next_check_replaces_status() {
    let script = "(set-option :produce-models true)(declare-const p Bool)(assert p)        (check-sat)(get-info :all-statistics)(check-sat-assuming (true))        (get-info :all-statistics)(get-value (p))(check-sat-assuming ((not p)))        (get-info :all-statistics)(get-value (p))(check-sat)";
    for (args, _) in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        let stdout = std::str::from_utf8(&output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 9, "{stdout}");
        assert_eq!(lines[0], "sat");
        assert!(lines[1].starts_with("(:time "), "{stdout}");
        assert!(lines[2].starts_with("(error "), "{stdout}");
        assert_eq!(lines[3], lines[1]);
        assert_eq!(lines[4], "((p true))");
        assert_eq!(lines[5], "unsat");
        assert!(lines[6].starts_with("(:time "), "{stdout}");
        assert!(lines[7].starts_with("(error "), "{stdout}");
        assert_eq!(lines[8], "sat");
    }
}

#[test]
fn cli_zero_arity_sort_aliases_support_scoped_definitions_and_assertions() {
    let script = "(set-option :global-declarations false)\
        (set-option :print-success true)(set-logic QF_UF)\
        (declare-sort U 0)(define-sort A () U)(define-sort B () A)\
        (define-sort Flag () Bool)(declare-fun a () B)\
        (define-fun id ((x A)) B x)(define-fun truth () Flag true)\
        (assert (= (id a) a))(check-sat)(push 1)\
        (define-sort Local () B)(declare-fun b () Local)\
        (assert (not (= (id b) b)))(check-sat)(pop 1)\
        (define-sort Local () Bool)(assert truth)(check-sat)(exit)";
    for (args, _) in proof_choices() {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let lines = std::str::from_utf8(&output.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>();
        assert_eq!(lines.iter().filter(|&&line| line == "success").count(), 18);
        assert_eq!(
            lines
                .iter()
                .filter(|&&line| line != "success")
                .copied()
                .collect::<Vec<_>>(),
            ["sat", "unsat", "sat"]
        );
    }
    let output = transcript(script, &["--competition"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
}

#[test]
fn cli_rejected_sort_alias_preserves_model_and_competition_stops() {
    let script = "(set-option :produce-models true)(declare-sort U 0)\
        (define-sort A () U)(declare-const a A)(check-sat)\
        (define-sort Fresh (T) T)(get-value (a))(check-sat)";
    for (args, _) in proof_choices() {
        let output = transcript(script, args);
        assert!(!output.status.success(), "{output:?}");
        let text = std::str::from_utf8(&output.stdout).unwrap();
        let lines = text.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 4, "{text}");
        assert_eq!(lines[0], "sat");
        assert!(lines[1].starts_with("(error "), "{text}");
        assert!(lines[2].starts_with("((a (as @m"), "{text}");
        assert!(lines[2].ends_with("|U|)))"), "{text}");
        assert_eq!(lines[3], "sat");
    }
    let output = transcript(script, &["--competition"]);
    assert!(!output.status.success());
    assert_eq!(output.stdout, b"sat\n(error \"command failed\")\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn unused_metadata_attributes_succeed_in_every_routed_family() {
    for logic in [
        "QF_UF", "QF_BV", "QF_DT", "QF_S", "QF_LRA", "QF_LIA", "QF_NRA", "QF_NIA",
    ] {
        let (sort, value) = match logic {
            "QF_LRA" | "QF_NRA" => ("Real", "0.0"),
            "QF_LIA" | "QF_NIA" => ("Int", "0"),
            _ => ("Bool", "true"),
        };
        let script = format!(
            r#"(set-option :print-success true)(set-logic {logic})
               (set-info :author "fixture")(set-info :difficulty 1)
               (set-info :custom (nested (value 1)))(set-info :custom)
               (set-info :status unsat)(declare-const x {sort})
               (assert (= x {value}))(check-sat)(exit)"#
        );
        let actual = transcript(&script, &[]);
        assert!(actual.status.success(), "{logic}: {actual:?}");
        assert!(actual.stderr.is_empty(), "{logic}: {actual:?}");
        assert_eq!(actual.stdout, b"success\nsuccess\nsuccess\nsuccess\nsuccess\nsuccess\nsuccess\nsuccess\nsuccess\nsat\nsuccess\n", "{logic}");
    }
}

#[test]
fn used_metadata_attributes_keep_their_validation() {
    for metadata in [
        "(set-info)",
        "(set-info source 1)",
        "(set-info :custom 1 2)",
        "(set-info :status)",
        "(set-info :status yes)",
        "(set-info :source)",
        "(set-info :source ())",
        "(set-info :smt-lib-version version)",
    ] {
        let actual = transcript(metadata, &[]);
        assert!(!actual.status.success(), "{metadata}: {actual:?}");
        assert!(
            actual.stdout.starts_with(b"(error "),
            "{metadata}: {actual:?}"
        );
        assert!(actual.stderr.is_empty(), "{metadata}: {actual:?}");
    }
}
