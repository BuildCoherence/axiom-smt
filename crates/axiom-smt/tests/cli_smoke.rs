use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

use axiom_smt::command::{execute, CommandErrorKind, CommandOutcomeKind, CommandRequest};
use axiom_smt::query::CheckLimits;
use axiom_smt::reader::{ReadOutcome, SExprReader};
use axiom_smt::session::{CheckStatus, Session};

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");
const M07_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/m07-generated-qf-uf-sat.smt2"
);
const BOOLEAN_PROXY_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/qf-uf-boolean-proxy.smt2"
);
const M07_SHA256: &str = "eba35e9095c0936a066d98bd7fbad8c3be65cb9a6184506b066a366141f8b07f";
static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

fn temporary_file(bytes: &[u8]) -> PathBuf {
    let index = NEXT_FILE.fetch_add(1, Ordering::Relaxed);
    let path =
        std::env::temp_dir().join(format!("axiom-smt-cli-{}-{index}.smt2", std::process::id()));
    fs::write(&path, bytes).unwrap();
    path
}

fn file_output(path: &Path) -> Output {
    Command::new(BINARY).arg(path).output().unwrap()
}

fn stdin_output(bytes: &[u8], args: &[&str]) -> Output {
    let mut child = Command::new(BINARY)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(bytes).unwrap();
    child.wait_with_output().unwrap()
}

fn native_results(script: &[u8]) -> Vec<CheckStatus> {
    let mut reader = SExprReader::new("native.smt2");
    reader.feed(script).unwrap();
    reader.finish();
    let mut session = Session::new();
    let mut results = Vec::new();
    loop {
        let form = match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => panic!("finished reader needs input"),
        };
        match execute(&mut session, form, CheckLimits::default())
            .unwrap()
            .kind
        {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                results.push(session.check_prepared(prepared).unwrap());
            }
            CommandOutcomeKind::Request(CommandRequest::Exit) => break,
            _ => {}
        }
    }
    results
}

fn checked_output(output: &Output, status: &str) {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, format!("{status}\n").as_bytes());
    assert!(output.stderr.is_empty(), "{output:?}");
}

fn interactive() -> (Child, Receiver<String>) {
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let stdout = child.stdout.take().unwrap();
    let (sender, receiver) = mpsc::channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            if sender.send(line.unwrap()).is_err() {
                break;
            }
        }
    });
    (child, receiver)
}

#[test]
fn help_and_version_succeed() {
    let help = Command::new(BINARY).arg("--help").output().unwrap();
    assert!(help.status.success());
    let usage = String::from_utf8(help.stdout).unwrap();
    assert!(usage.starts_with(
        "Usage: axiom-smt [--proofs] [--proof-output=PATH] [--competition[=<track>]] [--stats] [FILE]\n"
    ));
    assert!(usage.contains("--proofs requests original proofs"));
    assert!(usage.contains("--stats writes each check's get-info :all-statistics response"));
    assert!(help.stderr.is_empty());

    let version = Command::new(BINARY).arg("--version").output().unwrap();
    assert!(version.status.success());
    assert_eq!(
        String::from_utf8(version.stdout).unwrap(),
        format!("axiom-smt {}\n", env!("CARGO_PKG_VERSION"))
    );
    assert!(version.stderr.is_empty());
}

#[test]
fn file_and_closed_stdin_agree_with_native_sat_unsat_and_assumptions() {
    let cases = [
        (
            b"(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (= (f a) (f b)))(check-sat)(exit)".as_slice(),
            CheckStatus::Sat,
            "sat",
        ),
        (
            b"(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)(exit)".as_slice(),
            CheckStatus::Unsat,
            "unsat",
        ),
        (
            b"(declare-const p Bool)(assert p)(check-sat-assuming ((not p)))(exit)".as_slice(),
            CheckStatus::Unsat,
            "unsat",
        ),
    ];
    for (script, expected, token) in cases {
        assert_eq!(native_results(script), vec![expected]);
        let path = temporary_file(script);
        checked_output(&file_output(&path), token);
        checked_output(&stdin_output(script, &[]), token);
        fs::remove_file(path).unwrap();
    }
}

#[test]
fn a_satisfied_assumption_listed_several_times_is_answered() {
    // Each repeat of an assumption that already holds opens a decision level without assigning
    // a variable, so the conflict under the last assumption sits at a level past the variable
    // count.
    let script = b"(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not q) r))(assert (or (not q) (not r)))(check-sat-assuming (p p p p q))(exit)".as_slice();
    assert_eq!(native_results(script), vec![CheckStatus::Unsat]);
    let path = temporary_file(script);
    checked_output(&file_output(&path), "unsat");
    checked_output(&stdin_output(script, &[]), "unsat");
    fs::remove_file(path).unwrap();
}

#[test]
fn generated_m07_payload_executes_metadata_and_exit_on_both_inputs() {
    let bytes = fs::read(M07_FIXTURE).unwrap();
    let digest = Command::new("sha256sum").arg(M07_FIXTURE).output().unwrap();
    assert!(digest.status.success());
    assert!(String::from_utf8(digest.stdout)
        .unwrap()
        .starts_with(M07_SHA256));
    assert!(
        bytes.starts_with(b"; Generated for this repository with Python random.Random(7001).\n")
    );
    assert!(bytes
        .windows(b"(set-info :status sat)".len())
        .any(|part| part == b"(set-info :status sat)"));
    assert!(bytes.ends_with(b"(check-sat)\n(exit)\n"));
    assert_eq!(native_results(&bytes), vec![CheckStatus::Sat]);
    checked_output(&file_output(Path::new(M07_FIXTURE)), "sat");
    checked_output(&stdin_output(&bytes, &[]), "sat");
}

#[test]
fn boolean_proxy_fixture_returns_validated_model_and_values() {
    let bytes = fs::read(BOOLEAN_PROXY_FIXTURE).unwrap();
    assert_eq!(native_results(&bytes), vec![CheckStatus::Sat]);
    for output in [
        file_output(Path::new(BOOLEAN_PROXY_FIXTURE)),
        stdin_output(&bytes, &[]),
    ] {
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        let lines = stdout.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 2, "{stdout}");
        assert_eq!(lines[0], "sat");
        assert!(lines[1].starts_with("(((and "), "{stdout}");
        assert!(lines[1].ends_with(" true))"), "{stdout}");
    }
}

#[test]
fn z3_reference_split_fixtures_are_unsat_on_cli_and_native() {
    for name in [
        "qf-uf-z3-split-distinct.smt2",
        "qf-uf-z3-split-defined-ite.smt2",
        "qf-uf-z3-split-defined-bool.smt2",
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures")
            .join(name);
        let bytes = fs::read(&path).unwrap();
        assert_eq!(native_results(&bytes), vec![CheckStatus::Unsat], "{name}");
        checked_output(&file_output(&path), "unsat");
        checked_output(&stdin_output(&bytes, &[]), "unsat");
    }
}

#[test]
fn separate_uninterpreted_sorts_keep_disequality_consequences_typed() {
    let prefix = b"(set-logic QF_UF)(declare-sort U 0)(declare-sort V 0)(declare-const u0 U)(declare-const u1 U)(declare-const v0 V)(declare-const v1 V)(assert (distinct u0 u1))(assert (= v0 v1))";
    let sat_script = [prefix.as_slice(), b"(check-sat)(exit)"].concat();
    assert_eq!(native_results(&sat_script), vec![CheckStatus::Sat]);
    checked_output(&stdin_output(&sat_script, &[]), "sat");
    #[cfg(feature = "proofs")]
    checked_output(&stdin_output(&sat_script, &["--proofs"]), "sat");

    let both = [
        prefix.as_slice(),
        b"(check-sat)(assert (= u0 u1))(check-sat)(exit)",
    ]
    .concat();
    assert_eq!(
        native_results(&both),
        vec![CheckStatus::Sat, CheckStatus::Unsat]
    );
    let path = temporary_file(&both);
    for output in [file_output(&path), stdin_output(&both, &[])] {
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"sat\nunsat\n");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn interactive_stream_flushes_before_eof_and_waits_for_split_forms_and_utf8() {
    let (mut child, receiver) = interactive();
    let input = child.stdin.as_mut().unwrap();
    input.write_all(b"(check-").unwrap();
    input.flush().unwrap();
    assert!(receiver.recv_timeout(Duration::from_millis(100)).is_err());
    input.write_all(b"sat)\n").unwrap();
    input.flush().unwrap();
    assert_eq!(
        receiver.recv_timeout(Duration::from_secs(5)).unwrap(),
        "sat"
    );

    input.write_all(b"(set-info :source |\xce").unwrap();
    input.flush().unwrap();
    assert!(receiver.recv_timeout(Duration::from_millis(100)).is_err());
    input.write_all(b"\xbb|)\n(check-sat)\n").unwrap();
    input.flush().unwrap();
    assert_eq!(
        receiver.recv_timeout(Duration::from_secs(5)).unwrap(),
        "sat"
    );
    input.write_all(b"(exit)\n").unwrap();
    assert!(child.wait().unwrap().success());
}

#[test]
fn unfinished_input_at_eof_is_a_located_protocol_error() {
    let output = stdin_output(b"(assert true", &[]);
    assert!(!output.status.success());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stdout.starts_with("(error \"<stdin>:0-1: malformed input: UnterminatedList"),
        "{stdout}"
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn command_failures_recover_without_guessed_or_duplicate_status() {
    let script = b"(set-info :status unsat)(set-logic ABVFPLRA)(assert (+ true true))(assert true false)(check-sat)(push 1)(assert false)(check-sat)(pop 1)(check-sat)(reset)(check-sat)(exit)";
    let output = stdin_output(script, &[]);
    assert!(!output.status.success());
    assert!(output.stderr.is_empty());
    let stdout = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<_> = stdout.lines().collect();
    assert_eq!(lines.len(), 7, "{stdout}");
    assert!(lines[0].contains("UnsupportedLogic"));
    assert!(lines[1].contains("Elaborate"));
    assert!(lines[2].contains("Malformed"));
    assert_eq!(&lines[3..], &["unknown", "unknown", "unknown", "sat"]);

    let mut reader = SExprReader::new("native.smt2");
    reader.feed(b"(assert (+ true true))").unwrap();
    reader.finish();
    let form = match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("unexpected form {other:?}"),
    };
    let error = execute(&mut Session::new(), form, CheckLimits::default()).unwrap_err();
    assert!(matches!(error.kind, CommandErrorKind::Elaborate(_)));
}

#[test]
fn competition_mode_stops_at_the_first_failed_command() {
    let script = b"(declare-const p Bool)(assert (not p))(assert q)(check-sat)(exit)";
    let competition = stdin_output(script, &["--competition"]);
    assert!(!competition.status.success());
    let stdout = String::from_utf8(competition.stdout).unwrap();
    assert!(stdout.starts_with("(error "), "{stdout}");
    assert_eq!(stdout.lines().count(), 1, "{stdout}");

    let interactive = stdin_output(script, &[]);
    assert!(!interactive.status.success());
    let stdout = String::from_utf8(interactive.stdout).unwrap();
    assert!(stdout.ends_with("sat\n"), "{stdout}");
}

#[test]
fn model_error_and_competition_diagnostics_are_separate() {
    let output = stdin_output(b"(check-sat)(get-model)(exit)", &["--competition"]);
    assert!(!output.status.success());
    assert_eq!(output.stdout, b"sat\n(error \"command failed\")\n");
    assert!(output.stderr.is_empty());

    let missing = Command::new(BINARY)
        .args(["--competition", "/no/such/axiom-smt-benchmark.smt2"])
        .output()
        .unwrap();
    assert!(!missing.status.success());
    assert!(missing.stdout.is_empty());
    assert!(missing.stderr.is_empty());

    let bad_args = Command::new(BINARY)
        .args(["--bogus", "--competition"])
        .output()
        .unwrap();
    assert!(!bad_args.status.success());
    assert!(bad_args.stdout.is_empty());
    assert!(bad_args.stderr.is_empty());
}

#[cfg(not(feature = "proofs"))]
#[test]
fn unavailable_proof_mode_is_rejected_before_input() {
    let output = Command::new(BINARY).arg("--proofs").output().unwrap();
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("ProofsUnavailable"));
}

#[cfg(feature = "proofs")]
#[test]
fn enabled_proof_cli_commits_original_boolean_euf_and_defined_assumptions() {
    let script = b"(declare-const p Bool)(assert (and p (not p)))(check-sat)(reset)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)(reset)(declare-const p Bool)(declare-const q Bool)(define-fun compound () Bool (and p q))(define-fun constant () Bool true)(check-sat-assuming (compound compound (not compound) (not constant)))(check-sat-assuming ((not constant)))(check-sat-assuming (compound))(exit)";
    let output = stdin_output(script, &["--proofs"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"unsat\nunsat\nunsat\nunsat\nsat\n");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn bench_parser_accepts_actual_one_shot_stdout() {
    let output = stdin_output(b"(check-sat)(exit)", &[]);
    checked_output(&output, "sat");
    let path = temporary_file(&output.stdout);
    let runner = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/bench/run.py");
    let python = Command::new("python3")
        .arg("-c")
        .arg("import importlib.util, pathlib, sys\nspec = importlib.util.spec_from_file_location('bench_run', sys.argv[1])\nmodule = importlib.util.module_from_spec(spec)\nspec.loader.exec_module(module)\nargv = ['axiom-smt', 'benchmark.smt2']\nheader = b'axiom-smt benchmark.smt2' + module.OUTPUT_SEPARATOR\nactual = pathlib.Path(sys.argv[2]).read_bytes()\nresult = module.parse_result(b'cputime=1s\\nwalltime=1s\\nmemory=1B\\nreturnvalue=0\\n', 0, header + actual, argv)\nassert result['valid_completed_run'] and result['logical_result'] == 'sat', result")
        .arg(runner)
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert!(python.status.success(), "{python:?}");
}

/// Five pigeons in four holes as Boolean constants: unsatisfiable only after search.
fn pigeonhole_script() -> Vec<u8> {
    let (pigeons, holes) = (5, 4);
    let mut script = String::from("(set-logic QF_UF)");
    for pigeon in 0..pigeons {
        for hole in 0..holes {
            script.push_str(&format!("(declare-const p{pigeon}h{hole} Bool)"));
        }
        let choices: String = (0..holes)
            .map(|hole| format!(" p{pigeon}h{hole}"))
            .collect();
        script.push_str(&format!("(assert (or{choices}))"));
    }
    for hole in 0..holes {
        for first in 0..pigeons {
            for second in first + 1..pigeons {
                script.push_str(&format!(
                    "(assert (not (and p{first}h{hole} p{second}h{hole})))"
                ));
            }
        }
    }
    script.push_str("(check-sat)(exit)");
    script.into_bytes()
}

fn traced_output(input: &Path, trace: &Path, conflicts: Option<u64>) -> (Output, Vec<String>) {
    let mut command = Command::new(BINARY);
    command.arg(format!("--search-trace={}", trace.display()));
    if let Some(conflicts) = conflicts {
        command.arg(format!("--search-trace-conflicts={conflicts}"));
    }
    let output = command.arg(input).output().unwrap();
    let rows = fs::read_to_string(trace)
        .unwrap()
        .lines()
        .map(str::to_string)
        .collect();
    fs::remove_file(trace).unwrap();
    (output, rows)
}

#[test]
fn search_trace_leaves_the_transcript_unchanged_and_repeats() {
    let input = temporary_file(&pigeonhole_script());
    let plain = file_output(&input);
    checked_output(&plain, "unsat");
    let trace = temporary_file(b"");
    let (first, rows) = traced_output(&input, &trace, None);
    assert_eq!(
        (&first.status, &first.stdout, &first.stderr),
        (&plain.status, &plain.stdout, &plain.stderr)
    );
    assert_eq!(rows[0], "axiom-smt-search-trace\t1");
    let end: Vec<&str> = rows.last().unwrap().split('\t').collect();
    assert_eq!(end[..2], ["end", "exit"]);
    assert!(end[3].parse::<u64>().unwrap() > 1, "{rows:?}");
    let (second, repeated) = traced_output(&input, &trace, None);
    assert_eq!(second.stdout, plain.stdout);
    assert_eq!(repeated, rows);

    let counters = |output: &Output| -> Vec<String> {
        String::from_utf8_lossy(&output.stderr)
            .trim_matches(|ch| ch == '(' || ch == ')' || ch == '\n')
            .split(" :")
            .filter(|entry| !entry.contains("time "))
            .map(str::to_string)
            .collect()
    };
    let statistics = Command::new(BINARY)
        .arg("--stats")
        .arg(&input)
        .output()
        .unwrap();
    let traced_statistics = Command::new(BINARY)
        .args(["--stats", &format!("--search-trace={}", trace.display())])
        .arg(&input)
        .output()
        .unwrap();
    fs::remove_file(&trace).unwrap();
    assert_eq!(traced_statistics.stdout, plain.stdout);
    let counted = counters(&statistics);
    assert_eq!(counters(&traced_statistics), counted);
    for (column, name) in [(2, "decisions"), (3, "conflicts"), (5, "restarts")] {
        assert!(
            counted.contains(&format!("{name} {}", end[column])),
            "{name}: {counted:?} {rows:?}"
        );
    }

    let (budgeted, prefix) = traced_output(&input, &trace, Some(1));
    assert_eq!(budgeted.stdout, plain.stdout);
    assert_eq!(prefix[1], rows[1]);
    let end: Vec<&str> = prefix.last().unwrap().split('\t').collect();
    assert_eq!((end[1], end[3]), ("budget", "1"));
    assert_eq!(prefix.len(), 3);
    fs::remove_file(input).unwrap();
}

#[test]
fn search_trace_options_are_refused_before_input() {
    let missing = std::env::temp_dir()
        .join(format!("axiom-smt-cli-missing-{}", std::process::id()))
        .join("trace.tsv");
    let unwritable = format!("--search-trace={}", missing.display());
    let scratch = format!(
        "--search-trace={}",
        std::env::temp_dir()
            .join(format!("axiom-smt-cli-refused-{}.tsv", std::process::id()))
            .display()
    );
    let scratch = scratch.as_str();
    for (args, message) in [
        (
            &["--search-trace-conflicts=1"][..],
            "--search-trace-conflicts requires --search-trace",
        ),
        (
            &["--search-trace="],
            "expected one nonempty --search-trace path",
        ),
        (
            &[scratch, "--search-trace=b"],
            "expected one nonempty --search-trace path",
        ),
        (
            &[scratch, "--search-trace-conflicts=0"],
            "expected a positive search trace conflict count",
        ),
        (
            &[
                scratch,
                "--search-trace-conflicts=1",
                "--search-trace-conflicts=2",
            ],
            "expected one search trace conflict count",
        ),
        (
            &["--capture-cli", scratch],
            "--search-trace requires solving",
        ),
        (&[unwritable.as_str()], "cannot create search trace"),
    ] {
        let output = Command::new(BINARY)
            .args(args)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert!(!output.status.success(), "{args:?}");
        assert!(output.stdout.is_empty(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(message),
            "{args:?}: {output:?}"
        );
    }
}
