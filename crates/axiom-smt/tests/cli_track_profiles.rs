use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::Duration;

#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;
use support::transcript;

const ERROR: &str = "(error \"command failed\")\n";
const SINGLE: &str = "(set-option :print-success false)(set-logic QF_UF)";
const INCREMENTAL: &str = "(set-option :print-success true)(set-logic QF_UF)";
const MODEL: &str =
    "(set-option :print-success false)(set-option :produce-models true)(set-logic QF_UF)";

fn golden(track: &str, input: &str, expected: &str, succeeds: bool) {
    let flag = format!("--competition={track}");
    let result = transcript(input, &[&flag, "--stats"]);
    assert_eq!(result.status.success(), succeeds, "{track}: {result:?}");
    assert!(result.stderr.is_empty(), "{track}: {result:?}");
    assert_eq!(
        String::from_utf8(result.stdout).unwrap(),
        expected,
        "{track}: {input}"
    );
}

#[test]
fn competition_incremental_unsat_growth_preserves_profile_transcript() {
    golden("incremental", &format!("{INCREMENTAL}(push 1)(assert false)(check-sat)(assert true)(check-sat)(pop 1)(check-sat)(exit)"), "success\nsuccess\nsuccess\nsuccess\nunsat\nsuccess\nunsat\nsuccess\nsat\nsuccess\n", true);
    golden("incremental", &format!("{INCREMENTAL}(push 1)(assert false)(check-sat)(assert true)(check-sat)(get-info :all-statistics)(pop 1)(check-sat)(exit)"), &format!("success\nsuccess\nsuccess\nsuccess\nunsat\nsuccess\nunsat\n{ERROR}"), false);
}

#[test]
fn competition_tracks_have_golden_transcripts() {
    for track in ["single-query", "parallel"] {
        golden(
            track,
            &format!("{SINGLE}(assert true)(check-sat)(exit)"),
            "sat\n",
            true,
        );
        golden(
            track,
            &format!("{SINGLE}(assert false)(check-sat)"),
            "unsat\n",
            true,
        );
    }
    golden(
        "incremental",
        &format!("{INCREMENTAL}(declare-fun p () Bool)(check-sat)(push 1)(assert p)(assert (not p))(check-sat)(pop 1)(check-sat)(exit)"),
        "success\nsuccess\nsuccess\nsat\nsuccess\nsuccess\nsuccess\nunsat\nsuccess\nsat\nsuccess\n",
        true,
    );
    golden(
        "model-validation",
        &format!("{MODEL}(check-sat)(get-model)(exit)"),
        "sat\n(\n)\n",
        true,
    );
    golden(
        "single-query",
        &format!("{SINGLE}(declare-sort U 0)(define-sort A () U)(declare-fun p (A) Bool)(define-fun yes ((x A)) Bool (p x))(declare-fun a () A)(assert (yes a))(check-sat)"),
        "sat\n",
        true,
    );
}

#[test]
fn competition_tracks_reject_illegal_commands_before_later_answers() {
    for track in ["single-query", "parallel"] {
        for suffix in ["(check-sat)", "(push 1)", "(get-model)", "(get-unsat-core)"] {
            golden(
                track,
                &format!("{SINGLE}(check-sat){suffix}(check-sat)"),
                &format!("sat\n{ERROR}"),
                false,
            );
        }
    }
    for suffix in [
        "(push 2)",
        "(push 0)",
        "(pop 1)",
        "(pop 2)",
        "(get-model)",
        "(check-sat-assuming ())",
    ] {
        golden(
            "incremental",
            &format!("{INCREMENTAL}{suffix}(check-sat)(exit)"),
            &format!("success\nsuccess\n{ERROR}"),
            false,
        );
    }
    for track in [
        "single-query",
        "parallel",
        "model-validation",
        "incremental",
    ] {
        let (prefix, printed) = match track {
            "model-validation" => (MODEL, ""),
            "incremental" => (INCREMENTAL, "success\nsuccess\n"),
            _ => (SINGLE, ""),
        };
        for bad in [
            "(declare-const p Bool)",
            "(reset)",
            "(reset-assertions)",
            "(assert (! true :named sat))",
            "(assert (and true (! true :named unknown)))",
            "(define-fun p () Bool (! true :named unsat))",
            "(set-option :print-success false)",
            "(set-option :produce-models true)",
            "(get-info :all-statistics)",
            "(assert unknown)",
            "(declare-sort U 1)",
            "(define-sort U (A) A)",
            "(exit)",
        ] {
            golden(
                track,
                &format!("{prefix}{bad}(check-sat)(get-model)(exit)"),
                &format!("{printed}{ERROR}"),
                false,
            );
        }
    }
    for bad in ["(get-unsat-core)", "(get-model)"] {
        golden(
            "model-validation",
            &format!("{MODEL}{bad}(check-sat)(get-model)"),
            ERROR,
            false,
        );
    }
    golden(
        "model-validation",
        &format!("{MODEL}(check-sat)(assert true)(get-model)(check-sat)"),
        &format!("sat\n{ERROR}"),
        false,
    );
    golden(
        "model-validation",
        &format!("{MODEL}(assert false)(check-sat)(get-model)(check-sat)"),
        &format!("unsat\n{ERROR}"),
        false,
    );
    golden(
        "model-validation",
        &format!("{MODEL}(check-sat)(get-model)(get-model)(check-sat)"),
        &format!("sat\n(\n)\n{ERROR}"),
        false,
    );
}

#[test]
fn competition_tracks_reject_wrong_options_and_incomplete_input() {
    for track in ["single-query", "parallel", "model-validation"] {
        for input in ["", "(set-option :print-success true)(set-logic QF_UF)(check-sat)", "(set-option :print-success false)(set-option :print-success false)(set-logic QF_UF)(check-sat)"] {
            golden(track, input, ERROR, false);
        }
    }
    for input in [
        "(set-option :produce-models true)(set-option :print-success false)(set-logic QF_UF)(check-sat)",
        "(set-option :print-success false)(set-option :produce-models false)(set-logic QF_UF)(check-sat)",
        "(set-option :print-success false)(set-option :produce-models true)(set-option :produce-models true)(set-logic QF_UF)(check-sat)",
    ] {
        golden("model-validation", input, ERROR, false);
    }
    golden(
        "incremental",
        &format!("{SINGLE}(check-sat)(exit)"),
        ERROR,
        false,
    );
    golden(
        "incremental",
        &format!("{INCREMENTAL}(set-option :print-success true)(check-sat)(exit)"),
        &format!("success\nsuccess\n{ERROR}"),
        false,
    );
    golden(
        "incremental",
        &format!("{INCREMENTAL}(check-sat)"),
        &format!("success\nsuccess\nsat\n{ERROR}"),
        false,
    );
    golden("single-query", SINGLE, ERROR, false);
    golden(
        "model-validation",
        &format!("{MODEL}(check-sat)"),
        &format!("sat\n{ERROR}"),
        false,
    );
}

#[test]
fn competition_track_argument_errors_are_silent() {
    // In the certify build, the Unsat Core track is a track, not an argument error:
    // `unsat_core_track_argument_selects_the_track_with_its_feature` pins what it does then.
    let unsat_core = (!cfg!(feature = "certify")).then(|| vec!["--competition=unsat-core"]);
    for args in [
        vec!["--competition="],
        vec!["--competition=unknown"],
        vec!["--competition=single-query", "--competition=incremental"],
        vec!["--competition=single-query", "--competition"],
        vec!["--competition", "--competition=single-query"],
        vec!["--invalid", "--competition=single-query"],
        vec!["--competition=single-query", "--capture-cli"],
    ]
    .into_iter()
    .chain(unsat_core)
    {
        let result = transcript("(check-sat)", &args);
        assert!(!result.status.success(), "{args:?}: {result:?}");
        assert!(
            result.stdout.is_empty() && result.stderr.is_empty(),
            "{args:?}: {result:?}"
        );
    }
    let result = transcript("(check-sat)(check-sat)", &["--competition", "--stats"]);
    assert!(result.status.success());
    assert_eq!(result.stdout, b"sat\nsat\n");
    assert!(result.stderr.is_empty());
}

#[cfg(feature = "certify")]
#[test]
fn unsat_core_track_argument_selects_the_track_with_its_feature() {
    // The track's profile reads the script: one without the track's header gets the command error alone.
    let result = transcript("(check-sat)", &["--competition=unsat-core"]);
    assert!(!result.status.success(), "{result:?}");
    assert_eq!(result.stdout, ERROR.as_bytes());
    assert!(result.stderr.is_empty(), "{result:?}");
    // With the header it answers the check and the named core.
    let result = transcript(
        "(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic QF_UF)\
         (declare-fun p () Bool)(assert (! p :named a))(assert (! (not p) :named b))\
         (check-sat)(get-unsat-core)(exit)",
        &["--competition=unsat-core"],
    );
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"unsat\n(a b)\n");
    assert!(result.stderr.is_empty(), "{result:?}");
}

#[test]
fn competition_tracks_reject_post_exit_buffer_and_file_tail() {
    for track in [
        "single-query",
        "parallel",
        "model-validation",
        "incremental",
    ] {
        let (script, expected) = match track {
            "model-validation" => (
                format!("{MODEL}(check-sat)(get-model)(exit)"),
                "sat\n(\n)\n",
            ),
            "incremental" => (
                format!("{INCREMENTAL}(check-sat)(exit)"),
                "success\nsuccess\nsat\nsuccess\n",
            ),
            _ => (format!("{SINGLE}(check-sat)(exit)"), "sat\n"),
        };
        golden(
            track,
            &format!("{script}(check-sat)"),
            &format!("{expected}{ERROR}"),
            false,
        );
        for tail in ["(", "(check-sat", "sat", "\"unfinished", "|unfinished"] {
            golden(
                track,
                &format!("{script}{tail}"),
                &format!("{expected}{ERROR}"),
                false,
            );
        }
        let path = std::env::temp_dir().join(format!(
            "axiom-track-tail-{}-{track}.smt2",
            std::process::id()
        ));
        std::fs::write(&path, format!("{script}{}(check-sat)", " ".repeat(16_384))).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
            .arg(format!("--competition={track}"))
            .arg(&path)
            .output()
            .unwrap();
        std::fs::remove_file(path).unwrap();
        assert!(!result.status.success(), "{result:?}");
        assert!(result.stderr.is_empty(), "{result:?}");
        assert_eq!(result.stdout, format!("{expected}{ERROR}").as_bytes());
    }
}

#[test]
fn incremental_track_flushes_each_response_and_exits_with_stdin_open() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .arg("--competition=incremental")
        .arg("--stats")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let (sender, receiver) = mpsc::channel();
    let read = std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines() {
            sender.send(line.unwrap()).unwrap();
        }
    });
    for (command, response) in [
        ("(set-option :print-success true)", "success"),
        ("(set-logic QF_UF)", "success"),
        ("(check-sat)", "sat"),
        ("(push 1)", "success"),
        ("(assert false)", "success"),
        ("(check-sat)", "unsat"),
        ("(pop 1)", "success"),
        ("(check-sat)", "sat"),
        ("(exit)", "success"),
    ] {
        // One write: the solver may exit on `(exit)` before a separately written newline arrives.
        stdin.write_all(format!("{command}\n").as_bytes()).unwrap();
        stdin.flush().unwrap();
        match receiver.recv_timeout(Duration::from_secs(10)) {
            Ok(actual) => assert_eq!(actual, response),
            Err(error) => {
                child.kill().unwrap();
                panic!("response for {command} was not flushed: {error}");
            }
        }
    }
    assert!(receiver.recv_timeout(Duration::from_secs(10)).is_err());
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success(), "{result:?}");
    assert!(result.stderr.is_empty(), "{result:?}");
    drop(stdin);
    read.join().unwrap();
}
