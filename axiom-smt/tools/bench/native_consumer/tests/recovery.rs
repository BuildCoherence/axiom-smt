use axiom_native_consumer::compiler::compile;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Fixture {
    directory: PathBuf,
    input: PathBuf,
    trace: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let directory = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("target/recovery-tests")
            .join(format!(
                "{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
        fs::create_dir_all(&directory).unwrap();
        let source = include_bytes!("fixtures/recovery.smt2");
        let capture = include_str!("fixtures/recovery.capture.tsv");
        let typed = compile(source.to_vec(), capture).unwrap();
        assert_eq!(typed.terms[0].operator, "apply:1");
        let input = directory.join("input.smt2");
        let trace = directory.join("input.trace");
        fs::write(&input, source).unwrap();
        fs::write(&trace, typed.render()).unwrap();
        Self {
            directory,
            input,
            trace,
        }
    }

    fn run(&self, mode: &str, arguments: &[&str], fault: Option<(&str, &str)>) -> Output {
        let mut command = Command::new(env!("CARGO_BIN_EXE_axiom-native-consumer"));
        command
            .arg("replay")
            .arg(&self.input)
            .arg(&self.trace)
            .args([mode, "disabled"])
            .args(arguments)
            .env_remove("AXIOM_SMT_TEST_PANIC")
            .env_remove("AXIOM_SMT_TEST_CERTIFICATE");
        if let Some((name, value)) = fault {
            command.env(name, value);
        }
        command.output().unwrap()
    }

    fn internal(&self) -> Output {
        self.run(
            "solve",
            &["0", "--continue-after-error"],
            Some(("AXIOM_SMT_TEST_CERTIFICATE", "sat-model")),
        )
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.directory).unwrap();
    }
}

fn stdout(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

#[test]
fn recovery_options_preserve_successful_replay_output() {
    let fixture = Fixture::new();
    let original = fixture.run("solve", &["0"], None);
    assert_eq!(original.status.code(), Some(0));
    for options in [
        vec!["0", "--continue-after-error"],
        vec!["--competition-checks", "0"],
        vec!["0", "--continue-after-error", "--competition-checks"],
    ] {
        let result = fixture.run("solve", &options, None);
        assert_eq!(result.status.code(), Some(0));
        assert_eq!(result.stdout, original.stdout);
    }
    assert!(stdout(&original).contains("status\t2\tUnsat\n"));
    assert!(stdout(&original).contains("value\t3\t0\t74727565\n"));
}

#[test]
fn prepare_rejects_recovery_options_and_requested_values() {
    let fixture = Fixture::new();
    for arguments in [
        vec!["--continue-after-error"],
        vec!["--competition-checks"],
        vec!["0"],
    ] {
        let result = fixture.run("prepare", &arguments, None);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("preparation cannot evaluate values")
                || String::from_utf8_lossy(&result.stderr)
                    .contains("check recovery options require solve mode")
        );
    }
}

#[test]
fn duplicate_unknown_and_extra_replay_arguments_are_rejected() {
    let fixture = Fixture::new();
    for arguments in [
        vec!["--continue-after-error", "--continue-after-error"],
        vec!["--competition-checks", "--competition-checks"],
        vec!["--unknown"],
        vec!["0", "0"],
        vec!["invalid-term"],
    ] {
        let result = fixture.run("solve", &arguments, None);
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
    }
}

#[test]
fn stopped_check_keeps_reason_with_recovery_options() {
    use axiom_native_consumer::replay::{run_with_options, Mode, ReplayOptions};
    use axiom_smt::query::SessionConfig;
    use axiom_smt::session::{CheckStatus, UnknownReason};

    let source = include_bytes!("fixtures/recovery.smt2");
    let capture = include_str!("fixtures/recovery.capture.tsv");
    let mut trace = compile(source.to_vec(), capture).unwrap();
    let first = trace
        .operations
        .iter_mut()
        .find(|operation| operation.kind == "check-sat")
        .unwrap();
    first.data = first.data.replace(",-:", ",0:");
    for competition_checks in [false, true] {
        let (checks, _) = run_with_options(
            &trace,
            source.len(),
            SessionConfig::default(),
            Mode::Solve,
            &[0],
            ReplayOptions {
                continue_after_error: true,
                competition_checks,
            },
        )
        .unwrap();
        assert!(matches!(
            checks[0].status,
            Some(CheckStatus::Unknown(UnknownReason::Stopped(_)))
        ));
        assert_eq!(checks[0].stop_reason.as_deref(), Some("TimedOut"));
        assert!(checks[0].error.is_none());
        assert!(checks[0].values.is_empty());
        assert_eq!(checks[1].status, Some(CheckStatus::Sat));
        assert_eq!(checks[1].values, [(0, "true".into())]);
    }
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn internal_error_is_recorded_without_status() {
    let result = Fixture::new().internal();
    assert!(stdout(&result)
        .starts_with("axiom-smt-native-replay\t1\nerror\t0\tInternal\tOriginalEvaluation\n"));
    assert!(!stdout(&result).contains("status\t0\t"));
    assert!(!stdout(&result).contains("prepared\t0\t"));
    assert!(stdout(&result).ends_with("end\t4\n"));
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn error_row_has_no_model_value() {
    let result = Fixture::new().internal();
    assert!(stdout(&result).contains("error\t0\tInternal\tOriginalEvaluation\n"));
    assert!(!stdout(&result).contains("value\t0\t"));
    assert!(stdout(&result).contains("value\t1\t0\t74727565\n"));
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn error_row_makes_exit_unsuccessful() {
    let result = Fixture::new().internal();
    assert!(stdout(&result).contains("error\t0\tInternal\tOriginalEvaluation\n"));
    assert_eq!(result.status.code(), Some(1));
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn internal_recovery_uses_same_session() {
    let result = Fixture::new().internal();
    let output = stdout(&result);
    assert!(output.contains("error\t0\tInternal\tOriginalEvaluation\n"));
    assert!(output.contains("prepared\t1\t4\t2\t\t1\t1:0:-\t\t-\tDisabled\n"));
    assert!(output.contains("status\t1\tSat\nvalue\t1\t0\t74727565\n"));
    assert!(output.contains("status\t2\tUnsat\n"));
    assert!(output.contains("status\t3\tSat\nvalue\t3\t0\t74727565\n"));
    assert!(output.ends_with("end\t4\n"));
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn incomplete_unknown_keeps_reason_and_recovers() {
    let fixture = Fixture::new();
    for site in ["check", "check-before-answer"] {
        let result = fixture.run(
            "solve",
            &["0", "--competition-checks"],
            Some(("AXIOM_SMT_TEST_PANIC", site)),
        );
        assert_eq!(result.status.code(), Some(0));
        let output = stdout(&result);
        assert!(output.contains("status\t0\tUnknown(IncompleteReasoning)\n"));
        assert!(!output.contains("stopped\t"));
        assert!(!output.contains("value\t0\t"));
        assert!(output.contains("status\t1\tSat\nvalue\t1\t0\t74727565\n"));
        assert!(output.contains("status\t2\tUnsat\n"));
        assert!(output.contains("status\t3\tSat\n"));
        assert!(output.ends_with("end\t4\n"));
    }
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn ordinary_native_unwind_reaches_host() {
    let result = Fixture::new().run(
        "solve",
        &["--continue-after-error"],
        Some(("AXIOM_SMT_TEST_PANIC", "check")),
    );
    assert_eq!(result.status.code(), Some(101));
    assert!(result.stdout.is_empty());
}

#[test]
#[ignore = "requires certify,axiom-smt/test-panic-injection"]
fn default_check_error_keeps_fail_fast_contract() {
    let result = Fixture::new().run(
        "solve",
        &["0"],
        Some(("AXIOM_SMT_TEST_CERTIFICATE", "sat-model")),
    );
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains(
        "axiom-native-consumer: check and required artifacts: Internal(OriginalEvaluation)"
    ));
}
