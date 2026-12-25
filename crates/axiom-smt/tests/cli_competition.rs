use std::io::Write;
use std::process::{Command, Stdio};

#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;
use support::transcript;

#[test]
fn competition_stats_is_silent_and_explicit_statistics_remain_available() {
    let script =
        "(declare-const p Bool)(check-sat)(get-info :all-statistics)(assert false)(check-sat)";
    for args in [
        &["--competition", "--stats"][..],
        &["--stats", "--competition"][..],
    ] {
        let output = transcript(script, args);
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        let lines = text.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 3, "{text}");
        assert_eq!(lines[0], "sat");
        assert!(lines[1].starts_with("(:time "), "{text}");
        assert_eq!(lines[2], "unsat");
    }
}

#[test]
fn competition_reachable_errors_have_no_status_tokens_and_stop_answers() {
    let cases = [
        "(",
        "(assert \"unterminated)",
        "(assert |unterminated)",
        "(assert #xZZ)",
        ")",
        "sat",
        "()",
        "(assert true false)",
        "(declare-const 1 Bool)",
        "(declare-const p sat)",
        "(declare-sort U sat)",
        "(declare-sort U 1)",
        "(set-logic sat)",
        "(set-option :timeout sat)",
        "(set-option :produce-models sat)",
        "(set-info :status sat-suffix)",
        "(declare-const sat Bool)(declare-const sat Bool)",
        "(assert unknown)",
        "(assert 1)",
        "(assert (not true false))",
        "(declare-const sat Bool)(assert (sat true))",
        "(assert (let ((sat true)(sat false)) sat))",
        "(define-fun sat () Bool unknown)",
        "(define-fun sat ((unknown Bool)(unknown Bool)) Bool true)",
        "(pop 1)",
        "(assert true)(set-logic QF_UF)",
        "(assert true)(set-option :produce-models true)",
        "(assert true)(set-option :global-declarations false)",
        "(get-info :reason-unknown)",
        "(get-info :all-statistics)",
        "(get-model)",
        "(get-value (true))",
        "(set-option :produce-models true)(get-model)",
        "(set-option :produce-models true)(get-value (true))",
        "(check-sat-assuming (unknown))",
        "(check-sat-assuming ((and true false)))",
        "(set-option :produce-models true)(declare-const p Bool)(get-value ((as @unknown Bool)))",
        "(get-proof)",
        "(get-unsat-core)",
        "(unknown)",
        "(set-option :unknown true)",
        "(get-option :unknown)",
        "(get-info :unknown)",
    ];
    for script in cases {
        let output = transcript(
            &format!("{script}(check-sat)(get-model)"),
            &["--competition", "--stats"],
        );
        assert!(!output.status.success(), "{script}: {output:?}");
        assert!(output.stderr.is_empty(), "{script}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            text == "(error \"command failed\")\n" || text == "unsupported\n",
            "{script}: {text}"
        );
        for token in ["sat", "unsat", "unknown"] {
            assert!(
                !text.to_ascii_lowercase().contains(token),
                "{script}: {text}"
            );
        }
    }
}

#[test]
fn competition_file_error_does_not_echo_token_bearing_source_path() {
    let path = std::env::temp_dir().join(format!(
        "axiom-smt-sat-unsat-unknown-{}.smt2",
        std::process::id()
    ));
    std::fs::write(&path, b"(assert unknown)(check-sat)").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .arg("--competition")
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    assert!(!output.status.success());
    assert!(output.stderr.is_empty());
    assert_eq!(output.stdout, b"(error \"command failed\")\n");
}

#[cfg(not(feature = "test-panic-injection"))]
#[test]
fn default_build_ignores_panic_injection_environment() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .arg("--competition")
        .env("AXIOM_SMT_TEST_PANIC", "elaboration")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"(check-sat)")
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert_eq!(output.stdout, b"sat\n");
    assert!(output.stderr.is_empty());
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn competition_elaboration_panic_terminates_silently_without_status_or_artifact() {
    for args in [&["--competition"][..], &["--competition", "--stats"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
            .args(args)
            .env("AXIOM_SMT_TEST_PANIC", "elaboration")
            .env("RUST_BACKTRACE", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"(assert false)(check-sat)(get-model)(check-sat)")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(!output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn developer_elaboration_panic_keeps_default_diagnostics() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .env("AXIOM_SMT_TEST_PANIC", "elaboration")
        .env("RUST_BACKTRACE", "0")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"(check-sat)")
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(101), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8(output.stderr)
        .unwrap()
        .contains("injected elaboration panic"));
}

#[cfg(all(feature = "test-panic-injection", feature = "proofs"))]
#[test]
fn competition_elaboration_panic_leaves_predeclared_proof_empty() {
    let path = std::env::temp_dir().join(format!(
        "axiom-smt-elaboration-panic-{}.alethe",
        std::process::id()
    ));
    std::fs::write(&path, []).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(["--competition", "--proofs"])
        .arg(format!("--proof-output={}", path.display()))
        .env("AXIOM_SMT_TEST_PANIC", "elaboration")
        .env("RUST_BACKTRACE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"(assert false)(check-sat)(check-sat)")
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    assert!(output.stderr.is_empty());
    assert!(output.stdout.is_empty());
    assert!(std::fs::read(&path).unwrap().is_empty());
    std::fs::remove_file(path).unwrap();
}

#[cfg(feature = "test-panic-injection")]
fn injected_transcript(script: &str, args: &[&str], sites: &str) -> std::process::Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .env("AXIOM_SMT_TEST_PANIC", sites)
        .env("RUST_BACKTRACE", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(feature = "test-panic-injection")]
fn competition_modes() -> Vec<Vec<&'static str>> {
    let mut modes = vec![vec!["--competition"], vec!["--competition", "--stats"]];
    if cfg!(feature = "proofs") {
        modes.push(vec!["--competition", "--proofs", "--stats"]);
    }
    modes
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn competition_panic_injection_matrix_terminates_artifact_requests() {
    let prefix = "(set-option :produce-models true)(set-option :produce-unsat-cores true)\
        (declare-const p Bool)";
    for args in competition_modes() {
        for (site, script, expected) in [
            ("elaboration", "(assert false)(check-sat)", ""),
            (
                "core",
                "(assert (! false :named a))(check-sat)(get-unsat-core)(check-sat)",
                "unsat\n",
            ),
            ("artifact", "(get-proof)(check-sat)", ""),
            ("model", "(check-sat)(get-model)(check-sat)", "sat\n"),
            (
                "value",
                "(check-sat)(get-value (p true))(check-sat)",
                "sat\n",
            ),
            (
                "value-readback",
                "(check-sat)(get-value ((as @m1_7_1_0 Bool)))(check-sat)",
                "sat\n",
            ),
        ] {
            let output = injected_transcript(&format!("{prefix}{script}"), &args, site);
            assert!(!output.status.success(), "{site} {args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{site} {args:?}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{site} {args:?}");
        }
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn competition_check_panic_rebuild_matches_exact_original_fresh_run() {
    let prefix = "(set-option :produce-models true)(declare-sort U 0)\
        (declare-const a U)(declare-const b U)(declare-fun f (U) U)\
        (declare-const p Bool)(define-fun q () Bool (not p))\
        (assert (= (f a) b))(push 1)(assert (! p :named live))\
        (push 1)(assert false)(pop 1)";
    let suffix = "(check-sat-assuming ((not p)))(pop 1)(check-sat)\
        (get-value ((= (f a) b) (or p q)))(push 1)(assert false)(check-sat)\
        (pop 1)(reset-assertions)(check-sat)(get-model)";
    for args in competition_modes() {
        for site in ["check", "check-before-answer"] {
            for check in ["(check-sat)", "(check-sat-assuming (p (not p) p))"] {
                let fresh = transcript(&format!("{prefix}{suffix}"), &args);
                assert!(fresh.status.success(), "{fresh:?}");
                let output = injected_transcript(
                    &format!("{prefix}{check}(get-info :reason-unknown){suffix}"),
                    &args,
                    site,
                );
                assert!(output.status.success(), "{args:?}: {output:?}");
                assert!(output.stderr.is_empty(), "{output:?}");
                let expected = [
                    b"unknown\n(:reason-unknown incomplete)\n".as_slice(),
                    &fresh.stdout,
                ]
                .concat();
                assert_eq!(output.stdout, expected, "{args:?} {check}");
            }
        }
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn competition_check_panic_failed_rebuild_stops_all_later_answers() {
    for args in competition_modes() {
        for site in ["check", "check-before-answer"] {
            let output = injected_transcript(
                "(assert false)(check-sat)(get-info :reason-unknown)(reset)(check-sat)(get-model)",
                &args,
                &format!("{site},rebuild"),
            );
            assert!(!output.status.success(), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
            assert_eq!(output.stdout, b"unknown\n");
        }
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn competition_check_panic_unknown_exposes_no_model_core_value_or_proof() {
    for args in competition_modes() {
        for site in ["check", "check-before-answer"] {
            for request in [
                "(get-model)",
                "(get-value (true))",
                "(get-unsat-core)",
                "(get-proof)",
            ] {
                let output = injected_transcript(
                    &format!("(set-option :produce-models true)(check-sat){request}(check-sat)"),
                    &args,
                    site,
                );
                assert!(!output.status.success(), "{request}: {output:?}");
                assert!(output.stderr.is_empty(), "{request}: {output:?}");
                let refused = request == "(get-model)"
                    || request == "(get-value (true))"
                    || (cfg!(feature = "certify") && request == "(get-unsat-core)");
                let response = if refused {
                    "unknown\n(error \"command failed\")\n"
                } else {
                    "unknown\nunsupported\n"
                };
                assert_eq!(output.stdout, response.as_bytes(), "{request}");
            }
        }
    }
}

#[cfg(feature = "test-panic-injection")]
#[test]
fn developer_check_panic_keeps_default_diagnostics() {
    for site in ["check", "check-before-answer"] {
        let output = injected_transcript("(assert false)(check-sat)(check-sat)", &[], site);
        assert_eq!(output.status.code(), Some(101), "{site}: {output:?}");
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8(output.stderr)
            .unwrap()
            .contains(&format!("injected {site} panic")));
    }
}

#[cfg(all(feature = "test-panic-injection", feature = "proofs"))]
#[test]
fn competition_proof_export_panic_clears_partial_destination_without_deleting() {
    for site in [
        "proof-export",
        "check",
        "check,rebuild",
        "check-before-answer",
        "check-before-answer,rebuild",
    ] {
        let path = std::env::temp_dir().join(format!(
            "axiom-smt-proof-panic-{}-{site}.alethe",
            std::process::id()
        ));
        std::fs::write(&path, []).unwrap();
        let flag = format!("--proof-output={}", path.display());
        let output = injected_transcript(
            "(assert false)(check-sat)(check-sat)",
            &["--competition", "--proofs", "--stats", &flag],
            site,
        );
        assert!(!output.status.success(), "{site}: {output:?}");
        assert!(output.stderr.is_empty(), "{site}: {output:?}");
        let expected: &[u8] = match site {
            "check" | "check-before-answer" => b"unknown\n(error \"command failed\")\n",
            "check,rebuild" | "check-before-answer,rebuild" => b"unknown\n",
            _ => b"",
        };
        assert_eq!(output.stdout, expected, "{site}");
        assert!(std::fs::metadata(&path).unwrap().is_file());
        assert_eq!(std::fs::metadata(&path).unwrap().len(), 0, "{site}");
        std::fs::remove_file(path).unwrap();
    }
}
