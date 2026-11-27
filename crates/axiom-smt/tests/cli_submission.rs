#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers for other suites."
)]
mod support;

fn bare_track(track: &str) {
    for (assertion, expected) in [("", "sat\n"), ("(assert false)", "unsat\n")] {
        let expected = if track == "unsat-core" && expected == "unsat\n" {
            "unknown\n"
        } else {
            expected
        };
        let flag = format!("--competition={track}");
        let output = support::transcript(
            &format!("(set-logic QF_UF){assertion}(check-sat)"),
            &[&flag],
        );
        assert!(output.status.success(), "{track}: {output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    }
}

#[test]
fn single_query_accepts_bare_status_scripts() {
    bare_track("single-query");
}

#[test]
fn incremental_accepts_bare_status_scripts() {
    bare_track("incremental");
}

#[test]
fn model_validation_accepts_bare_status_scripts() {
    bare_track("model-validation");
}

#[cfg(feature = "certify")]
#[test]
fn unsat_core_accepts_bare_status_scripts() {
    bare_track("unsat-core");
}

#[test]
fn parallel_accepts_bare_status_scripts() {
    bare_track("parallel");
}

#[test]
fn artifact_option_is_optional_for_status_but_required_for_artifact_requests() {
    let mut tracks = vec![("model-validation", "get-model")];
    if cfg!(feature = "certify") {
        tracks.push(("unsat-core", "get-unsat-core"));
    }
    for (track, request) in tracks {
        let flag = format!("--competition={track}");
        let script = "(set-option :print-success false)(set-logic QF_UF)(check-sat)";
        let output = support::transcript(script, &[&flag]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"sat\n");
        let output = support::transcript(&format!("{script}({request})"), &[&flag]);
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"sat\n(error \"command failed\")\n");
    }
}

#[test]
fn arithmetic_trivial_scripts_publish_decisions_and_empty_models() {
    for logic in ["LRA", "QF_LRA", "QF_NRA", "QF_RDL", "QF_UFLRA"] {
        for (assertion, request, expected) in [
            ("", "(get-model)", "sat\n(\n)\n"),
            ("(assert false)", "", "unsat\n"),
        ] {
            let output = support::transcript(
                &format!("(set-option :produce-models true)(set-logic {logic}){assertion}(check-sat){request}"),
                &[],
            );
            assert!(output.status.success(), "{logic}: {output:?}");
            assert_eq!(
                String::from_utf8(output.stdout).unwrap(),
                expected,
                "{logic}"
            );
        }
    }
}

fn competition_flags() -> Vec<&'static str> {
    let mut flags = vec![
        "--competition",
        "--competition=single-query",
        "--competition=incremental",
        "--competition=model-validation",
        "--competition=parallel",
    ];
    if cfg!(feature = "certify") {
        flags.push("--competition=unsat-core");
    }
    flags
}

fn rejects_before_status(script: &str) {
    for flag in competition_flags() {
        let output = support::transcript(script, &[flag]);
        assert!(!output.status.success(), "{flag}: {script}: {output:?}");
        assert!(output.stderr.is_empty(), "{flag}: {output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert_eq!(stdout.lines().count(), 1, "{flag}: {script}: {stdout}");
        assert!(stdout.starts_with("(error "), "{flag}: {script}: {stdout}");
    }
}

#[test]
fn competition_rejects_malformed_logic_before_a_check() {
    rejects_before_status("(set-logic QF_LRA extra)(check-sat)");
}

#[test]
fn competition_rejects_malformed_check_before_a_status() {
    rejects_before_status("(set-logic QF_LRA)(check-sat false)");
}

#[test]
fn competition_rejects_invalid_arithmetic_assertion_before_a_check() {
    rejects_before_status("(set-logic QF_LRA)(assert missing)(check-sat)");
}

#[test]
fn competition_rejects_wrong_arities_across_routed_commands() {
    for command in [
        "(declare-sort S 0 extra)",
        "(declare-const x Real extra)",
        "(declare-fun x () Real extra)",
        "(define-sort S () Real extra)",
        "(define-fun p () Bool true extra)",
        "(declare-datatype T ((t)) extra)",
        "(declare-datatypes ((T 0)) (((t))) extra)",
        "(assert true extra)",
        "(check-sat extra)",
        "(check-sat-assuming () extra)",
        "(push 1 extra)",
        "(pop 0 extra)",
        "(get-model extra)",
        "(get-value (x) extra)",
        "(get-unsat-core extra)",
        "(get-info :reason-unknown extra)",
        "(get-option :produce-models extra)",
        "(get-proof extra)",
        "(get-assertions extra)",
        "(get-assignment extra)",
        "(reset extra)",
        "(reset-assertions extra)",
        "(echo \"unreachable\" extra)",
        "(exit extra)",
    ] {
        rejects_before_status(&format!("(set-logic QF_LRA){command}(check-sat)"));
    }
}

#[test]
fn competition_rejects_invalid_command_argument_shapes() {
    for script in [
        "(set-logic)(check-sat)",
        "(set-logic \"QF_LRA\")(check-sat)",
        "(set-option :print-success false extra)(check-sat)",
        "(set-info :status sat extra)(check-sat)",
        "(set-info status sat)(check-sat)",
        "(set-logic QF_LRA)(push false)(check-sat)",
        "(set-logic QF_LRA)(pop false)(check-sat)",
        "(set-logic QF_LRA)(get-value ())(check-sat)",
        "(set-logic QF_LRA)(get-value false)(check-sat)",
        "(set-logic QF_LRA)(check-sat-assuming false)(check-sat)",
        "(set-logic QF_LRA)(get-info false)(check-sat)",
        "(set-logic QF_LRA)(get-option false)(check-sat)",
        "(set-logic QF_LRA)(unknown-command)(check-sat)",
        "()(check-sat)",
        "true(check-sat)",
        "(\"check-sat\")",
    ] {
        rejects_before_status(script);
    }
}

#[test]
fn competition_arithmetic_rejects_invalid_terms_at_command_time() {
    for logic in ["QF_LRA", "QF_RDL", "QF_LIA", "QF_IDL", "QF_NRA", "QF_NIA"] {
        for assertion in [
            "missing",
            "(= missing 0)",
            "1",
            "(not true false)",
            "(= true 0)",
            "(let ((x missing)) true)",
            "(! true :named)",
        ] {
            rejects_before_status(&format!(
                "(set-logic {logic})(assert {assertion})(check-sat)"
            ));
        }
    }
    let output = support::transcript("(set-logic QF_LRA)(assert missing)", &["--competition"]);
    assert!(!output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.lines().count(), 1, "{stdout}");
    assert!(stdout.starts_with("(error "), "{stdout}");
}

#[test]
fn unsupported_arithmetic_does_not_mask_a_later_invalid_command() {
    for prefix in [
        "(declare-fun x () Real)(assert (> (* x x) 1))",
        "(assert (forall ((x Real)) true))",
        "(define-fun p () Bool (forall ((x Real)) true))",
        "(define-fun p ((x Real)) Real (* x x))",
    ] {
        rejects_before_status(&format!(
            "(set-logic LRA){prefix}(assert missing)(check-sat)"
        ));
    }
}

#[test]
fn competition_arithmetic_validation_distinguishes_total_division_from_unsupported_reasoning() {
    for (logic, prefix) in [
        ("QF_LRA", "(declare-fun x () Real)(assert (> (* x x) 1))"),
        ("QF_RDL", "(declare-fun x () Real)(assert (> (* 2 x) 1))"),
        ("QF_LIA", "(declare-fun x () Int)(assert (> (* x x) 1))"),
        ("QF_NRA", "(assert (= (/ 1 0) 0))"),
        ("LRA", "(assert (forall ((x Real)) true))"),
        (
            "LIA",
            "(define-fun p () Bool (forall ((x Int)) true))(assert p)",
        ),
    ] {
        for flag in competition_flags() {
            let output =
                support::transcript(&format!("(set-logic {logic}){prefix}(check-sat)"), &[flag]);
            assert!(output.status.success(), "{logic}: {flag}: {output:?}");
            let expected: &[u8] = if matches!(logic, "QF_NRA" | "LIA" | "LRA") {
                b"sat\n"
            } else {
                b"unknown\n"
            };
            assert_eq!(output.stdout, expected, "{logic}: {flag}");
            assert!(output.stderr.is_empty(), "{output:?}");
        }
    }
}

#[test]
fn competition_arithmetic_validation_restores_scopes_and_definition_signatures() {
    let output = support::transcript(
        "(set-option :produce-models true)(set-logic QF_LRA)\
         (declare-fun x () Real)(define-fun twice ((y Real)) Real (+ y y))\
         (assert (= x 1))(push 1)(declare-fun p () Bool)(assert p)(pop 1)\
         (declare-fun p () Bool)(assert p)(assert (= (twice x) 2))\
         (check-sat)(get-value (x))",
        &["--competition"],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"sat\n((x 1.0))\n");
    rejects_before_status(
        "(set-logic QF_LRA)(push 1)(declare-fun p () Bool)(pop 1)(assert p)(check-sat)",
    );
    rejects_before_status(
        "(set-logic QF_LRA)(define-fun p () Bool true)(assert (p true))(check-sat)",
    );
}

#[test]
fn competition_checks_invalid_terms_inside_unsupported_arithmetic() {
    for script in [
        "(set-logic QF_LRA)(declare-fun x () Real)(assert (and (> (* x x) 1) missing))(check-sat)",
        "(set-logic QF_LRA)(declare-fun x () Real)(assert (and (> (* x x) 1) (= true 0)))(check-sat)",
        "(set-logic QF_NRA)(assert (and (= (/ 1 0) 0) missing))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real)) (= missing x)))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real)) 1))(check-sat)",
        "(set-logic LIA)(assert (and (exists ((x Int)) true) (= x 1)))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real)) (= x true)))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real) (x Real)) true))(check-sat)",
        "(set-logic LRA)(assert (forall () true))(check-sat)",
        "(set-logic LRA)(assert (forall false true))(check-sat)",
        "(set-logic LRA)(assert (forall (x) true))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real extra)) true))(check-sat)",
        "(set-logic LRA)(assert (forall (((x) Real)) true))(check-sat)",
        "(set-logic LRA)(assert (forall ((1 Real)) true))(check-sat)",
        "(set-logic LRA)(assert (forall ((x MissingSort)) true))(check-sat)",
        "(set-logic LRA)(assert (forall ((x Real)) true extra))(check-sat)",
    ] {
        rejects_before_status(script);
    }
}

#[test]
fn competition_type_checking_preserves_unsupported_quantifier_scopes() {
    for (logic, prefix, expected) in [
        ("LRA", "(declare-fun x () Real)(assert (forall ((x Bool)) (and x (exists ((x Real)) (= x 1)))))", "unsat\n"),
        ("LRA", "(assert (exists ((x Real)) (let ((y x)) (> (* y y) 1))))", "unknown\n"),
        ("LIA", "(define-fun p ((x Int)) Bool (forall ((y Int)) (= (+ x y) (+ y x))))(assert (p 1))", "sat\n"),
    ] {
        for flag in competition_flags() {
            let output = support::transcript(&format!("(set-logic {logic}){prefix}(check-sat)"), &[flag]);
            let expected = if flag == "--competition=unsat-core" && expected == "unsat\n" {
                "unknown\n"
            } else {
                expected
            };
            assert!(output.status.success(), "{logic}: {flag}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{logic}: {flag}");
            assert!(output.stderr.is_empty(), "{output:?}");
        }
    }
}
