//! QF_LRA, QF_RDL, QF_LIA and QF_IDL through the real binary: the script route answers statuses
//! and the model of a SAT status. SAT is printed only after every live original assertion
//! evaluates true on the model, and `get-model` and `get-value` print exactly the values that
//! evaluation judged; UNSAT is the certifier's checked refutation in the certify build and the
//! solver's refutation otherwise. `push` and `pop` scope assertions and declarations; proofs,
//! cores, assumptions and `reset-assertions` are refused by name. A model the exact evaluation
//! refuses is never printed as `sat`.

use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

#[test]
fn mixed_real_relaxation_admits_both_labels_and_track_fixtures() {
    for logic in ["QF_LIRA", "QF_NIRA"] {
        for track in ["single-query", "parallel", "unsat-core"] {
            for (assertion, expected) in [("", "sat"), ("(assert false)", "unsat")] {
                if track == "unsat-core" && (expected == "sat" || !cfg!(feature = "certify")) {
                    continue;
                }
                let core_option = if track == "unsat-core" {
                    "(set-option :produce-unsat-cores true)"
                } else {
                    ""
                };
                let artifact = if track == "unsat-core" && expected == "unsat" {
                    "(get-unsat-core)"
                } else {
                    ""
                };
                let output = transcript(
                    &format!("(set-option :print-success false){core_option}(set-logic {logic}){assertion}(check-sat){artifact}"),
                    &[&format!("--competition={track}")],
                );
                assert!(output.status.success(), "{logic} {track}: {output:?}");
                let wanted = if artifact.is_empty() {
                    vec![expected]
                } else {
                    vec![expected, "()"]
                };
                assert_eq!(lines(&output), wanted, "{logic} {track}: {output:?}");
            }
        }
    }
}

#[test]
fn mixed_real_relaxation_preserves_integer_domains_and_real_witnesses() {
    for logic in ["QF_LIRA", "QF_NIRA"] {
        for (body, expected) in [
            (
                "(declare-const x Int)(assert (= (to_real x) (/ 1.0 2.0)))",
                "unknown",
            ),
            (
                "(declare-const x Real)(assert (> x 0))(assert (< x 1))",
                "sat",
            ),
            ("(declare-const x Int)(assert (= x 2))", "sat"),
            (
                "(declare-const x Real)(assert (> x 1.0))(assert (< x 0.0))",
                "unsat",
            ),
        ] {
            let output = transcript(&format!("(set-logic {logic}){body}(check-sat)"), &[]);
            assert!(output.status.success(), "{logic} {body}: {output:?}");
            assert_eq!(lines(&output), [expected], "{logic} {body}: {output:?}");
        }
        let output = transcript(
            &format!("(set-logic {logic})(declare-const x Int)(assert (> x 0))(assert (< x 1))(check-sat)"),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let statuses = lines(&output);
        assert!(
            statuses == ["unknown"] || statuses == ["unsat"],
            "{logic}: {output:?}"
        );
    }
}

#[test]
fn mixed_real_relaxation_refuses_floor_and_integrality_before_subset_refutation() {
    for logic in ["QF_LIRA", "QF_NIRA"] {
        for body in [
            "(assert (= (to_int 0.5) 0))",
            "(assert (is_int 1.0))",
            "(declare-const x Int)(assert (= (to_int 0.5) x))(assert false)",
            "(assert (is_int 1.0))(assert false)",
            "(declare-const x Int)(assert (= (|to_int| 0.5) x))(assert false)",
            "(declare-const x Int)(assert (|is_int| (to_real x)))(assert false)",
            "(declare-const x Int)(assert (= ((as to_int Int) 0.5) x))(assert false)",
            "(declare-const x Int)(assert ((as is_int Bool) (to_real x)))(assert false)",
            "(declare-const x Int)(assert (= ((as |to_int| Int) 0.5) x))(assert false)",
            "(declare-const x Int)(assert ((as |is_int| Bool) (to_real x)))(assert false)",
        ] {
            let output = transcript(&format!("(set-logic {logic}){body}(check-sat)"), &[]);
            assert_eq!(lines(&output), ["unknown"], "{logic} {body}: {output:?}");
        }
    }
}

#[test]
fn mixed_real_relaxation_keeps_integer_operations_and_products_incomplete() {
    for logic in ["QF_LIRA", "QF_NIRA"] {
        for body in [
            "(declare-const x Int)(assert (= (div x 2) 1))(assert (= x 3))",
            "(declare-const x Int)(assert (= (mod x 2) 1))(assert (= x 3))",
            "(declare-const x Int)(assert (= (abs x) 2))(assert (= x (- 2)))",
        ] {
            let output = transcript(&format!("(set-logic {logic}){body}(check-sat)"), &[]);
            assert_eq!(lines(&output), ["unknown"], "{logic} {body}: {output:?}");
        }
    }
    let output = transcript(
        "(set-logic QF_NIRA)(declare-const x Int)(assert (= (* x x) 2))(check-sat)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let statuses = lines(&output);
    assert!(
        statuses == ["unknown"] || statuses == ["unsat"],
        "{output:?}"
    );
}

#[test]
fn mixed_real_relaxation_models_keep_integer_and_real_sorts() {
    for logic in ["QF_LIRA", "QF_NIRA"] {
        let output = transcript(
            &format!(
                "(set-option :print-success false)(set-option :produce-models true)(set-logic {logic})\
                (declare-fun x () Int)(declare-fun n () Int)(declare-fun r () Real)\
                (assert (= x 2))(assert (= n (- 2)))(assert (= r (/ 1.0 2.0)))\
                ; (is_int 0.5)\n(check-sat)(get-model)"
            ),
            &["--competition=model-validation"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n"), "{logic}: {text}");
        assert!(text.contains("|x| () Int 2)"), "{logic}: {text}");
        assert!(text.contains("|n| () Int (- 2))"), "{logic}: {text}");
        assert!(text.contains("|r| () Real (/ 1.0 2.0))"), "{logic}: {text}");
    }
}

#[test]
fn nonlinear_model_validation_prints_only_original_constants() {
    for (logic, sort) in [("QF_NIA", "Int"), ("QF_NRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-option :print-success false)(set-option :produce-models true)\
                 (set-logic {logic})(declare-fun x () {sort})(declare-fun y () {sort})\
                 (assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))\
                 (check-sat)(get-model)(exit)"
            ),
            &["--competition=model-validation"],
        );
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        assert!(stdout.starts_with("sat\n"), "{stdout}");
        assert!(stdout.contains("|x|"));
        assert!(stdout.contains("|y|"));
        assert!(!stdout.contains("|t"));
    }
}

#[test]
fn nonlinear_sat_requires_exact_originals_and_scopes_the_model() {
    for (logic, sort) in [("QF_NIA", "Int"), ("QF_NRA", "Real")] {
        let script = format!(
            "(set-option :produce-models true)(set-logic {logic})\
             (declare-const x {sort})(declare-const y {sort})(assert (= x 2))\
             (assert (= y 3))(assert (= (* x y) 6))(check-sat)(get-model)\
             (push 1)(assert (= (* x y) 7))(check-sat)(pop 1)(check-sat)"
        );
        let output = transcript(&script, &[]);
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        let statuses: Vec<_> = stdout
            .lines()
            .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
            .collect();
        assert_eq!(statuses, ["sat", "unsat", "sat"], "{stdout}");
        assert!(stdout.contains("|x|"));
        assert!(!stdout.contains("|t"));
    }
}

#[test]
fn quantified_arithmetic_logics_answer_ground_checks_and_scope_quantifiers() {
    for (logic, sort) in [("LIA", "Int"), ("LRA", "Real")] {
        for args in [&[][..], &["--competition"][..]] {
            let output = transcript(
                &format!(
                    "(set-logic {logic})(declare-const x {sort})(assert (= x 1))\
                     (check-sat)(push 1)(assert (> x 2))(check-sat)(pop 1)\
                     (push 1)(assert (forall ((y {sort})) false))(check-sat)\
                     (push 1)(assert false)(check-sat)(pop 1)(check-sat)(pop 1)\
                     (check-sat)(push 1)(assert (exists ((y {sort})) (= y x)))\
                     (check-sat)(pop 1)(check-sat)\
                     (assert false)(push 1)(assert (forall ((y {sort})) true))\
                     (check-sat)(pop 1)(check-sat)"
                ),
                args,
            );
            assert!(output.status.success(), "{logic} {args:?}: {output:?}");
            assert_eq!(
                lines(&output),
                [
                    "sat", "unsat", "unsat", "unsat", "unsat", "sat", "sat", "sat", "unsat",
                    "unsat"
                ],
                "{logic} {args:?}"
            );
        }
    }
}

#[test]
fn quantified_arithmetic_definitions_cannot_publish_a_ground_answer() {
    for (logic, sort) in [("LIA", "Int"), ("LRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-logic {logic})(declare-const x {sort})(assert (= x 1))\
                 (push 1)(define-fun p () Bool (forall ((y {sort})) false))\
                 (assert p)(check-sat)(pop 1)(check-sat)\
                 (push 1)(define-fun p () Bool (exists ((y {sort})) (= y x)))\
                 (assert p)(check-sat)(pop 1)(check-sat)"
            ),
            &["--competition"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(lines(&output), ["unsat", "sat", "sat", "sat"], "{logic}");
    }
}

#[test]
fn nonlinear_quantified_arithmetic_admission_matches_ground_routes() {
    for (logic, admitted) in [
        ("NIA", true),
        ("NRA", true),
        ("NIRA", false),
        ("UFNIA", true),
        ("UFNRA", true),
        ("AUFNIRA", true),
        ("UFDTNIA", true),
    ] {
        let output = transcript(&format!("(set-logic {logic})(check-sat)"), &[]);
        if admitted {
            assert!(output.status.success(), "{logic}: {output:?}");
            assert_eq!(lines(&output), ["sat"], "{logic}: {output:?}");
        } else {
            assert!(!output.status.success(), "{logic}: {output:?}");
            assert!(
                lines(&output)[0].starts_with("(error"),
                "{logic}: {output:?}"
            );
        }
    }
}

#[test]
fn a_live_arithmetic_quantifier_clears_the_ground_model() {
    for (logic, sort) in [("LIA", "Int"), ("LRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-const x {sort})(assert (= x 1))(check-sat)\
                 (push 1)(assert (forall ((y {sort})) false))(check-sat)(get-model)\
                 (pop 1)(check-sat)(get-value (x))"
            ),
            &[],
        );
        let lines = lines(&output);
        assert!(!output.status.success(), "{logic}: {output:?}");
        assert_eq!(&lines[..2], ["sat", "unsat"], "{logic}");
        assert!(lines[2].starts_with("(error"), "{logic}: {lines:?}");
        assert!(
            lines[2].contains("no current sat model"),
            "{logic}: {lines:?}"
        );
        assert_eq!(lines[3], "sat", "{logic}");
        let value = if sort == "Int" { "1" } else { "1.0" };
        assert_eq!(lines[4], format!("((x {value}))"), "{logic}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_live_arithmetic_quantifier_clears_the_checked_ground_core() {
    for (logic, sort) in [("LIA", "Int"), ("LRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-option :produce-unsat-cores true)(set-logic {logic})\
                 (declare-const x {sort})(assert (! (= x 0) :named a))\
                 (assert (! (= x 1) :named b))(check-sat)(get-unsat-core)\
                 (push 1)(assert (exists ((y {sort})) (= y x)))\
                 (check-sat)(get-unsat-core)(pop 1)(check-sat)(get-unsat-core)"
            ),
            &[],
        );
        let lines = lines(&output);
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(
            lines,
            ["unsat", "(a b)", "unsat", "(a b)", "unsat", "(a b)"],
            "{logic}"
        );
    }
}

#[test]
fn products_over_different_compound_factors_are_never_refuted_together() {
    let output = transcript(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (= (* (+ x 1) y) 6))(assert (= (* (+ x 2) y) 8))(check-sat)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(matches!(stdout.trim(), "sat" | "unknown"), "{stdout}");
}

fn transcript(script: &str, args: &[&str]) -> Output {
    transcript_with(script, args, &[])
}

fn transcript_with(script: &str, args: &[&str], environment: &[(&str, &str)]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .envs(environment.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    child.wait_with_output().unwrap()
}

fn lines(output: &Output) -> Vec<String> {
    String::from_utf8(output.stdout.clone())
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}

/// `(logic, declarations, a satisfiable assertion, an unsatisfiable pair)` per logic.
const LOGICS: [(&str, &str, &str, &str); 4] = [
    (
        "QF_LRA",
        "(declare-fun x () Real)(declare-fun y () Real)",
        "(assert (< (+ x (* 2 y)) 1.5))",
        "(assert (> x 2))(assert (< (* 2 x) 3))",
    ),
    (
        "QF_RDL",
        "(declare-fun x () Real)(declare-fun y () Real)",
        "(assert (<= (- x y) 3))",
        "(assert (< (- x y) 1))(assert (> (- x y) 2))",
    ),
    (
        "QF_LIA",
        "(declare-fun x () Int)(declare-fun y () Int)",
        "(assert (= (* 2 x) (+ y 1)))",
        "(assert (= (* 2 x) (* 2 y)))(assert (= x (+ y 1)))",
    ),
    (
        "QF_IDL",
        "(declare-fun x () Int)(declare-fun y () Int)",
        "(assert (<= (- x y) 3))",
        "(assert (< (- x y) 1))(assert (> (- x y) 0))",
    ),
];

/// `n + 1` integers in `[0, n)`, pairwise distinct: UNSAT, and not decided within a millisecond.
fn pigeons(n: usize) -> String {
    let mut script = String::new();
    for i in 0..=n {
        script.push_str(&format!(
            "(declare-fun x{i} () Int)(assert (and (<= 0 x{i}) (< x{i} {n})))"
        ));
    }
    for i in 0..=n {
        for j in i + 1..=n {
            script.push_str(&format!("(assert (distinct x{i} x{j}))"));
        }
    }
    script
}

#[test]
fn every_logic_prints_sat_and_unsat() {
    for (logic, declarations, sat, unsat) in LOGICS {
        for (body, status) in [(sat, "sat"), (unsat, "unsat")] {
            let output = transcript(
                &format!("(set-logic {logic}){declarations}{body}(check-sat)"),
                &[],
            );
            assert!(output.status.success(), "{logic}: {output:?}");
            assert!(output.stderr.is_empty(), "{logic}: {output:?}");
            assert_eq!(lines(&output), [status], "{logic}");
        }
    }
}

#[test]
fn a_later_check_reads_the_script_so_far() {
    let output = transcript(
        "(set-logic QF_LRA)(declare-fun x () Real)(assert (> x 1))(check-sat)(assert (< x 0))(check-sat)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(lines(&output), ["sat", "unsat"]);
}

#[test]
fn unknown_is_printed_with_its_reason() {
    for (label, script, expected) in [
        (
            "a form outside the lane",
            "(set-logic QF_LRA)(declare-fun x () Real)(assert (> (* x x) 1))(check-sat)(get-info :reason-unknown)".to_owned(),
            ["unknown", "(:reason-unknown incomplete)"],
        ),
        (
            "the timeout",
            format!(
                "(set-option :timeout 1)(set-logic QF_LIA){}(check-sat)(get-info :reason-unknown)",
                pigeons(9)
            ),
            ["unknown", "(:reason-unknown timeout)"],
        ),
    ] {
        let output = transcript(&script, &[]);
        assert!(output.status.success(), "{label}: {output:?}");
        assert_eq!(lines(&output), expected, "{label}");
    }
}

#[test]
fn competition_prints_the_status_alone() {
    for (logic, declarations, sat, unsat) in LOGICS {
        for (body, status) in [(sat, "sat"), (unsat, "unsat")] {
            let script = format!(
                "(set-option :print-success false)(set-info :status {status})(set-logic {logic}){declarations}{body}(check-sat)(exit)"
            );
            let output = transcript(&script, &["--competition"]);
            assert!(output.status.success(), "{logic}: {output:?}");
            assert_eq!(output.stdout, format!("{status}\n").as_bytes(), "{logic}");
        }
    }
}

#[test]
fn status_only_commands_are_refused_by_name_and_a_later_check_answers() {
    for command in [
        "(get-assignment)",
        "(get-proof)",
        "(get-unsat-core)",
        "(check-sat-assuming (true))",
    ] {
        let head = command[1..].split([' ', ')']).next().unwrap();
        for (logic, declarations, sat, _) in LOGICS {
            let output = transcript(
                &format!("(set-logic {logic}){declarations}{sat}(check-sat){command}(check-sat)"),
                &[],
            );
            assert_eq!(
                lines(&output),
                [
                    "sat".to_owned(),
                    format!(
                        "(error \"{head} is not available for {logic}: this logic answers status only\")"
                    ),
                    "sat".to_owned(),
                ],
                "{logic} {command}"
            );
        }
    }
}

#[test]
fn push_and_pop_scope_assertions_and_declarations() {
    for (logic, declarations, sat, unsat) in LOGICS {
        let sort = if matches!(logic, "QF_LRA" | "QF_RDL") {
            "Real"
        } else {
            "Int"
        };
        let scoped = transcript(
            &format!("(set-logic {logic}){declarations}{sat}(push 1){unsat}(check-sat)(pop 1)(check-sat)"),
            &[],
        );
        assert!(scoped.status.success(), "{logic}: {scoped:?}");
        assert_eq!(lines(&scoped), ["unsat", "sat"], "{logic}");
        let popped = transcript(
            &format!("(set-logic {logic})(push 1)(declare-fun z () {sort})(pop 1)(assert (> z 0))(check-sat)(get-info :reason-unknown)"),
            &[],
        );
        assert!(popped.status.success(), "{logic}: {popped:?}");
        assert_eq!(
            lines(&popped),
            ["unknown", "(:reason-unknown incomplete)"],
            "{logic}"
        );
        let redeclared = transcript(
            &format!("(set-logic {logic})(push 1)(declare-fun z () {sort})(pop 1)(declare-fun z () {sort})(assert (> z 0))(check-sat)"),
            &[],
        );
        assert_eq!(lines(&redeclared), ["sat"], "{logic}");
        let competition = transcript(
            &format!("(set-option :print-success false)(set-logic {logic}){declarations}{sat}(push 1){unsat}(check-sat)(pop 1)(check-sat)(exit)"),
            &["--competition"],
        );
        assert!(competition.status.success(), "{logic}: {competition:?}");
        assert_eq!(competition.stdout, b"unsat\nsat\n", "{logic}");
    }
}

#[cfg(feature = "proofs")]
#[test]
fn proof_mode_refuses_the_logics() {
    for (logic, declarations, sat, _) in LOGICS {
        let output = transcript(
            &format!("(set-logic {logic}){declarations}{sat}(check-sat)"),
            &["--proofs"],
        );
        assert!(!output.status.success(), "{output:?}");
        assert_eq!(
            lines(&output)[0],
            format!("(error \"{logic}: proofs are not produced for this logic\")"),
        );
    }
}

/// Logics the family does not answer stay refused at set-logic.
#[test]
fn neighbouring_logics_stay_refused() {
    for logic in ["LIRA", "NIRA"] {
        let output = transcript(&format!("(set-logic {logic})"), &[]);
        assert!(
            lines(&output)[0].starts_with("(error"),
            "{logic}: {output:?}"
        );
    }
}

/// A lane's model raised before the exact evaluation (once per process): the false original vetoes
/// SAT with an internal error and no status, and the next check, read again from the script,
/// answers.
#[cfg(feature = "test-panic-injection")]
#[test]
fn a_false_candidate_is_refused_by_the_evaluation_and_the_next_check_answers() {
    for (logic, sort) in [
        ("QF_LRA", "Real"),
        ("QF_RDL", "Real"),
        ("QF_LIA", "Int"),
        ("QF_IDL", "Int"),
    ] {
        let script = format!(
            "(set-logic {logic})(declare-fun x () {sort})(declare-fun y () {sort})(assert (= (- x y) 2))(check-sat)(check-sat)"
        );
        let output = transcript_with(&script, &[], &[("AXIOM_SMT_TEST_ARITHMETIC_MODEL", "1")]);
        assert!(!output.status.success(), "{logic}: {output:?}");
        let lines = lines(&output);
        assert!(
            lines[0].starts_with("(error \"internal solver error: "),
            "{logic}: {lines:?}"
        );
        assert_eq!(lines[1..], ["sat"], "{logic}");
        let competition = transcript_with(
            &format!(
                "(set-option :print-success false)(set-logic {logic})(declare-fun x () {sort})(declare-fun y () {sort})(assert (= (- x y) 2))(check-sat)(exit)"
            ),
            &["--competition"],
            &[("AXIOM_SMT_TEST_ARITHMETIC_MODEL", "1")],
        );
        assert!(!competition.status.success(), "{logic}: {competition:?}");
        assert_eq!(
            competition.stdout, b"(error \"command failed\")\n",
            "{logic}"
        );
    }
}

#[test]
fn get_model_and_get_value_print_the_evaluated_model() {
    for (logic, declarations, assertions, model, values) in [
        (
            "QF_LIA",
            "(declare-fun x () Int)(declare-fun y () Int)",
            "(assert (= x (- 3)))(assert (= (+ x y) 4))",
            ["(define-fun |x| () Int (- 3))", "(define-fun |y| () Int 7)"],
            "((x (- 3)) (y 7))",
        ),
        (
            "QF_IDL",
            "(declare-fun x () Int)(declare-fun y () Int)",
            "(assert (= (- x y) (- 2)))(assert (= y 5))",
            ["(define-fun |x| () Int 3)", "(define-fun |y| () Int 5)"],
            "((x 3) (y 5))",
        ),
        (
            "QF_LRA",
            "(declare-fun x () Real)(declare-fun y () Real)",
            "(assert (= (* 3 x) (- 1)))(assert (= y 2.5))",
            [
                "(define-fun |x| () Real (- (/ 1.0 3.0)))",
                "(define-fun |y| () Real (/ 5.0 2.0))",
            ],
            "((x (- (/ 1.0 3.0))) (y (/ 5.0 2.0)))",
        ),
        (
            "QF_RDL",
            "(declare-fun x () Real)(declare-fun y () Real)",
            "(assert (= (- x y) 2))(assert (= y (- 7)))",
            [
                "(define-fun |x| () Real (- 5.0))",
                "(define-fun |y| () Real (- 7.0))",
            ],
            "((x (- 5.0)) (y (- 7.0)))",
        ),
    ] {
        let script = format!(
            "(set-option :produce-models true)(set-logic {logic}){declarations}{assertions}(check-sat)(get-model)(get-value (x y))"
        );
        let expected = format!("sat\n(\n  {}\n  {}\n)\n{values}\n", model[0], model[1]);
        let output = transcript(&script, &[]);
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "{logic}");
        // The track's benchmark: the scrambler's two options, the script, one `get-model`.
        let track = transcript(
            &format!("(set-option :print-success false)(set-option :produce-models true)(set-logic {logic}){declarations}{assertions}(check-sat)(get-model)(exit)"),
            &["--competition=model-validation"],
        );
        assert!(track.status.success(), "{logic}: {track:?}");
        assert_eq!(
            String::from_utf8_lossy(&track.stdout),
            format!("sat\n(\n  {}\n  {}\n)\n", model[0], model[1]),
            "{logic}"
        );
        let without = transcript(
            &format!(
                "(set-logic {logic}){declarations}{assertions}(check-sat)(get-model)(check-sat)"
            ),
            &[],
        );
        assert_eq!(
            lines(&without),
            ["sat", "(error \":produce-models is false\")", "sat"],
            "{logic}"
        );
        let unknown = transcript(
            &format!("(set-option :produce-models true)(set-logic {logic})(push 1){declarations}(pop 1){assertions}(check-sat)(get-model)"),
            &[],
        );
        assert_eq!(
            lines(&unknown),
            ["unknown", "(error \"no current sat model\")"],
            "{logic}"
        );
    }
}

#[test]
fn cancelled_equality_aliases_follow_incremental_scopes() {
    let output = transcript(
        "(set-option :print-success true)(set-logic QF_LRA)(declare-fun x () Real)\
         (assert (not (= x (+ x 1))))(assert (not (= (+ x 1) x)))(check-sat)\
         (push 1)(assert (or (= x (+ x 1)) (= (+ x 1) x)))(check-sat)\
         (pop 1)(check-sat)(push 1)(assert (= x (+ x 0)))(check-sat)(pop 1)(check-sat)(exit)",
        &["--competition=incremental"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        lines(&output)
            .into_iter()
            .filter(|line| *line != "success")
            .collect::<Vec<_>>(),
        ["sat", "unsat", "sat", "sat", "sat"]
    );
}

#[test]
fn popped_cancelled_equality_does_not_bind_its_reversed_successor() {
    let output = transcript(
        "(set-option :print-success true)(set-logic QF_LRA)(declare-fun x () Real)\
         (push 1)(assert (= x (+ x 1)))(check-sat)(pop 1)(check-sat)\
         (push 1)(assert (= (+ x 1) x))(check-sat)(pop 1)(check-sat)(exit)",
        &["--competition=incremental"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        lines(&output)
            .into_iter()
            .filter(|line| *line != "success")
            .collect::<Vec<_>>(),
        ["unsat", "sat", "unsat", "sat"]
    );
}

#[test]
fn nonlinear_incremental_linear_checks_and_products_follow_scopes() {
    let output = transcript(
        "(set-option :print-success true)(set-logic QF_NIA)(declare-fun x () Int)\
         (push 1)(assert (= x 7))(check-sat)(pop 1)\
         (push 1)(assert (> x 0))(check-sat)\
         (push 1)(assert (= (* x x) 4))(check-sat)\
         (assert (= x 0))(check-sat)(pop 1)\
         (assert (= x 101))(check-sat)(pop 1)(check-sat)(exit)",
        &["--competition=incremental"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(
        lines(&output)
            .into_iter()
            .filter(|line| *line != "success")
            .collect::<Vec<_>>(),
        ["sat", "sat", "sat", "unsat", "sat", "sat"]
    );
}

#[test]
fn nonlinear_status_dispatch_binds_each_current_abstraction() {
    for args in [&[][..], &["--competition"][..]] {
        let output = transcript(
            "(set-option :produce-models true)(set-logic QF_NIA)(declare-fun x () Int)\
             (push 1)(assert (= x 7))(check-sat)(get-value (x))(pop 1)\
             (push 1)(assert (= x 101))(check-sat)(get-value (x))\
             (push 1)(assert (= (* x x) 10201))(check-sat)(get-value (x))\
             (assert (= x 0))(check-sat)(pop 1)(check-sat)(get-value (x))",
            args,
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            lines(&output),
            [
                "sat",
                "((x 7))",
                "sat",
                "((x 101))",
                "sat",
                "((x 101))",
                "unsat",
                "sat",
                "((x 101))"
            ]
        );
    }
}
