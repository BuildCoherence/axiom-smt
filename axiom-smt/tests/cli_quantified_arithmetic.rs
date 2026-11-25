use std::io::Write;
use std::process::{Command, Stdio};

fn execute(script: &str, mode: &str) -> std::process::Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .arg(mode)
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

fn run(script: &str, mode: &str) -> String {
    let output = execute(script, mode);
    assert!(
        output.status.success(),
        "{}: {} {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn answer(logic: &str, body: &str) -> String {
    run(
        &format!("(set-logic {logic}){body}(check-sat)"),
        "--competition",
    )
}

#[test]
fn contradictory_assumptions_cannot_use_a_closed_candidate() {
    let source = "(set-logic LRA)(declare-const p Bool)(assert (forall ((x Real)) (> (+ x 1) x)))(check-sat-assuming (p (not p)))";
    for mode in ["--competition", "--competition=incremental"] {
        let output = execute(source, mode);
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            !text.lines().any(|line| matches!(line, "sat" | "unsat")),
            "{text}"
        );
        assert!(!output.status.success(), "{text}");
    }
}

#[test]
fn closed_quantified_scopes_match_fresh_processes() {
    let positive = "(assert (forall ((x Real)) (exists ((y Real)) (> y x))))";
    let negative = "(assert (forall ((x Real)) (> x 0)))";
    let statuses = |output: &str| {
        output
            .lines()
            .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    for mode in ["--competition", "--competition=incremental"] {
        let scoped = run(
            &format!("(set-logic LRA)(push 1){positive}(check-sat)(pop 1){negative}(check-sat)"),
            mode,
        );
        let fresh_positive = run(&format!("(set-logic LRA){positive}(check-sat)"), mode);
        let fresh_negative = run(&format!("(set-logic LRA){negative}(check-sat)"), mode);
        let mut fresh = statuses(&fresh_positive);
        fresh.extend(statuses(&fresh_negative));
        assert_eq!(fresh, ["sat", "unsat"]);
        assert_eq!(statuses(&scoped), fresh);
    }
}

#[test]
fn incomplete_arithmetic_and_nested_universals_never_publish_sat() {
    for (logic, body) in [
        ("LRA", "(declare-const a Real)(assert (forall ((x Real)) (>= (+ x 1.0) x)))(assert (= (/ 8.0 2.0 2.0) 4.0))"),
        ("LIA", "(declare-const a Int)(assert (forall ((x Int)) (or (> x a) (forall ((y Int)) (> y x)))))"),
    ] {
        let result = answer(logic, &format!("(set-option :timeout 1000){body}"));
        assert!(matches!(result.as_str(), "unsat\n" | "unknown\n"), "{logic}: {result}");
    }
}

#[test]
fn validated_quantified_candidates_keep_unit_gap_models_across_scopes() {
    let source = "(set-option :produce-models true)(set-option :timeout 3000)(set-logic LIA)(declare-const a Int)(declare-const b Int)(assert (= b (+ a 1)))(push 1)(assert (forall ((x Int)) (or (<= x a) (>= x b))))(check-sat)(get-model)(pop 1)(push 1)(assert (exists ((x Int)) (forall ((y Int)) (> x y))))(check-sat)(pop 1)(check-sat)";
    let result = run(source, "--competition");
    assert_eq!(
        result
            .lines()
            .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
            .collect::<Vec<_>>(),
        ["sat", "unsat", "sat"],
        "{result}"
    );
    assert!(result.contains("define-fun |a|"), "{result}");
    assert!(result.contains("define-fun |b|"), "{result}");
}

#[test]
fn asserted_quantifier_units_keep_checked_refutations() {
    for body in [
        "(distinct x a b)",
        "(or (< x a) (> x a))",
        "(or (<= x a) (>= x b))",
        "(<= x a)",
        "(>= x a)",
        "false",
    ] {
        assert_eq!(answer("LRA", &format!("(set-option :timeout 10000)(declare-const a Real)(declare-const b Real)(assert (= b (+ a 2)))(assert (forall ((x Real)) {body}))")), "unsat\n", "{body}");
    }
}

#[test]
fn symbolic_bounds_keep_the_integer_and_real_unit_gaps_distinct() {
    for (logic, sort) in [("LIA", "Int"), ("LRA", "Real")] {
        let source = format!("(set-option :timeout 1000)(declare-const a {sort})(declare-const b {sort})(assert (= b (+ a 1)))(assert (forall ((x {sort})) (or (<= x a) (>= x b))))");
        let result = answer(logic, &source);
        if logic == "LIA" {
            assert_ne!(result, "unsat\n");
        } else {
            assert_eq!(result, "unsat\n");
        }
    }
    assert_ne!(
        answer(
            "LIA",
            "(set-option :timeout 1000)(declare-const a Int)(assert (forall ((x Int)) (distinct (* 2 x) (+ (* 2 a) 1))))"
        ),
        "unsat\n"
    );
}

#[test]
fn quantified_model_cubes_keep_checked_answers_across_push_and_pop() {
    for (logic, sort, gap) in [("LIA", "Int", "2"), ("LRA", "Real", "0.5")] {
        for mode in ["--competition", "--competition=incremental"] {
            let success = if mode.ends_with("incremental") {
                "true"
            } else {
                "false"
            };
            let source = format!("(set-option :print-success {success})(set-logic {logic})(declare-fun a () {sort})(declare-fun b () {sort})(push 1)(assert (forall ((x {sort})) (and (<= x a) (<= x b))))(check-sat)(pop 1)(assert (forall ((x {sort})) (= x x)))(check-sat)(push 1)(assert (= b (+ a {gap})))(assert (forall ((x {sort})) (or (<= x a) (>= x b))))(check-sat)(pop 1)(check-sat)(exit)");
            let output = run(&source, mode);
            let answers = output
                .lines()
                .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
                .collect::<Vec<_>>();
            assert_eq!(
                answers,
                ["unsat", "sat", "unsat", "sat"],
                "{logic}: {mode}: {output}"
            );
        }
    }
}

#[cfg(feature = "certify")]
const GROUND_FIXTURE_LOGICS: &[(&str, Option<&str>)] = &[
    (
        "ABV",
        Some("(declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))(assert (= (select a #b00) #b01))"),
    ),
    (
        "AUFBVDTLIA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "AUFBVDTNIA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "AUFBVDTNIRA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    ("AUFDTLIA", None),
    ("AUFDTLIRA", None),
    ("AUFDTNIRA", None),
    ("AUFLIA", Some("(declare-fun a () (Array Int Int))(assert (= (select a 0) 3))")),
    ("AUFLIRA", None),
    ("AUFNIA", Some("(declare-fun x () Int)(assert (= x 3))")),
    (
        "UFBVDTLIA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "UFBVDTNIA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "UFBVDTNIRA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "UFBVDT",
        Some("(declare-datatypes ((D 0)) (((leaf))))(declare-fun x () D)(assert (= x leaf))"),
    ),
    (
        "UFBVLIA",
        Some("(declare-fun x () (_ BitVec 4))(assert (= x #b0011))"),
    ),
    (
        "UFDTLIA",
        Some("(declare-datatypes ((D 0)) (((leaf (value Int)))))(declare-fun x () D)(assert (= x (leaf 3)))"),
    ),
    (
        "UFDTLIRA",
        Some("(declare-datatypes ((D 0)) (((leaf (value Real)))))(declare-fun x () D)(assert (= x (leaf 1.5)))"),
    ),
    ("UFDTNIRA", None),
    (
        "UFDT",
        Some("(declare-datatypes ((D 0)) (((leaf))))(declare-fun x () D)(assert (= x leaf))"),
    ),
    ("UFNIRA", None),
];

#[cfg(feature = "certify")]
#[test]
fn single_query_ground_fixtures_use_checked_ground_lanes() {
    for &(logic, ground) in GROUND_FIXTURE_LOGICS {
        let check = |body: &str| {
            run(
                &format!("(set-logic {logic}){body}(check-sat)"),
                "--competition=single-query",
            )
        };
        assert_eq!(check(""), "sat\n", "{logic}");
        assert_eq!(check("(assert false)"), "unsat\n", "{logic}");
        if let Some(body) = ground {
            assert_eq!(check(body), "sat\n", "{logic}");
        } else {
            assert_eq!(check("(assert true)"), "unknown\n", "{logic}");
        }
        assert_eq!(
            check("(assert (forall ((p Bool)) (or p (not p))))"),
            "unknown\n",
            "{logic}"
        );
        for mode in [
            "--competition",
            "--competition=unsat-core",
            "--competition=parallel",
        ] {
            assert_eq!(
                run(&format!("(set-logic {logic})(check-sat)"), mode),
                "unknown\n",
                "{logic} {mode}"
            );
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn single_query_ground_fixtures_keep_live_quantifiers_and_unsupported_sorts() {
    for (logic, body) in [
        ("ABV", "(declare-fun x () Int)(assert (= x 0))"),
        (
            "ABV",
            "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(assert (= (f #b0000) #b0001))",
        ),
        ("UFBVDTNIRA", "(declare-fun x () Real)(assert (= x 0.0))"),
        (
            "AUFBVDTLIA",
            "(declare-datatypes ((D 0)) (((leaf))))(declare-fun x () D)(assert (= x leaf))",
        ),
        ("AUFLIA", "(declare-fun x () Real)(assert (= x 0.0))"),
        (
            "AUFLIA",
            "(define-fun p () Bool (forall ((x Int)) (= x x)))(assert p)",
        ),
    ] {
        assert_eq!(
            run(
                &format!("(set-logic {logic}){body}(check-sat)"),
                "--competition=single-query"
            ),
            "unknown\n",
            "{logic}: {body}"
        );
    }
    for body in [
        "(define-fun unused () Bool (forall ((x Int)) (= x x)))(assert true)",
        "(define-fun unused () Bool (forall ((x Int)) (= x x)))(assert (let ((unused true)) unused))",
        "(declare-fun |forall| () Bool)(assert |forall|)",
    ] {
        assert_eq!(run(&format!("(set-logic AUFLIA){body}(check-sat)"), "--competition=single-query"), "sat\n", "{body}");
    }
    assert_eq!(
        run(
            "(set-logic UFLIRA)(check-sat)",
            "--competition=single-query"
        ),
        "unknown\n"
    );
}

#[cfg(feature = "certify")]
#[test]
fn single_query_ground_lanes_keep_their_checked_theory_refutations() {
    for (logic, body) in [
        ("ABV", "(declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))(assert (not (= (select (store a #b00 #b01) #b00) #b01)))"),
        ("AUFLIA", "(declare-fun x () Int)(assert (< x 0))(assert (> x 1))"),
        ("AUFNIA", "(declare-fun x () Int)(assert (< x 0))(assert (> x 1))"),
        ("UFDT", "(declare-datatypes ((D 0)) (((leaf) (branch (child D)))))(assert (= leaf (branch leaf)))"),
        ("UFDTLIA", "(declare-datatypes ((D 0)) (((leaf (value Int)))))(assert (not (= (value (leaf 3)) 3)))"),
        ("UFDTLIRA", "(declare-datatypes ((D 0)) (((leaf (value Real)))))(assert (not (= (value (leaf 1.5)) 1.5)))"),
        ("UFBVDT", "(declare-datatypes ((D 0)) (((leaf (value (_ BitVec 4))))))(assert (not (= (value (leaf #b0011)) #b0011)))"),
        ("UFBVLIA", "(declare-fun x () (_ BitVec 4))(assert (= x #b0011))(assert (not (= (bvadd x #b0001) #b0100)))"),
        ("AUFBVDTLIA", "(declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))(assert (not (= (select (store a #b00 #b01) #b00) #b01)))"),
        ("AUFBVDTNIA", "(declare-fun a () (Array (_ BitVec 2) (_ BitVec 2)))(assert (not (= (select (store a #b00 #b01) #b00) #b01)))"),
    ] {
        assert_eq!(run(&format!("(set-logic {logic}){body}(check-sat)"), "--competition=single-query"), "unsat\n", "{logic}");
    }
}

#[cfg(feature = "certify")]
#[test]
fn wider_ground_logic_names_preserve_numeric_domains() {
    for (logic, body) in [
        ("UFBVDTLIA", "(declare-fun i () Int)(assert (> i 0))"),
        ("AUFBVDTNIRA", "(declare-fun x () Real)(assert (> x 0.0))"),
    ] {
        assert_eq!(
            run(
                &format!("(set-logic {logic}){body}(check-sat)"),
                "--competition=single-query"
            ),
            "unknown\n",
            "{logic}"
        );
    }
    let output = run(
        "(set-logic UFDTLIRA)(declare-fun x () Int)(assert (> x 0))(assert (< x 1))(check-sat)",
        "--competition=single-query",
    );
    assert!(
        matches!(output.as_str(), "unsat\n" | "unknown\n"),
        "{output}"
    );
}

#[cfg(feature = "certify")]
#[test]
fn single_query_ground_checks_reject_scope_assumption_and_label_commands() {
    for body in [
        "(assert (forall ((x Int)) (= x x)))(push 1)(check-sat)",
        "(declare-fun p () Bool)(check-sat-assuming (p))",
        "(define-fun p () Bool (! (forall ((x Int)) false) :named q))(assert q)(check-sat)",
    ] {
        let output = execute(
            &format!("(set-logic AUFLIA){body}"),
            "--competition=single-query",
        );
        assert!(!output.status.success(), "{body}");
        assert!(
            !String::from_utf8_lossy(&output.stdout)
                .lines()
                .any(|line| matches!(line, "sat" | "unsat")),
            "{body}"
        );
    }
    let output = execute("(set-option :global-declarations true)(set-logic AUFLIA)(push 1)(assert (! (forall ((x Int)) false) :named p))(pop 1)(assert p)(check-sat)", "--competition=single-query");
    assert!(!output.status.success());
    assert!(!String::from_utf8_lossy(&output.stdout)
        .lines()
        .any(|line| matches!(line, "sat" | "unsat")));
}

#[cfg(feature = "certify")]
#[test]
fn quantified_dependencies_survive_scopes_assumptions_and_global_labels() {
    assert_eq!(
        run(
            "(set-logic AUFLIA)(assert (forall ((x Int)) (= x x)))(push 1)(check-sat)",
            "--competition"
        ),
        "unknown\n"
    );
    assert_eq!(run("(set-logic AUFLIA)(define-fun p () Bool (forall ((x Int)) (= x x)))(check-sat-assuming (p))", "--competition"), "unknown\n");
    assert_eq!(run("(set-logic AUFLIA)(define-fun p () Bool (! (forall ((x Int)) (= x x)) :named q))(assert q)(check-sat)", "--competition"), "unknown\n");
    assert_eq!(run("(set-option :global-declarations true)(set-logic AUFLIA)(push 1)(assert (! (forall ((x Int)) (= x x)) :named p))(pop 1)(assert p)(check-sat)", "--competition"), "unknown\n");
}

#[test]
fn quoted_numeric_binders_cannot_authorize_unsat_or_a_core() {
    for logic in ["LIA", "LRA", "UFLIA", "UFLRA", "UFIDL"] {
        let sort = if logic.ends_with("LRA") {
            "Real"
        } else {
            "Int"
        };
        let body = format!("(exists ((|1| {sort})) (distinct 1 |1|))");
        for mode in ["--competition", "--competition=single-query"] {
            // Satisfiable (any binder value other than 1): QSAT-2's checked existential witness may answer sat;
            // a numeral read as the binder would make the body false, so only unsat would show that defect.
            let output = run(
                &format!("(set-logic {logic})(assert {body})(check-sat)"),
                mode,
            );
            assert!(
                matches!(output.as_str(), "sat\n" | "unknown\n"),
                "{logic} {mode}: {output}"
            );
        }
        #[cfg(feature = "certify")]
        {
            let script = format!("(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic {logic})(assert (! {body} :named premise))(check-sat)(get-unsat-core)");
            let output = execute(&script, "--competition=unsat-core");
            let stdout = String::from_utf8(output.stdout).unwrap();
            assert!(
                stdout.starts_with("unknown\n") || stdout.starts_with("sat\n"),
                "{logic}: {stdout}"
            );
            assert!(!stdout.lines().any(|line| line == "(premise)"));
        }
    }
}

#[test]
fn existential_arithmetic_sat_keeps_only_declared_model_values() {
    for logic in ["LIA", "LRA", "NIA", "NRA", "UFLIA", "UFLRA", "UFIDL"] {
        let real = matches!(logic, "LRA" | "NRA" | "UFLRA");
        let sort = if real { "Real" } else { "Int" };
        for mode in ["--competition", "--competition=model-validation"] {
            let source = format!(
                "(set-option :print-success false)(set-option :produce-models true)(set-logic {logic})
                (declare-fun x () {sort})(declare-fun k0 () {sort})
                (assert (= x 3))(assert (= k0 5))
                (assert (exists ((x {sort}) (y {sort})) (and (= x 2) (= y 3))))
                (check-sat)(get-model)"
            );
            let output = run(&source, mode);
            assert!(output.starts_with("sat\n"), "{logic}: {output}");
            assert_eq!(output.matches("define-fun").count(), 2, "{logic}: {output}");
            assert!(output.contains("|x|"), "{logic}: {output}");
            assert!(output.contains("|k0|"), "{logic}: {output}");
        }
    }
}

#[test]
fn nonlinear_ground_checks_preserve_existing_unsat_authority() {
    for logic in ["NIA", "NRA"] {
        assert_eq!(answer(logic, "(assert false)"), "unsat\n", "{logic}");
        assert_eq!(answer(logic, "(assert true)"), "sat\n", "{logic}");
    }
    for logic in ["QF_NIA", "QF_NRA", "LIA", "LRA"] {
        assert_eq!(answer(logic, "(assert false)"), "unsat\n", "{logic}");
    }
}

#[test]
fn integer_quantifiers_in_nonlinear_logics_are_never_read_over_the_reals() {
    // True over Int, false over Real (x = 1/2): a live quantified NIA check that read its binder as Real would refute it.
    // Its safety rests on the quantified capture refusing integer nonlinear text (NIA-NRA-GROUND-1 critique note 1).
    for mode in ["--competition", "--competition=single-query"] {
        let script = "(set-logic NIA)(assert (forall ((x Int)) (or (<= x 0) (>= x 1))))(check-sat)";
        assert!(
            matches!(run(script, mode).as_str(), "sat\n" | "unknown\n"),
            "{mode}"
        );
    }
}

#[test]
fn nonlinear_ground_checks_resume_after_quantified_assertions_are_popped() {
    for (logic, sort) in [("NIA", "Int"), ("NRA", "Real")] {
        let source = format!(
            "(set-logic {logic})(assert false)(push 1)
            (assert (forall ((x {sort})) (= x x)))(check-sat)(pop 1)(check-sat)"
        );
        assert_eq!(run(&source, "--competition"), "unknown\nunsat\n", "{logic}");
        let source = format!(
            "(set-logic {logic})
            (define-fun p () Bool (forall ((x {sort})) (= x x)))
            (assert false)(check-sat)(push 1)(assert p)(check-sat)(pop 1)(check-sat)"
        );
        assert_eq!(
            run(&source, "--competition"),
            "unsat\nunknown\nunsat\n",
            "{logic}"
        );
    }
}

#[test]
fn existential_arithmetic_polarity_definitions_and_nonlinear_witnesses() {
    for (logic, sort) in [
        ("LIA", "Int"),
        ("LRA", "Real"),
        ("NIA", "Int"),
        ("NRA", "Real"),
    ] {
        for body in [
            format!("(assert (not (forall ((x {sort})) (not (= x 2)))))"),
            format!("(define-fun p ((z {sort})) Bool (exists ((x {sort})) (= x z)))(assert (p 2))"),
            format!("(assert (exists ((x {sort})) (let ((y x)) (exists ((x {sort})) (and (= y 2) (= x 3))))))"),
            format!("(assert (=> (forall ((x {sort})) (not (= x 2))) false))"),
        ] {
            assert_eq!(answer(logic, &body), "sat\n", "{logic}: {body}");
            assert_eq!(
                run(
                    &format!("(set-logic {logic}){body}(check-sat)"),
                    "--competition=single-query",
                ),
                "sat\n",
                "{logic}: {body}"
            );
        }
        if matches!(logic, "NIA" | "NRA") {
            let body = format!(
                "(assert (exists ((x {sort}) (y {sort})) (and (= x 2) (= y 3) (= (* x y) 6))))"
            );
            assert_eq!(answer(logic, &body), "sat\n", "{logic}");
        }
        for body in [
            format!("(assert (forall ((x {sort})) (= x x)))"),
            format!("(assert (exists ((x {sort})) (forall ((y {sort})) (= x x))))"),
            format!("(assert (not (exists ((x {sort})) false)))"),
        ] {
            let expected = if matches!(logic, "LIA" | "LRA") {
                "sat\n"
            } else {
                "unknown\n"
            };
            assert_eq!(answer(logic, &body), expected, "{logic}: {body}");
        }
    }
}

#[test]
fn quantified_uf_patterns_preserve_checked_refutations() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let sort = if logic == "UFLRA" { "Real" } else { "Int" };
        for patterns in [
            ":pattern ((f x))",
            ":pattern ((f x) (f (f x)))",
            ":pattern ((f x)) :pattern ((f (f x)))",
        ] {
            for mode in ["--competition", "--competition=single-query"] {
                let script = format!(
                    "(set-logic {logic})(declare-fun f ({sort}) {sort})
                    (assert (forall ((x {sort})) (! (> (f x) (f x)) {patterns})))
                    (check-sat)"
                );
                assert_eq!(run(&script, mode), "unsat\n");
            }
        }
    }
}

#[test]
fn quantified_uf_patterns_validate_metadata_and_typed_operands() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let sort = if logic == "UFLRA" { "Real" } else { "Int" };
        for annotation in [
            "(= x x) :pattern",
            "(= x x) :pattern ()",
            "(= x x) :pattern x",
            "(= x x) :pattern ((f true))",
            "(= x x) :pattern ((missing x))",
            "(= x x) :pattern ((f x x))",
            "(= x true) :pattern ((f x))",
        ] {
            let script = format!(
                "(set-logic {logic})(declare-fun f ({sort}) {sort})
                (assert (forall ((x {sort})) (! {annotation})))(check-sat)"
            );
            let output = execute(&script, "--competition");
            assert!(!output.status.success(), "{logic}: {annotation}");
            assert!(
                !String::from_utf8_lossy(&output.stdout)
                    .lines()
                    .any(|line| matches!(line, "sat" | "unsat")),
                "{logic}: {annotation}"
            );
        }
    }
}

#[test]
fn quantified_uf_arithmetic_publication_distinguishes_ground_and_quantified_checks() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        for mode in ["--competition", "--competition=single-query"] {
            for (body, expected) in [
                (
                    format!(
                        "(declare-sort U 0)(declare-fun f (U {numeric}) {numeric})
                    (assert (forall ((x U) (n {numeric})) (> (f x n) n)))"
                    ),
                    "unknown\n",
                ),
                (
                    "(declare-sort U 0)(declare-fun p (U) Bool)
                    (assert (exists ((x U)) (and (p x) (not (p x)))))"
                        .to_string(),
                    "unsat\n",
                ),
                ("(assert false)".into(), "unsat\n"),
                ("(assert true)".into(), "sat\n"),
            ] {
                assert_eq!(
                    run(&format!("(set-logic {logic}){body}(check-sat)"), mode),
                    expected
                );
            }
        }
    }
}

#[test]
fn quantified_uf_arithmetic_scopes_and_reset_drop_quantified_state() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let source = format!(
            "(set-logic {logic})(declare-sort U 0)(declare-fun p (U) Bool)
            (push 1)(assert (forall ((x U)) (p x)))(check-sat)(pop 1)
            (assert (exists ((x U)) (not (p x))))(check-sat)
            (reset-assertions)(check-sat)(reset)(set-logic {logic})(check-sat)"
        );
        assert_eq!(
            run(&source, "--competition"),
            "unknown\nunknown\nsat\nsat\n"
        );
    }
}

#[test]
fn quantified_integer_and_real_refutations_use_checked_ground_arithmetic() {
    for logic in ["LIA", "LRA"] {
        let sort = if logic == "LIA" { "Int" } else { "Real" };
        assert_eq!(
            answer(logic, &format!("(assert (forall ((x {sort})) (> x x)))")),
            "unsat\n"
        );
        assert_eq!(
            answer(
                logic,
                &format!("(assert (exists ((x {sort})) (and (> x 1) (< x 0))))")
            ),
            "unsat\n"
        );
    }
    assert_eq!(
        answer("LIA", "(assert (exists ((x Int)) (and (> x 0) (< x 1))))"),
        "unsat\n"
    );
}

#[test]
fn arithmetic_counterexample_selection_finds_a_nonzero_instance() {
    assert_eq!(
        answer("LIA", "(assert (forall ((x Int)) (=> (> x 10) (< x 0))))"),
        "unsat\n"
    );
    assert_eq!(
        answer("LRA", "(assert (forall ((x Real)) (=> (> x 10) (< x 0))))"),
        "unsat\n"
    );
}

#[test]
fn integral_binders_do_not_receive_fractional_instances() {
    assert_eq!(
        answer("LIA", "(assert (forall ((x Int)) (not (= (* 2 x) 5))))"),
        "sat\n"
    );
}

#[test]
fn exact_values_and_sorts_keep_quantified_atoms_distinct() {
    let source = "(assert (forall ((x Int)) (=> (> x 3) (> x 2))))
        (assert (not (forall ((x Int)) (=> (> x 3) (> x 4)))))";
    assert_eq!(answer("LIA", source), "sat\n");
}

#[test]
fn nested_existential_witnesses_are_local_to_their_closed_atom() {
    assert_eq!(
        answer(
            "LIA",
            "(assert (forall ((x Int)) (exists ((y Int)) (> y x))))"
        ),
        "sat\n"
    );
}

#[test]
fn original_names_do_not_alias_internal_witnesses_or_atoms() {
    assert_eq!(
        answer(
            "LIA",
            "(declare-const k0 Int)(assert (= k0 0))(assert (exists ((x Int)) (= x 1)))"
        ),
        "sat\n"
    );
    assert_eq!(
        answer(
            "LIA",
            "(declare-const q0 Bool)(assert (not q0))(assert (forall ((x Int)) (= x x)))"
        ),
        "sat\n"
    );
}

#[test]
fn real_witnesses_keep_the_real_domain() {
    assert_eq!(
        answer("LRA", "(assert (exists ((x Real)) (and (> x 0) (< x 1))))"),
        "sat\n"
    );
}

#[test]
fn chained_comparisons_keep_their_original_arity() {
    assert_eq!(
        answer("LIA", "(assert (forall ((x Int)) (=> (< 0 x 2) (= x 1))))"),
        "sat\n"
    );
}

#[test]
fn macro_arguments_and_let_aliases_keep_lexical_scope() {
    assert_eq!(
        answer(
            "LIA",
            "(define-fun bounded ((z Int)) Bool (forall ((y Int)) (<= y z)))
        (assert (forall ((x Int)) (bounded x)))"
        ),
        "unsat\n"
    );
    assert_eq!(
        answer(
            "LIA",
            "(assert (forall ((x Int)) (let ((z x))
        (exists ((x Int)) (> x z)))))"
        ),
        "sat\n"
    );
}

#[test]
fn scope_changes_drop_the_quantified_refutation_and_model_state() {
    let source = "(set-logic LIA)(declare-const c Int)(push 1)
        (assert (forall ((x Int)) (> c x)))(check-sat)(pop 1)
        (assert (= c 0))(check-sat)";
    let output = run(source, "--competition");
    let answers: Vec<_> = output
        .lines()
        .filter(|s| matches!(*s, "sat" | "unsat" | "unknown"))
        .collect();
    assert_eq!(answers.len(), 2);
    assert_ne!(answers[1], "unsat");
    assert_eq!(answers[1], "sat");
}

#[test]
fn quantified_core_replays_original_assertions() {
    if !cfg!(feature = "certify") {
        return;
    }
    let source =
        "(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic LIA)
        (declare-fun c () Int)(assert (! (> c 0) :named a))
        (assert (! (forall ((x Int)) (=> (> x 10) (< c 0))) :named b))
        (check-sat)(get-unsat-core)";
    let output = run(source, "--competition=unsat-core");
    assert_eq!(output, "unsat\n(a b)\n");
}

#[test]
fn unsupported_integer_operations_cannot_authorize_a_refutation() {
    for operator in ["div", "mod"] {
        let body = format!("(assert (forall ((x Int)) (= ({operator} x 2) 0)))");
        assert_eq!(answer("LIA", &body), "unknown\n");
    }
}

#[test]
fn quantified_uf_sorts_codes_and_local_witnesses_preserve_satisfiable_formulas() {
    let mut bodies = vec![
        "(declare-sort U 0)(declare-fun f (U) Int)(assert (forall ((x U) (y U)) (= x y)))(assert (forall ((x U)) (> (f x) 0)))".to_owned(),
        "(declare-sort U 0)(declare-sort V 0)(declare-const v1 V)(declare-const v2 V)(assert (distinct v1 v2))(assert (forall ((x U) (y U)) (= x y)))".to_owned(),
        "(declare-sort U 0)(declare-fun g (U Int) Int)(declare-const a U)(declare-const b U)(assert (distinct (g a 0) (g b 0)))(assert (forall ((x U)) (>= (g x 0) 0)))".to_owned(),
        "(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (forall ((x U) (y U)) (= x y)))(assert (= a b))".to_owned(),
        "(declare-sort U 0)(declare-fun f (U) Int)(declare-const a U)(declare-const b U)(declare-const p Bool)(assert (= (f (ite p a b)) 1))(assert (= (f a) 2))(assert (forall ((x U)) (> (f x) 0)))".to_owned(),
        "(declare-sort U 0)(declare-fun P (U) Bool)(declare-const k0 U)(assert (P k0))(assert (exists ((y U)) (not (P y))))".to_owned(),
        "(declare-fun f (Int Int) Int)(assert (distinct (f 1 2) (f 2 1)))(assert (forall ((x Int)) (> (f x x) (- 1))))".to_owned(),
        "(declare-sort U 0)(assert (forall ((x U)) (exists ((y U)) (not (= x y)))))".to_owned(),
        "(declare-sort U 0)(assert (exists ((y U)) (forall ((x U)) (= x y))))".to_owned(),
    ];
    let aliases: Vec<_> = bodies[..2]
        .iter()
        .flat_map(|body| {
            [
                body.replace('U', "integer").replace('V', "real"),
                body.replace('U', "real").replace('V', "integer"),
            ]
        })
        .collect();
    bodies.extend(aliases);
    for name in ["g0", "k0", "q0", "a0", "s0", "v0"] {
        bodies.push(bodies[5].replace("k0", name));
        bodies.push(
            bodies[6]
                .replace("(f ", &format!("({name} "))
                .replace("declare-fun f ", &format!("declare-fun {name} ")),
        );
    }
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        for body in &bodies {
            let body = if logic == "UFLRA" {
                body.replace("Int", "Real")
            } else {
                body.clone()
            };
            assert_eq!(answer(logic, &body), "unknown\n", "{logic}: {body}");
        }
    }
}

#[test]
fn quantified_uf_never_publishes_a_ground_model_for_live_quantifiers() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        let body = format!("(declare-fun f ({numeric}) {numeric})(assert (forall ((x {numeric})) (> (f x) x)))(assert (forall ((x {numeric})) (< (f x) 0)))");
        assert_eq!(answer(logic, &body), "unsat\n", "{logic}: {body}");
    }
}

#[test]
fn ground_user_sort_checks_remain_unknown_when_the_uf_driver_refuses_them() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let body = "(declare-sort U 0)(declare-fun p (U) Bool)(declare-const a U)(assert (p a))(assert (not (p a)))";
        assert_eq!(answer(logic, body), "unknown\n");
    }
}

#[test]
fn quantified_uf_congruence_and_arithmetic_instances_publish_checked_refutations() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        for body in [
            format!("(declare-fun f ({numeric}) {numeric})(assert (forall ((x {numeric})) (=> (> x 10) (< (f x) 0))))(assert (forall ((x {numeric})) (>= (f x) 0)))"),
            "(declare-sort U 0)(declare-fun p (U) Bool)(declare-const a U)(declare-const b U)(assert (= a b))(assert (p a))(assert (not (p b)))(assert (forall ((x U)) (= x x)))".into(),
            format!("(declare-sort U 0)(declare-fun f (U) {numeric})(assert (forall ((x U)) (> (f x) 0)))(assert (exists ((x U)) (<= (f x) 0)))"),
        ] {
            assert_eq!(answer(logic, &body), "unsat\n", "{logic}: {body}");
        }
    }
}

#[test]
fn quantified_uf_scope_redeclaration_does_not_reuse_old_tables() {
    let source = "(set-logic UFLIA)(push 1)(declare-fun f (Int) Int)(assert (= (f 0) 1))(check-sat)(pop 1)(declare-fun f (Int) Int)(assert (= (f 0) 2))(assert (forall ((x Int)) (>= (f x) 2)))(check-sat)";
    assert_eq!(run(source, "--competition"), "sat\nunknown\n");
}

#[test]
fn quantified_uf_unsupported_signatures_and_operations_publish_no_answer() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        let other = if logic == "UFLRA" { "Int" } else { "Real" };
        for body in [
            format!("(declare-fun f (Bool) {numeric})(assert (forall ((x Bool)) (= (f x) 0)))"),
            "(declare-sort U 1)(declare-const a (U Int))(assert false)".into(),
            format!(
                "(declare-fun f ({other}) {other})(assert (forall ((x {other})) (> (f x) (f x))))"
            ),
            format!("(define-fun-rec f ((x {numeric})) {numeric} (f x))(assert false)"),
            format!("(declare-const a (Array {numeric} {numeric}))(assert false)"),
            "(declare-datatype D ((d)))(assert false)".into(),
            "(assert (forall ((x Int)) (= (div x 2) 0)))".into(),
            "(assert (forall ((x Int)) (= (mod x 2) 0)))".into(),
            "(assert (forall ((x Real)) (= (to_int x) 0)))".into(),
            "(define-fun unused ((x Int)) Int (div x 2))(assert (forall ((x Int)) (> x x)))".into(),
            "(define-fun unused ((x Int)) Int (mod x 2))(assert (forall ((x Int)) (> x x)))".into(),
            "(assert (or true (= (div 4 2) 0)))(assert false)".into(),
            "(assert ((_ divisible 2) 4))(assert false)".into(),
        ] {
            let result = execute(
                &format!("(set-logic {logic}){body}(check-sat)"),
                "--competition",
            );
            assert!(matches!(result.status.code(), Some(0 | 1)));
            assert!(result.stderr.is_empty());
            let output = String::from_utf8(result.stdout).unwrap();
            assert!(
                !output.lines().any(|line| matches!(line, "sat" | "unsat")),
                "{logic}: {body}: {output}"
            );
            assert!(
                output.contains("unknown") || output.contains("(error"),
                "{output}"
            );
        }
    }
}

#[test]
fn ground_uf_models_are_owned_by_the_original_evaluator_and_expire_on_changes() {
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        let source = format!("(set-option :print-success false)(set-option :produce-models true)(set-logic {logic})(declare-fun f ({numeric}) {numeric})(declare-const c {numeric})(assert (= c (f 0)))(assert (= (f 0) 2))(check-sat)(get-model)(get-value (c))(push 1)(assert (forall ((x {numeric})) (>= (f x) 2)))(check-sat)");
        let output = run(&source, "--competition");
        assert!(output.starts_with("sat\n"), "{output}");
        assert!(output.contains("define-fun"), "{output}");
        let compact: String = output.split_whitespace().collect();
        let value = if logic == "UFLRA" { "2.0" } else { "2" };
        assert!(compact.contains(&format!("((c{value}))")), "{output}");
        assert!(output.trim_end().ends_with("unknown"), "{output}");
    }
}

#[test]
fn quantified_uf_core_replays_only_original_named_assertions() {
    if !cfg!(feature = "certify") {
        return;
    }
    for logic in ["UFLIA", "UFLRA", "UFIDL"] {
        let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
        let source = format!("(set-option :print-success false)(set-option :produce-unsat-cores true)(set-logic {logic})(declare-fun f ({numeric}) {numeric})(assert (! (forall ((x {numeric})) (> (f x) 0)) :named positive))(assert (! (exists ((x {numeric})) (<= (f x) 0)) :named witness))(check-sat)(get-unsat-core)");
        assert_eq!(
            run(&source, "--competition=unsat-core"),
            "unsat\n(positive witness)\n"
        );
    }
}

#[test]
fn quantified_sat_checks_original_literal_kinds_in_local_scopes() {
    for (logic, sort, literal) in [
        ("LIA", "Int", "1"),
        ("LRA", "Real", "1.0"),
        ("NIA", "Int", "1"),
        ("NRA", "Real", "1.0"),
        ("UFLIA", "Int", "1"),
    ] {
        for body in [
            format!("(assert (exists ((|{literal}| {sort})) (and (= |{literal}| 5) (= x {literal}))))"),
            format!("(assert (not (forall ((|{literal}| {sort})) (not (and (= |{literal}| 5) (= x {literal}))))))"),
            format!("(assert (let ((|{literal}| 5)) (= x {literal})))(assert (exists ((z {sort})) (= z 5)))"),
            format!("(define-fun f ((|{literal}| {sort})) Bool (= x {literal}))(assert (f 5))(assert (exists ((z {sort})) (= z 5)))"),
        ] {
            let source = format!("(set-logic {logic})(declare-fun x () {sort})(assert (= x 5)){body}(check-sat)");
            for mode in ["--competition", "--competition=single-query"] {
                let answer = run(&source, mode);
                assert!(matches!(answer.as_str(), "unknown\n" | "unsat\n"), "{source}: {answer}");
            }
        }
    }
}

#[test]
fn universal_sat_prints_the_checked_model_and_only_defaults_unused_constants() {
    for (logic, sort, seven, eight, zero) in [
        ("LIA", "Int", "7", "8", "0"),
        ("LRA", "Real", "7.0", "8.0", "0.0"),
    ] {
        let source = format!(
            "(set-option :produce-models true)(set-logic {logic})\
             (declare-const c {sort})(declare-const unused {sort})\
             (define-fun f () {sort} (+ c 1))\
             (assert (! (= f {eight}) :named label))\
             (assert (forall ((x {sort})) (>= (+ x c) x)))\
             (check-sat)(get-model)(get-value (c unused))"
        );
        let output = run(&source, "--competition");
        assert!(output.starts_with("sat\n"), "{output}");
        assert!(
            output.contains(&format!("(define-fun |c| () {sort} {seven})")),
            "{output}"
        );
        assert!(
            output.contains(&format!("(define-fun |unused| () {sort} {zero})")),
            "{output}"
        );
        assert!(!output.contains("(define-fun |f|"), "{output}");
        assert!(!output.contains("(define-fun |label|"), "{output}");
        let compact: String = output.split_whitespace().collect();
        assert!(
            compact.contains(&format!("((c{seven})(unused{zero}))")),
            "{output}"
        );
    }
}

#[test]
fn alternating_sat_models_follow_the_live_push_pop_scope() {
    let source = "(set-logic LIA)(declare-const c Int)(assert (= c 7))\
        (assert (forall ((x Int)) (exists ((y Int)) (= y (+ x c)))))\
        (check-sat)(push 1)(assert (= c 8))(check-sat)(pop 1)(check-sat)";
    assert_eq!(run(source, "--competition"), "sat\nunsat\nsat\n");
}
