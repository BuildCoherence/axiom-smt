use std::io::Write;
use std::process::{Command, Output, Stdio};

fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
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

#[test]
fn integer_division_predicate_models_follow_euclidean_values_and_scopes() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_UFNIA)\
         (declare-fun x () Int)(declare-fun q () Int)(declare-fun r () Int)\
         (declare-fun p (Int) Bool)(push 1)(assert (= x (- 7)))\
         (assert (= q (div x 3)))(assert (= r (mod x 3)))(assert (p q))\
         (check-sat)(get-value (q r))(get-model)(pop 1)\
         (push 1)(assert (= x 7))(assert (= q (div x (- 3))))\
         (assert (= r (mod x (- 3))))(assert (p q))\
         (check-sat)(get-value (q r))(pop 1)(check-sat)",
        &[],
    );
    assert!(output.status.success(), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n((q (- 3)) (r 2))\n("), "{text}");
    assert!(text.contains("define-fun |p|"), "{text}");
    assert!(text.ends_with("sat\n((q (- 2)) (r 1))\nsat\n"), "{text}");
    assert!(output.stderr.is_empty());
}

#[test]
fn boolean_function_results_publish_checked_models_in_nonlinear_logics() {
    for (logic, sort) in [("QF_UFNIA", "Int"), ("QF_UFNRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-fun x () {sort})(declare-fun b () Bool)\
                 (declare-fun p ({sort}) Bool)(assert (= x 0))\
                 (assert (p x))(assert (= b (p x)))(check-sat)(get-value (b))(get-model)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n((b true))\n("), "{logic}: {text}");
        assert!(text.contains("define-fun |p|"), "{logic}: {text}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn boolean_function_models_follow_assertion_scopes() {
    for (logic, sort) in [("QF_UFNIA", "Int"), ("QF_UFNRA", "Real")] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-fun x () {sort})(declare-fun b () Bool)\
                 (declare-fun p ({sort}) Bool)(assert (= x 0))\
                 (push 1)(assert (p x))(assert (= b (p x)))\
                 (check-sat)(get-value (b))(pop 1)\
                 (push 1)(assert (not (p x)))(assert (= b (p x)))\
                 (check-sat)(get-value (b))(pop 1)(check-sat)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            "sat\n((b true))\nsat\n((b false))\nsat\n",
            "{logic}"
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn nonlinear_logics_answer_on_single_query_and_model_validation_tracks() {
    for (logic, sort) in [
        ("QF_UFNIA", "Int"),
        ("QF_UFNRA", "Real"),
        ("QF_ANIA", "Int"),
        ("QF_AUFNIA", "Int"),
    ] {
        let source = format!(
            "(set-logic {logic})(declare-fun x () {sort})\
             (assert (= (* x x) 4))(assert (> x 0))(check-sat)"
        );
        let output = transcript(
            &format!("(set-option :print-success false){source}"),
            &["--competition=single-query"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(output.stdout, b"sat\n", "{logic}");
        assert!(output.stderr.is_empty());
        let output = transcript(
            &format!("(set-option :print-success false)(set-option :produce-models true){source}(get-model)"),
            &["--competition=model-validation"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n("), "{logic}: {text}");
        assert!(text.contains("define-fun |x|"), "{logic}: {text}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn nonlinear_aliases_and_assertions_follow_incremental_scopes() {
    for logic in ["QF_UFNIA", "QF_ANIA", "QF_AUFNIA"] {
        let output = transcript(
            &format!(
                "(set-option :print-success true)(set-logic {logic})(define-sort N () Int)(declare-fun x () N)\
                 (assert (= (* x x) 4))(assert (> x 0))(check-sat)\
                 (push 1)(assert (< x 0))(check-sat)(pop 1)(check-sat)(exit)"
            ),
            &["--competition=incremental"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(output.stdout, b"success\nsuccess\nsuccess\nsuccess\nsuccess\nsuccess\nsat\nsuccess\nsuccess\nunknown\nsuccess\nsat\nsuccess\n", "{logic}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn nonlinear_unknown_retires_the_previous_model() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic QF_UFNRA)\
         (declare-fun x () Real)(assert (= (* x x) 4))(check-sat)\
         (assert (< (* x x) 0))(check-sat)(get-model)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\nunknown\n(error"), "{text}");
    assert!(text.contains("no current sat model"), "{text}");
    assert!(!text.contains("define-fun"), "{text}");
}

#[test]
fn quantified_function_counterexamples_publish_models_without_witness_constants() {
    for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
        let source = format!(
            "(set-option :print-success false)(set-logic {logic})\
             (declare-fun f ({sort}) {sort})\
             (assert (not (forall ((x {sort})) (= (f x) (* x x)))))(check-sat)"
        );
        let output = transcript(&source, &["--competition=single-query"]);
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(output.stdout, b"sat\n", "{logic}");
        assert!(output.stderr.is_empty());
        let source = source.replacen(
            "(set-logic",
            "(set-option :produce-models true)(set-logic",
            1,
        );
        let output = transcript(
            &format!("{source}(get-model)"),
            &["--competition=model-validation"],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n("), "{logic}: {text}");
        assert!(text.contains("define-fun |f|"), "{text}");
        assert!(!text.contains("ufla!w"), "{text}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn quantified_counterexample_models_expire_with_assertion_scopes() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic UFNIA)(declare-const a Int)\
         (assert (= a 2))(push 1)\
         (assert (not (forall ((x Int)) (= (* x x) a))))(check-sat)(get-value (a))\
         (pop 1)(check-sat)(get-value (a))(push 1)\
         (assert (not (forall ((x Int)) (= x x))))(check-sat)(get-model)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let last = if cfg!(feature = "certify") {
        "unsat"
    } else {
        "unknown"
    };
    assert!(
        text.starts_with(&format!("sat\n((a 2))\nsat\n((a 2))\n{last}\n(error")),
        "{text}"
    );
    assert!(text.contains("no current sat model"), "{text}");
}

#[test]
fn quantified_axiom_and_counterexample_supply_no_model() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic UFNIA)\
         (declare-fun f (Int) Int)\
         (assert (forall ((y Int)) (= (f y) 0)))\
         (assert (not (forall ((x Int)) (= (f x) 0))))\
         (check-sat)(get-model)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let answer = if cfg!(feature = "certify") {
        "unsat"
    } else {
        "unknown"
    };
    assert!(text.starts_with(&format!("{answer}\n(error")), "{text}");
    assert!(text.contains("no current sat model"), "{text}");
    assert!(!text.contains("define-fun"), "{text}");
}

#[test]
fn quantified_equality_refutations_require_a_certify_build() {
    for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
        let source =
            format!("(set-logic {logic})(assert (forall ((x {sort})) (distinct x 5)))(check-sat)");
        let output = transcript(&source, &[]);
        let expected = if cfg!(feature = "certify") {
            "unsat\n"
        } else {
            "unknown\n"
        };
        assert_eq!(output.stdout, expected.as_bytes(), "{logic}");
        assert!(output.stderr.is_empty());
    }
}

#[cfg(feature = "certify")]
#[test]
fn quantified_equality_refutations_retire_models_and_values() {
    let output = transcript(
        "(set-option :produce-models true)(set-logic UFNIA)(declare-fun a () Int)\
         (check-sat)(push 1)(assert (forall ((x Int)) (distinct x 5)))(check-sat)\
         (get-model)(get-value (a))(pop 1)(check-sat)(get-model)",
        &[],
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let answers: Vec<_> = text
        .lines()
        .filter(|line| matches!(*line, "sat" | "unsat" | "unknown"))
        .collect();
    assert_eq!(answers, ["sat", "unsat", "sat"], "{text}");
    assert_eq!(text.matches("no current sat model").count(), 2, "{text}");
    assert!(text.contains("define-fun |a|"), "{text}");
}

#[cfg(feature = "certify")]
#[test]
fn quantified_equality_replay_keeps_global_declarations_after_pop() {
    let output = transcript(
        "(set-option :global-declarations true)(set-logic UFNIA)(push 1)\
         (declare-fun a () Int)(pop 1)(assert (forall ((x Int)) (distinct x a)))(check-sat)",
        &[],
    );
    assert_eq!(output.stdout, b"unsat\n");
    assert!(output.stderr.is_empty());
}

#[cfg(feature = "certify")]
#[test]
fn popped_named_contradictions_do_not_reenter_equality_refutations() {
    for assertion in ["", "(assert n)"] {
        let output = transcript(
            &format!(
                "(set-option :global-declarations true)(set-logic UFNIA)(push 1)\
                 (assert (! (forall ((x Int)) (distinct x 5)) :named n))(pop 1)\
                 (assert (forall ((y Int)) (= y y))){assertion}(check-sat)"
            ),
            &[],
        );
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            !text.lines().any(|line| matches!(line, "sat" | "unsat")),
            "{text}"
        );
        if assertion.is_empty() {
            assert_eq!(text, "unknown\n");
        } else {
            assert!(
                text.starts_with("unknown\n") || text.starts_with("(error "),
                "{text}"
            );
        }
    }
}

#[test]
fn affine_proposals_restore_numeric_values_and_function_tables() {
    for (logic, sort, five) in [("QF_UFNIA", "Int", "5"), ("QF_UFNRA", "Real", "5.0")] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-fun x () {sort})(declare-fun f ({sort}) {sort})\
                 (assert (= (+ 10 (* (- 2) x)) 0))\
                 (assert (= (f x) 7))(assert (= (f 5) 7))\
                 (check-sat)(get-value (x))(get-model)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            text.starts_with(&format!("sat\n((x {five}))\n(")),
            "{logic}: {text}"
        );
        assert!(text.contains("define-fun |f|"), "{logic}: {text}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn affine_proposals_recompute_constants_after_scope_changes() {
    for (logic, sort, five, nine) in [
        ("QF_UFNIA", "Int", "5", "9"),
        ("QF_UFNRA", "Real", "5.0", "9.0"),
    ] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-fun x () {sort})(declare-fun f ({sort}) {sort})\
                 (push 1)(assert (= (+ 10 (* (- 2) x)) 0))(assert (= (f x) 7))\
                 (check-sat)(get-value (x))(pop 1)\
                 (push 1)(assert (= (+ 18 (* (- 2) x)) 0))(assert (= (f x) 11))\
                 (check-sat)(get-value (x))(pop 1)(check-sat)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            format!("sat\n((x {five}))\nsat\n((x {nine}))\nsat\n"),
            "{logic}"
        );
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn ground_function_values_remain_visible_after_arithmetic_substitution() {
    for (logic, sort, four) in [("QF_UFNIA", "Int", "4"), ("QF_UFNRA", "Real", "4.0")] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-const y {sort})(declare-fun f ({sort}) {sort})\
                 (assert (= (f 0) 3))(assert (= (* (f 0) y) 12))\
                 (check-sat)(get-value (y))(get-model)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(
            text.starts_with(&format!("sat\n((y {four}))\n(")),
            "{logic}: {text}"
        );
        assert!(text.contains("define-fun |f|"), "{logic}: {text}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn ground_function_points_expire_with_their_assertion_scopes() {
    for (logic, sort, four, five) in [
        ("QF_UFNIA", "Int", "4", "5"),
        ("QF_UFNRA", "Real", "4.0", "5.0"),
    ] {
        let output = transcript(
            &format!(
                "(set-option :produce-models true)(set-logic {logic})\
                 (declare-const y {sort})(declare-fun f ({sort}) {sort})\
                 (push 1)(assert (= (f 0) 3))(assert (= (* (f 0) y) 12))\
                 (check-sat)(get-value (y))(pop 1)\
                 (push 1)(assert (= (f 0) 5))(assert (= (* (f 0) y) 25))\
                 (check-sat)(get-value (y))(pop 1)(check-sat)"
            ),
            &[],
        );
        assert!(output.status.success(), "{logic}: {output:?}");
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            format!("sat\n((y {four}))\nsat\n((y {five}))\nsat\n"),
            "{logic}"
        );
        assert!(output.stderr.is_empty());
    }
}
