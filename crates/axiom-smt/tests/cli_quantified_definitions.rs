use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(script: &str, competition: bool) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_axiom-smt"));
    if competition {
        command.arg("--competition");
    }
    let mut child = command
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

fn same_as_direct(definitions: &str, call: &str, body: &str) {
    let prefix = "(set-logic UF)(declare-sort U 0)(declare-const a U)(declare-fun P (U) Bool)";
    for competition in [false, true] {
        let direct = run(&format!("{prefix}(assert {body})(check-sat)"), competition);
        let expanded = run(
            &format!("{prefix}{definitions}(assert {call})(check-sat)"),
            competition,
        );
        assert!(expanded.status.success(), "{expanded:?}");
        assert!(expanded.stderr.is_empty(), "{expanded:?}");
        assert_eq!(expanded.stdout, direct.stdout, "{definitions} {call}");
        if cfg!(feature = "certify") {
            assert_eq!(expanded.stdout, b"sat\n");
        } else {
            assert!(matches!(
                expanded.stdout.as_slice(),
                b"unknown\n" | b"unsat\n"
            ));
        }
    }
}

#[test]
fn quantified_definition_minimal_matches_direct() {
    same_as_direct(
        "(define-fun q () Bool (forall ((x U)) (= x x)))",
        "q",
        "(forall ((x U)) (= x x))",
    );
}

#[test]
fn quantified_definition_nested_shadowing_matches_direct() {
    same_as_direct(
        "(define-fun q () Bool (forall ((x U) (y U)) (exists ((x U)) (= x y))))",
        "q",
        "(forall ((x U) (y U)) (exists ((x U)) (= x y)))",
    );
}

#[test]
fn quantified_definition_parameters_and_calls_match_direct() {
    same_as_direct("(define-fun f ((x U)) Bool (forall ((y U)) (= x y)))(define-fun q () Bool (exists ((y U)) (f y)))", "q", "(exists ((y U)) (forall ((z U)) (= y z)))");
    same_as_direct(
        "(define-fun f ((x U)) Bool (forall ((x U)) (= x x)))",
        "(f a)",
        "(forall ((x U)) (= x x))",
    );
}

#[test]
fn quantified_definition_let_values_and_patterns_match_direct() {
    same_as_direct(
        "(define-fun f ((x U)) Bool (forall ((y U)) (let ((z y) (v x)) (exists ((w U)) (= z v)))))",
        "(f a)",
        "(forall ((y U)) (exists ((w U)) (= y a)))",
    );
    same_as_direct(
        "(define-fun q () Bool (forall ((x U)) (! (P x) :pattern ((P x)) :qid q)))",
        "q",
        "(forall ((x U)) (! (P x) :pattern ((P x)) :qid q))",
    );
}

#[test]
fn quantified_definition_scope_is_restored_on_pop() {
    let output = run("(set-logic UF)(declare-sort U 0)(define-fun q () Bool true)(push 1)(define-fun r () Bool (forall ((x U)) (= x x)))(assert r)(check-sat)(pop 1)(assert q)(check-sat)(assert r)", false);
    let text = String::from_utf8(output.stdout).unwrap();
    let prefix = if cfg!(feature = "certify") {
        "sat\nsat\n"
    } else {
        "unknown\nsat\n"
    };
    assert!(text.starts_with(prefix), "{text}");
    assert!(text.contains("UnknownSymbol(\"\"r\"\")"), "{text}");
}

#[test]
fn quantified_definition_named_use_matches_direct() {
    same_as_direct(
        "(define-fun q () Bool (forall ((x U)) (P x)))",
        "(! q :named n)",
        "(! (forall ((x U)) (P x)) :named n)",
    );
}

#[test]
fn quantified_definition_refutation_uses_the_existing_checker() {
    let prefix = "(set-logic UF)(declare-sort U 0)(declare-const a U)(declare-fun P (U) Bool)";
    for competition in [false, true] {
        let direct = run(
            &format!("{prefix}(assert (forall ((x U)) (P x)))(assert (not (P a)))(check-sat)"),
            competition,
        );
        let expanded = run(&format!("{prefix}(define-fun q () Bool (forall ((x U)) (P x)))(assert q)(assert (not (P a)))(check-sat)"), competition);
        assert!(expanded.status.success(), "{expanded:?}");
        assert!(expanded.stderr.is_empty(), "{expanded:?}");
        assert_eq!(expanded.stdout, direct.stdout);
        assert_eq!(
            expanded.stdout,
            if cfg!(feature = "certify") {
                b"unsat\n".as_slice()
            } else {
                b"unknown\n".as_slice()
            }
        );
    }
}

#[test]
fn quantified_definition_unused_sat_model_and_value_are_safe() {
    let output = run("(set-option :produce-models true)(set-logic UF)(declare-sort U 0)(declare-const p Bool)(define-fun q () Bool (forall ((x U)) (= x x)))(assert p)(check-sat)(get-model)(get-value (q))(get-value (p))", false);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n("), "{text}");
    assert!(text.contains("define-fun |p| () Bool true"), "{text}");
    assert!(!text.contains("define-fun |q|"), "{text}");
    assert!(text.contains("(error"), "{text}");
    assert!(text.ends_with("((p true))\n"), "{text}");
}

#[test]
fn quantified_boolean_definition_is_not_evaluated_as_a_ground_value() {
    let output = run("(set-option :produce-models true)(set-logic UF)(define-fun q () Bool (forall ((b Bool)) b))(check-sat)(get-model)(get-value (q))", false);
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.starts_with("sat\n("), "{text}");
    assert_eq!(
        text.lines()
            .filter(|line| line.starts_with("(error"))
            .count(),
        1,
        "{text}"
    );
    assert!(!text.contains("((q "), "{text}");
}

#[test]
fn quantified_definition_rejects_invalid_binders_and_bodies() {
    for (logic, body) in [
        ("QF_UF", "(forall ((x U)) (= x x))"),
        ("UF", "(forall () true)"),
        ("UF", "(forall ((x U)))"),
        ("UF", "(forall x true)"),
        ("UF", "(forall (x) true)"),
        ("UF", "(forall ((x U Bool)) true)"),
        ("UF", "(forall (((x) U)) true)"),
        ("UF", "(forall ((:x U)) true)"),
        ("UF", "(forall ((x (U))) true)"),
        ("UF", "(forall ((x U) (x U)) true)"),
        ("UF", "(forall ((true U)) true)"),
        ("UF", "(forall ((x Missing)) true)"),
        ("UF", "(forall ((x U)) x)"),
        ("UF", "(forall ((x U)) (x x))"),
        ("UF", "(forall ((x U)) missing)"),
        ("UF", "(forall ((x U)) (! true :pattern ()))"),
        ("UF", "(forall ((x U)) (! x :pattern (x)))"),
        ("UF", "(forall ((x U)) (! true))"),
        ("UF", "(forall ((x U)) (! true :pattern))"),
        ("UF", "(forall ((x U)) (! true :pattern foo))"),
        ("UF", "(forall ((x U)) (! true qid))"),
        ("UF", "(forall ((x U)) (! true (:qid q)))"),
        ("UF", "(forall ((x U)) (! true :named n))"),
    ] {
        let output = run(
            &format!("(set-logic {logic})(declare-sort U 0)(define-fun q () Bool {body})"),
            true,
        );
        assert!(!output.status.success(), "{body}: {output:?}");
        assert_eq!(output.stdout, b"(error \"command failed\")\n", "{body}");
    }
}
