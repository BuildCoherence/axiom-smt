//! A SAT model of the arithmetic logics defines every declared constant of the live levels: one
//! the live assertions reach only through a `let` binding no body uses, and one no live assertion
//! names at all, get a value, so the Model Validation track's validator finds no undefined
//! constant; `get-value` answers for both, and a constant popped with its level is gone.

use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

fn transcript(script: &str) -> Vec<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    let output = child.wait_with_output().unwrap();
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}

/// `(logic, sort, an assertion over x that reaches y only through an unused let binding)`.
const LOGICS: [(&str, &str, &str); 4] = [
    ("QF_LRA", "Real", "(assert (let ((b (> y 0.0))) (> x 0.0)))"),
    (
        "QF_RDL",
        "Real",
        "(assert (let ((b (> (- y x) 0.0))) (> (- x z) 0.0)))",
    ),
    ("QF_LIA", "Int", "(assert (let ((b (> y 0))) (> x 0)))"),
    (
        "QF_IDL",
        "Int",
        "(assert (let ((b (> (- y x) 0))) (> (- x z) 0)))",
    ),
];

#[test]
fn every_declared_constant_has_a_model_value() {
    for (logic, sort, assertion) in LOGICS {
        let script = format!(
            "(set-option :produce-models true)(set-logic {logic})\
             (declare-fun x () {sort})(declare-fun y () {sort})(declare-fun z () {sort})\
             (declare-const unused {sort})(declare-fun flag () Bool)\
             {assertion}(check-sat)(get-model)(get-value (y unused flag))"
        );
        let lines = transcript(&script);
        assert_eq!(
            lines.first().map(String::as_str),
            Some("sat"),
            "{logic}: {lines:?}"
        );
        for name in ["x", "y", "z", "unused"] {
            assert!(
                lines.iter().any(|line| line
                    .trim()
                    .starts_with(&format!("(define-fun |{name}| () {sort} "))),
                "{logic}: {name} has no model value: {lines:?}"
            );
        }
        assert!(
            lines
                .iter()
                .any(|line| line.trim() == "(define-fun |flag| () Bool false)"),
            "{logic}: flag has no model value: {lines:?}"
        );
        let values = lines.last().unwrap();
        assert!(
            values.starts_with("((y ")
                && values.contains("(unused ")
                && values.contains("(flag false)"),
            "{logic}: {values}"
        );
    }
}

#[test]
fn a_popped_constant_leaves_the_model() {
    for (logic, sort, _) in LOGICS {
        let zero = if sort == "Int" { "0" } else { "0.0" };
        let script = format!(
            "(set-option :produce-models true)(set-logic {logic})(declare-fun x () {sort})\
             (push 1)(declare-fun gone () {sort})(pop 1)\
             (assert (> x {zero}))(check-sat)(get-model)"
        );
        let lines = transcript(&script);
        assert_eq!(
            lines.first().map(String::as_str),
            Some("sat"),
            "{logic}: {lines:?}"
        );
        assert!(
            !lines.iter().any(|line| line.contains("|gone|")),
            "{logic}: {lines:?}"
        );
        assert!(
            lines.iter().any(|line| line.contains("|x|")),
            "{logic}: {lines:?}"
        );
    }
}
