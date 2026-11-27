use super::judge;
use crate::reader::{FormReader, ReadOutcome};

fn judged(source: &str, model: &str) -> Result<(), String> {
    let mut reader = FormReader::new("judge");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    judge(&forms.iter().collect::<Vec<_>>(), model)
}

#[test]
fn exceptional_definitions_apply_only_at_zero() {
    for (operator, sort, ordinary) in [
        ("div", "Int", "4"),
        ("mod", "Int", "0"),
        ("/", "Real", "4.0"),
    ] {
        let source =
            format!("(assert (= ({operator} 5 0) 7)) (assert (= ({operator} 8 2) {ordinary}))");
        let model = format!("((define-fun {operator} ((n {sort}) (d {sort})) {sort} 7))");
        assert!(judged(&source, &model).is_ok(), "{operator}");
        assert!(judged(&format!("{source} (assert (= ({operator} 5 0) 8))"), &model).is_err());
        assert!(judged(&source, "()").is_err());
    }
}

#[test]
fn exceptional_rows_are_congruent_and_defaulted() {
    let model = "((define-fun div ((n Int) (d Int)) Int (ite (= n 5) 7 3)))";
    assert!(judged(
        "(assert (= (div (+ 2 3) 0) 7)) (assert (= (div 6 0) 3))",
        model
    )
    .is_ok());
    assert!(judged(
        "(assert (= (div 5 0) 7)) (assert (= (div (+ 2 3) 0) 8))",
        model
    )
    .is_err());
    for invalid in [
        "((define-fun div ((n Int)) Int 7))",
        "((define-fun div ((n Bool) (d Int)) Int 7))",
        "((define-fun div ((n Int) (d Int)) Bool true))",
        "((define-fun div ((n Int) (d Int)) Int 7) (define-fun div ((n Int) (d Int)) Int 8))",
    ] {
        assert!(judged("(assert (= (div 5 0) 7))", invalid).is_err());
    }
}

#[test]
fn quoted_operator_functions_keep_their_own_interpretation() {
    let source = "(declare-fun |div| (Bool) Int) (assert (= (|div| true) 9)) (assert (= (div true) 9)) (assert (= (mod 8 0) 7))";
    let model = "((define-fun |div| ((n Bool)) Int 9) (define-fun mod ((n Int) (d Int)) Int 7))";
    assert!(judged(source, model).is_ok());
    let arithmetic = "((define-fun div ((n Int) (d Int)) Int 7))";
    assert!(judged(
        "(assert (= (|div| 8 0) 7)) (assert (= (|div| 8 2) 4))",
        arithmetic
    )
    .is_ok());
    assert!(judged("(assert (= (|div| 8 2) 9))", arithmetic).is_err());
    let ambiguous =
        "((define-fun |div| ((n Int) (d Int)) Int 9) (define-fun div ((n Int) (d Int)) Int 7))";
    assert!(judged("(assert (= (div 8 0) 7))", ambiguous).is_err());
}

#[test]
fn recursive_exceptional_interpretations_are_rejected() {
    for model in [
        "((define-fun div ((n Int) (d Int)) Int (div n d)))",
        "((define-fun div ((n Int) (d Int)) Int (mod n d)) (define-fun mod ((n Int) (d Int)) Int (div n d)))",
    ] {
        assert!(judged("(assert (= (div 5 0) 7))", model).is_err());
    }
}
