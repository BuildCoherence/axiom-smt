use super::*;
use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader, Syntax};
use std::rc::Rc;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn model(source: &str, logic: &str, control: Rc<CheckControl>) -> ScriptModel {
    let mut script = ArithmeticScript::new(logic).unwrap();
    let mut reader = SExprReader::new("model.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let syntax = Syntax::from_tree(&form);
        script.command(syntax.root());
    }
    let (answer, model) = script.check_model(control);
    assert_eq!(answer, ScriptAnswer::Sat);
    model.unwrap()
}

#[test]
fn existential_judge_checks_explicit_witness_and_every_assertion() {
    let control = control();
    let good = model(
        "(declare-const k0 Real)(assert (= k0 (/ 1.0 3.0)))",
        "QF_LRA",
        Rc::clone(&control),
    );
    let wrong = model(
        "(declare-const k0 Real)(assert (= k0 0.0))",
        "QF_LRA",
        Rc::clone(&control),
    );
    let assertion = "(assert (exists ((x Real)) (= (* 3.0 x) 1.0)))";
    assert!(judge(assertion, RealSyntaxLogic::QfLra, &good, &control));
    assert!(!judge(assertion, RealSyntaxLogic::QfLra, &wrong, &control));
    assert!(!judge(
        &format!("{assertion}(assert false)"),
        RealSyntaxLogic::QfLra,
        &good,
        &control
    ));
    let missing = model("(assert true)", "QF_LRA", Rc::clone(&control));
    assert!(!judge(
        assertion,
        RealSyntaxLogic::QfLra,
        &missing,
        &control
    ));
    let wrong_sort = model(
        "(declare-const k0 Bool)(assert k0)",
        "QF_LIA",
        Rc::clone(&control),
    );
    assert!(!judge(
        assertion,
        RealSyntaxLogic::QfLra,
        &wrong_sort,
        &control
    ));
}

#[test]
fn existential_judge_rejects_universal_and_mixed_binders() {
    let control = control();
    let values = model(
        "(declare-const k0 Real)(declare-const k1 Real)(assert (= k0 2.0))(assert (= k1 2.0))",
        "QF_LRA",
        Rc::clone(&control),
    );
    for assertion in [
        "(assert (forall ((x Real)) (= x 2.0)))",
        "(assert (exists ((x Real)) (forall ((y Real)) (= x y))))",
        "(assert (not (exists ((x Real)) (= x 2.0))))",
        "(assert (= true (exists ((x Real)) (= x 2.0))))",
        "(assert (xor true (exists ((x Real)) (= x 2.0))))",
    ] {
        assert!(
            !judge(assertion, RealSyntaxLogic::QfLra, &values, &control),
            "{assertion}"
        );
    }
    assert!(judge(
        "(assert (not (forall ((x Real)) (not (= x 2.0)))))",
        RealSyntaxLogic::QfLra,
        &values,
        &control
    ));
}

#[test]
fn existential_judge_reads_original_literal_kinds_in_every_local_scope() {
    let control = control();
    for (logic, dialect, sort, literal) in [
        ("QF_LIA", RealSyntaxLogic::QfLia, "Int", "1"),
        ("QF_LRA", RealSyntaxLogic::QfLra, "Real", "1.0"),
        ("QF_NIA", RealSyntaxLogic::QfNia, "Int", "1"),
        ("QF_NRA", RealSyntaxLogic::QfNra, "Real", "1.0"),
        ("QF_LIA", RealSyntaxLogic::QfUflia, "Int", "1"),
    ] {
        let values = model(&format!("(declare-const v0 {sort})(declare-const k0 {sort})(assert (= v0 5))(assert (= k0 5))"), logic, Rc::clone(&control));
        for body in [
            format!("(assert (exists ((|{literal}| {sort})) (and (= |{literal}| 5) (= x {literal}))))"),
            format!("(assert (exists ((z {sort})) (and (= z 5) (let ((|{literal}| 5)) (= x {literal})))))"),
            format!("(assert (let ((|{literal}| 5)) (= x {literal})))(assert (exists ((z {sort})) (= z 5)))"),
            format!("(define-fun f ((|{literal}| {sort})) Bool (= x {literal}))(assert (f 5))(assert (exists ((z {sort})) (= z 5)))"),
        ] {
            let source = format!("(declare-const x {sort})(assert (= x 5)){body}");
            assert!(!judge(&source, dialect, &values, &control), "{logic}: {source}");
        }
    }
}

#[test]
fn existential_judge_preserves_implication_and_ite_polarities() {
    let control = control();
    let values = model(
        "(declare-const k0 Int)(assert (= k0 2))",
        "QF_LIA",
        Rc::clone(&control),
    );
    for (body, accepted) in [
        ("(=> (forall ((x Int)) (not (= x 2))) false)", true),
        ("(=> true (exists ((x Int)) (= x 2)))", true),
        ("(=> true true (exists ((x Int)) (= x 2)))", true),
        ("(=> (exists ((x Int)) (= x 2)) true)", false),
        ("(ite true (exists ((x Int)) (= x 2)) false)", true),
        ("(ite false false (exists ((x Int)) (= x 2)))", true),
        ("(ite (exists ((x Int)) (= x 2)) true false)", false),
        (
            "(not (ite true (forall ((x Int)) (not (= x 2))) true))",
            true,
        ),
    ] {
        assert_eq!(
            judge(
                &format!("(assert {body})"),
                RealSyntaxLogic::QfLia,
                &values,
                &control
            ),
            accepted,
            "{body}"
        );
    }
}

#[test]
fn existential_judge_keeps_scopes_sorts_and_nonlinear_values() {
    let control = control();
    let values = model("(declare-const v0 Int)(declare-const k0 Int)(declare-const k1 Int)(declare-const k2 Bool)(assert (= v0 7))(assert (= k0 2))(assert (= k1 3))(assert k2)", "QF_NIA", Rc::clone(&control));
    for source in [
        "(declare-const x Int)(assert (= x 7))(assert (exists ((x Int) (y Int) (b Bool)) (and b (= (* x y) 6))))",
        "(declare-const x Int)(assert (= x 7))(define-fun f ((a Int)) Bool (exists ((x Int)) (let ((old x)) (exists ((x Int)) (exists ((b Bool)) (and b (= old a) (= x 3)))))))(assert (f 2))",
    ] {
        assert!(judge(source, RealSyntaxLogic::QfNia, &values, &control), "{source}");
    }
    assert!(!judge(
        "(assert true)",
        RealSyntaxLogic::QfNia,
        &values,
        &control
    ));
    assert!(!judge(
        "(assert (exists ((x Int)) (= missing x)))",
        RealSyntaxLogic::QfNia,
        &values,
        &control
    ));
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(!judge(
        "(assert (exists ((x Int)) (= x 2)))",
        RealSyntaxLogic::QfNia,
        &values,
        &stopped
    ));
}
