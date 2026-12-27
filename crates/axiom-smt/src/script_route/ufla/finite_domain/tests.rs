use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};
use crate::script_route::ScriptDriver;

fn forms(source: &str) -> Vec<crate::reader::SExpr> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(form.to_sexpr());
    }
    result
}

fn found(source: &str) -> Option<Model> {
    let forms = forms(source);
    let commands: Vec<_> = forms.iter().collect();
    let script = super::super::term::read(&commands, false).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let result = candidate(&script, &control);
    if let Some(model) = &result {
        let printed = super::super::model::print(&script, model).unwrap();
        super::super::judge::judge(&commands, &printed).unwrap();
    }
    result
}

const FUNCTION: &str = "(declare-fun f (Int) Int)";

#[test]
fn a_missing_function_row_leaves_a_finite_case_open() {
    let base = "(declare-fun f (Int Int) Int)
        (declare-fun x () Int)(declare-fun y () Int)(declare-fun z () Int)
        (assert (or (= x 1) (= 0 x)))(assert (or (= 1 y) (= y 0)))
        (assert (= (f 0 0) 1))(assert (= 2 (f 0 1)))(assert (= (f 1 1) 1))
        (assert (= z (f x y)))(assert (distinct z 1))(assert (distinct z 2))";
    for (extra, expected) in [
        ("", crate::script_route::Decision::Sat),
        (
            "(assert (or (= (f 1 0) 2) (= (f 1 0) 3)))",
            crate::script_route::Decision::Sat,
        ),
        (
            "(assert (= (f 1 0) 2))",
            crate::script_route::Decision::Unsat,
        ),
    ] {
        let source = format!("{base}{extra}");
        let (decision, _) = super::super::tests::decide("QF_UFLIA", &source);
        assert_eq!(decision, expected);
    }
}

#[test]
fn finite_lists_and_disequalities_produce_an_original_model() {
    let model = found(&format!(
        "{FUNCTION}(assert (= (f 0) 0))\
         (assert (or (= (f 1) 0) (= (f 1) 1)))\
         (assert (or (= (f 2) 0) (= (f 2) 1) (= (f 2) 2)))\
         (assert (distinct (f 0) (f 1) (f 2)))"
    ))
    .unwrap();
    let values: Vec<_> = model.functions["f"]
        .rows
        .iter()
        .map(|(_, value)| value)
        .collect();
    assert_eq!(
        values,
        vec![
            &Value::Number(0.into()),
            &Value::Number(1.into()),
            &Value::Number(2.into())
        ]
    );
}

#[test]
fn every_list_intersects_the_previous_lists() {
    let model = found(&format!(
        "{FUNCTION}(assert (or false (= (f 0) 0) (= (f 0) 1)))\
         (assert (or (= (f 0) 1) (= (f 0) 2)))"
    ))
    .unwrap();
    assert_eq!(model.functions["f"].rows[0].1, Value::Number(1.into()));
}

#[test]
fn congruence_unifies_the_domains_of_equal_arguments() {
    assert!(found(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (declare-fun f (Int) Int)\
         (assert (or (= x 0) (= x 1)))(assert (or (= y 0) (= y 1)))\
         (assert (= x y))(assert (= z 0))\
         (assert (or (= (f x) 0) (= (f x) 1)))\
         (assert (or (= (f y) 0) (= (f y) 1)))\
         (assert (not (= (f x) z)))"
    )
    .is_some());
}

#[test]
fn exhausted_or_contradictory_domains_give_no_candidate() {
    for body in [
        "(assert (= (f 0) 0))(assert (= (f 0) 1))",
        "(assert (= (f 0) 0))(assert (= (f 1) 0))(assert (distinct (f 0) (f 1)))",
        "(assert (= (f 0) 0))(assert (not (= (f 0) (f 0))))",
        "(assert (= 0 1))",
        "(assert false)",
        "(assert (or false false))",
    ] {
        assert!(found(&format!("{FUNCTION}{body}")).is_none(), "{body}");
    }
}

#[test]
fn unbounded_vertices_and_mixed_disjunctions_fall_through() {
    for body in [
        "(assert (distinct (f 0) (f 1)))",
        "(assert (or (= (f 0) 0) (= (f 1) 1)))",
        "(assert (> (f 0) 1))",
        "(assert (= (* (f 0) (f 0)) 4))",
        "(assert (not true))",
    ] {
        assert!(found(&format!("{FUNCTION}{body}")).is_none(), "{body}");
    }
}

#[test]
fn coincident_numeric_argument_tuples_cannot_have_two_results() {
    assert!(found(
        "(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)\
         (assert (= x 0))(assert (= y 0))\
         (assert (= (f x) 1))(assert (= (f y) 2))"
    )
    .is_none());
    assert!(found(
        "(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)\
         (assert (or (= x 0) (= x 1)))(assert (or (= y 0) (= y 1)))\
         (assert (= (f x) 1))(assert (= (f y) 2))"
    )
    .is_none());
}

#[test]
fn a_pre_cancelled_search_returns_no_candidate() {
    let forms = forms(&format!("{FUNCTION}(assert (= (f 0) 0))"));
    let commands: Vec<_> = forms.iter().collect();
    let script = super::super::term::read(&commands, false).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(candidate(&script, &control).is_none());
}

#[test]
fn irrelevant_declarations_keep_total_default_interpretations() {
    let model = found(
        "(declare-fun f (Int) Int)(declare-fun unused (Int) Int)\
         (declare-const flag Bool)(assert (and true (= (f 0) 2)))",
    )
    .unwrap();
    assert_eq!(model.constants["flag"], Value::Bool(false));
    assert!(model.functions["unused"].rows.is_empty());
}

#[test]
fn the_route_rejects_a_native_candidate_that_falsifies_an_original() {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            BAD_MODEL.set(false);
        }
    }
    BAD_MODEL.set(true);
    let _reset = Reset;
    let (decision, driver) =
        super::super::tests::decide("QF_UFIDL", "(declare-fun f (Int) Int)(assert (= (f 0) 7))");
    assert_eq!(decision, crate::script_route::Decision::Unknown);
    assert!(!driver.has_model());
    assert!(driver
        .reason()
        .unwrap()
        .starts_with("model refused by the judge:"));
}

#[test]
fn the_route_preserves_the_printed_function_model() {
    let (decision, driver) =
        super::super::tests::decide("QF_UFIDL", "(declare-fun f (Int) Int)(assert (= (f 0) 7))");
    assert_eq!(decision, crate::script_route::Decision::Sat);
    assert!(driver.has_model());
    let text = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(text.contains("(ite (= x!1 0) 7 0)"), "{text}");
}

#[test]
fn reversed_pins_equal_results_and_tautologies_keep_the_original_model() {
    assert!(found(
        "(declare-fun f (Int) Int)\
         (assert (or true (= (f 9) 3)))\
         (assert (= 2 (f 0)))(assert (= (f 1) (f 0)))"
    )
    .is_some());
}

#[test]
fn popped_constraints_do_not_enter_the_next_native_candidate() {
    use std::rc::Rc;
    let (decision, mut driver) =
        super::super::tests::decide("QF_UFIDL", "(declare-fun f (Int) Int)(assert (= (f 0) 7))");
    assert_eq!(decision, crate::script_route::Decision::Sat);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let original = driver.model(&control).unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    assert!(!driver.has_model());
    let mut reader = FormReader::new("test");
    reader.feed(b"(assert (= (f 0) 8))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(!driver.has_model());
    assert_eq!(
        driver.check(control.clone()).unwrap(),
        crate::script_route::Decision::Sat
    );
    assert_eq!(driver.model(&control).unwrap(), original);
}
