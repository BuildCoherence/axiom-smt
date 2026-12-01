use super::*;
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn model(values: &[(&str, &'static str, &str)]) -> ScriptModel {
    ScriptModel::from_constants(
        values
            .iter()
            .map(|(name, sort, value)| (name.to_string(), *sort, value.to_string()))
            .collect(),
    )
}

fn accepts(source: &str, integer: bool, values: &[(&str, &'static str, &str)]) -> bool {
    check(source, integer, model(values), control()).is_some_and(|receipt| receipt.matches(source))
}

#[test]
fn universal_models_require_checked_counterquery_refutations() {
    assert!(accepts(
        "(set-logic QF_LIA)(assert (forall ((x Int)) (>= (+ x 1) x)))",
        true,
        &[]
    ));
    assert!(accepts(
        "(set-logic QF_LRA)(declare-const c Real)(assert (forall ((x Real)) (>= (+ x c) x)))",
        false,
        &[("v0", "Real", "2.0")]
    ));
    assert!(!accepts(
        "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
        true,
        &[]
    ));
    assert!(!accepts(
        "(set-logic QF_LRA)(declare-const c Real)(assert (forall ((x Real)) (>= (+ x c) x)))",
        false,
        &[("v0", "Real", "(- 1.0)")]
    ));
}

#[test]
fn nonlinear_universal_models_are_checked_with_their_pinned_parameters() {
    for (logic, sort, integer) in [("QF_NIA", "Int", true), ("QF_NRA", "Real", false)] {
        let source = format!("(set-logic {logic})(declare-const c {sort})(assert (forall ((x {sort})) (= (* x (+ x c)) (+ (* x x) x))))");
        assert!(accepts(&source, integer, &[("v0", sort, "1")]));
        assert!(!accepts(&source, integer, &[("v0", sort, "2")]));
    }
}

#[test]
fn nonlinear_ground_queries_cannot_change_the_numeric_family() {
    for (logic, integer) in [("QF_NRA", true), ("QF_NIA", false)] {
        let source = format!("(set-logic {logic})(assert true)");
        assert!(super::super::decide_ground(&source, integer, control()).is_err());
    }
}

#[test]
fn a_false_quantified_producer_model_is_refused_directly() {
    let source = "(set-logic QF_LRA)(declare-const a Real)(assert (forall ((y Real)) (=> (> y a) (> y 0))))(assert (< a 0))";
    let model = model(&[("v0", "Real", "(- 1.0)")]);
    assert!(counterquery(source, false, &model, &control()).is_some());
    assert!(check(source, false, model, control()).is_none());
}

#[test]
fn dependent_existential_witness_is_not_a_constant_model_value() {
    assert!(accepts(
        "(set-logic QF_LIA)(assert (forall ((x Int)) (exists ((y Int)) (= y (+ x 1)))))",
        true,
        &[]
    ));
    assert!(!accepts(
        "(set-logic QF_LIA)(assert (exists ((y Int)) (forall ((x Int)) (= y x))))",
        true,
        &[]
    ));
}

#[test]
fn counterquery_negates_the_whole_assertion_list_once() {
    for (source, expected) in [
        ("(set-logic QF_LIA)", "(assert (not true))"),
        ("(set-logic QF_LIA)(assert true)", "(assert (not true))"),
        (
            "(set-logic QF_LIA)(assert true)(assert false)",
            "(assert (not (and true false)))",
        ),
    ] {
        let query = counterquery(source, true, &model(&[]), &control()).unwrap();
        assert!(query.source.contains(expected), "{}", query.source);
    }
    assert!(check("(set-logic QF_LIA)", true, model(&[]), control()).is_none());
    assert!(!accepts(
        "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(assert (= x 2))",
        true,
        &[("v0", "Int", "1")]
    ));
}

#[test]
fn model_domain_is_exact_and_contains_no_definitions_or_labels() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(define-fun f () Int (+ x 1))(assert (= f 3))(assert (= x 5))";
    assert!(counterquery(source, true, &model(&[("v0", "Int", "5")]), &control()).is_some());
    for entries in [
        vec![("v0", "Int", "5"), ("f", "Int", "3")],
        vec![("v0", "Int", "5"), ("v1", "Int", "3")],
        vec![("f", "Int", "3")],
        vec![("v0", "Int", "5"), ("v0", "Int", "3")],
        vec![],
    ] {
        assert!(counterquery(source, true, &model(&entries), &control()).is_none());
    }
    assert!(!accepts(source, true, &[("v0", "Int", "5")]));
    let named = "(set-logic QF_LIA)(declare-const x Int)(assert (! (= x 1) :named label))";
    assert!(counterquery(
        named,
        true,
        &model(&[("v0", "Int", "1"), ("label", "Bool", "true")]),
        &control()
    )
    .is_none());
    assert!(counterquery(named, true, &model(&[("v0", "Int", "1")]), &control()).is_some());
}

#[test]
fn literal_models_reject_expressions_zero_denominators_and_open_values() {
    let source = "(set-logic QF_LRA)(declare-const x Real)(assert (= x x))";
    for value in [
        "(/ 1.0 0.0)",
        "(+ 1.0 1.0)",
        "x",
        "s0",
        "(/ x 0.0)",
        "(let ((x 1.0)) x)",
        "(- (- 1.0))",
        "(! 1.0 :named label)",
        "1.0)(set-info :status sat",
    ] {
        assert!(
            counterquery(source, false, &model(&[("v0", "Real", value)]), &control()).is_none(),
            "{value}"
        );
    }
    for value in ["0.0", "1.5", "(- 2.0)", "(/ 1.0 2.0)", "(- (/ 1.0 2.0))"] {
        assert!(
            counterquery(source, false, &model(&[("v0", "Real", value)]), &control()).is_some(),
            "{value}"
        );
    }
    assert!(counterquery(source, false, &model(&[("v0", "Int", "1")]), &control()).is_none());
    let integers = "(set-logic QF_LIA)(declare-const x Int)(assert (= x x))";
    for (sort, value) in [("Int", "1.5"), ("Int", "(/ 1 2)"), ("Bool", "true")] {
        assert!(counterquery(integers, true, &model(&[("v0", sort, value)]), &control()).is_none());
    }
}

#[test]
fn canonical_symbol_ids_prevent_name_capture() {
    let source = "(set-logic QF_LIA)(declare-const |x y| Int)(declare-const v0 Int)(declare-const k0 Int)(declare-const q0 Int)(declare-const s0 Int)(assert (forall ((z Int)) (and (= |x y| 5) (= v0 6) (= k0 7) (= q0 8) (= s0 9))))";
    let values = [
        ("v0", "Int", "5"),
        ("v1", "Int", "6"),
        ("v2", "Int", "7"),
        ("v3", "Int", "8"),
        ("v4", "Int", "9"),
    ];
    assert!(accepts(source, true, &values));
    let receipt = check(source, true, model(&values), control()).unwrap();
    let text = receipt.into_model().text();
    for (name, value) in [("x y", 5), ("v0", 6), ("k0", 7), ("q0", 8), ("s0", 9)] {
        assert!(text.contains(&format!("(define-fun |{name}| () Int {value})")));
    }
    assert!(!accepts(
        source,
        true,
        &[
            ("v0", "Int", "4"),
            ("v1", "Int", "6"),
            ("v2", "Int", "7"),
            ("v3", "Int", "8"),
            ("v4", "Int", "9")
        ]
    ));
    assert!(counterquery(source, true, &model(&[("x y", "Int", "5")]), &control()).is_none());
}

#[test]
fn shadowed_bound_and_let_names_do_not_fix_the_free_constant() {
    for body in [
        "(and (= x 1) (forall ((x Int)) (= x x)))",
        "(and (= x 1) (let ((x 2)) (= x 2)))",
    ] {
        let source = format!("(set-logic QF_LIA)(declare-const x Int)(assert {body})(assert (forall ((z Int)) (= z z)))");
        assert!(!accepts(&source, true, &[("v0", "Int", "0")]));
        assert!(accepts(&source, true, &[("v0", "Int", "1")]));
    }
}

#[test]
fn receipts_rebuild_the_exact_counterquery_for_the_live_scope() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 1))(assert (forall ((z Int)) (= z z)))";
    let mut receipt = check(source, true, model(&[("v0", "Int", "1")]), control()).unwrap();
    assert!(receipt.matches(source));
    assert!(!receipt.matches("(set-logic QF_LIA)(declare-const y Int)(assert (= y 1))(assert (forall ((z Int)) (= z z)))"));
    let popped = "(set-logic QF_LIA)(declare-const x Int)(assert (= x 2))(assert (forall ((z Int)) (= z z)))";
    assert!(!receipt.matches(popped));
    receipt.model = model(&[("v0", "Int", "2")]);
    assert!(!receipt.matches(source));
    assert!(!receipt.matches(popped));
}

#[test]
fn unsupported_functions_and_invalid_nonlinear_models_are_refused() {
    for source in [
        "(set-logic QF_UFLIA)(declare-const x Int)(assert (= x x))",
        "(set-logic QF_UFLRA)(declare-fun f (Real) Real)(assert (= (f 0.0) 0.0))",
    ] {
        assert!(counterquery(source, true, &model(&[("v0", "Int", "1")]), &control()).is_none());
    }
    assert!(check(
        "(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) 1))",
        true,
        model(&[("v0", "Int", "0")]),
        control()
    )
    .is_none());
    assert!(counterquery(
        "(set-logic QF_LIA)(declare-fun f (Int) Int)(assert true)",
        true,
        &model(&[("v0", "Int", "1")]),
        &control()
    )
    .is_none());
}

#[test]
fn nia_original_model_checks_keep_signed_euclidean_semantics() {
    let source = "(set-logic QF_NIA)(declare-const c Int)(assert (forall ((x Int)) (=> (= x (- 13)) (= (mod x (- 5)) c))))";
    assert!(accepts(source, true, &[("v0", "Int", "2")]));
    assert!(!accepts(source, true, &[("v0", "Int", "3")]));
}

#[test]
fn boolean_and_exact_signed_values_remain_typed() {
    assert!(accepts(
        "(set-logic QF_LIA)(declare-const b Bool)(assert (forall ((x Int)) (and b (= x x))))",
        true,
        &[("v0", "Bool", "true")]
    ));
    assert!(!accepts(
        "(set-logic QF_LIA)(declare-const b Bool)(assert (forall ((x Int)) (and b (= x x))))",
        true,
        &[("v0", "Bool", "false")]
    ));
    assert!(accepts(
        "(set-logic QF_LIA)(declare-const x Int)(assert (forall ((z Int)) (= x (- 3))))",
        true,
        &[("v0", "Int", "(- 3)")]
    ));
    assert!(accepts(
        "(set-logic QF_LRA)(declare-const x Real)(assert (forall ((z Real)) (= x (- (/ 1.0 2.0)))))",
        false,
        &[("v0", "Real", "(- (/ 1.0 2.0))")]
    ));
}

#[test]
fn zero_divisors_do_not_validate_planted_models() {
    let source = "(set-logic QF_LRA)(declare-const c Real)(assert (forall ((x Real)) (< (/ x c) (/ x 0.0))))";
    let values = [("v0", "Real", "0.0")];
    assert!(counterquery(source, false, &model(&values), &control()).is_some());
    assert!(!accepts(source, false, &values));
    assert!(!accepts(source, false, &[("v0", "Real", "(/ c 0.0)")]));
}

#[test]
fn cancelled_controls_cannot_publish_or_match_sat_receipts() {
    let source = "(set-logic QF_LIA)(assert (forall ((x Int)) (= x x)))";
    let token = crate::query::CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    }));
    let receipt = check(source, true, model(&[]), Rc::clone(&control)).unwrap();
    token.cancel();
    assert!(!receipt.matches(source));
    assert!(check(source, true, model(&[]), control).is_none());
}
