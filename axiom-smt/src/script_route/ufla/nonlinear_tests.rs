use super::tests::decide;
use super::*;
use crate::query::{CancellationToken, CheckLimits};

#[test]
fn nonlinear_function_models_are_judged_exactly() {
    for (logic, sort) in [
        ("QF_UFNIA", "Int"),
        ("QF_UFNRA", "Real"),
        ("UFNIA", "Int"),
        ("AUFNIRA", "Int"),
        ("UFNRA", "Real"),
    ] {
        let source = format!(
            "(declare-fun x () {sort})(declare-fun f ({sort}) {sort})\
             (assert (= (* x x) 4))(assert (> x 0))\
             (assert (= (f x) (* x x)))(assert (= (f 2) 4))"
        );
        let (decision, driver) = decide(logic, &source);
        assert_eq!(decision, Decision::Sat, "{logic}: {:?}", driver.reason());
        let model = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(model.contains("|f|"), "{model}");
    }
}

#[test]
fn nonlinear_array_models_are_judged_by_value() {
    for logic in ["QF_ANIA", "QF_AUFNIA", "AUFNIRA"] {
        let (decision, driver) = decide(
            logic,
            "(declare-fun x () Int)(declare-fun a () (Array Int Int))\
             (assert (> x 0))\
             (assert (= (select (store a x (* x x)) x) 4))\
             (assert (= (select a 2) 4))",
        );
        assert_eq!(decision, Decision::Sat, "{logic}: {:?}", driver.reason());
    }
}

#[test]
fn nonlinear_refutations_publish_no_unsat_evidence() {
    for (logic, sort) in [("QF_UFNIA", "Int"), ("QF_UFNRA", "Real")] {
        let (decision, driver) = decide(
            logic,
            &format!("(declare-fun x () {sort})(assert (< (* x x) 0))"),
        );
        assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
        assert_eq!(driver.unsat_level(), None);
        assert!(!driver.has_model());
    }
}

#[test]
fn nonlinear_logic_retains_existing_checked_linear_refutations() {
    for (logic, sort) in [("QF_UFNIA", "Int"), ("QF_UFNRA", "Real")] {
        let (decision, driver) = decide(
            logic,
            &format!(
                "(declare-fun x () {sort})(declare-fun y () {sort})\
                 (declare-fun f ({sort}) {sort})(assert (= x y))\
                 (assert (distinct (f x) (f y)))"
            ),
        );
        assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
        assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    }
}

#[test]
fn linear_logic_does_not_enter_nonlinear_search() {
    let (decision, driver) = decide(
        "QF_UFLRA",
        "(declare-fun x () Real)(assert (= (* x x) 4))(assert (> x 0))",
    );
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
}

#[test]
fn stopped_nonlinear_check_has_no_model_or_evidence() {
    let mut driver = Driver::new("QF_UFNIA").unwrap();
    let cancel = CancellationToken::new();
    cancel.cancel();
    let limits = CheckLimits {
        cancellation: Some(cancel),
        ..CheckLimits::default()
    };
    let decision = driver.check(Rc::new(CheckControl::new(&limits))).unwrap();
    assert_eq!(decision, Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn judge_rejects_false_products_function_tables_and_array_values() {
    let source = "(declare-fun x () Int)(declare-fun f (Int) Int)\
                  (declare-fun a () (Array Int Int))\
                  (assert (= (* x x) 4))(assert (= (f x) (* x x)))\
                  (assert (= (select a x) 4))";
    let mut reader = crate::reader::FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut commands = Vec::new();
    while let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() {
        commands.push(form.to_sexpr());
    }
    let commands: Vec<_> = commands.iter().collect();
    assert!(judge::judge(
        &commands,
        "((define-fun x () Int 2)(define-fun f ((k Int)) Int 4)\
          (define-fun a () (Array Int Int) ((as const (Array Int Int)) 4)))",
    )
    .is_ok());
    for model in [
        "((define-fun x () Int 3)(define-fun f ((k Int)) Int 9)\
          (define-fun a () (Array Int Int) ((as const (Array Int Int)) 4)))",
        "((define-fun x () Int 2)(define-fun f ((k Int)) Int 3)\
          (define-fun a () (Array Int Int) ((as const (Array Int Int)) 4)))",
        "((define-fun x () Int 2)(define-fun f ((k Int)) Int 4)\
          (define-fun a () (Array Int Int) ((as const (Array Int Int)) 3)))",
    ] {
        assert!(judge::judge(&commands, model).is_err());
    }
}

#[test]
fn quantified_nonlinear_datatype_models_use_the_checked_projection() {
    let (decision, driver) = decide(
        "UFDTNIA",
        "(declare-datatype Box ((box (field Int))))\
         (declare-fun b () Box)(declare-fun x () Int)\
         (declare-fun unused (Bool) Int)\
         (define-fun unused_quantifier () Bool (forall ((y Int)) false))\
         (assert (= b (box x)))(assert (= (* x x) 4))(assert (> x 0))",
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}
