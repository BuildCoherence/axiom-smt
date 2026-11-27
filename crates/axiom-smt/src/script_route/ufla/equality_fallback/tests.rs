use super::super::Driver;
use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};
use std::time::Duration;

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("equality fallback test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn commands(driver: &mut Driver, source: &str) {
    for form in forms(source) {
        driver
            .command(Syntax::from_tree(&form).root(), &control())
            .unwrap();
    }
}

fn driver(logic: &str, source: &str) -> Driver {
    let mut driver = Driver::new(logic).unwrap();
    commands(&mut driver, source);
    driver
}

fn unknown(logic: &str, source: &str) {
    let mut driver = driver(logic, source);
    let control = control();
    assert_eq!(
        driver.check(control.clone()).unwrap(),
        Decision::Unknown,
        "{logic}: {source}"
    );
    assert!(control.poll().is_ok(), "{logic}: {source}");
    assert!(!driver.has_model(), "{source}");
    assert_eq!(driver.unsat_level(), None);
}

const NEAR_MISS_BUDGET: crate::engine::quantified::LoopBudget =
    crate::engine::quantified::LoopBudget {
        rounds: 20,
        lemmas: 64,
    };

fn near_miss_budget(run: impl FnOnce()) {
    super::super::super::equality::with_test_loop_budget(NEAR_MISS_BUDGET, run);
}

fn budget_unknown(logic: &str, source: &str) {
    let (_, observations) =
        super::super::super::equality::observe_test_loop(|| unknown(logic, source));
    assert_eq!(observations.len(), 1, "{logic}: {source}: {observations:?}");
    assert_eq!(
        observations[0].result, "Err(Unknown(LemmaBudget))",
        "{logic}: {source}: {observations:?}"
    );
    assert_eq!(observations[0].lemmas, NEAR_MISS_BUDGET.lemmas);
}

#[test]
fn near_miss_budget_still_checks_quantified_refutations() {
    near_miss_budget(|| {
        for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
            let mut driver = driver(
                logic,
                &format!("(assert (forall ((x {sort})) (distinct x 5)))"),
            );
            let control = control();
            let ((decision, calls), observations) =
                super::super::super::equality::observe_test_loop(|| {
                    count_calls(|| {
                        super::super::super::equality::with_probe_work(0, || {
                            driver.check(control.clone())
                        })
                    })
                });
            assert_eq!(decision.unwrap(), Decision::Unsat);
            assert_eq!(calls, 1);
            assert!(control.poll().is_ok());
            assert_eq!(observations.len(), 1);
            let observation = &observations[0];
            // Measured for each sort: two searched rounds and three emitted lemmas.
            assert_eq!((observation.rounds, observation.lemmas), (2, 3));
            assert_eq!(observation.result, "Ok(())");
            assert!(NEAR_MISS_BUDGET.rounds >= 10 * observation.rounds);
            assert!(NEAR_MISS_BUDGET.lemmas >= 10 * observation.lemmas);
        }
    });
}

#[test]
fn quantified_numeric_and_boolean_refutations_are_checked() {
    for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
        for source in [
            format!("(assert (forall ((x {sort})) (distinct x 5)))"),
            format!(
                "(declare-fun x () {sort})(declare-fun y () {sort})\
                     (assert (forall ((b Bool)) (= b (< x y))))"
            ),
        ] {
            let mut driver = driver(logic, &source);
            assert_eq!(
                driver.check(control()).unwrap(),
                Decision::Unsat,
                "{source}"
            );
            assert!(!driver.has_model());
            assert_eq!(driver.unsat_level(), None);
        }
    }
}

#[test]
fn zero_divisor_functions_do_not_refute_arithmetic_models() {
    // The positive refutation needs two rounds and three lemmas; 20/64 is at least tenfold.
    near_miss_budget(|| {
        budget_unknown(
            "UFNRA",
            "(assert (forall ((x Real)) (= (/ x 0.0) (+ x 1.0))))",
        );
        budget_unknown("UFNIA", "(assert (forall ((x Int)) (= (div x 0) (+ x 1))))");
        budget_unknown("UFNIA", "(assert (forall ((x Int)) (= (mod x 0) (+ x 1))))");
    });
}

#[test]
fn numeral_aliases_and_chained_comparisons_keep_their_models() {
    for source in [
        "(assert (= 1 1.0))(assert (forall ((x Real)) (= x x)))",
        "(assert (= 0.0 0.00))(assert (forall ((x Real)) (= x x)))",
        "(declare-fun x () Real)(assert (< 0 x 2))(assert (forall ((y Real)) (= y y)))",
    ] {
        unknown("UFNRA", source);
    }
}

#[test]
fn arithmetic_operations_remain_separate_functions() {
    // The positive refutation needs two rounds and three lemmas; 20/64 is at least tenfold.
    near_miss_budget(|| {
        budget_unknown(
            "UFNIA",
            "(assert (distinct 0 1))\
         (assert (forall ((x Int)) (and (= (+ x 0) x) (= (* x 0) 0)\
           (= (- x x) 0) (= (div x 1) x) (= (mod x 1) 0) (not (< x x)))))",
        );
        budget_unknown(
            "UFNRA",
            "(assert (< 0.0 1.0))\
         (assert (forall ((x Real)) (and (= (+ x 0.0) x) (= (* x 0.0) 0.0)\
           (= (- x x) 0.0) (= (/ x 1.0) x) (not (< x x)))))",
        );
    });
}

#[test]
fn infinite_domains_and_dependent_witnesses_are_not_exhausted() {
    // The positive refutation needs two rounds and three lemmas; 20/64 is at least tenfold.
    near_miss_budget(|| {
        for (logic, sort) in [("UFNIA", "Int"), ("UFNRA", "Real")] {
            budget_unknown(
                logic,
                &format!(
                    "(declare-fun f ({sort}) {sort})(declare-fun g ({sort}) {sort})\
                      (assert (forall ((x {sort})) (= (g (f x)) x)))\
                      (assert (forall ((x {sort})) (distinct (f x) 0)))"
                ),
            );
            budget_unknown(
                logic,
                &format!("(assert (forall ((x {sort})) (exists ((y {sort})) (distinct x y))))"),
            );
        }
    });
}

#[test]
fn mixed_sorts_in_integer_logic_supply_no_refutation() {
    unknown(
        "UFNIA",
        "(declare-fun i () Int)(declare-fun r () Real)\
         (assert (= (to_real i) r))(assert (forall ((x Int)) (= x x)))",
    );
}

#[test]
fn an_abstract_model_is_never_published_as_sat() {
    let mut driver = driver(
        "UFNIA",
        "(assert (= 0 1))(assert (forall ((x Int)) (= x x)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(!driver.has_model());
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn other_quantified_arithmetic_routes_do_not_enter_the_fallback() {
    for logic in ["ALIA", "ANIA"] {
        unknown(logic, "(assert (forall ((x Int)) (distinct x 5)))");
    }
}

#[test]
fn quantified_arrays_and_datatypes_keep_arithmetic_in_the_fallback() {
    for (logic, source) in [
        (
            "AUFNIRA",
            "(declare-fun a () (Array Int Int))\
             (assert (forall ((x Int)) (> (select a x) x)))\
             (assert (= (select a 0) 0))",
        ),
        (
            "UFDTNIA",
            "(declare-datatype Box ((box (value Int))))\
             (declare-fun f (Box) Int)\
             (assert (forall ((x Int)) (> (f (box x)) x)))\
             (assert (= (f (box 0)) 0))",
        ),
    ] {
        let mut driver = driver(logic, source);
        let (decision, calls) = count_calls(|| driver.check(control()));
        assert_eq!(decision.unwrap(), Decision::Unsat, "{logic}");
        assert_eq!(calls, 1, "{logic}");
        assert!(!driver.has_model(), "{logic}");
        assert_eq!(driver.unsat_level(), None, "{logic}");
    }
}

#[test]
fn quantified_array_and_datatype_fallbacks_follow_scopes_and_stops() {
    for logic in ["AUFNIRA", "UFDTNIA"] {
        let mut driver = driver(logic, "(declare-fun a () Int)");
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat, "{logic}");
        driver.push(Some(1)).unwrap().unwrap();
        commands(&mut driver, "(assert (forall ((x Int)) (distinct x 5)))");
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let cancelled = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        }));
        assert_eq!(
            driver.check(cancelled).unwrap(),
            Decision::Unknown,
            "{logic}"
        );
        assert!(!driver.has_model(), "{logic}");
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat, "{logic}");
        assert!(!driver.has_model(), "{logic}");
        driver.pop(Some(1)).unwrap().unwrap();
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat, "{logic}");
    }
}

#[test]
fn stopped_controls_cannot_publish_a_refutation() {
    let mut driver = driver("UFNIA", "(assert (forall ((x Int)) (distinct x 5)))");
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        ..CheckLimits::default()
    };
    let expired = Rc::new(CheckControl::with_test_clock(&limits, || {
        Duration::from_secs(2)
    }));
    assert_eq!(driver.check(expired).unwrap(), Decision::Unknown);
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let cancelled = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    }));
    assert_eq!(driver.check(cancelled).unwrap(), Decision::Unknown);
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}

#[test]
fn replay_rejects_unsupported_logic_and_commands() {
    assert!(!refuted("QF_UF", &[forms("(assert false)")], &control()));
    assert!(!refuted("UFNIA", &[forms("(check-sat)")], &control()));
    assert!(!refuted(
        "UFNIA",
        &[forms("(assert (forall ((x Int)) (< x true)))")],
        &control(),
    ));
}

#[test]
fn scoped_checks_discard_refutations_and_previous_models() {
    let mut driver = driver("UFNIA", "(declare-fun a () Int)");
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(2)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (distinct x 5)))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(!driver.has_model());
    assert!(driver.model(&control()).is_err());
    let term = forms("a").remove(0);
    let syntax = Syntax::from_tree(&term);
    assert!(driver.values(&[syntax.root()], &control()).is_err());
    driver.pop(Some(2)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (= x x)))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
}

#[test]
fn global_declarations_survive_popped_levels() {
    let mut driver = driver("UFNIA", "");
    driver.push(Some(1)).unwrap().unwrap();
    let declaration = forms("(declare-fun a () Int)").remove(0);
    driver
        .global_command(Syntax::from_tree(&declaration).root(), &control())
        .unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (distinct x a)))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}
