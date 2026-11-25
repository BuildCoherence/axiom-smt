use super::*;
use crate::reader::{FormReader, ReadOutcome};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn datatype_names(driver: &Driver) -> Result<Vec<String>, String> {
    driver.datatype_core(&CheckLimits::default(), None).unwrap()
}

#[test]
fn combined_datatype_core_deletes_redundant_names_in_each_target_logic() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFBVDT"] {
        let mut driver = driver(
            logic,
            "(declare-datatype D ((A) (B)))\
             (assert (! (= A B) :named |conflict name|))\
             (assert (! true :named spare))",
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        assert_eq!(datatype_names(&driver).unwrap(), vec!["|conflict name|"]);
        assert_eq!(datatype_names(&driver).unwrap(), vec!["|conflict name|"]);
    }
}

#[test]
fn combined_datatype_core_preserves_background_and_necessary_members() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFBVDT"] {
        for (body, expected) in [
            (
                "(assert (= x A))\
                 (assert (! (= x B) :named conflict))\
                 (assert (! true :named spare))",
                vec!["conflict"],
            ),
            ("(assert (= A B))(assert (! true :named spare))", vec![]),
            (
                "(assert (! (= x A) :named first))\
                 (assert (! (= y B) :named second))\
                 (assert (! (= x y) :named third))",
                vec!["first", "second", "third"],
            ),
        ] {
            let mut driver = driver(
                logic,
                &format!(
                    "(declare-datatype D ((A) (B)))\
                     (declare-const x D)(declare-const y D){body}"
                ),
            );
            assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
            assert_eq!(datatype_names(&driver).unwrap(), expected);
        }
    }
}

#[test]
fn combined_datatype_core_leaves_other_logic_routes_unchanged() {
    for logic in ["QF_LIRA", "QF_NIRA", "QF_UFDTNIA"] {
        let mut driver = driver(
            logic,
            "(declare-datatype D ((A) (B)))\
             (assert (! (= A B) :named conflict))\
             (assert (! true :named spare))",
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        assert_eq!(datatype_names(&driver).unwrap(), vec!["conflict", "spare"]);
    }
}

#[test]
fn combined_datatype_core_refuses_undecided_named_alias_sources() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFBVDT"] {
        let mut driver = driver(
            logic,
            "(declare-datatype D ((A) (B)))\
             (assert (! true :named |owner name|))\
             (assert |owner name|)\
             (assert (! (= A B) :named conflict))\
             (assert (! true :named spare))",
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(datatype_names(&driver).is_err());
    }
}

#[test]
fn combined_datatype_core_requires_current_and_fresh_checked_unsat() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFBVDT"] {
        let mut driver = driver(
            logic,
            "(declare-datatype D ((A) (B)))\
             (assert (! (= A B) :named conflict))\
             (assert (! true :named spare))",
        );
        assert!(datatype_names(&driver).is_err());
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        assert!(driver
            .datatype_core(
                &CheckLimits {
                    timeout: Some(std::time::Duration::ZERO),
                    ..CheckLimits::default()
                },
                None,
            )
            .unwrap()
            .is_err());
        let stopped = crate::query::CancellationToken::new();
        stopped.cancel();
        assert!(driver
            .datatype_core(
                &CheckLimits {
                    cancellation: Some(stopped),
                    ..CheckLimits::default()
                },
                None,
            )
            .unwrap()
            .is_err());
        let mut other = self::driver(
            logic,
            "(declare-datatype D ((A) (B)))\
             (assert (! (= A A) :named satisfiable))",
        );
        driver.levels = std::mem::take(&mut other.levels);
        assert!(datatype_names(&driver).is_err());
    }
}

fn commands(driver: &mut Driver, source: &str) {
    let mut reader = FormReader::new("core-test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
}

fn driver(logic: &str, source: &str) -> Driver {
    let mut driver = Driver::new(logic).unwrap();
    driver.cores = true;
    commands(&mut driver, source);
    driver
}

fn core(driver: &Driver) -> Result<Vec<String>, String> {
    driver.release_core(&CheckLimits::default(), None)
}

fn checked(driver: &mut Driver) {
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(driver.native.is_none());
}

fn congruence(sort: &str) -> String {
    format!(
        "(declare-fun x () {sort})(declare-fun y () {sort})(declare-fun f ({sort}) {sort})\
         (assert (! (= x y) :named equal))\
         (assert (! (> (+ (f x) (* 2 (f y))) 3) :named lower))\
         (assert (! (<= (f x) 1) :named upper))\
         (assert (! true :named spare))"
    )
}

#[test]
fn linear_core_mode_uses_existing_checked_refinements() {
    for logic in ["QF_UFLIA", "QF_UFLRA", "QF_UFIDL", "QF_AUFLIA"] {
        assert_eq!(
            Driver::with_cores(logic).is_some(),
            cfg!(feature = "certify")
        );
    }
    for logic in ["QF_ALIA", "QF_LIA", "QF_UFNIA", "QF_UFNRA"] {
        assert!(Driver::with_cores(logic).is_none());
    }
    for (logic, sort) in [
        ("QF_UFLIA", "Int"),
        ("QF_UFLRA", "Real"),
        ("QF_AUFLIA", "Int"),
    ] {
        let mut driver = driver(logic, &congruence(sort));
        checked(&mut driver);
        assert_eq!(core(&driver).unwrap(), vec!["equal", "lower", "upper"]);
    }
}

#[test]
fn linear_core_replays_fractional_real_and_integer_only_refutations() {
    for (logic, source, expected) in [
        (
            "QF_UFLRA",
            "(declare-fun f (Real) Real)\
             (assert (! (> (f 0.0) (/ 1.0 2.0)) :named lower))\
             (assert (! (<= (* 2.0 (f 0.0)) 1.0) :named upper))\
             (assert (! true :named spare))",
            vec!["lower", "upper"],
        ),
        (
            "QF_UFLIA",
            "(declare-fun f (Int) Int)\
             (assert (! (= (* 2 (f 0)) 1) :named odd))\
             (assert (! true :named spare))",
            vec!["odd"],
        ),
    ] {
        let mut driver = driver(logic, source);
        checked(&mut driver);
        assert_eq!(core(&driver).unwrap(), expected);
    }
}

#[test]
fn linear_core_replays_unnamed_background_and_whole_list() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        for (body, expected) in [
            (
                "(assert (> x 0))(assert (<= x 0))(assert (! true :named spare))",
                vec![],
            ),
            (
                "(assert (> x 0))(assert (! (<= x 0) :named needed))",
                vec!["needed"],
            ),
            ("(assert (> x 0))(assert (<= x 0))", vec![]),
        ] {
            let mut driver = driver(logic, &format!("(declare-fun x () {sort}){body}"));
            checked(&mut driver);
            assert_eq!(core(&driver).unwrap(), expected);
        }
    }
}

#[test]
fn linear_core_preserves_quoted_referenced_owners_and_duplicate_terms() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let mut driver = driver(
            logic,
            &format!(
                "(declare-fun x () {sort})\
                 (assert (! (! (> x 0) :named alias) :named |outer owner|))\
                 (assert (! (not alias) :named opposite))\
                 (assert (! true :named spare))"
            ),
        );
        checked(&mut driver);
        assert_eq!(core(&driver).unwrap(), vec!["|outer owner|", "opposite"]);

        let mut driver = self::driver(
            logic,
            &format!(
                "(declare-fun x () {sort})\
                 (assert (! (> x 0) :named first))\
                 (assert (! (> x 0) :named second))\
                 (assert (! (<= x 0) :named opposite))"
            ),
        );
        checked(&mut driver);
        let names = core(&driver).unwrap();
        assert_eq!(names.len(), 2);
        assert!(names.iter().any(|name| name == "opposite"));
        assert!(names.iter().any(|name| name == "first" || name == "second"));
    }
}

#[test]
fn linear_core_refuses_stale_sat_unknown_ambiguous_and_stopped_queries() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let mut driver = driver(logic, &congruence(sort));
        assert!(core(&driver).is_err());
        checked(&mut driver);
        driver.invalidate_refutation();
        assert!(core(&driver).is_err());
        checked(&mut driver);
        assert!(driver.push(Some(0)).unwrap().is_ok());
        assert!(core(&driver).is_err());
        checked(&mut driver);
        assert!(driver.pop(Some(0)).unwrap().is_ok());
        assert!(core(&driver).is_err());
        checked(&mut driver);
        assert!(driver
            .release_core(
                &CheckLimits {
                    timeout: Some(std::time::Duration::ZERO),
                    ..CheckLimits::default()
                },
                None
            )
            .is_err());
        assert_eq!(core(&driver).unwrap(), vec!["equal", "lower", "upper"]);
        for body in [
            "(assert true)",
            "(declare-sort U 0)(declare-fun a () U)(assert (= a a))",
            "(assert (! false :named same))(assert (! true :named |same|))",
        ] {
            let mut other = self::driver(logic, body);
            other.check(control()).unwrap();
            assert!(core(&other).is_err());
        }
    }
}

#[test]
fn linear_core_requires_fresh_unsat_for_every_replayed_subset() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        for after in [
            format!("(declare-fun x () {sort})(assert (! (> x 0) :named only))"),
            format!("(declare-fun x () {sort})(assert (! (= (* x x) (- 1)) :named only))"),
            "(declare-sort U 0)(declare-fun a () U)(assert (! (= a a) :named only))".into(),
        ] {
            let mut driver = driver(logic, &congruence(sort));
            checked(&mut driver);
            let mut changed = self::driver(logic, &after);
            driver.levels = std::mem::take(&mut changed.levels);
            assert!(core(&driver).is_err());
        }
    }
}

#[test]
fn linear_core_rechecks_round_admission_and_recovers_after_rejection() {
    fn add_assertion(_: &mut term::Script, text: &mut String, _: &mut [term::Id]) {
        text.push_str("(assert false)");
    }
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let mut driver = driver(logic, &congruence(sort));
        checked(&mut driver);
        refine::tamper::set(Some(add_assertion));
        let rejected = core(&driver);
        refine::tamper::set(None);
        assert!(rejected.is_err());
        assert_eq!(core(&driver).unwrap(), vec!["equal", "lower", "upper"]);
    }
}

#[test]
fn difference_core_refutes_and_shrinks_strict_cycles_with_full_evidence() {
    for terms in [("x", "y"), ("(f x)", "(f y)")] {
        let mut driver = driver(
            "QF_UFIDL",
            &format!(
                "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)\
                 (assert (! (< (- {} {}) 0) :named a))\
                 (assert (! (< (- {} {}) 0) :named b))\
                 (assert (! true :named spare))",
                terms.0, terms.1, terms.1, terms.0,
            ),
        );
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Full));
        assert!(driver.native.as_ref().unwrap().current(&control()));
        assert_eq!(core(&driver).unwrap(), vec!["a", "b"]);
    }
}

#[test]
fn difference_core_replays_unnamed_background_and_empty_selections() {
    for (body, expected) in [
        (
            "(assert (< x 0))(assert (! (>= x 0) :named needed))\
             (assert (! true :named spare))",
            vec!["needed"],
        ),
        (
            "(assert (< x 0))(assert (>= x 0))(assert (! true :named spare))",
            vec![],
        ),
        ("(assert (< x 0))(assert (>= x 0))", vec![]),
    ] {
        let mut driver = driver("QF_UFIDL", &format!("(declare-fun x () Int){body}"));
        assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
        assert_eq!(core(&driver).unwrap(), expected);
    }
}

#[test]
fn difference_core_refuses_a_selection_missing_a_needed_assertion() {
    let mut driver = driver(
        "QF_UFIDL",
        "(declare-fun x () Int)(declare-fun y () Int)\
         (assert (! (< (- x y) 0) :named a))\
         (assert (! (< (- y x) 0) :named b))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let receipt = driver.native.take().unwrap();
    let mut incomplete = self::driver(
        "QF_UFIDL",
        "(declare-fun x () Int)(declare-fun y () Int)\
         (assert (! (< (- x y) 0) :named a))",
    );
    incomplete.native = Some(receipt);
    incomplete.unsat_level = Some(UnsatEvidenceLevel::Full);
    assert_eq!(
        core(&incomplete),
        Err("no fresh Full refutation of the named selection".into())
    );
}

#[test]
fn difference_core_bounds_nonfinal_probes_and_keeps_the_final_deadline() {
    use crate::script_route::named_core::ProbePhase;
    let mut driver = driver("QF_UFIDL", "(assert false)");
    let elapsed = Rc::new(std::cell::Cell::new(Duration::from_millis(250)));
    let clock = elapsed.clone();
    let control = Rc::new(CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || clock.get(),
    ));
    assert_eq!(driver.check(control.clone()).unwrap(), Decision::Unsat);
    assert_eq!(driver.checked_elapsed, Duration::from_millis(250));
    for phase in [ProbePhase::Seed, ProbePhase::Deletion] {
        let bounded = driver.core_probe_control(control.clone(), phase);
        assert_eq!(bounded.remaining(), Some(Duration::from_millis(500)));
        elapsed.set(Duration::from_millis(750));
        assert_eq!(
            bounded.poll(),
            Err(crate::check_control::StopReason::TimedOut)
        );
        elapsed.set(Duration::from_millis(250));
    }
    assert!(Rc::ptr_eq(
        &driver.core_probe_control(control.clone(), ProbePhase::Final),
        &control
    ));
    elapsed.set(Duration::from_millis(900));
    assert_eq!(
        driver
            .core_probe_control(control.clone(), ProbePhase::Deletion)
            .remaining(),
        Some(Duration::from_millis(100))
    );
    let linear = self::driver("QF_UFLIA", "(assert false)");
    assert!(Rc::ptr_eq(
        &linear.core_probe_control(control.clone(), ProbePhase::Deletion),
        &control
    ));
    driver.invalidate_refutation();
    assert_eq!(driver.checked_elapsed, Duration::ZERO);
    driver.checked_elapsed = Duration::from_secs(1);
    driver.invalidate();
    assert_eq!(driver.checked_elapsed, Duration::ZERO);
}

#[test]
fn reversed_array_equalities_release_their_named_core() {
    let mut driver = driver(
        "QF_AUFLIA",
        "(declare-fun a () (Array Int Int))\
        (declare-fun b () (Array Int Int))\
        (assert (! (= b a) :named n1))(assert (! (not (= a b)) :named n2))",
    );
    checked(&mut driver);
    assert_eq!(core(&driver).unwrap(), vec!["n1", "n2"]);
}

#[test]
fn popped_array_orientations_do_not_survive_into_a_model() {
    let declarations = "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))\
        (declare-fun i () Int)";
    let mut driver = driver("QF_AUFLIA", declarations);
    driver.push(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(assert (= b a))(assert (distinct (select a i) (select b i)))",
    );
    checked(&mut driver);
    driver.pop(Some(1)).unwrap().unwrap();
    let assertions = "(assert (not (= a b)))(assert (= (select a i) (select b i)))";
    commands(&mut driver, assertions);
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    let printed = driver.model(&control()).unwrap();
    super::judge::judge(
        &driver.levels.iter().flatten().collect::<Vec<_>>(),
        &printed,
    )
    .unwrap();
}
