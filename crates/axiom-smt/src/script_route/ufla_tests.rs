use std::rc::Rc;

use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

/// The decision and the driver after reading `source` (commands after `set-logic`) for `logic`.
pub(super) fn decide(logic: &str, source: &str) -> (Decision, Driver) {
    let mut driver = Driver::new(logic).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    let decision = driver.check(control).unwrap();
    (decision, driver)
}

#[test]
fn a_congruence_conflict_is_refined_to_a_model() {
    let (decision, driver) = decide(
        "QF_UFLRA",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)\
         (assert (= (- x y) 1.0))(assert (not (= (f x) (f y))))",
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn an_integer_congruence_refutation_has_checked_evidence() {
    let (decision, driver) = decide(
        "QF_UFLIA",
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)\
         (assert (= (- x y) 0))(assert (not (= (f x) (f y))))",
    );
    assert_eq!(decision, Decision::Unsat);
    assert_eq!(
        driver.unsat_level(),
        Some(crate::certify::UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn an_application_is_judged_through_its_printed_table() {
    // Unsat in both references; a judge reading f(x) and f(y) from their abstraction constants
    // would accept x = y with two different results.
    let (decision, driver) = decide(
        "QF_UFLIA",
        "(declare-fun f (Int) Int)(declare-fun x () Int)(declare-fun y () Int)\
         (assert (= x y))(assert (not (= (f x) (f y))))",
    );
    assert_eq!(decision, Decision::Unsat);
    assert_eq!(
        driver.unsat_level(),
        Some(crate::certify::UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn equal_array_values_in_two_representations_are_not_distinct() {
    let (decision, _) = decide(
        "QF_ALIA",
        "(assert (not (= (store ((as const (Array Int Int)) 0) 1 0) ((as const (Array Int Int)) 0))))",
    );
    assert_eq!(decision, Decision::Unknown);
    let (decision, driver) = decide(
        "QF_ALIA",
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))\
         (assert (= b (store a 1 (select a 1))))(assert (not (= a b)))",
    );
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert!(driver
        .unsat_level()
        .is_some_and(|level| level.satisfies(crate::certify::UnsatEvidenceLevel::Lemma)));
}

#[test]
fn an_input_constant_spelled_like_a_generated_name_stays_apart() {
    for name in [
        "a0", "a1", "a2", "a3", "v0", "v1", "w0", "d0", "u!0", "ufla!a3",
    ] {
        let (decision, driver) = decide(
            "QF_UFLIA",
            &format!(
                "(declare-fun |{name}| () Int)(declare-fun f (Int) Int)(declare-fun x () Int)\
                 (assert (> |{name}| 0))(assert (< (f x) 0))"
            ),
        );
        assert_eq!(decision, Decision::Sat, "{name}: {:?}", driver.reason());
        let model = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(model.contains(&format!("|{name}|")), "{model}");
    }
}

#[test]
fn sort_shapes_without_an_exact_judgement_are_refused() {
    for (logic, script) in [
        (
            "QF_AUFLIA",
            "(declare-fun g (Int) (Array Int Int))(assert (= (select (g 0) 0) 1))",
        ),
        ("QF_UFLRA", "(declare-fun x () Int)(assert (> x 0))"),
        ("QF_UFLIA", "(declare-fun x () Real)(assert (> x 0.0))"),
    ] {
        let (decision, driver) = decide(logic, script);
        assert_eq!(decision, Decision::Unknown, "{script}");
        assert!(
            driver.reason().unwrap().starts_with("not read"),
            "{script}: {:?}",
            driver.reason()
        );
    }
}

#[test]
fn arrays_are_refined_to_a_judged_model() {
    for script in [
        // Read over write, both ways.
        "(declare-fun a () (Array Int Int))(declare-fun i () Int)(declare-fun j () Int)\
         (assert (= (select (store a i 5) j) 7))",
        // Extensionality: a witness index separates two arrays.
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))\
         (assert (not (= a b)))(assert (= (select a 0) (select b 0)))",
        // Store chains over one base, equal and unequal.
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))\
         (assert (= b (store (store a 1 2) 3 4)))(assert (= (select b 1) (select a 3)))",
        // Two stores of one class: each store's element reads the class.
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))(declare-fun i () Int)\
         (declare-fun j () Int)(assert (= (store a i 1) (store b j 2)))(assert (= (select a j) 2))",
        // A read of the base moves up to the store at every other index.
        "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))(declare-fun i () Int)\
         (assert (= b (store a 0 5)))(assert (= (select a i) 7))(assert (not (= (select b i) 7)))\
         (assert (or (= i 0) (= i 1)))",
        // Nested arrays.
        "(declare-fun m () (Array Int (Array Int Int)))(declare-fun k () Int)\
         (assert (= (select (select m k) 2) 9))(assert (> k 3))",
    ] {
        let (decision, driver) = decide("QF_ALIA", script);
        assert_eq!(decision, Decision::Sat, "{script}: {:?}", driver.reason());
    }
}

#[test]
fn conditional_writes_restore_aliases_and_keep_earlier_choices_available() {
    let source = "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))
        (declare-fun c () (Array Int Int))(declare-fun i () Int)(declare-fun j () Int)
        (assert (= (select a 0) 3))(assert (= i 1))
        (assert (or (and (= a b) (= i j)) (and (= b (store a 0 5)) (= j 1))))
        (assert (or (= b c) (= c (store b j 8))))
        (assert (= (select c 1) 8))";
    for (value, expected) in [(3, Decision::Sat), (5, Decision::Sat), (4, Decision::Unsat)] {
        let query = format!("{source}(assert (= (select c 0) {value}))");
        let (decision, driver) = decide("QF_ALIA", &query);
        assert_eq!(decision, expected, "{:?}", driver.reason());
        if decision == Decision::Sat {
            let model = driver
                .model(&CheckControl::new(&CheckLimits::default()))
                .unwrap();
            judge::judge(&driver.levels.iter().flatten().collect::<Vec<_>>(), &model).unwrap();
        }
    }
}

#[test]
fn conditional_array_cycles_can_overlap_or_follow_different_paths() {
    let mut source = String::from(
        "(declare-const a0 (Array Int Int))
        (declare-const x Int)(declare-const y Int)(assert (not (= x y)))
        (declare-const p Int)(declare-const q Int)(declare-const r Int)(declare-const s Int)
        (assert (= p (select a0 x)))(assert (= (select a0 x) q))
        (assert (= s (+ 1 r)))(assert (= (+ q 2) r))
        (assert (= p 1))(assert (= (select a0 y) 1))",
    );
    for i in 0..3 {
        let j = i + 1;
        source.push_str(&format!(
            "(declare-const a{j} (Array Int Int))
            (declare-const k{i} Int)(declare-const op{i} Int)(declare-const old{i} Int)
            (assert (= old{i} (select a{i} k{i})))
            (assert (or (and (= op{i} 7) (= a{i} a{j}))
                (and (= 5 op{i}) (= old{i} 2) (= (store a{i} k{i} 1) a{j}))
                (and (= op{i} 3) (= 1 old{i}) (= a{j} (store a{i} k{i} 2)))))"
        ));
    }
    for (left, right, expected) in [
        (1, 2, Decision::Sat),
        (2, 2, Decision::Sat),
        (3, 1, Decision::Unsat),
    ] {
        let query =
            format!("{source}(assert (= (select a3 x) {left}))(assert (= (select a3 y) {right}))");
        let (decision, driver) = decide("QF_ALIA", &query);
        assert_eq!(decision, expected, "{:?}", driver.reason());
        if expected == Decision::Sat {
            let model = driver
                .model(&CheckControl::new(&CheckLimits::default()))
                .unwrap();
            judge::judge(&driver.levels.iter().flatten().collect::<Vec<_>>(), &model).unwrap();
        }
    }
}

#[test]
fn numbered_array_steps_allow_other_paths_and_repeated_actions() {
    let source = "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))
        (declare-fun c () (Array Int Int))(declare-fun d () (Array Int Int))
        (declare-fun i () Int)(declare-fun j () Int)(declare-fun k () Int)
        (assert (= (select a 0) 0))
        (assert (or (and (= 9 k) (= c d)) (and (= k 2) (= d (store c 0 3)))))
        (assert (or (and (= b (store a 0 1)) (= 2 i)) (and (= i 9) (= a b))))
        (assert (or (and (= b c) (= j 9)) (and (= 2 j) (= (store b 0 2) c))))";
    for value in 0..=4 {
        let query = format!("{source}(assert (= (select d 0) {value}))");
        let (decision, driver) = decide("QF_ALIA", &query);
        let expected = if value == 4 {
            Decision::Unsat
        } else {
            Decision::Sat
        };
        assert_eq!(decision, expected, "{:?}", driver.reason());
        if decision == Decision::Sat {
            let model = driver
                .model(&CheckControl::new(&CheckLimits::default()))
                .unwrap();
            judge::judge(&driver.levels.iter().flatten().collect::<Vec<_>>(), &model).unwrap();
        }
    }
}

#[test]
fn boolean_array_models_are_judged() {
    for logic in ["QF_ALIA", "QF_ANIA"] {
        for script in [
            // Read over write over Boolean elements, both ways.
            "(declare-fun a () (Array Int Bool))(declare-fun i () Int)(declare-fun j () Int)\
             (assert (distinct i j))(assert (= (select (store a i true) j) false))",
            // Extensionality: a witness index separates two arrays.
            "(declare-fun a () (Array Int Bool))(declare-fun b () (Array Int Bool))\
             (assert (not (= a b)))(assert (= (select a 0) (select b 0)))",
            // Store chains over one base, equal and unequal.
            "(declare-fun a () (Array Int Bool))(declare-fun b () (Array Int Bool))\
             (assert (= b (store (store a 1 true) 3 false)))(assert (= (select b 1) (select a 3)))",
            // Three pairwise distinct arrays over the Int index sort: the shared default
            // cannot separate the families, so the extensionality witnesses must.
            "(declare-fun a () (Array Int Bool))(declare-fun b () (Array Int Bool))\
             (declare-fun c () (Array Int Bool))\
             (assert (not (= a b)))(assert (not (= a c)))(assert (not (= b c)))",
        ] {
            let (decision, driver) = decide(logic, script);
            assert_eq!(
                decision,
                Decision::Sat,
                "{logic} {script}: {:?}",
                driver.reason()
            );
        }
    }
}

#[test]
fn functions_over_arrays_and_booleans_are_refined_to_a_judged_model() {
    for (logic, script) in [
        (
            "QF_UFLIA",
            "(declare-fun f (Bool) Int)(declare-fun x () Int)(assert (> (f (> x 0)) 0))",
        ),
        (
            "QF_AUFLIA",
            "(declare-fun f ((Array Int Int)) Int)(declare-fun a () (Array Int Int))\
             (assert (not (= (f a) (f (store a 0 (+ (select a 0) 1))))))",
        ),
        (
            "QF_UFLIA",
            "(declare-fun p (Int) Bool)(declare-fun x () Int)(declare-fun y () Int)\
             (assert (p x))(assert (not (p y)))(assert (<= (- x y) 0))(assert (>= (- x y) (- 1)))",
        ),
        (
            "QF_UFLRA",
            "(declare-fun g (Real Real) Real)(declare-fun x () Real)\
             (assert (< 0.0 (g x 1.5) 1.0))(assert (= (g 1.5 x) (+ (g x 1.5) 2.0)))",
        ),
    ] {
        let (decision, driver) = decide(logic, script);
        assert_eq!(decision, Decision::Sat, "{script}: {:?}", driver.reason());
    }
}

#[test]
fn the_printed_model_lists_every_constant_and_function() {
    let (decision, driver) = decide(
        "QF_AUFLIA",
        "(declare-fun f (Int Int) Int)(declare-fun a () (Array Int Int))(declare-fun x () Int)\
         (assert (= (f x 2) (select a x)))(assert (= (select a 3) (- 4)))(assert (= x 3))",
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("(define-fun |x| () Int 3)"), "{model}");
    assert!(
        model.contains("(store ((as const (Array Int Int)) ") && model.contains(" 3 (- 4))"),
        "{model}"
    );
    assert!(
        model.contains(
            "(define-fun |f| ((x!1 Int) (x!2 Int)) Int (ite (and (= x!1 3) (= x!2 2)) (- 4) "
        ),
        "{model}"
    );
}

#[test]
fn every_loop_exit_without_a_judged_model_is_unknown() {
    // A stopped check.
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    let token = CancellationToken::new();
    let limits = CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    };
    let control = Rc::new(CheckControl::new(&limits));
    let mut reader = FormReader::new("test");
    reader
        .feed(b"(declare-fun x () Real)(declare-fun f (Real) Real)(assert (> (f x) x))")
        .unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    token.cancel();
    assert_eq!(driver.check(control).unwrap(), Decision::Unknown);
    assert!(
        driver.reason().unwrap().starts_with("stopped"),
        "{:?}",
        driver.reason()
    );
    assert!(!driver.has_model());
}

/// The commands of `source` as parsed.
fn forms(source: &str) -> Vec<crate::reader::SExpr> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

#[test]
fn the_judge_refuses_a_printed_model_that_falsifies_an_assertion() {
    let commands = forms(
        "(declare-fun x () Int)(declare-fun a () (Array Int Int))(declare-fun f (Int) Int)\
         (assert (= (f x) 2))(assert (= (select a x) 3))",
    );
    let commands: Vec<&crate::reader::SExpr> = commands.iter().collect();
    let model = "(\n  (define-fun |x| () Int 1)\n  \
                 (define-fun |a| () (Array Int Int) (store ((as const (Array Int Int)) 0) 1 3))\n  \
                 (define-fun |f| ((x!1 Int)) Int (ite (= x!1 1) 2 0))\n)";
    assert_eq!(judge::judge(&commands, model), Ok(()));
    for (table, value) in [
        ("(ite (= x!1 1) 2 0)", "(ite (= x!1 0) 2 0)"),
        (" 1 3))", " 2 3))"),
        ("() Int 1)", "() Int 5)"),
    ] {
        let falsified = model.replace(table, value);
        assert!(judge::judge(&commands, &falsified).is_err(), "{falsified}");
    }
}

#[test]
fn macro_parameters_of_one_position_keep_their_sorts() {
    // The critique's script is read; with no Real constant the arithmetic lane refuses it.
    let critique = "(define-fun m1 ((b Bool)) Bool b)(define-fun m2 ((x Real)) Real (+ x 1.0))";
    let (_, driver) = decide("QF_UFLRA", &format!("{critique}(assert (= (m2 1.0) 2.0))"));
    let reason = driver.reason().unwrap_or_default();
    assert!(!reason.starts_with("not read"), "{reason}");
    let (decision, driver) = decide(
        "QF_UFLRA",
        &format!("(declare-fun z () Real){critique}(assert (= (m2 z) 2.0))"),
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("(define-fun |z| () Real 1.0)"), "{model}");
    let (decision, driver) = decide(
        "QF_UFLIA",
        "(declare-fun y () Int)(define-fun m1 ((b Bool)) Bool b)\
         (define-fun m2 ((x Int)) Int (+ x 1))(assert (m1 (= (m2 y) 3)))",
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
    let model = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert!(model.contains("(define-fun |y| () Int 2)"), "{model}");
}

#[test]
fn a_reused_symbol_is_refused_when_read() {
    for (source, refusal) in [
        (
            "(declare-fun x () Real)(assert (! (> x 0.0) :named p))(assert (! (< x 1.0) :named p))",
            "the label p reuses a name",
        ),
        (
            "(declare-fun x () Real)(assert (! (> x 0.0) :named x))",
            "the label x reuses a name",
        ),
        (
            "(declare-fun x () Real)(define-fun x () Real 1.0)(assert (> x 0.0))",
            "define-fun x reuses a declared name",
        ),
        (
            "(declare-fun f (Real) Real)(define-fun f ((y Real)) Real y)(assert (> (f 1.0) 0.0))",
            "define-fun f reuses a declared name",
        ),
        (
            "(define-fun c () Real 1.0)(define-fun c () Real 2.0)(assert (> c 0.0))",
            "define-fun c reuses a declared name",
        ),
        (
            "(define-fun c () Real 1.0)(declare-fun c () Real)(assert (> c 0.0))",
            "c declared twice",
        ),
    ] {
        let (decision, driver) = decide("QF_UFLRA", source);
        assert_eq!(decision, Decision::Unknown, "{source}");
        assert_eq!(
            driver.reason(),
            Some(format!("not read: {refusal}").as_str()),
            "{source}"
        );
    }
}
