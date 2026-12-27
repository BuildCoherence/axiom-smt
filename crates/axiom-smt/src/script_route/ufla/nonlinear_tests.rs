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
fn table_candidates_replay_every_write() {
    let prefix = "(declare-fun i () Int)(declare-fun a () (Array Int (Array Int Int)))\
        (declare-fun b () (Array Int (Array Int Int)))";
    let copy = "(assert (= b (let ((r (select a i))) (store a i (store r 0 (select r 1))))))";
    let free = format!(
        "{prefix}{copy}(assert (= (select (select b 0) 0) 3))\
        (assert (= (select (select a 0) 1) 4))"
    );
    let (decision, driver) = decide("QF_ANIA", &free);
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
    let printed = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    judge::judge(
        &driver.levels.iter().flatten().collect::<Vec<_>>(),
        &printed,
    )
    .unwrap();
    // Replacing the updated table by its base would satisfy this one.
    let (decision, _) = decide("QF_ANIA", &format!("{free}(assert (= i 0))"));
    assert_eq!(decision, Decision::Unsat);
    // Conversely the update can be necessary for a model to exist.
    let changed = format!(
        "{prefix}{copy}(assert (= (select (select a i) 0) 3))\
        (assert (= (select (select b i) 0) 4))"
    );
    let (decision, driver) = decide("QF_ANIA", &changed);
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn complete_table_assignments_restore_written_values() {
    let prefix = "(declare-fun i () Int)(declare-fun a () (Array Int (Array Int Int)))\
        (declare-fun b () (Array Int (Array Int Int)))\
        (assert (= (select (select a 0) 0) 3))";
    let update = "(let ((r (select a i))) (store a i (store r 0 4)))";
    for equality in [format!("(= b {update})"), format!("(= {update} b)")] {
        let source = format!("{prefix}(assert (and {equality} (= 3 (select (select b 0) 0))))");
        let (decision, driver) = decide("QF_ANIA", &source);
        assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
        let printed = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        judge::judge(
            &driver.levels.iter().flatten().collect::<Vec<_>>(),
            &printed,
        )
        .unwrap();
        // There is no fresh write location if the other assertions pin i.
        let (decision, _) = decide("QF_ANIA", &format!("{source}(assert (= i 0))"));
        assert_eq!(decision, Decision::Unsat);
    }
}

#[test]
fn zero_table_guesses_still_observe_writes_and_arithmetic() {
    let prefix = "(declare-fun a () (Array Int (Array Int Int)))
        (declare-fun n () Int)
        (assert (= (mod (select (select a 1) 2) 7) n))
        (assert (= n 0))";
    for (value, expected) in [(0, Decision::Sat), (3, Decision::Unsat)] {
        let source = format!(
            "{prefix}(assert (= 0 (select (select
             (store a 1 (store (select a 1) 2 {value})) 1) 2)))"
        );
        let (decision, driver) = decide("QF_ANIA", &source);
        assert_eq!(decision, expected, "{:?}", driver.reason());
    }
    // A scalar refutation using a guessed zero read cannot establish
    // unsatisfiability of the original query.
    let nonzero = "(declare-fun a () (Array Int (Array Int Int)))
        (assert (= (select (select a 1) 2) 3))";
    assert_eq!(decide("QF_ANIA", nonzero).0, Decision::Sat);
}

#[test]
fn table_assignments_propagate_reads_from_previous_updates() {
    let body = "(declare-fun a () (Array Int (Array Int Int)))
        (declare-fun b () (Array Int (Array Int Int)))
        (declare-fun c () (Array Int (Array Int Int)))
        (declare-fun i () Int)(declare-fun j () Int)(declare-fun k () Int)
        (assert (= (+ i 1) 0))
        (assert (= (store b i (store (select b i) 3 k)) c))
        (assert (= k (+ (select (select b i) 2) 1)))
        (assert (= b (store a j (store (select a j) 2 7))))
        (assert (= j i))";
    for logic in ["QF_ALIA", "QF_ANIA"] {
        let (answer, driver) = decide(logic, body);
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
        let printed = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        judge::judge(
            &driver.levels.iter().flatten().collect::<Vec<_>>(),
            &printed,
        )
        .unwrap();
        let wrong = format!("{body}(assert (= (select (select c i) 3) 7))");
        assert_eq!(decide(logic, &wrong).0, Decision::Unsat);
    }
}

#[test]
fn bounded_indices_preserve_nested_writes_in_the_judged_model() {
    let body = "(declare-fun a () (Array Int (Array Int Int)))
        (declare-fun b () (Array Int (Array Int Int)))
        (declare-fun i () Int)(declare-fun j () Int)(declare-fun n () Int)
        (assert (<= j (+ 1 i)))(assert (>= j (+ i 1)))
        (assert (< (mod j 7) (mod n 7)))
        (assert (= b (store a i (store (select a i) j 5))))
        (assert (= 5 (select (select b i) (+ 1 i))))";
    let (answer, driver) = decide("QF_ANIA", body);
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    let printed = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    judge::judge(
        &driver.levels.iter().flatten().collect::<Vec<_>>(),
        &printed,
    )
    .unwrap();
}

#[test]
fn negative_indices_and_remainders_have_a_checked_nested_array_model() {
    let (answer, driver) = decide(
        "QF_ANIA",
        "(declare-fun a () (Array Int (Array Int Int)))
         (declare-fun b () (Array Int (Array Int Int)))
         (declare-fun k () Int)
         (assert (not (> 16 (mod k 17))))
         (assert (= b (store a k (store (select a k) 2 (mod k 5)))))
         (assert (= 4 (select (select b k) 2)))",
    );
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    let printed = driver
        .model(&CheckControl::new(&CheckLimits::default()))
        .unwrap();
    judge::judge(
        &driver.levels.iter().flatten().collect::<Vec<_>>(),
        &printed,
    )
    .unwrap();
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
    // The Integer split: the round's text is admitted and the checked interval refutation
    // verifies x*x < 0 (a square is never negative), so the refutation now publishes at the
    // Lemma level.
    let (decision, driver) = decide("QF_UFNIA", "(declare-fun x () Int)(assert (< (* x x) 0))");
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());
    // The Real split has no interval lane: its lane refutation still publishes nothing.
    let (decision, driver) = decide("QF_UFNRA", "(declare-fun x () Real)(assert (< (* x x) 0))");
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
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

/// The round text of the bounded UF-product scenario, for a driver-level refutation.
const BOUNDED_PRODUCT: &str = "(declare-fun x () Int)(declare-fun f (Int) Int)\
    (assert (>= x 0))(assert (<= x 1))\
    (assert (>= (f x) 0))(assert (<= (f x) 1))\
    (assert (> (* (f x) x) 1))";

#[test]
fn quotient_bounds_compare_positive_divisors_and_nonnegative_numerators() {
    let prefix = "(declare-fun f (Int) Int)(declare-const n Int)(declare-const m Int)
                  (declare-const d Int)(declare-const e Int)";
    for contradiction in [
        "(assert (<= e d))(assert (> (div n d) (div n e)))",
        "(assert (<= n m))(assert (> (div n d) (div m d)))",
        "(assert (<= e (div n d)))(assert (> d (div n e)))",
    ] {
        let source =
            format!("{prefix}(assert (<= 0 n))(assert (< 0 d))(assert (< 0 e)){contradiction}");
        let (decision, driver) = decide("QF_UFNIA", &source);
        assert_eq!(decision, Decision::Unsat, "{source} {:?}", driver.reason());
        assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
        assert!(!driver.has_model());
    }
    for possible in [
        "(assert (= d 0))(assert (= (div n d) 3))(assert (= n 0))",
        "(assert (= d 3))(assert (= e 1))(assert (= n (- 6)))
         (assert (> (div n d) (div n e)))",
        "(assert (= d (- 2)))(assert (= n 6))(assert (= (div n d) (- 3)))",
    ] {
        let source = format!("{prefix}{possible}");
        let (decision, driver) = decide("QF_UFNIA", &source);
        assert_ne!(decision, Decision::Unsat, "{source}");
        assert_eq!(driver.unsat_level(), None);
    }
}

#[test]
fn nonlinear_dividends_preserve_remainder_bounds_only_for_nonzero_divisors() {
    let prefix = "(declare-fun f (Int) Int)(declare-const x Int)(declare-const y Int)
        (define-fun p () Int (* x (f y)))
        (define-fun r () Int (ite (= 0 (f x)) p (mod p (f x))))
        (assert (< r 0))";
    let (decision, driver) = decide("QF_UFNIA", &format!("{prefix}(assert (> (f x) 0))"));
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    let (decision, driver) = decide(
        "QF_UFNIA",
        &format!("{prefix}(assert (= (f x) 0))(assert (= x 1))(assert (= (f y) (- 1)))"),
    );
    assert_ne!(decision, Decision::Unsat);
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn symbolic_remainders_stay_in_range_even_for_negative_dividends() {
    let (decision, driver) = decide(
        "QF_UFNIA",
        "(declare-fun f (Int) Int)(declare-const x Int)
         (assert (< x 0))(assert (> (f x) 0))
         (assert (or (< (mod x (f x)) 0) (>= (mod x (f x)) (f x))))",
    );
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());

    let (decision, driver) = decide(
        "QF_UFNIA",
        "(declare-const x Int)(declare-const d Int)(declare-fun f (Int) Int)
         (assert (= d 0))(assert (= x 5))(assert (= (mod x d) 7))",
    );
    assert_ne!(decision, Decision::Unsat);
    assert_eq!(driver.unsat_level(), None);
}

#[test]
fn wrapped_successor_requires_a_checked_remainder_in_range() {
    let (decision, driver) = decide(
        "QF_UFNIA",
        "(declare-fun f (Int) Int)(declare-const x Int)
         (assert (<= 0 x))(assert (< x (f x)))
         (assert (distinct (mod (+ x 1) (f x)) (ite (= (+ x 1) (f x)) 0 (+ x 1))))",
    );
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());
}

#[test]
fn remainder_bounds_do_not_extend_to_other_quotients() {
    for (dividend, divisor, result) in [
        ("(+ x 1)", "4", "0"),
        ("(- x 8)", "4", "3"),
        ("(+ x 2)", "(- 4)", "1"),
    ] {
        let body = format!(
            "(declare-fun f (Int) Int)(declare-const x Int)
            (assert (= x 7))(assert (= (f x) {divisor}))
            (assert (= (mod {dividend} (f x)) {result}))"
        );
        let (decision, driver) = decide("QF_UFNIA", &body);
        assert_eq!(decision, Decision::Sat, "{body} {:?}", driver.reason());
    }
}

#[test]
fn conditional_remainders_require_both_arguments_to_agree() {
    let body = "(declare-fun f (Int) Int)(declare-const x Int)(declare-const y Int)
        (define-fun pick ((a Int) (b Int)) Int (ite (< a b) a b))
        (assert (distinct (mod (pick x y) (f x))
            (ite (< x y) (mod x (f x)) (mod y (f x)))))";
    let (decision, driver) = decide("QF_UFNIA", body);
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());

    let (decision, driver) = decide(
        "QF_UFNIA",
        "(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)
         (assert (= x 5))(assert (= y 7))(assert (= (f x) 2))(assert (= (f y) 3))
         (assert (= (mod y (f x)) 1))
         (assert (distinct (mod (ite (< x y) x y) (f x)) (mod x (f y))))",
    );
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn a_satisfiable_congruence_relaxation_cannot_supply_a_remainder_model() {
    let (decision, driver) = decide(
        "QF_UFNIA",
        "(declare-const x Int)(declare-const y Int)(declare-fun f (Int) Int)
         (assert (= (f x) 2))(assert (= (mod y (f x)) 0))
         (assert (= (mod (ite (< x y) x y) (f x)) 3))",
    );
    assert_ne!(decision, Decision::Sat);
    assert!(!driver.has_model());
}

#[test]
fn guarded_remainders_of_abstract_applications_require_a_checked_round() {
    let source = "(declare-fun f (Int) Int)(declare-fun x () Int)
        (define-fun reduce ((a Int)) Int (ite (= 0 (f x)) a (mod a (f x))))
        (assert (distinct (reduce (+ (reduce x) (f x))) (reduce x)))";
    let (decision, driver) = decide("QF_UFNIA", source);
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());
}

#[test]
fn admitted_round_nia_interval_refutation_publishes_at_lemma() {
    let (decision, driver) = decide("QF_UFNIA", BOUNDED_PRODUCT);
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());
}

#[test]
fn required_full_never_publishes_the_lemma_only_bridge() {
    use crate::reader::{FormReader, ReadOutcome};
    let mut driver = Driver::new("QF_UFNIA").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reader = FormReader::new("test");
    reader.feed(BOUNDED_PRODUCT.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    let decision = driver.check_at(control, UnsatEvidenceLevel::Full).unwrap();
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
}

#[test]
fn forged_root_text_keeps_the_nia_refutation_unpublished() {
    fn drop_a_bound(_: &mut super::term::Script, text: &mut String, _: &mut [super::term::Id]) {
        if let Some(pos) = text.find("(assert (<= ") {
            let end = text[pos..].find("))").map(|e| pos + e + 2).unwrap();
            text.replace_range(pos..end, "");
        }
    }
    super::refine::tamper::set(Some(drop_a_bound));
    let (decision, driver) = decide("QF_UFNIA", BOUNDED_PRODUCT);
    super::refine::tamper::set(None);
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
}

#[test]
fn forged_lemma_clauses_keep_the_nia_refutation_unpublished() {
    fn corrupt_the_clauses(
        _: &mut super::term::Script,
        _: &mut String,
        clauses: &mut [super::term::Id],
    ) {
        if clauses.len() > 1 {
            clauses.swap(0, 1);
        }
    }
    let source = "(declare-const x Int)(declare-const y Int)\
        (declare-fun p (Int) Bool)(declare-fun f (Int) Int)\
        (assert (= x y))(assert (p x))(assert (p y))\
        (assert (>= x 0))(assert (<= x 1))\
        (assert (>= (f x) 0))(assert (<= (f x) 1))\
        (assert (> (* (f x) x) 1))";
    let (decision, driver) = decide("QF_UFNIA", source);
    assert_eq!(decision, Decision::Unsat, "{:?}", driver.reason());
    super::refine::tamper::set(Some(corrupt_the_clauses));
    let (decision, driver) = decide("QF_UFNIA", source);
    super::refine::tamper::set(None);
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
}

#[test]
fn undeclared_symbol_in_the_round_text_keeps_the_nia_refutation_unpublished() {
    fn drop_the_last_declaration(
        _: &mut super::term::Script,
        text: &mut String,
        _: &mut [super::term::Id],
    ) {
        let mut last = None;
        let mut search = 0;
        while let Some(pos) = text[search..].find("(declare-fun ") {
            last = Some(search + pos);
            search += pos + 1;
        }
        if let Some(start) = last {
            let end = text[start..].find(')').map(|e| start + e + 1).unwrap();
            text.replace_range(start..end, "");
        }
    }
    super::refine::tamper::set(Some(drop_the_last_declaration));
    let (decision, driver) = decide("QF_UFNIA", BOUNDED_PRODUCT);
    super::refine::tamper::set(None);
    assert_eq!(decision, Decision::Unknown, "{:?}", driver.reason());
    assert_eq!(driver.unsat_level(), None);
    assert!(!driver.has_model());
}

#[test]
fn interval_receipts_require_integer_logic_live_control_and_the_exact_text() {
    use crate::script_route::arithmetic::checked_interval_refutation;
    let text = "(set-logic QF_NIA)(declare-const x Int)(declare-const a Int)\
        (assert (>= x 0))(assert (<= x 1))(assert (>= a 0))(assert (<= a 1))\
        (assert (> (* a x) 1))";
    let control = CheckControl::new(&CheckLimits::default());
    assert!(
        checked_interval_refutation(text, "FOL", &control).is_err(),
        "an unknown logic name must deny the receipt"
    );
    assert!(
        checked_interval_refutation(text, "QF_NRA", &control).is_err(),
        "an unsupported Real logic must deny the receipt"
    );
    let stopped = control.within_work(0);
    assert!(
        checked_interval_refutation(text, "QF_NIA", &stopped).is_err(),
        "a stopped control must deny the receipt"
    );
    let open = "(set-logic QF_NIA)(declare-const x Int)(declare-const a Int)\
        (assert (> (* a x) 1))";
    assert!(
        checked_interval_refutation(open, "QF_NIA", &control).is_err(),
        "an unrefuted text must deny the receipt"
    );
    let receipt = checked_interval_refutation(text, "QF_NIA", &control)
        .expect("the bounded product is refuted by a verified interval proof");
    assert!(receipt.verifies(text, &control));
    assert!(!receipt.verifies(text, &stopped));
    let changed = text.replace("(> (* a x) 1)", "(> (* a x) 0)");
    assert!(
        !receipt.verifies(&changed, &control),
        "a receipt must not verify for a changed assertion text"
    );
}
