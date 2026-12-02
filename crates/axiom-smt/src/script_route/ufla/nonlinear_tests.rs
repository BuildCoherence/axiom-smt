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
