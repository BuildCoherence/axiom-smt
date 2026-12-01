use std::rc::Rc;
use std::time::Duration;

use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

use super::super::{Decision, Driver, Prepared, ScriptDriver};
use super::*;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(5)),
        ..CheckLimits::default()
    }))
}

fn commands(driver: &mut Driver, text: &str) {
    let mut reader = FormReader::new("arithmetic bridge");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
}

fn prepared(text: &str) -> (Driver, Prepared) {
    prepared_in("UFNIRA", text)
}

fn prepared_in(logic: &str, text: &str) -> (Driver, Prepared) {
    let mut driver = Driver::new(logic).unwrap();
    commands(&mut driver, text);
    let prepared = driver.prepare(&control()).unwrap();
    (driver, prepared)
}

fn never_refutes(text: &str) {
    let (_, prepared) = prepared(text);
    assert!(
        !matches!(refute(prepared.source, &control()), Ok(Some(_))),
        "{text}"
    );
}

#[test]
fn real_integrality_and_casts_remain_uninterpreted() {
    for (logic, binder) in [("UFLIRA", "Int"), ("UFNRA", "Real")] {
        let (_, prepared) = prepared_in(
            logic,
            &format!(
                "(declare-const r Real)(assert (< 0 r))(assert (< r 1))
             (assert (forall ((x {binder})) (= x x)))"
            ),
        );
        assert!(!matches!(refute(prepared.source, &control()), Ok(Some(_))));
    }
    for text in [
        "(declare-const r Real)(assert (< 0 r))(assert (< r 1))
         (assert (forall ((x Int)) (= x x)))",
        "(declare-const r Real)(assert (< 0 r))(assert (< r 1))
         (assert (forall ((x Real)) (= x x)))",
        "(declare-const r Real)(declare-const i Int)
         (assert (= i (to_int r)))(assert (not (= (to_real i) r)))
         (assert (forall ((x Int)) (=> (= x i) (>= x 0))))",
        "(declare-const r Real)(declare-const i Int)(assert (= r (+ i 0.5)))
         (assert (forall ((x Int)) (=> (= x i) (>= x 0))))",
    ] {
        never_refutes(text);
    }
}

#[test]
fn ground_inputs_and_images_without_integer_arithmetic_are_declined() {
    for text in [
        "(declare-const x Int)(assert (> x 0))(assert (< x 0))",
        "(declare-sort S 0)(assert (forall ((x S)) (not (= x x))))",
        "(assert (forall ((x Int)) (= (* x x) (* x x))))",
    ] {
        let (_, prepared) = prepared(text);
        assert!(refute(prepared.source, &control()).unwrap().is_none());
    }
}

#[test]
fn quoted_arithmetic_names_and_coded_function_keys_are_distinct() {
    for text in [
        "(declare-const |2| Int)(assert (= |2| 3))
         (assert (forall ((y Int)) (= (* |2| y) (* 3 y))))",
        "(declare-fun f (Bool) Int)(declare-fun g (Int) Int)
         (assert (forall ((i Int)) (= (g i) 5)))(assert (= (f true) 0))",
        "(declare-fun |+| (Int Int) Int)(assert (= (|+| 1 2) 7))
         (assert (forall ((x Int)) (= (|+| x x) 7)))",
    ] {
        never_refutes(text);
    }
}

#[test]
fn abstract_sort_domains_are_never_merged() {
    for (first, second, declarations) in [
        ("S", "T", "(declare-sort S 0)(declare-sort T 0)"),
        ("S", "Real", "(declare-sort S 0)"),
        ("(Array Int Int)", "(Array Int Real)", ""),
        ("(_ BitVec 8)", "(_ BitVec 16)", ""),
    ] {
        never_refutes(&format!(
            "{declarations}(declare-const a {second})(declare-const b {second})
             (assert (distinct a b))
             (assert (forall ((x {first})(y {first})) (= x y)))"
        ));
    }
}

#[test]
fn literal_spellings_shadowing_subtraction_and_zero_division_are_safe() {
    for text in [
        "(declare-const r Real)(assert (= r 1.0))(assert (= r 1))
         (assert (forall ((x Int)) (= x x)))",
        "(assert (= #b0101 (_ bv5 4)))(assert (forall ((x Int)) (= x x)))",
        "(declare-fun f (Int) Int)
         (assert (forall ((x Int)) (=> (= (f x) 1) (exists ((x Int)) (= (f x) 2)))))
         (assert (= (f 0) 1))(assert (= (f 5) 2))",
        "(declare-const x Int)(assert (= x (- 10 3 2)))
         (assert (forall ((y Int)) (=> (= y x) (= y 5))))",
        "(assert (forall ((x Int)) (= (div x 0) 7)))",
        "(declare-fun f (Int) Int)
         (assert (let ((q (forall ((x Int)) (> (f x) 0)))) (not q)))",
    ] {
        never_refutes(text);
    }
}

#[test]
fn integer_arithmetic_and_boolean_argument_refutations_are_checked() {
    for text in [
        "(assert (forall ((x Int)) (< x x)))",
        "(declare-const x Int)(assert (>= x 0))(assert (< x 0))
         (assert (forall ((y Int)) (= y y)))",
        "(declare-fun f (Bool) Int)(assert (= (f true) 0))
         (assert (forall ((b Bool)) (> (f b) 0)))",
        "(declare-fun f (Int) Int)(assert (= (f 5) 0))
         (assert (forall ((x Int)) (> (f x) 0)))",
        "(declare-const x Int)(assert (= x (- 10 3 2)))
         (assert (forall ((y Int)) (=> (= y x) (= y 4))))",
        "(assert (forall ((y Int)) (= (* (+ 1 2) y) (* 2 y))))",
        "(assert (forall ((y Int)) (= (- y) y)))",
    ] {
        let (driver, prepared) = prepared(text);
        let receipt = refute(Rc::clone(&prepared.source), &control())
            .unwrap_or_else(|error| panic!("{text}: {error}"))
            .unwrap_or_else(|| panic!("{text}: no checked refutation"));
        assert!(receipt.current(&prepared.source, &driver.owner, driver.revision, &control()));
        assert!(!receipt.current(&prepared.source, &Rc::new(()), driver.revision, &control()));
        assert!(!receipt.current(
            &prepared.source,
            &driver.owner,
            driver.revision + 1,
            &control()
        ));
    }
}

#[test]
fn bridge_work_expiry_preserves_the_native_refutation_and_core() {
    let text = "(assert (forall ((x Int)) (= x x)))
        (assert (! (not (= 0 0)) :named contradiction))";
    let (_, prepared) = prepared(text);
    let parent = control();
    assert!(with_probe_work(0, || probe(Rc::clone(&prepared.source), &parent)).is_err());
    assert!(parent.poll().is_ok());
    assert!(super::super::native::refute(prepared.binding, &parent)
        .unwrap()
        .is_some());
    #[cfg(feature = "certify")]
    {
        let mut driver = Driver::with_cores("UFNIRA").unwrap();
        commands(&mut driver, text);
        assert_eq!(
            with_probe_work(0, || driver.check(control())).unwrap(),
            Decision::Unsat
        );
        assert!(driver.bridge_refutation.is_none());
        assert!(driver.refutation.is_some());
        assert_eq!(
            driver.core_with_runtime(&CheckLimits::default(), None),
            Some(Ok(vec!["contradiction".into()]))
        );
    }
}

#[cfg(feature = "certify")]
#[test]
fn checked_arithmetic_refutations_precede_erased_search() {
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (= (+ x 1) x)))");
    let (decision, erased) = super::super::observe_test_loop(|| driver.check(control()));
    assert_eq!(decision.unwrap(), Decision::Unsat);
    assert!(driver.bridge_refutation.is_some());
    assert!(erased.is_empty());
}

#[cfg(feature = "certify")]
#[test]
fn a_bounded_native_refutation_precedes_the_arithmetic_bridge() {
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-fun f (Int) Int)
         (assert (forall ((x Int)) (= (f x) (f 0))))
         (assert (not (= (f 1) (f 0))))",
    );
    let parent = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(1 << 20));
    assert_eq!(driver.check(Rc::clone(&parent)).unwrap(), Decision::Unsat);
    assert!(driver.refutation.is_some());
    assert!(driver.bridge_refutation.is_none());
    assert_eq!(parent.poll(), Ok(()));
}

#[cfg(feature = "certify")]
#[test]
fn source_ordered_probe_refutes_before_arithmetic_spends_the_query() {
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(
        &mut driver,
        include_str!(
            "../../../../tests/fixtures/equality-abstraction/source-ordered-integer-probe.smt2"
        ),
    );
    let parent = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(1 << 24));
    assert_eq!(driver.check(Rc::clone(&parent)).unwrap(), Decision::Unsat);
    assert!(driver.refutation.is_some());
    assert_eq!(parent.poll(), Ok(()));
}

#[test]
fn the_native_probe_does_not_refute_satisfiable_integer_function_images() {
    for text in [
        "(declare-fun f (Int) Int)
         (assert (forall ((x Int)) (= (f x) (f 0))))
         (assert (= (f 0) 0))",
        "(declare-fun f (Int) Int)
         (assert (forall ((x Int)) (= (f x) x)))
         (assert (not (= (f 0) (f 1))))",
    ] {
        let (_, prepared) = prepared(text);
        let parent = control();
        assert!(
            super::super::native::probe(prepared.binding, &parent, false)
                .unwrap()
                .is_none()
        );
        assert_eq!(parent.poll(), Ok(()));
    }
}

#[test]
fn the_native_probe_preserves_parent_cancellation() {
    let (_, prepared) = prepared(
        "(declare-fun f (Int) Int)
         (assert (forall ((x Int)) (= (f x) (f 0))))
         (assert (not (= (f 1) (f 0))))",
    );
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let parent = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(super::super::native::probe(prepared.binding, &parent, false).is_err());
    assert_eq!(
        parent.poll(),
        Err(crate::check_control::StopReason::Cancelled)
    );
}

#[cfg(feature = "certify")]
#[test]
fn an_inconclusive_native_probe_preserves_the_arithmetic_bridge() {
    let text = "(declare-fun f (Int) Int)(assert (= (f 0) (f 0)))
        (assert (forall ((x Int)) (= (+ x 1) x)))";
    let (_, prepared) = prepared(text);
    assert!(
        super::super::native::probe(prepared.binding, &control(), false)
            .unwrap()
            .is_none()
    );
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(&mut driver, text);
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(driver.bridge_refutation.is_some());
    assert!(driver.refutation.is_none());
}

#[test]
fn many_private_sort_declarations_keep_their_original_order() {
    let mut text = String::new();
    for id in 0..13 {
        text.push_str(&format!(
            "(declare-sort S{id} 0)(declare-const x{id} S{id})(assert (= x{id} x{id}))"
        ));
    }
    text.push_str("(assert (forall ((z Int)) (< z z)))");
    let (_, prepared) = prepared(&text);
    assert!(refute(prepared.source, &control()).unwrap().is_some());
}

fn rejected_image(source: Rc<Snapshot>, text: String) {
    let accepted = ArithmeticScript::refute_projection(&text, true, control()).unwrap();
    let accepted = accepted.expect("mutated image must have its own checked private refutation");
    assert!(accepted.matches(&text));
    assert!(binding::bind(source, text, accepted, Arithmetic::Integer, &control()).is_err());
}

#[test]
fn altered_private_roots_values_order_and_receipts_are_rejected() {
    let (_, prepared) = prepared(
        "(declare-const x Int)(assert (= x (- 10 3 2)))
         (assert (forall ((z Int)) (< z z)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    assert!(text.contains("10"));
    rejected_image(Rc::clone(&prepared.source), text.replace("10", "11"));
    rejected_image(Rc::clone(&prepared.source), format!("{text}(assert false)"));
    let cut = text.find("(assert ").unwrap();
    let end = text[cut..].find('\n').unwrap() + cut;
    rejected_image(
        Rc::clone(&prepared.source),
        format!("{}{}", &text[..cut], &text[end + 1..]),
    );
    let accepted = ArithmeticScript::refute_projection(&text, true, control()).unwrap();
    assert!(binding::bind(
        prepared.source,
        format!("{text}\n"),
        accepted.unwrap(),
        Arithmetic::Integer,
        &control()
    )
    .is_err());
}

#[test]
fn reordered_subtraction_children_are_rejected_even_when_the_value_agrees() {
    let (_, prepared) = prepared(
        "(declare-const x Int)(assert (= x (- 10 3 2)))
         (assert (forall ((z Int)) (< z z)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    let changed = text.replace("(- 10 3 2)", "(- 10 2 3)");
    assert_ne!(text, changed);
    rejected_image(prepared.source, changed);
}

#[test]
fn merged_sorts_heads_and_changed_boolean_binders_are_rejected() {
    let (_, prepared) = prepared(
        "(declare-sort S 0)(declare-sort T 0)
         (declare-const a S)(declare-const b T)
         (declare-fun f (Bool) Int)(declare-fun g (Int) Int)
         (assert (= a a))(assert (= b b))(assert (= (f true) (g 1)))
         (assert (forall ((b Bool)) (= b b)))
         (assert (forall ((z Int)) (< z z)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    let sorts = text
        .replace("(declare-sort u1 0)\n", "")
        .replace("u1", "u0");
    assert_ne!(text, sorts);
    rejected_image(Rc::clone(&prepared.source), sorts);
    let functions = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .functions;
    let ids = functions
        .iter()
        .enumerate()
        .filter_map(|(id, key)| {
            (key.signature.arguments == [Sort::Bool] || key.signature.arguments == [Sort::Int])
                .then_some(id)
        })
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), 2);
    let declaration = format!("(declare-fun f{} (Int ) Int)\n", ids[1]);
    let heads = text
        .replace(&declaration, "")
        .replace(&format!("f{}", ids[1]), &format!("f{}", ids[0]));
    assert_ne!(text, heads);
    rejected_image(Rc::clone(&prepared.source), heads);
    let code = text.replace("(ite true 1 0)", "(ite true 0 1)");
    assert_ne!(text, code);
    rejected_image(Rc::clone(&prepared.source), code);
    let changed = text.replace(" Bool)", " Int)");
    assert_ne!(text, changed);
    rejected_image(prepared.source, changed);
}

#[test]
fn abstract_real_sort_cannot_be_replaced_by_integers() {
    let (_, interval) = prepared(
        "(declare-const r Real)(assert (< 0 r))(assert (< r 1))
         (assert (forall ((x Int)) (= x x)))",
    );
    rejected_image(
        interval.source,
        "(set-logic QF_UFLIA)(declare-const r Int)
        (assert (< 0 r))(assert (< r 1))(assert (forall ((x Int)) (= x x)))"
            .into(),
    );
    let (_, prepared) = prepared(
        "(declare-const r Real)(assert (< 0 r))(assert (< r 1))
         (assert (forall ((z Int)) (< z z)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    rejected_image(
        prepared.source,
        text.replace("(declare-sort u0 0)\n", "")
            .replace("u0", "Int"),
    );
}

#[test]
fn planted_refutations_of_satisfiable_sources_are_rejected() {
    let (_, original) = prepared(
        "(declare-const x Int)(assert (= x 1))(assert (not (= x 0)))
         (assert (forall ((y Int)) (= y y)))",
    );
    let text = Projection::new(&original.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    let changed = text.replace("(= f0 1)", "(= f0 0)");
    assert_ne!(text, changed);
    rejected_image(Rc::clone(&original.source), changed);
    rejected_image(original.source, format!("{text}(assert false)"));

    let (_, original) = prepared(
        "(declare-fun f (Bool) Int)(declare-fun g (Int) Int)
         (assert (forall ((i Int)) (= (g i) 5)))(assert (= (f true) 0))",
    );
    rejected_image(
        original.source,
        "(set-logic QF_UFLIA)(declare-fun f0 (Int) Int)
        (assert (forall ((i Int)) (= (f0 i) 5)))(assert (= (f0 1) 0))"
            .into(),
    );

    let (_, original) = prepared(
        "(declare-fun f (Bool) Int)(assert (= (f true) 0))(assert (= (f false) 1))
         (assert (forall ((b Bool)) (= b b)))",
    );
    let text = Projection::new(&original.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    let changed = text.replace("(ite false 1 0)", "(ite false 1 1)");
    assert_ne!(text, changed);
    rejected_image(original.source, changed);
}

#[test]
fn globally_reused_binders_are_rejected() {
    let (_, prepared) = prepared(
        "(assert (forall ((x Int)) (= x x)))
         (assert (forall ((y Int)) (< y y)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Integer, &control())
        .unwrap()
        .emit()
        .unwrap();
    let source = &prepared.source;
    let mut terms = source.terms.clone();
    let binders = terms
        .iter()
        .filter_map(|term| match &term.operator {
            Operator::Quantifier(_, binders) => Some(binders[0].0),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(binders.len(), 2);
    for term in &mut terms {
        match &mut term.operator {
            Operator::Quantifier(_, local) if local[0].0 == binders[1] => local[0].0 = binders[0],
            Operator::Bound(id) if *id == binders[1] => *id = binders[0],
            _ => {}
        }
    }
    let changed = Rc::new(Snapshot {
        owner: Rc::clone(&source.owner),
        revision: source.revision,
        terms,
        declarations: source.declarations.clone(),
        constructors: source.constructors.clone(),
        assertions: source.assertions.clone(),
    });
    let erased = super::super::erase::erase(&changed, &control()).unwrap();
    assert!(super::super::binding::bind(&changed, erased, &control()).is_ok());
    rejected_image(changed, text);
}

#[test]
fn private_nonrefutations_never_publish_sat_models_or_cores() {
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-const x Int)(assert (> x 0))(assert (forall ((y Int)) (= y y)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    assert!(driver.bridge_refutation.is_none());
    assert!(!driver.has_model());
    assert!(!driver.serves_models());
    assert!(driver.model(&control()).is_err());
    #[cfg(feature = "certify")]
    assert!(driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .is_err());
    #[cfg(not(feature = "certify"))]
    assert!(driver
        .core_with_runtime(&CheckLimits::default(), None)
        .is_none());
}

#[test]
fn popped_assertions_and_assumptions_have_separate_receipts() {
    let mut driver = Driver::new("UFNIRA").unwrap();
    commands(&mut driver, "(declare-const p Bool)");
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (forall ((x Int)) (= x 0)))");
    let prepared = driver.prepare(&control()).unwrap();
    let stale = refute(prepared.source, &control()).unwrap().unwrap();
    assert_eq!(
        driver.check(control()).unwrap(),
        if cfg!(feature = "certify") {
            Decision::Unsat
        } else {
            Decision::Unknown
        }
    );
    driver.pop(Some(1)).unwrap().unwrap();
    let current = driver.prepare(&control()).unwrap();
    assert!(!stale.current(&current.source, &driver.owner, driver.revision, &control()));
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
    commands(&mut driver, "(assert (forall ((x Int)) (=> p (< x x))))");
    let mut reader = FormReader::new("assumptions");
    reader.feed(b"(check-sat-assuming (p))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!()
    };
    assert_eq!(
        driver.check_assuming(form, control()).unwrap().unwrap(),
        if cfg!(feature = "certify") {
            Decision::Unsat
        } else {
            Decision::Unknown
        }
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
}

fn checked_for_core(driver: &mut Driver) {
    #[cfg(feature = "certify")]
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    #[cfg(not(feature = "certify"))]
    {
        driver.invalidate().unwrap();
        let prepared = driver.prepare(&control()).unwrap();
        let receipt = refute(Rc::clone(&prepared.source), &control())
            .unwrap()
            .unwrap();
        driver.prepared = Some(prepared);
        driver.bridge_refutation = Some(receipt);
    }
}

#[test]
fn arithmetic_bridge_cores_replay_ground_subsets_natively() {
    use super::super::super::named_core;
    let mut driver = Driver::with_cores("UFNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-sort S 0)(declare-const a S)(declare-const b S)
         (assert (! (= a b) :named same))
         (assert (! (distinct a b) :named different))
         (assert (! (forall ((x Int)) (= (+ x 1) (+ 1 x))) :named arithmetic))",
    );
    checked_for_core(&mut driver);
    assert!(driver.bridge_refutation.is_some());
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = named_core::names(&forms);
    assert!(with_probe_work(0, || driver.publish_core(
        &forms,
        &names,
        vec!["same".into(), "different".into(), "arithmetic".into()],
        &control(),
    ))
    .is_ok());
    assert_eq!(
        driver.core_with_runtime(&CheckLimits::default(), None),
        Some(Ok(vec!["same".into(), "different".into()]))
    );
}

#[test]
fn original_core_subsets_are_rebuilt_and_private_names_are_rejected() {
    use super::super::super::named_core;
    let mut driver = Driver::with_cores("UFNIRA").unwrap();
    commands(
        &mut driver,
        "(declare-const x Int)
         (assert (! (forall ((y Int)) (>= y x)) :named |bound name|))
         (assert (! (= x 1) :named spare))",
    );
    checked_for_core(&mut driver);
    let forms = driver.levels.iter().flatten().cloned().collect::<Vec<_>>();
    let names = named_core::names(&forms);
    for candidate in [
        vec![],
        vec!["0".into()],
        vec!["missing".into()],
        vec!["f3".into()],
        vec!["n12".into()],
        vec!["spare".into()],
    ] {
        assert!(driver
            .publish_core(&forms, &names, candidate, &control())
            .is_err());
    }
    let core = driver
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .unwrap();
    assert!(core.contains(&"|bound name|".into()), "{core:?}");
    let mut background = Driver::with_cores("UFNIRA").unwrap();
    commands(
        &mut background,
        "(assert (forall ((x Int)) (< x x)))(assert (! true :named spare))",
    );
    checked_for_core(&mut background);
    assert!(background
        .core_with_runtime(&CheckLimits::default(), None)
        .unwrap()
        .unwrap()
        .is_empty());
}

#[test]
fn real_linear_projection_refutes_only_checked_typed_originals() {
    for text in [
        "(assert (forall ((x Real)) (= (+ x 1.0) x)))",
        "(declare-fun f (Real) Real)
         (assert (forall ((x Real)) (= (f x) (* 2.0 x))))
         (assert (not (forall ((x Real)) (= (+ (f x) (f x)) (* 4.0 x)))))",
        "(declare-fun f (Bool Real) Real)
         (assert (forall ((x Real)) (= (f true x) (+ x 1.0))))
         (assert (<= (f true 2.0) 2.0))",
        "(declare-const r Real)(assert (forall ((i Int)) (> r 0.0)))
         (assert (< r 0.0))",
    ] {
        let (driver, prepared) = prepared(text);
        let receipt = refute(Rc::clone(&prepared.source), &control())
            .unwrap_or_else(|error| panic!("{text}: {error}"))
            .unwrap_or_else(|| panic!("{text}: no checked real refutation"));
        assert!(receipt.current(&prepared.source, &driver.owner, driver.revision, &control()));
        assert!(!receipt.current(
            &prepared.source,
            &driver.owner,
            driver.revision + 1,
            &control()
        ));
    }
}

#[test]
fn real_projection_preserves_open_intervals_and_integer_domains() {
    for text in [
        "(declare-const r Real)(assert (> r 0.0))(assert (< r 1.0))
         (assert (forall ((x Real)) (= x x)))",
        "(declare-const r Real)(assert (> r 0.25))(assert (< r 0.5))
         (assert (forall ((i Int)) (= i i)))",
        "(declare-fun f (Bool Real) Real)
         (assert (forall ((x Real)) (= (f true x) x)))
         (assert (not (= (f true 0.25) (f true 0.5))))",
    ] {
        never_refutes(text);
    }
}

#[test]
fn real_projection_rejects_changed_literals_and_integer_sort_images() {
    let (_, prepared) = prepared(
        "(declare-const r Real)(assert (= r 0.25))
         (assert (forall ((x Real)) (< x x)))",
    );
    let text = Projection::new(&prepared.source, Arithmetic::Real, &control())
        .unwrap()
        .emit()
        .unwrap();
    let changed = text.replace("0.25", "0.5");
    let accepted = ArithmeticScript::refute_projection(&changed, false, control())
        .unwrap()
        .expect("changed image has its own checked refutation");
    assert!(binding::bind(
        Rc::clone(&prepared.source),
        changed,
        accepted,
        Arithmetic::Real,
        &control()
    )
    .is_err());
    let accepted = ArithmeticScript::refute_projection(&text, false, control())
        .unwrap()
        .expect("real image is refuted");
    assert!(binding::bind(
        prepared.source,
        text,
        accepted,
        Arithmetic::Integer,
        &control()
    )
    .is_err());
}
