use super::*;
use crate::query::CheckLimits;
use crate::script_route::{Decision, ScriptDriver};

#[test]
fn datatype_functions_keep_quoted_reserved_names() {
    for name in ["as", "let", "!", "_"] {
        let source = format!("(declare-datatype D ((d)))(define-fun |{name}| ((a Bool) (b Bool)) Bool (not a))(assert (|{name}| false true))");
        let (answer, driver) = decide("QF_UFDTLIA", &source);
        assert_eq!(answer, Decision::Sat, "{name}: {:?}", driver.reason());
    }
}

fn decide(logic: &str, text: &str) -> (Decision, super::super::Driver) {
    let mut driver = super::super::Driver::new(logic).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut reader = FormReader::new("datatype-combination");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    let answer = driver.check(control).unwrap();
    (answer, driver)
}

#[test]
fn unused_numeric_reference_datatypes_have_total_models() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(
            logic,
            "(declare-datatype Box ((box (field Int)))) (declare-fun f (Box) Int) (assert true)",
        );
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
        let model = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(model.contains("(define-fun |f|"), "{model}");
    }
}

#[test]
fn arithmetic_fields_and_functions_reconstruct_from_constructor_rows() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatype Box ((box (field Int)))) (declare-const b Box) (declare-fun f (Box) Int) (assert (= b (box 3))) (assert (= (f b) 7))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
        let printed = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(printed.contains("(|box| 3)"), "{printed}");
    }
}

#[test]
fn integer_datatype_predicates_preserve_constructor_fields_and_congruence() {
    let source = "(declare-datatype D ((left (field Int)) (right)))\
        (declare-const x D)(declare-fun p (D) Bool)\
        (assert (= x (left 3)))(assert (= (field x) 3))\
        (assert (p x))(assert (not (p right)))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let schema = Schema::read(&refs).unwrap();
    let lowered = schema.lower(&refs, Mode::Integer).unwrap();
    let mut cache = term::ReadCache::datatype(false);
    let script = cache.read(std::slice::from_ref(&lowered)).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let lowered = schema.constrain(&lowered, &script, &control).unwrap();
    let script = cache.read(std::slice::from_ref(&lowered)).unwrap();
    let model = super::super::refine::combination::predicate_candidate(
        &lowered.iter().collect::<Vec<_>>(),
        &script,
        &control,
    )
    .expect("a combined predicate candidate");
    let printed = reconstruct(&schema, &model, &control).unwrap();
    super::super::judge::judge(&refs, &printed).unwrap();
    let (answer, driver) = decide("QF_UFDTLIA", source);
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn rejected_integer_predicate_candidates_fall_back_to_a_judged_datatype_model() {
    thread_local! {
        static REJECTED: std::cell::RefCell<Option<Model>> = const {
            std::cell::RefCell::new(None)
        };
    }
    fn nonintegral_constant(candidate: &mut Model) {
        candidate
            .constants
            .insert("n".into(), Value::Number(rug::Rational::from((1, 2))));
        REJECTED.with(|slot| *slot.borrow_mut() = Some(candidate.clone()));
    }
    fn false_predicate(candidate: &mut Model) {
        let table = candidate.functions.get_mut("p").unwrap();
        for (_, value) in &mut table.rows {
            *value = Value::Bool(false);
        }
        table.default = Some(Value::Bool(false));
        REJECTED.with(|slot| *slot.borrow_mut() = Some(candidate.clone()));
    }
    let source = "(declare-datatype D ((d (field Int))))\
        (declare-const x D)(declare-const n Int)(declare-fun p (D) Bool)\
        (assert (= n 3))(assert (= x (d n)))(assert (p x))";
    let commands = parse(source).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let schema = Schema::read(&refs).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    for (corrupt, reconstruction_fails) in [
        (nonintegral_constant as fn(&mut Model), true),
        (false_predicate as fn(&mut Model), false),
    ] {
        tamper::set(Some(corrupt));
        let result = solve(&refs, Mode::Integer, &control);
        tamper::set(None);
        let rejected = REJECTED
            .with(|slot| slot.borrow_mut().take())
            .expect("the integer predicate candidate must reach reconstruction");
        let proposed = reconstruct(&schema, &rejected, &control);
        if reconstruction_fails {
            assert!(proposed.unwrap_err().contains("nonintegral"));
        } else {
            let printed = proposed.expect("a well-typed but false predicate model");
            assert!(super::super::judge::judge(&refs, &printed).is_err());
        }
        let printed = result.expect("a rejected proposal must leave refinement available");
        super::super::judge::judge(&refs, &printed).unwrap();
        assert_eq!(
            super::super::judge::evaluate(&refs, &printed, &parse("n (field x) (p x)").unwrap(),)
                .unwrap(),
            vec![
                Value::Number(3.into()),
                Value::Number(3.into()),
                Value::Bool(true),
            ]
        );
    }
}

#[test]
fn integer_datatype_predicate_contradictions_require_original_refutations() {
    let (answer, driver) = decide(
        "QF_UFDTLIA",
        "(declare-datatype D ((d (field Int))))\
         (declare-const x D)(declare-fun p (D) Bool)\
         (assert (= x (d 3)))(assert (p x))(assert (not (p (d 3))))",
    );
    assert_ne!(answer, Decision::Sat);
    if answer == Decision::Unsat {
        assert!(driver
            .unsat_level()
            .is_some_and(|level| level.satisfies(crate::certify::UnsatEvidenceLevel::Lemma)));
    }
}

#[test]
fn bit_vector_fields_reconstruct_through_the_existing_ufbv_candidate() {
    let (answer, driver) = decide("QF_UFBVDT", "(declare-datatype Box ((box (field (_ BitVec 8))))) (declare-const b Box) (declare-fun f (Box) (_ BitVec 8)) (assert (= b (box #x03))) (assert (= (f b) #x07))");
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn reflexive_datatype_disequality_has_a_checked_refutation() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        let (answer, driver) = decide(
            logic,
            "(declare-datatype Unit ((unit))) (assert (not (= unit unit)))",
        );
        assert_eq!(answer, Decision::Unsat, "{:?}", driver.reason());
    }
}

#[test]
fn unchanged_pure_numeric_subsets_publish_checked_unsat() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        let (answer, driver) = decide(logic, "(declare-datatype Unit ((unit))) (assert false)");
        assert_eq!(answer, Decision::Unsat, "{:?}", driver.reason());
    }
}

#[test]
fn exhaustive_constructor_cases_never_publish_a_combined_refutation() {
    let answers = ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"].map(|logic| {
        let (answer, _) = decide(
            logic,
            "(declare-datatype D ((a) (b))) (declare-const x D) (assert (not (= x a))) (assert (not (= x b)))",
        );
        (logic, answer)
    });
    assert!(
        answers
            .iter()
            .all(|(_, answer)| matches!(answer, Decision::Unknown)),
        "{answers:?}"
    );
}

#[test]
fn constructor_cycles_never_publish_a_combined_refutation() {
    let answers = ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"].map(|logic| {
        let (answer, _) = decide(
            logic,
            "(declare-datatype List ((nil) (cons (tl List)))) (declare-const x List) (assert (= x (cons x)))",
        );
        (logic, answer)
    });
    assert!(
        answers
            .iter()
            .all(|(_, answer)| matches!(answer, Decision::Unknown)),
        "{answers:?}"
    );
}

#[test]
fn datatype_values_are_evaluated_from_the_current_printed_model() {
    let (answer, driver) = decide(
        "QF_UFDTLIA",
        "(declare-datatype D ((d (field Int)))) (declare-const x D) (assert (= x (d 3)))",
    );
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    let mut reader = FormReader::new("values");
    reader.feed(b"(x (field x))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("values");
    };
    let crate::reader::NodeKind::List(items) = form.kind() else {
        panic!("values");
    };
    assert_eq!(
        driver
            .values(
                &items.iter().collect::<Vec<_>>(),
                &CheckControl::new(&CheckLimits::default())
            )
            .unwrap(),
        vec!["(|d| 3)", "3"]
    );
}

#[test]
fn printer_parameters_do_not_capture_user_constructor_names() {
    let (answer,driver)=decide("QF_UFDTLIA","(declare-datatype D ((|x!0|) (|datatype!argument!0|))) (declare-fun f (D) Int) (assert (= (f |x!0|) 3)) (assert (= (f |datatype!argument!0|) 4))");
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn datatype_reconstruction_rejects_cycles_and_table_collisions() {
    let commands =
        parse("(declare-datatype List ((nil) (cons (tail List)))) (declare-const a List)").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let schema = Schema::read(&refs).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut model = Model::default();
    model
        .constants
        .insert("nil".into(), Value::Number(0.into()));
    model.constants.insert("a".into(), Value::Number(1.into()));
    model.functions.insert(
        "cons".into(),
        Table {
            rows: vec![(vec![Value::Number(1.into())], Value::Number(1.into()))],
            default: None,
        },
    );
    model.functions.insert("tail".into(), Table::default());
    assert!(reconstruct(&schema, &model, &control)
        .unwrap_err()
        .contains("cyclic"));
    model.functions.get_mut("cons").unwrap().rows[0].1 = Value::Number(0.into());
    assert!(reconstruct(&schema, &model, &control)
        .unwrap_err()
        .contains("inconsistent"));
}

#[test]
fn model_printer_preserves_field_values_and_function_results() {
    let commands=parse("(declare-datatype Box ((box (field Int)))) (declare-const a Box) (declare-fun f (Box) Int) (assert (= a (box 3))) (assert (= (f a) 7))").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let schema = Schema::read(&refs).unwrap();
    let mut model = Model::default();
    model.constants.insert("a".into(), Value::Number(5.into()));
    model.functions.insert(
        "box".into(),
        Table {
            rows: vec![(vec![Value::Number(3.into())], Value::Number(5.into()))],
            default: None,
        },
    );
    model.functions.insert("field".into(), Table::default());
    model.functions.insert(
        "f".into(),
        Table {
            rows: vec![(vec![Value::Number(5.into())], Value::Number(7.into()))],
            default: None,
        },
    );
    let printed =
        reconstruct(&schema, &model, &CheckControl::new(&CheckLimits::default())).unwrap();
    assert!(printed.contains("(|box| 3)"), "{printed}");
    super::super::judge::judge(&refs, &printed).unwrap();
}

#[test]
fn model_printer_keeps_uninterpreted_names_disjoint_between_sorts() {
    let commands =
        parse("(declare-sort U 0)(declare-sort V 0)(declare-fun f (Int) U)(declare-fun g (Int) V)")
            .unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let schema = Schema::read(&refs).unwrap();
    let mut model = Model::default();
    model.functions.insert("f".into(), Table::default());
    model.functions.insert("g".into(), Table::default());
    let printed =
        reconstruct(&schema, &model, &CheckControl::new(&CheckLimits::default())).unwrap();
    let response = parse(&printed).unwrap();
    let definitions = list(&response[0]).unwrap();
    let first = list(&list(&definitions[0]).unwrap()[4]).unwrap();
    let second = list(&list(&definitions[1]).unwrap()[4]).unwrap();
    assert_ne!(
        name(&first[1]).unwrap(),
        name(&second[1]).unwrap(),
        "{printed}"
    );
    super::super::judge::judge(&refs, &printed).unwrap();
}

#[test]
fn selector_constraints_reconstruct_unknown_record_codes() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatype Box ((box (field Int)))) (declare-const b Box) (assert (> (field b) 0))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    }
}

#[test]
fn nested_numeric_records_reconstruct_selector_rows_recursively() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatypes ((Inner 0) (Outer 0)) (((inner (number Int))) ((outer (record Inner))))) (declare-const b Outer) (assert (= (number (record b)) 7))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
        let printed = driver
            .model(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(printed.contains("(|outer| (|inner| 7))"), "{printed}");
    }
}

#[test]
fn constructor_disjointness_and_projection_guide_numeric_candidates() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatype D ((left (left-value Int)) (right (right-value Int)))) (declare-const x D) (assert (= x (left 3))) (assert (distinct (left 3) (right 3) (left 4))) (assert (= (left-value x) 3))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    }
}

#[test]
fn constructor_tests_choose_a_model_constructor_for_unknown_values() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatype D ((empty) (box (field Int)))) (declare-const x D) (assert ((_ is box) x)) (assert (= (field x) 5))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    }
}

#[test]
fn bit_vector_selectors_reconstruct_unknown_record_codes() {
    let (answer, driver) = decide("QF_UFBVDT", "(declare-datatype Box ((box (field (_ BitVec 8))))) (declare-const b Box) (assert (bvugt (field b) #x00))");
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn constructor_disjointness_has_a_checked_combined_refutation() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA", "QF_UFBVDT"] {
        let (answer, driver) = decide(logic, "(declare-datatype D ((a) (b))) (assert (= a b))");
        assert_eq!(answer, Decision::Unsat, "{:?}", driver.reason());
    }
}

#[test]
fn boolean_constructor_fields_preserve_numeric_lane_sorting() {
    for logic in ["QF_UFDTLIA", "QF_UFDTLIRA", "QF_UFDTNIA"] {
        let (answer, driver) = decide(logic, "(declare-datatype Box ((box (flag Bool) (field Int)))) (declare-const b Box) (assert (= b (box true 3))) (assert (flag b)) (assert (= (field b) 3))");
        assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
    }
}
