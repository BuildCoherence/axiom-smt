use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use rug::Rational;

fn append(driver: &mut Driver, source: &str) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
}

fn check(driver: &mut Driver) -> Decision {
    driver
        .check(Rc::new(CheckControl::new(&CheckLimits::default())))
        .unwrap()
}

fn value(driver: &Driver, source: &str) -> model::Value {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one term");
    };
    let commands: Vec<_> = driver.levels.iter().flatten().collect();
    judge::evaluate(
        &commands,
        &driver.model.as_ref().unwrap().0,
        &[form.to_sexpr()],
    )
    .unwrap()
    .pop()
    .unwrap()
}

fn seeded(logic: &str) -> Driver {
    let mut driver = Driver::new(logic).unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 7))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(!driver.has_model());
    driver
}

#[test]
fn a_previous_array_model_is_only_a_freshly_judged_proposal() {
    for logic in ["QF_AUFLIA", "QF_ALIA"] {
        let mut driver = seeded(logic);
        assert_eq!(check(&mut driver), Decision::Sat);
        assert_eq!(
            value(&driver, "(select a 0)"),
            model::Value::Number(Rational::from(7))
        );
        append(&mut driver, "(assert (= (select a 0) 0))");
        assert!(!driver.has_model());
        assert_eq!(check(&mut driver), Decision::Sat);
        assert_eq!(
            value(&driver, "(select a 0)"),
            model::Value::Number(Rational::from(0))
        );
        driver.push(Some(1)).unwrap().unwrap();
        append(&mut driver, "(assert (= (select a 0) 1))");
        assert_eq!(check(&mut driver), Decision::Unsat);
        assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
        assert!(!driver.has_model());
        driver.pop(Some(1)).unwrap().unwrap();
        assert_eq!(check(&mut driver), Decision::Sat);
        assert_eq!(
            value(&driver, "(select a 0)"),
            model::Value::Number(Rational::from(0))
        );
    }
}

#[test]
fn array_model_proposals_honor_work_stops_before_and_after_judgment() {
    for (work, expected) in [
        (0, Decision::Unknown),
        (1, Decision::Unknown),
        (2, Decision::Sat),
    ] {
        let mut driver = seeded("QF_AUFLIA");
        let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
        assert_eq!(driver.check(control).unwrap(), expected);
        assert_eq!(driver.has_model(), expected == Decision::Sat);
    }
}

#[test]
fn array_model_proposals_preserve_scope_and_rebinding() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(declare-const x Int)(assert (= x 7))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    append(&mut driver, "(declare-const x Bool)(assert x)");
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(value(&driver, "x"), model::Value::Bool(true));
    append(&mut driver, "(declare-const y Int)(assert (= y 3))");
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(value(&driver, "y"), model::Value::Number(Rational::from(3)));
    driver.set_incremental_reuse(false);
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 7))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(Rational::from(0))
    );
}

#[test]
fn a_retained_array_model_does_not_bypass_current_admission() {
    let mut driver = seeded("QF_AUFLIA");
    append(&mut driver, "(declare-const b (Array Real Int))");
    assert_eq!(check(&mut driver), Decision::Unknown);
    assert!(!driver.has_model());
}

#[test]
fn an_unprintable_array_model_proposal_falls_back() {
    let mut driver = seeded("QF_AUFLIA");
    let script = driver.read_cache.read(&driver.levels).unwrap();
    let mut invalid = model::Model::default();
    invalid
        .constants
        .insert("a".into(), model::Value::Bool(true));
    driver.previous_model = Some(model::Proposal::new(&script, invalid));
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(Rational::from(0))
    );
}

#[test]
fn retained_model_signatures_and_rows_are_exact() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    append(
        &mut driver,
        "(declare-const a (Array Int Int))(declare-fun f (Int) Int)",
    );
    let script = driver.read_cache.read(&driver.levels).unwrap();
    let mut model = model::Model::default();
    model
        .constants
        .insert("a".into(), model::zero(&script.constants[0].1));
    model.functions.insert(
        "f".into(),
        model::Table {
            rows: vec![(
                vec![model::Value::Number(Rational::from(1))],
                model::Value::Number(Rational::from(7)),
            )],
            default: Some(model::Value::Number(Rational::from(0))),
        },
    );
    let proposal = model::Proposal::new(&script, model.clone());
    assert!(proposal.candidate(&script).is_some());
    for signature in [
        term::Signature {
            arguments: vec![term::Sort::Int, term::Sort::Int],
            result: term::Sort::Int,
        },
        term::Signature {
            arguments: vec![term::Sort::Bool],
            result: term::Sort::Int,
        },
        term::Signature {
            arguments: vec![term::Sort::Int],
            result: term::Sort::Bool,
        },
    ] {
        let mut changed = script.clone();
        changed.functions.insert("f".into(), signature);
        assert!(proposal.candidate(&changed).is_none());
    }
    let mut changed = script.clone();
    let signature = changed.functions.remove("f").unwrap();
    changed.functions.insert("g".into(), signature);
    let projected = proposal.candidate(&changed).unwrap();
    assert_eq!(projected.functions.len(), 1);
    assert!(projected.functions["g"].rows.is_empty());
    changed.functions.clear();
    assert!(proposal.candidate(&changed).unwrap().functions.is_empty());
    changed = script.clone();
    changed.constants[0].1 = term::Sort::Int;
    assert!(proposal.candidate(&changed).is_none());
    let mut missing = model.clone();
    missing.functions.clear();
    assert!(model::Proposal::new(&script, missing)
        .candidate(&script)
        .is_none());
    model.functions.get_mut("f").unwrap().rows[0].0.clear();
    assert!(model::Proposal::new(&script, model)
        .candidate(&script)
        .is_none());
}

#[test]
fn retained_array_models_complete_new_declarations_before_judgment() {
    let mut driver = seeded("QF_AUFLIA");
    append(
        &mut driver,
        "(declare-const x Int)(declare-fun f (Int) Int)",
    );
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(7.into())
    );
    assert_eq!(value(&driver, "x"), model::Value::Number(0.into()));
    assert_eq!(value(&driver, "(f 19)"), model::Value::Number(0.into()));
    append(&mut driver, "(assert (= (f x) 3))");
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(value(&driver, "(f x)"), model::Value::Number(3.into()));
}

fn array_models(values: &[i32]) -> Driver {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    for value in values {
        driver.push(Some(1)).unwrap().unwrap();
        append(&mut driver, &format!("(assert (= (select a 0) {value}))"));
        assert_eq!(check(&mut driver), Decision::Sat);
        driver.pop(Some(1)).unwrap().unwrap();
    }
    driver
}

#[test]
fn an_earlier_array_model_recovers_after_a_different_sat_model() {
    let mut driver = array_models(&[0, 1]);
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 0))");
    let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(3));
    assert_eq!(driver.check(limited).unwrap(), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(0.into())
    );
    driver.pop(Some(1)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 1))");
    let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(3));
    assert_eq!(driver.check(limited).unwrap(), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(1.into())
    );
}

#[test]
fn an_earlier_model_still_obeys_stops_before_and_after_judgment() {
    for work in 0..3 {
        let mut driver = array_models(&[0, 1]);
        driver.push(Some(1)).unwrap().unwrap();
        append(&mut driver, "(assert (= (select a 0) 0))");
        let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
        assert_eq!(driver.check(limited).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
}

#[test]
fn parent_preparation_tracks_sibling_scopes_and_parent_mutations() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 0))");
    for index in [1, 2] {
        driver.push(Some(1)).unwrap().unwrap();
        append(&mut driver, &format!("(assert (= (select a 0) {index}))"));
        assert_eq!(check(&mut driver), Decision::Unsat);
        driver.pop(Some(1)).unwrap().unwrap();
    }
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (>= (select a 0) 0))");
    assert_eq!(check(&mut driver), Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 3))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn scoped_preparation_does_not_bind_a_redeclared_sort() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(declare-const x Int)(assert (= x 1))");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= x 2))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    driver.pop(Some(2)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(declare-const x Bool)(assert x)");
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (not x))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(value(&driver, "x"), model::Value::Bool(true));
}

#[test]
fn retained_root_preparation_survives_deeper_children_but_not_a_root_mutation() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(
        &mut driver,
        "(declare-const a (Array Int Int))(assert (= (select a 0) 0))",
    );
    assert_eq!(driver.root_assertions, 1);
    let root = Rc::clone(&driver.scope_generations[0]);
    driver.push(Some(2)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 1))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 2))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    assert_eq!(driver.root_assertions, 1);
    assert!(Rc::ptr_eq(&root, &driver.scope_generations[0]));
    driver.pop(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 3))");
    assert_eq!(driver.root_assertions, 2);
    assert!(!Rc::ptr_eq(&root, &driver.scope_generations[0]));
    driver.push(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Unsat);
}

#[test]
fn promoted_global_assertions_count_once_in_the_retained_root() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(&mut driver, "(declare-const a (Array Int Int))");
    driver.push(Some(1)).unwrap().unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut reader = FormReader::new("test");
    reader.feed(b"(assert (= (select a 0) 1))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one assertion")
    };
    driver.global_command(form, &control).unwrap();
    assert_eq!(driver.root_assertions, 1);
    driver.pop(Some(1)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 2))");
    assert_eq!(check(&mut driver), Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(1.into())
    );
}

#[test]
fn a_branch_screen_never_admits_an_unchecked_root_model() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(
        &mut driver,
        "(declare-const a (Array Int Int))
         (assert (= (select a 0) 7))(assert (= (select a 1) 9))",
    );
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert true)");
    let script = driver.read_cache.read(&driver.levels).unwrap();
    let mut invalid = model::Model::default();
    invalid.constants.insert(
        "a".into(),
        model::Value::Array(Rc::new(model::ArrayValue::constant(model::Value::Number(
            0.into(),
        )))),
    );
    driver.previous_model = Some(model::Proposal::new(&script, invalid));
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(7.into())
    );
    assert_eq!(
        value(&driver, "(select a 1)"),
        model::Value::Number(9.into())
    );
}

#[test]
fn model_screening_metadata_restores_scopes_and_rechecks_existing_commands() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(
        &mut driver,
        "(declare-const a (Array Int Int))(assert true)(assert true)",
    );
    assert!(driver.model_screening.iter().all(|enabled| *enabled));
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (! true :named b))");
    assert!(!driver.model_screening[1]);
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(driver.model_screening.iter().all(|enabled| *enabled));
    driver.set_incremental_reuse(false);
    append(&mut driver, "(assert (! true :named c))");
    driver.set_incremental_reuse(true);
    assert!(!driver.model_screening[0]);
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn promoted_labels_disable_root_model_screening() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    driver.set_incremental_reuse(true);
    append(
        &mut driver,
        "(declare-const a (Array Int Int))(assert true)(assert true)",
    );
    driver.push(Some(1)).unwrap().unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut reader = FormReader::new("test");
    reader.feed(b"(assert (! true :named b))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one assertion")
    };
    driver.global_command(form, &control).unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(!driver.model_screening[0]);
    assert_eq!(check(&mut driver), Decision::Sat);
}

#[test]
fn an_oldest_model_recovers_and_promotes_all_three_proposals() {
    let mut driver = array_models(&[0, 1, 2]);
    for expected in [0, 1, 2, 0] {
        driver.push(Some(1)).unwrap().unwrap();
        append(
            &mut driver,
            &format!("(assert (= (select a 0) {expected}))"),
        );
        let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(4));
        assert_eq!(driver.check(limited).unwrap(), Decision::Sat);
        assert_eq!(
            value(&driver, "(select a 0)"),
            model::Value::Number(expected.into())
        );
        let promoted = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(2));
        assert_eq!(driver.check(promoted).unwrap(), Decision::Sat);
        driver.pop(Some(1)).unwrap().unwrap();
    }
}

#[test]
fn an_oldest_model_obeys_stops_before_and_after_judgment() {
    for work in 0..4 {
        let mut driver = array_models(&[0, 1, 2]);
        driver.push(Some(1)).unwrap().unwrap();
        append(&mut driver, "(assert (= (select a 0) 0))");
        let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
        assert_eq!(driver.check(limited).unwrap(), Decision::Unknown);
        assert!(!driver.has_model());
    }
}

#[test]
fn only_three_array_proposals_survive_fresh_models() {
    let mut driver = array_models(&[0, 1, 2, 3]);
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 0))");
    let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(4));
    assert_eq!(driver.check(limited).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(0.into())
    );
}

#[test]
fn an_oldest_model_is_cleared_when_reuse_is_disabled() {
    let mut driver = array_models(&[0, 1, 2]);
    driver.set_incremental_reuse(false);
    driver.set_incremental_reuse(true);
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 0))");
    let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(4));
    assert_eq!(driver.check(limited).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
}

#[test]
fn an_oldest_model_failing_a_current_assertion_is_rejected() {
    let mut driver = array_models(&[0, 1, 2]);
    driver.push(Some(1)).unwrap().unwrap();
    append(&mut driver, "(assert (= (select a 0) 3))");
    let limited = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(4));
    assert_eq!(driver.check(limited).unwrap(), Decision::Unknown);
    assert!(!driver.has_model());
    assert_eq!(check(&mut driver), Decision::Sat);
    assert_eq!(
        value(&driver, "(select a 0)"),
        model::Value::Number(3.into())
    );
}

#[test]
fn scalar_combination_preparation_preserves_nonroot_scopes_and_redeclarations() {
    for (logic, sort) in [("QF_UFLIA", "Int"), ("QF_UFLRA", "Real")] {
        let mut driver = Driver::with_combination(logic).unwrap();
        driver.set_combination_preparation(true);
        append(&mut driver, &format!("(declare-const a {sort})"));
        for expected in [3, 7, 11] {
            driver.push(Some(1)).unwrap().unwrap();
            append(&mut driver, &format!("(declare-fun f ({sort}) {sort})"));
            for (argument, offset) in [(0, 0), (1, 1), (2, 4), (3, 9)] {
                append(
                    &mut driver,
                    &format!("(assert (= (f {argument}) {}))", expected + offset),
                );
            }
            assert_eq!(check(&mut driver), Decision::Sat);
            assert_eq!(
                value(&driver, "(f 0)"),
                model::Value::Number(expected.into())
            );
            driver.push(Some(1)).unwrap().unwrap();
            append(&mut driver, &format!("(assert (= (f 0) {}))", expected + 1));
            assert_eq!(check(&mut driver), Decision::Unsat);
            driver.pop(Some(1)).unwrap().unwrap();
            assert_eq!(check(&mut driver), Decision::Sat);
            assert_eq!(
                value(&driver, "(f 0)"),
                model::Value::Number(expected.into())
            );
            driver.pop(Some(1)).unwrap().unwrap();
        }
        driver.push(Some(1)).unwrap().unwrap();
        append(
            &mut driver,
            &format!("(declare-fun f ({sort} {sort}) {sort})(assert (= (f 0 0) 99))"),
        );
        assert_eq!(check(&mut driver), Decision::Sat);
        assert_eq!(value(&driver, "(f 0 0)"), model::Value::Number(99.into()));
        driver.set_combination_preparation(false);
        assert_eq!(check(&mut driver), Decision::Sat);
        assert_eq!(value(&driver, "(f 0 0)"), model::Value::Number(99.into()));
    }
}
