use std::rc::Rc;

use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn commands(driver: &mut Driver, source: &str) -> Result<(), String> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control())?;
    }
    Ok(())
}

fn check(driver: &mut Driver, expected: Decision) {
    assert_eq!(
        driver.check(control()).unwrap(),
        expected,
        "{:?}",
        driver.reason()
    );
}

#[test]
fn cached_parents_retain_declarations_definitions_and_labels() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(
        &mut driver,
        "(define-sort Scalar () Real)(declare-fun x () Scalar)\
         (define-fun next ((v Scalar)) Scalar (+ v 1.0))\
         (assert (! (= (next x) 2.0) :named p))",
    )
    .unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert p)").unwrap();
    check(&mut driver, Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    driver.push(Some(0)).unwrap().unwrap();
    commands(&mut driver, "(declare-fun y () Scalar)").unwrap();
    commands(&mut driver, "(assert (= x 2.0))").unwrap();
    check(&mut driver, Decision::Unsat);
    assert_eq!(driver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    assert!(!driver.has_model());
    driver.pop(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    let model = driver.model(&control()).unwrap();
    assert!(model.contains("(define-fun |x| () Real 1.0)"), "{model}");
}

#[test]
fn a_changed_last_level_is_read_before_becoming_a_parent() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(&mut driver, "(declare-fun x () Real)(assert (> x 0.0))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(define-fun c () Real 2.0)").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    driver.pop(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= x c))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= x 3.0))").unwrap();
    check(&mut driver, Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    let model = driver.model(&control()).unwrap();
    assert!(model.contains("(define-fun |x| () Real 2.0)"), "{model}");
}

#[test]
fn popped_parents_are_replaced_before_the_same_depth_is_used() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(&mut driver, "(declare-fun x () Real)(assert (= x 1.0))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(define-fun c () Real 1.0)").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    driver.pop(Some(2)).unwrap().unwrap();
    driver.push(Some(2)).unwrap().unwrap();
    commands(&mut driver, "(assert (= c x))").unwrap();
    check(&mut driver, Decision::Unknown);
    assert_eq!(driver.reason(), Some("not read: unknown symbol c"));
    assert!(!driver.has_model());
    assert_eq!(driver.unsat_level(), None);
    driver.pop(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(define-fun c () Real 2.0)").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= c 2.0))").unwrap();
    check(&mut driver, Decision::Sat);
}

#[test]
fn a_refused_parent_does_not_become_a_cached_prefix() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(&mut driver, "(declare-fun x () Real)(assert (= x 1.0))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(
        &mut driver,
        "(define-fun c () Real 1.0)(assert (missing x))",
    )
    .unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    for _ in 0..2 {
        check(&mut driver, Decision::Unknown);
        assert_eq!(
            driver.reason(),
            Some("not read: operator missing on these sorts")
        );
        assert!(!driver.has_model());
        assert_eq!(driver.unsat_level(), None);
    }
    commands(&mut driver, "(assert false)").unwrap();
    check(&mut driver, Decision::Unknown);
    assert_eq!(driver.unsat_level(), None);
    driver.pop(Some(2)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(define-fun c () Real 2.0)(assert (= c 2.0))").unwrap();
    check(&mut driver, Decision::Sat);
}

#[test]
fn alias_refusals_follow_cached_scope_lifetimes() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(
        &mut driver,
        "(declare-sort Unused 0)(declare-fun x () Real)(assert (= x 1.0))",
    )
    .unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(declare-fun y () (Array Unused Real))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Unknown);
    assert_eq!(driver.reason(), Some("not read: sort Unused"));
    driver.pop(Some(2)).unwrap().unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(declare-fun y () Real)(assert (= y x))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
}

#[test]
fn every_check_gets_a_graph_without_previous_refinement_terms() {
    let mut reader = FormReader::new("test");
    reader
        .feed(b"(declare-fun x () Int)(assert (= x 1))")
        .unwrap();
    reader.finish();
    let mut commands = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        commands.push(form.to_sexpr());
    }
    let levels = vec![commands, Vec::new()];
    let mut cache = term::ReadCache::new(false);
    let mut first = cache.read(&levels).unwrap();
    let roots = first.roots.clone();
    let terms = first.arena.len();
    let fresh = first.arena.intern(term::Node::Fresh(0), term::Sort::Int);
    first.roots.push(fresh);
    let second = cache.read(&levels).unwrap();
    assert_eq!(second.roots, roots);
    assert_eq!(second.arena.len(), terms);
    assert_eq!(second.arena.lookup(&term::Node::Fresh(0)), None);
}

#[test]
fn cached_sort_and_macro_parameters_keep_their_sorts() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(
        &mut driver,
        "(declare-fun x () Real)(define-fun yes ((b Bool)) Bool b)\
         (define-fun next ((v Real)) Real (+ v 1.0))",
    )
    .unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (yes (= (next x) 2.0)))").unwrap();
    check(&mut driver, Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    commands(&mut driver, "(assert (= x 3.0))").unwrap();
    check(&mut driver, Decision::Unsat);
    driver.pop(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
}

#[test]
fn a_refused_sort_command_keeps_the_cached_model_and_prefix() {
    let mut driver = Driver::new("QF_UFLRA").unwrap();
    commands(&mut driver, "(declare-fun x () Real)(assert (= x 1.0))").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    assert!(commands(&mut driver, "(declare-sort S 1)").is_err());
    assert!(driver.has_model());
    driver.push(Some(1)).unwrap().unwrap();
    check(&mut driver, Decision::Sat);
    assert!(driver.pop(None).unwrap().is_err());
    assert!(driver.push(None).unwrap().is_err());
    check(&mut driver, Decision::Sat);
}
