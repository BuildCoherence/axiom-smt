use std::rc::Rc;

use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};
use crate::script_route::{Decision, ScriptDriver};

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("binding test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        result.push(form.to_sexpr());
    }
    result
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn read(text: &str, real: bool) -> (Vec<SExpr>, Script) {
    let forms = forms(text);
    let script = term::read(&forms.iter().collect::<Vec<_>>(), real).unwrap();
    (forms, script)
}

fn bound(forms: &[SExpr], script: &Script, real: bool) -> Result<(), String> {
    bind(&forms.iter().collect::<Vec<_>>(), script, real, &control())
}

const DECLARATIONS: &str = "(declare-const x Int)(declare-const y Int)\
    (declare-const a (Array Int Int))(declare-fun f (Int Int) Int)";
const ORIGINAL: &str = "(and (<= (f x y) 7) (= (select a x) 3))";

fn rejects_changed_root(changed: &str) {
    let (forms, script) = read(&format!("{DECLARATIONS}(assert {ORIGINAL})"), false);
    assert_eq!(bound(&forms, &script, false), Ok(()));
    let (_, script) = read(&format!("{DECLARATIONS}(assert {changed})"), false);
    assert!(bound(&forms, &script, false).is_err());
}

#[test]
fn source_binding_rejects_false_root() {
    rejects_changed_root("false");
}

#[test]
fn existential_store_binding_rejects_a_changed_witness_index_or_root() {
    let source = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))\
        (assert (exists ((v Int)) (= b (store a 0 v))))";
    let (forms, script) = read(source, false);
    assert_eq!(bound(&forms, &script, false), Ok(()));
    for changed in [
        source.replace("a 0", "a 1"),
        source.replace("(exists ((v Int)) (= b (store a 0 v)))", "false"),
    ] {
        let (_, changed) = read(&changed, false);
        assert!(bound(&forms, &changed, false).is_err());
    }
}

#[test]
fn array_conditional_binding_rejects_swapped_branches_and_conditions() {
    let source = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))\
        (declare-const p Bool)(declare-const q Bool)\
        (assert (= (select (ite p a b) 0) 7))";
    let (forms, script) = read(source, false);
    assert_eq!(bound(&forms, &script, false), Ok(()));
    for changed in [
        source.replace("ite p a b", "ite p b a"),
        source.replace("ite p a b", "ite q a b"),
    ] {
        let (_, changed) = read(&changed, false);
        assert!(bound(&forms, &changed, false).is_err());
    }
}

#[test]
fn source_binding_rejects_swapped_uf_arguments() {
    rejects_changed_root("(and (<= (f y x) 7) (= (select a x) 3))");
}

#[test]
fn source_binding_rejects_changed_select_index() {
    rejects_changed_root("(and (<= (f x y) 7) (= (select a y) 3))");
}

#[test]
fn source_binding_rejects_strict_comparison() {
    rejects_changed_root("(and (< (f x y) 7) (= (select a x) 3))");
}

#[test]
fn source_binding_rejects_dropped_conjunct() {
    rejects_changed_root("(<= (f x y) 7)");
}

#[test]
fn source_binding_rejects_changed_numeral() {
    rejects_changed_root("(and (<= (f x y) 8) (= (select a x) 3))");
}

#[test]
fn source_binding_preserves_occurrences_order_sorts_and_declarations() {
    let declarations = "(declare-const x Int)(declare-const y Int)";
    let (forms, mut script) = read(
        &format!("{declarations}(assert (<= x 0))(assert (<= y 1))(assert (<= x 0))"),
        false,
    );
    assert_eq!(bound(&forms, &script, false), Ok(()));
    script.roots.swap(0, 1);
    assert!(bound(&forms, &script, false).is_err());
    script.roots.swap(0, 1);
    script.roots.pop();
    assert!(bound(&forms, &script, false).is_err());
    let (forms, script) = read("(declare-fun f (Int) Int)(assert (= (f 1) 0))", false);
    let (_, changed) = read("(declare-fun g (Int) Int)(assert (= (g 1) 0))", false);
    assert!(bound(&forms, &changed, false).is_err());
    let (_, changed) = read("(declare-fun f (Real) Real)(assert (= (f 1) 0))", true);
    assert!(bound(&forms, &changed, false).is_err());
    let mut changed = script.clone();
    changed.arena = term::Arena::new();
    let one = changed
        .arena
        .intern(term::Node::Number(1.into()), Sort::Real);
    let f = changed.arena.app("f", vec![one], Sort::Int);
    let zero = changed
        .arena
        .intern(term::Node::Number(0.into()), Sort::Int);
    changed.roots[0] = changed.arena.bool_app("=", vec![f, zero]);
    assert!(bound(&forms, &changed, false).is_err());
}

#[test]
fn source_binding_reads_shared_lets_macros_labels_and_sort_aliases() {
    for (real, source) in [
        (
            false,
            "(define-sort Id (T) T)(define-sort A () (Array (Id Int) Int))\
         (declare-const a A)(declare-const x (Id Int))\
         (define-fun next ((x Int)) Int (+ x 1))\
         (define-fun twice ((y Int)) Int (next (next y)))\
         (define-fun c () Int (twice 3))\
         (assert (! (let ((x 2) (y x)) (= (select (store a y c) y) c)) :named first))\
         (assert (and first first (= (twice x) (+ (+ x 1) 1))))",
        ),
        (
            true,
            "(declare-const x Real)(declare-fun f (Real Real) Bool)\
         (define-fun g ((x Real) (y Real)) Bool (f (- x) (/ y 2.0)))\
         (assert (let ((x 0.125) (y x)) (or (g x y) (not (g y x)))))",
        ),
        (
            false,
            "(declare-const x Int)(declare-const a (Array Int (Array Int Int)))\
         (assert (ite (distinct x 0 1)\
           (=> (and (< x 2 3) (>= x (- 1)))\
               (= (select (select a x) 0) (mod (div (abs x) 2) 3)))\
           (xor true false (= (* x x) (- (+ x 2) 1)))))",
        ),
        (
            false,
            "(declare-const x Int)(define-fun f ((y Int)) Int (+ x y))\
         (assert (let ((x 99)) (= (f x) (+ x 1))))",
        ),
    ] {
        let (forms, script) = read(source, real);
        assert_eq!(bound(&forms, &script, real), Ok(()), "{source}");
    }
}

#[test]
fn source_binding_reads_deep_sort_alias_chains_without_recursion() {
    let mut source = String::from("(define-sort S0 () Int)");
    for index in 1..20000 {
        source.push_str(&format!("(define-sort S{index} () S{})", index - 1));
    }
    source.push_str("(declare-const x S19999)(assert (= x 0))");
    let (forms, script) = read(&source, false);
    assert_eq!(bound(&forms, &script, false), Ok(()));
}

#[test]
fn source_binding_checks_array_identity_and_exact_shape() {
    let source = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))\
        (assert (= (store a 0 7) b))";
    let (forms, script) = read(source, false);
    assert_eq!(bound(&forms, &script, false), Ok(()));
    let (_, changed) = read(&source.replace("(store a 0 7)", "(store b 0 7)"), false);
    assert!(bound(&forms, &changed, false).is_err());
    let source = "(declare-const x Real)(assert (= (- x 0.10) (/ 1 10)))";
    let (forms, script) = read(source, true);
    assert_eq!(bound(&forms, &script, true), Ok(()));
    let (_, changed) = read(&source.replace("0.10", "0.11"), true);
    assert!(bound(&forms, &changed, true).is_err());
    let (_, changed) = read(&source.replace("(- x 0.10)", "(+ x 0.10)"), true);
    assert!(bound(&forms, &changed, true).is_err());
}

#[test]
fn source_binding_rejects_non_source_nodes_missing_nodes_and_stop() {
    let (forms, mut script) = read("(declare-const x Int)(assert (= x 0))", false);
    for node in [term::Node::Fresh(0), term::Node::Param(0, Sort::Int)] {
        let foreign = script.arena.intern(node, Sort::Int);
        let zero = script.arena.intern(term::Node::Number(0.into()), Sort::Int);
        script.roots[0] = script.arena.bool_app("=", vec![foreign, zero]);
        assert!(bound(&forms, &script, false).is_err());
    }
    let forward = script.arena.len() as u32;
    script.roots[0] = script.arena.bool_app("not", vec![forward]);
    assert!(bound(&forms, &script, false).is_err());
    script.roots[0] = u32::MAX;
    assert!(bound(&forms, &script, false).is_err());
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(bind(&forms.iter().collect::<Vec<_>>(), &script, false, &control).is_err());
}

fn driver(logic: &str, source: &str) -> super::super::Driver {
    let mut driver = super::super::Driver::new(logic).unwrap();
    let mut reader = FormReader::new("binding driver test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
    driver
}

fn replace_root(script: &mut Script) {
    script.roots[0] = script.arena.intern(term::Node::Bool(false), Sort::Bool);
}

struct Restore;
impl Drop for Restore {
    fn drop(&mut self) {
        tamper::set(None);
    }
}

#[test]
fn source_binding_withholds_refinement_and_native_unsat_and_core_replays() {
    for (logic, source) in [
        (
            "QF_UFLIA",
            "(declare-fun f (Int) Int)(assert (! (= (f 0) 0) :named a))",
        ),
        (
            "QF_UFLRA",
            "(declare-fun f (Real) Real)(assert (! (= (f 0) 0) :named a))",
        ),
        (
            "QF_UFIDL",
            "(declare-fun f (Int) Int)(assert (! (= (f 0) 0) :named a))",
        ),
    ] {
        let mut driver = driver(logic, source);
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        let _restore = Restore;
        tamper::set(Some(replace_root));
        assert_eq!(
            driver.check(control()).unwrap(),
            Decision::Unknown,
            "{logic}"
        );
        assert!(
            driver.reason().unwrap().starts_with("source binding:"),
            "{logic}: {:?}",
            driver.reason()
        );
        assert!(driver.native.is_none());
        assert_eq!(driver.unsat_level(), None);
        tamper::set(None);
        let contradictory = format!("{source}(assert (! (not a) :named b))");
        let mut core_driver = self::driver(logic, &contradictory);
        core_driver.cores = true;
        assert_eq!(core_driver.check(control()).unwrap(), Decision::Unsat);
        tamper::set(Some(replace_root));
        assert!(core_driver
            .core_with_runtime(&CheckLimits::default(), None)
            .unwrap()
            .is_err());
    }
}

#[test]
fn source_binding_follows_live_push_pop_and_global_declarations() {
    let mut driver = driver("QF_UFLIA", "(declare-const x Int)(assert (<= x 0))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    driver.push(Some(1)).unwrap().unwrap();
    let mut reader = FormReader::new("binding scope test");
    reader.feed(b"(assert (> x 0))").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("assertion");
    };
    driver.command(form, &control()).unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    let mut reader = FormReader::new("binding global test");
    reader.feed(b"(declare-const y Int)").unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("declaration");
    };
    driver.global_command(form, &control()).unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    let mut reader = FormReader::new("binding global use test");
    reader.feed(b"(assert (> x 0))(assert (= y 0))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control()).unwrap();
    }
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
}
