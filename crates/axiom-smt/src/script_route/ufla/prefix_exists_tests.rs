#![cfg(feature = "certify")]

use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome, SExpr};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn levels(source: &str) -> Vec<Vec<SExpr>> {
    let mut reader = FormReader::new("prefix exists test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    vec![forms]
}

fn mixed(source: &str) -> Result<Option<Decision>, String> {
    mixed_ground_model(&levels(source), &control())
}

#[test]
fn bounded_exists_with_exclusions_is_sat() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x4))\
                  (assert (exists ((x (_ BitVec 4))) (and (bvult x t) (not (= x #x0)) (not (= x #x1)) (not (= x #x2)))))";
    assert_eq!(mixed(source), Ok(Some(Decision::Sat)));
}

#[test]
fn negated_bounded_exists_is_sat() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x3))\
                  (assert (not (exists ((x (_ BitVec 4))) (and (bvult x t) (not (= x #x0)) (not (= x #x1)) (not (= x #x2))))))";
    assert_eq!(mixed(source), Ok(Some(Decision::Sat)));
}

#[test]
fn impossible_bounded_exists_returns_none_never_unsat() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x0))\
                  (assert (exists ((x (_ BitVec 4))) (and (bvult x t) (not (= x #x0)) (not (= x #x1)) (not (= x #x2)))))";
    assert_eq!(mixed(source), Ok(None));
}

#[test]
fn unsupported_signed_bound_is_not_sat() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x4))\
                  (assert (exists ((x (_ BitVec 4))) (and (bvslt x t) (not (= x #x0)) (not (= x #x1)) (not (= x #x2)))))";
    let result = mixed(source);
    assert!(result != Ok(Some(Decision::Sat)));
}

#[test]
fn prefix_composes_with_existing_scalar_and_array_store_witnesses() {
    for element in ["(_ BitVec 4)", "(Array (_ BitVec 4) (_ BitVec 4))"] {
        let source = format!("(declare-const t (_ BitVec 4))(assert (= t #x4))(declare-const a (Array (_ BitVec 4) {element}))(declare-const b (Array (_ BitVec 4) {element}))(assert (exists ((e {element})) (= a (store b #x0 e))))(assert (exists ((x (_ BitVec 4))) (and (bvult x t) (not (= x #x0)) (not (= x #x1)) (not (= x #x2)))))");
        assert_eq!(mixed(&source), Ok(Some(Decision::Sat)));
    }
}

#[test]
fn prefix_does_not_admit_an_unsupported_remaining_quantifier() {
    let source = "(declare-const t (_ BitVec 4))(assert (= t #x4))(assert (exists ((x (_ BitVec 4))) (and (bvult x t) (not (= x #x0)))))(assert (exists ((y (_ BitVec 4))) (and (bvslt y t) (not (= y #x0)))))";
    assert_eq!(mixed(source), Ok(None));
}
