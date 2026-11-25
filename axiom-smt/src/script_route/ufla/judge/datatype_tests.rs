use super::{evaluate, judge};
use crate::reader::{FormReader, ReadOutcome, SExpr};
use crate::script_route::ufla::model::Value;

#[test]
fn qualified_scalar_values_do_not_call_quoted_as() {
    let source = "(declare-fun |as| (Int Int) Int)(declare-const Int Int)(declare-const x Int)(assert (distinct (as x Int) x))";
    let model = "((define-fun |as| ((a Int) (b Int)) Int 9)(define-fun Int () Int 2)(define-fun x () Int 1))";
    assert!(judged(source, model).is_err());
    assert!(judged(
        "(declare-const x Int)(assert (= (as x Int) x))",
        "((define-fun x () Int 1))"
    )
    .is_ok());
    assert!(judged(
        "(declare-const x Int)(assert (= (as x Bool) x))",
        "((define-fun x () Int 1))"
    )
    .is_err());
}

#[test]
fn constant_array_qualification_requires_a_reserved_head() {
    let expressions = forms("(as const (Array Int Int)) (|as| const (Array Int Int))");
    assert!(super::constant_array(&expressions[0]));
    assert!(!super::constant_array(&expressions[1]));
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("judge");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn judged(source: &str, model: &str) -> Result<(), String> {
    let forms = forms(source);
    judge(&forms.iter().collect::<Vec<_>>(), model)
}

const LIST: &str = "(declare-datatypes ((L 0)) (((nil) (cons (head Int) (tail L)))))";

#[test]
fn constructor_values_keep_structure_and_arithmetic_fields() {
    let source =
        format!("{LIST} (declare-const xs L) (assert (= (head xs) 7)) (assert (= (tail xs) nil))");
    let model = "((define-fun xs () L (cons (+ 3 4) nil)))";
    assert!(judged(&source, model).is_ok());
    assert!(judged(&format!("{source} (assert (= xs nil))"), model).is_err());
    assert!(judged(&format!("{source} (assert (= (head xs) 8))"), model).is_err());
}

#[test]
fn constructor_models_reject_other_sort_arity_and_field_types() {
    let source = format!("{LIST} (declare-datatype Other ((other))) (declare-const xs L)");
    for body in [
        "other",
        "(cons 1)",
        "(cons true nil)",
        "(cons (/ 1.0 2.0) nil)",
    ] {
        assert!(judged(&source, &format!("((define-fun xs () L {body}))")).is_err());
    }
    assert!(judged(&source, "((define-fun xs () Other other))").is_err());
}

#[test]
fn constructors_and_testers_use_the_declared_datatype() {
    let source = format!("{LIST} (assert ((_ is cons) (cons 1 nil))) (assert (not ((_ is nil) (cons 1 nil)))) (assert ((_ is nil) (as nil L)))");
    assert!(judged(&source, "()").is_ok());
    assert!(judged(&format!("{LIST} (assert ((_ is nil) (cons 1 nil)))"), "()").is_err());
    assert!(judged(
        &format!("{LIST} (declare-datatype E ((e))) (assert ((_ is nil) e))"),
        "()"
    )
    .is_err());
    assert!(judged(&format!("{LIST} (assert ((_ is nil) nil nil))"), "()").is_err());
    assert!(judged(
        &format!("{LIST} (assert (= ((as cons L) 1 nil) (cons 1 nil)))"),
        "()"
    )
    .is_ok());
}

#[test]
fn datatype_groups_accept_mutually_recursive_values() {
    let source = "(declare-datatypes ((A 0) (B 0)) (((az) (ab (toB B))) ((bz) (ba (toA A))))) (declare-const x A) (assert (= (toB x) (ba az)))";
    assert!(judged(source, "((define-fun x () A (ab (ba az))))").is_ok());
}

#[test]
fn matching_selector_preserves_constructor_field_over_a_model_override() {
    let source = format!("{LIST} (assert (= (head (cons 7 nil)) 7))");
    let model = "((define-fun head ((x L)) Int 99))";
    assert!(judged(&source, model).is_ok());
    assert!(judged(
        &format!("{LIST} (assert (= (head (cons 7 nil)) 99))"),
        model
    )
    .is_err());
}

#[test]
fn wrong_constructor_selector_requires_a_typed_model_interpretation() {
    let source = format!("{LIST} (assert (= (head nil) 7))");
    assert!(judged(&source, "()").is_err());
    assert!(judged(&source, "((define-fun head ((x L)) Int 7))").is_ok());
    assert!(judged(&source, "((define-fun head ((x L)) Int 8))").is_err());
    assert!(judged(&source, "((define-fun head ((x L)) Bool true))").is_err());
    assert!(judged(&source, "((define-fun head ((x L)) Int true))").is_err());
    assert!(judged(&source, "((define-fun head ((x Int)) Int 7))").is_err());
    assert!(judged(
        &format!("{source} (assert (= (head nil) 8))"),
        "((define-fun head ((x L)) Int 7))"
    )
    .is_err());
}

#[test]
fn selectors_reject_values_of_another_datatype() {
    let source = format!("{LIST} (declare-datatype E ((e))) (assert (= (head e) 7))");
    assert!(judged(&source, "((define-fun head ((x L)) Int 7))").is_err());
}

#[test]
fn datatype_uf_parameters_and_results_match_original_declarations() {
    let source = format!("{LIST} (declare-fun f (L) L) (assert (= (head (f nil)) 3))");
    assert!(judged(&source, "((define-fun f ((x L)) L (cons 3 nil)))").is_ok());
    assert!(judged(&source, "((define-fun f ((x Int)) L (cons 3 nil)))").is_err());
    assert!(judged(&source, "((define-fun f ((x L)) Int 3))").is_err());
    assert!(judged(&source, "((define-fun f ((x L)) L 3))").is_err());
    assert!(judged(
        &format!("{LIST} (declare-fun f (L) Int) (assert (= (f 3) 7))"),
        "((define-fun f ((x L)) Int 7))"
    )
    .is_err());
}

#[test]
fn datatype_bit_vector_fields_keep_their_width_and_value() {
    let source = "(declare-datatype D ((box (bits (_ BitVec 4))))) (declare-const x D) (assert (= (bvadd (bits x) #b0001) #b1000))";
    assert!(judged(source, "((define-fun x () D (box #b0111)))").is_ok());
    assert!(judged(source, "((define-fun x () D (box #b0110)))").is_err());
    assert!(judged(source, "((define-fun x () D (box #b111)))").is_err());
}

#[test]
fn qualified_uninterpreted_values_include_the_declared_sort() {
    let source = "(declare-sort U 0) (declare-sort V 0) (declare-datatype D ((box (value U)))) (declare-const x D) (declare-const u U) (assert (= (value x) u))";
    let model = "((define-fun u () U (as @a U)) (define-fun x () D (box (as @a U))))";
    assert!(judged(source, model).is_ok());
    assert!(judged(
        source,
        "((define-fun u () U (as @a V)) (define-fun x () D (box (as @a U))))"
    )
    .is_err());
    let commands = forms("(declare-sort U 0) (declare-sort V 0)");
    let terms = forms("(as @a U) (as @a V) (as @a U)");
    let values = evaluate(&commands.iter().collect::<Vec<_>>(), "()", &terms).unwrap();
    assert_ne!(values[0], values[1]);
    assert_eq!(values[0], values[2]);
    assert_eq!(values[0], Value::Uninterpreted("U".into(), "@a".into()));
}

#[test]
fn monomorphic_sort_aliases_preserve_datatype_and_field_types() {
    let source = "(define-sort N () Int) (declare-datatype D ((box (value N)))) (define-sort E () D) (declare-const x E) (assert (= (value x) 4))";
    assert!(judged(source, "((define-fun x () D (box 4)))").is_ok());
    assert!(judged(source, "((define-fun x () D (box true)))").is_err());
    let numeric = "(define-sort Identity (T) T) (declare-const n (Identity Int)) (assert (= n 4))";
    assert!(judged(numeric, "((define-fun n () Int 4))").is_ok());
}

#[test]
fn exact_numeric_conversions_preserve_integrality_and_floor() {
    let source = "(assert (= (to_real 3) 3.0)) (assert (= (to_int (/ 3.0 2.0)) 1)) (assert (= (to_int (/ (- 3.0) 2.0)) (- 2))) (assert (= (to_int (- 2.0)) (- 2))) (assert (is_int 2.0)) (assert (not (is_int (/ 1.0 2.0))))";
    assert!(judged(source, "()").is_ok());
    assert!(judged("(assert (= (to_int (/ (- 3.0) 2.0)) (- 1)))", "()").is_err());
    assert!(judged("(assert (= (to_real (/ 3.0 2.0)) 1.5))", "()").is_err());
    for term in [
        "(to_real)",
        "(to_real 1 2)",
        "(to_int)",
        "(to_int 1 2)",
        "(is_int)",
        "(is_int 1 2)",
    ] {
        assert!(judged(&format!("(assert (= {term} {term}))"), "()").is_err());
    }
}
