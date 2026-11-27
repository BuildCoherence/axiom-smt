use std::rc::Rc;

use super::*;
use crate::engine::datatype::bridge::source;
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn solved(script: &str) -> (super::super::Accepted, Names) {
    let mut input = source(script).unwrap();
    let names = std::mem::take(&mut input.names);
    let (run, accepted) =
        crate::engine::datatype::solve_script(input, control(), usize::MAX).unwrap();
    assert_eq!(run.status, "sat", "{script}");
    (accepted.expect("a SAT keeps its evaluated model"), names)
}

fn printed(script: &str) -> String {
    let (accepted, names) = solved(script);
    model(&accepted.input, &names, &accepted.model, &control()).unwrap()
}

fn status(script: &str) -> &'static str {
    let input = source(script).unwrap();
    crate::engine::datatype::solve_script(input, control(), usize::MAX)
        .unwrap()
        .0
        .status
}

/// The printed model's definitions of constants and functions, one per line.
fn definitions(model: &str) -> Vec<String> {
    model
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("(define-fun"))
        .map(str::to_owned)
        .collect()
}

/// The script with every declared symbol replaced by its printed definition: SAT exactly when the
/// printed values make every assertion true.
fn substituted(declarations: &str, assertions: &str, definitions: &[String]) -> String {
    format!(
        "(set-logic QF_UFDT){declarations}{}{assertions}",
        definitions.concat()
    )
}

const LIST: &str = "(declare-datatypes ((L 0)) (((nil) (cons (hd Bool) (tl L)))))";

#[test]
fn recursive_values_print_as_finite_constructor_terms() {
    let model = printed(&format!(
        "(set-logic QF_DT){LIST}(declare-const x L)(assert ((_ is cons) x))(assert (hd x))\
         (assert ((_ is cons) (tl x)))(assert (not (hd (tl x))))(assert ((_ is nil) (tl (tl x))))"
    ));
    assert!(
        model.contains("(define-fun x () L (cons true (cons false nil)))"),
        "{model}"
    );
}

#[test]
fn nullary_constructors_of_parametric_instances_are_qualified() {
    let model = printed(
        "(set-logic QF_DT)(declare-datatype Box (par (T) ((none) (some (val T)))))\
         (declare-const b (Box Bool))(declare-const c (Box Bool))(assert ((_ is none) b))\
         (assert ((_ is some) c))(assert (val c))",
    );
    assert!(
        model.contains("(define-fun b () (Box Bool) (as none (Box Bool)))"),
        "{model}"
    );
    assert!(
        model.contains("(define-fun c () (Box Bool) (some true))"),
        "{model}"
    );
}

#[test]
fn uninterpreted_values_print_as_distinct_abstract_values() {
    let model = printed(
        "(set-logic QF_UFDT)(declare-sort U 0)(declare-const u U)(declare-const v U)\
         (assert (not (= u v)))",
    );
    let lines = definitions(&model);
    let value = |name: &str| {
        lines
            .iter()
            .find(|line| line.starts_with(&format!("(define-fun {name} () U (as @m0_")))
            .unwrap_or_else(|| panic!("{model}"))
            .clone()
    };
    assert_ne!(
        value("u")
            .rsplit_once(' ')
            .unwrap()
            .0
            .rsplit_once(' ')
            .unwrap()
            .1,
        value("v")
            .rsplit_once(' ')
            .unwrap()
            .0
            .rsplit_once(' ')
            .unwrap()
            .1,
        "{model}"
    );
}

#[test]
fn a_selector_on_another_constructor_prints_the_value_it_was_evaluated_with() {
    let model = printed(&format!(
        "(set-logic QF_DT){LIST}(declare-const x L)(assert ((_ is nil) x))(assert (hd x))"
    ));
    assert!(model.contains("(define-fun x () L nil)"), "{model}");
    assert!(
        model.contains(
            "(define-fun hd ((x!0 L)) Bool (ite ((_ is cons) x!0) (hd x!0) (ite (= x!0 nil) true false)))"
        ),
        "{model}"
    );
}

#[test]
fn functions_print_their_rows_over_parameters() {
    let declarations = "(declare-datatype C ((r) (g) (b)))";
    let assertions = "(assert (= (f r) g))(assert (= (f g) b))(assert (not (= (f b) r)))";
    let model = printed(&format!(
        "(set-logic QF_UFDT){declarations}(declare-fun f (C) C){assertions}"
    ));
    let lines = definitions(&model);
    let f = lines
        .iter()
        .find(|line| line.starts_with("(define-fun f ((x!0 C)) C (ite (= x!0 "))
        .unwrap_or_else(|| panic!("{model}"));
    assert_eq!(
        status(&substituted(
            declarations,
            assertions,
            std::slice::from_ref(f)
        )),
        "sat"
    );
}

#[test]
fn the_printed_model_is_the_evaluated_one_and_an_altered_value_is_refuted() {
    let declarations = format!("{LIST}(declare-datatype C ((r) (g)))");
    let assertions = "(assert ((_ is cons) x))(assert (= (tl x) y))(assert (not (= c (f y))))\
                      (assert (= (f x) r))(assert (hd x))";
    let model = printed(&format!(
        "(set-logic QF_UFDT){declarations}(declare-const x L)(declare-const y L)(declare-const c C)\
         (declare-fun f (L) C){assertions}"
    ));
    let lines: Vec<String> = definitions(&model)
        .into_iter()
        .filter(|line| !line.starts_with("(define-fun hd ") && !line.starts_with("(define-fun tl "))
        .collect();
    assert_eq!(lines.len(), 4, "{model}");
    assert_eq!(
        status(&substituted(&declarations, assertions, &lines)),
        "sat"
    );
    let c = lines
        .iter()
        .position(|line| line.starts_with("(define-fun c "))
        .unwrap();
    let mut altered = lines.clone();
    altered[c] = if lines[c].ends_with(" r)") {
        lines[c].replace(" r)", " g)")
    } else {
        lines[c].replace(" g)", " r)")
    };
    assert_ne!(altered, lines);
    assert_eq!(
        status(&substituted(&declarations, assertions, &altered)),
        "unsat"
    );
}

#[test]
fn values_are_read_from_the_same_model() {
    let script = format!(
        "(set-logic QF_DT){LIST}(declare-const x L)(assert ((_ is cons) x))(assert (not (hd x)))\
         (assert ((_ is nil) (tl x)))"
    );
    let (accepted, names) = solved(&script);
    let mut reader = crate::reader::FormReader::new("values.smt2");
    reader
        .feed(b"(x (tl x) (hd x) (cons true x) (hd (tl x)) (= x (cons false nil)))")
        .unwrap();
    reader.finish();
    let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("a term list");
    };
    let crate::reader::NodeKind::List(items) = form.kind() else {
        panic!("a term list");
    };
    let items: Vec<_> = items.iter().collect();
    let mut script_state = crate::engine::datatype::bridge::Script::default();
    let mut commands = crate::reader::FormReader::new("script.smt2");
    commands.feed(script.as_bytes()).unwrap();
    commands.finish();
    let control = control();
    while let Ok(crate::reader::ReadOutcome::Item(command)) = commands.next_form() {
        script_state.command(command, &control, usize::MAX).unwrap();
    }
    let (input, terms) = script_state
        .with_terms(&items, &control, usize::MAX)
        .unwrap();
    let values = values(
        &accepted.input,
        &names,
        &accepted.model,
        &input.context,
        &input.signature,
        &terms,
        &control,
    )
    .unwrap();
    let wrong = model(&accepted.input, &names, &accepted.model, &control).unwrap();
    let hd_nil = if wrong.contains("(ite (= x!0 nil) true false)") {
        "true"
    } else {
        "false"
    };
    assert_eq!(
        values,
        [
            "(cons false nil)",
            "nil",
            "false",
            "(cons true (cons false nil))",
            hd_nil,
            "true"
        ],
        "{wrong}"
    );
}

#[test]
fn a_value_term_over_an_instance_the_model_lacks_is_refused() {
    let script = "(set-logic QF_DT)(declare-datatype Box (par (T) ((none) (some (val T)))))\
                  (declare-const b (Box Bool))(assert ((_ is some) b))";
    let (accepted, names) = solved(script);
    let mut reader = crate::reader::FormReader::new("values.smt2");
    reader
        .feed(b"((as none (Box (Box Bool))) (some (as none (Box (Box Bool)))))")
        .unwrap();
    reader.finish();
    let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("a term list");
    };
    let crate::reader::NodeKind::List(items) = form.kind() else {
        panic!("a term list");
    };
    let items: Vec<_> = items.iter().collect();
    let mut script_state = crate::engine::datatype::bridge::Script::default();
    let mut commands = crate::reader::FormReader::new("script.smt2");
    commands.feed(script.as_bytes()).unwrap();
    commands.finish();
    let control = control();
    while let Ok(crate::reader::ReadOutcome::Item(command)) = commands.next_form() {
        script_state.command(command, &control, usize::MAX).unwrap();
    }
    let (input, terms) = script_state
        .with_terms(&items, &control, usize::MAX)
        .unwrap();
    assert_eq!(terms.len(), 2);
    let refused = values(
        &accepted.input,
        &names,
        &accepted.model,
        &input.context,
        &input.signature,
        &terms,
        &control,
    );
    assert_eq!(
        refused,
        Err("get-value names a datatype the model does not cover".to_owned())
    );
}
