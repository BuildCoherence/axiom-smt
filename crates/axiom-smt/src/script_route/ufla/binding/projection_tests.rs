use std::rc::Rc;

use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};
use crate::script_route::{Decision, ScriptDriver};

#[test]
fn empty_assertion_terms_remain_invalid() {
    let original = vec![forms("(assert ())")];
    assert!(verify(&original, &original, &HashSet::new(), &control()).is_err());
}

#[test]
fn every_retained_command_keeps_its_definition_dependencies() {
    for command in [
        "(define-fun-rec use () Bool p)",
        "(define-funs-rec ((use () Bool)) (p))",
        "(define-const use Bool p)",
        "(get-value (p))",
    ] {
        let original = vec![forms(&format!(
            "(define-fun p () Bool (forall ((x Int)) false)){command}"
        ))];
        let projected = vec![original[0][1..].to_vec()];
        assert!(
            verify(&original, &projected, &HashSet::new(), &control()).is_err(),
            "{command}"
        );
        assert!(
            verify(&original, &original, &HashSet::new(), &control()).is_ok(),
            "{command}"
        );
    }
}

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("projection test");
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

#[test]
fn projected_assertion_replaced_by_false_is_rejected() {
    let original = vec![forms("(declare-const x Int)(assert (= x 1))")];
    let mut projected = original.clone();
    projected[0][1] = forms("(assert false)").remove(0);
    assert!(verify(&original, &projected, &HashSet::new(), &control()).is_err());
}

#[test]
fn dropped_referenced_definition_is_rejected() {
    let original = vec![forms("(define-fun p () Bool true)(assert p)")];
    let projected = vec![vec![original[0][1].clone()]];
    assert!(verify(&original, &projected, &HashSet::new(), &control()).is_err());
}

#[test]
fn nonliteral_label_carrier_is_rejected() {
    for body in [
        "(or false (! false :named p))",
        "(! true :named p)",
        "(or |true| (! false :named p))",
        "(or true false)",
    ] {
        let original = vec![forms(&format!("(assert {body})(assert true)"))];
        let projected = vec![vec![original[0][1].clone()]];
        assert!(
            verify(&original, &projected, &HashSet::from([0]), &control()).is_err(),
            "{body}"
        );
    }
}

#[test]
fn original_occurrences_bind_after_only_unreachable_owners_are_removed() {
    let original = vec![forms(
        "(define-fun p ((x Int)) Bool (forall ((y Int)) (= x y)))\
        (assert (or true (! (forall ((z Int)) false) :named q)))\
        (declare-const x Int)(assert (= x 0))(assert (= x 0))",
    )];
    let projected = vec![original[0][2..].to_vec()];
    let source = verify(&original, &projected, &HashSet::from([1]), &control()).unwrap();
    assert!(std::ptr::eq(source[1], &original[0][3]));
    assert!(std::ptr::eq(source[2], &original[0][4]));
    let script =
        super::super::term::read(&projected.iter().flatten().collect::<Vec<_>>(), false).unwrap();
    assert_eq!(
        super::super::bind(&source, &script, false, &control()),
        Ok(())
    );
    let mut missing = projected.clone();
    missing[0].pop();
    assert!(verify(&original, &missing, &HashSet::from([1]), &control()).is_err());
}

#[test]
fn projection_follows_transitive_definitions_and_label_owners() {
    for text in [
        "(define-fun p () Bool q)(define-fun q () Bool true)(assert p)",
        "(define-fun p () Bool true)(assert (or true (! p :named q)))(assert q)",
        "(define-fun p () Bool (! true :named q))(assert q)",
    ] {
        let original = vec![forms(text)];
        for removed in 0..original[0].len() - 1 {
            let mut projected = original.clone();
            projected[0].remove(removed);
            let names = if text.contains("(or true") {
                HashSet::from([1])
            } else {
                HashSet::new()
            };
            assert!(
                verify(&original, &projected, &names, &control()).is_err(),
                "{text}: {removed}"
            );
        }
    }
}

#[test]
fn projection_respects_parallel_lets_parameters_and_quantifier_binders() {
    for text in [
        "(define-fun p () Bool false)(assert (let ((p true)) p))",
        "(define-fun p () Bool false)(define-fun id ((p Bool)) Bool p)(assert (id true))",
        "(define-fun p () Bool false)(assert (forall ((p Bool)) p))",
    ] {
        let original = vec![forms(text)];
        let projected = vec![original[0][1..].to_vec()];
        assert!(
            verify(&original, &projected, &HashSet::new(), &control()).is_ok(),
            "{text}"
        );
    }
    let original = vec![forms(
        "(define-fun p () Bool false)(assert (let ((p true) (q p)) q))",
    )];
    assert!(verify(
        &original,
        &[original[0][1..].to_vec()],
        &HashSet::new(),
        &control()
    )
    .is_err());
}

#[test]
fn projection_rejects_shadowed_literals_changed_levels_and_declarations() {
    let original = vec![forms(
        "(declare-const true Bool)(assert (or true (! false :named q)))(assert false)",
    )];
    assert!(verify(
        &original,
        &[vec![original[0][0].clone(), original[0][2].clone()]],
        &HashSet::from([1]),
        &control()
    )
    .is_err());
    let original = vec![forms("(declare-const x Int)"), forms("(assert (= x 0))")];
    assert!(verify(
        &original,
        &[
            Vec::new(),
            vec![original[0][0].clone(), original[1][0].clone()]
        ],
        &HashSet::new(),
        &control()
    )
    .is_err());
    assert!(verify(&original, &original[..1], &HashSet::new(), &control()).is_err());
    assert!(verify(&original, &original, &HashSet::from([1]), &control()).is_err());
    assert!(verify(
        &original,
        &[Vec::new(), original[1].clone()],
        &HashSet::new(),
        &control()
    )
    .is_err());
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(verify(&original, &original, &HashSet::new(), &stopped).is_err());
}

#[test]
fn corrupted_projection_never_publishes_a_refutation() {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            tamper::set(None);
        }
    }
    fn corrupt(levels: &mut [Vec<SExpr>]) {
        *levels[0].last_mut().unwrap() = forms("(assert false)").remove(0);
    }
    for (logic, sort) in [
        ("ALIA", "Int"),
        ("ANIA", "Int"),
        ("UFNIA", "Int"),
        ("AUFNIRA", "Int"),
        ("UFDTNIA", "Int"),
        ("UFNRA", "Real"),
    ] {
        let mut driver = crate::script_route::ufla::Driver::new(logic).unwrap();
        let mut reader = FormReader::new("projection driver test");
        reader
            .feed(format!("(declare-const x {sort})(assert (= x 1))").as_bytes())
            .unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            driver.command(form, &control()).unwrap();
        }
        assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
        let _restore = Restore;
        tamper::set(Some(corrupt));
        assert_eq!(driver.check(control()).unwrap(), Decision::Unknown);
        assert!(driver.reason().unwrap().contains("source binding"));
        assert_eq!(driver.unsat_level(), None);
        tamper::set(None);
    }
}

#[test]
fn global_carriers_require_a_literal_true_body_before_any_answer() {
    for logic in ["ALIA", "ANIA", "UFNIA", "AUFNIRA", "UFDTNIA", "UFNRA"] {
        for (literal, expected) in [("true", Decision::Sat), ("false", Decision::Unknown)] {
            let mut driver = crate::script_route::ufla::Driver::new(logic).unwrap();
            let mut reader = FormReader::new("global carrier test");
            reader
                .feed(format!("(assert (or {literal} (! false :named q)))").as_bytes())
                .unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("assertion");
            };
            driver.global_command(form, &control()).unwrap();
            assert_eq!(
                driver.check(control()).unwrap(),
                expected,
                "{logic}: {literal}"
            );
        }
    }
}

#[test]
fn projection_refuses_malformed_or_ambiguous_omission_owners() {
    for text in [
        "(define-fun p () Bool)",
        "(define-fun p ((x)) Bool true)",
        "(define-fun p ((x Int) (x Int)) Bool true)",
        "(define-fun p () Bool (let ((x)) true))",
        "(define-fun p () Bool (! true :named))",
        "(define-fun p () Bool (! true :named q :named q))",
        "(define-fun p () Bool true)(define-fun p () Bool false)",
        "(define-fun p () Bool (! true :named q))(declare-const q Bool)",
        "(declare-const q Bool)(define-fun p () Bool (! true :named q))",
    ] {
        let original = vec![forms(text)];
        assert!(
            verify(&original, &[Vec::new()], &HashSet::new(), &control()).is_err(),
            "{text}"
        );
    }
    let original = vec![forms("(assert true)(assert true)")];
    let mut reordered = original.clone();
    reordered[0].swap(0, 1);
    assert!(verify(&original, &reordered, &HashSet::new(), &control()).is_err());
}

#[test]
fn unused_boolean_argument_functions_can_be_omitted() {
    for declaration in [
        "(declare-fun f (Bool Int) Real)",
        "(declare-fun f (Bool) Bool)",
    ] {
        let original = vec![forms(&format!("{declaration}(assert true)"))];
        let projected = vec![original[0][1..].to_vec()];
        assert!(verify(&original, &projected, &HashSet::new(), &control()).is_ok());
    }
}

#[test]
fn live_declarations_cannot_be_omitted() {
    for text in [
        "(declare-fun f (Bool) Int)(assert (= (f true) 0))",
        "(declare-fun f (Bool) Int)(define-fun p () Bool (= (f true) 0))(assert p)",
        "(declare-fun f (Bool) Int)(assert (or true (! (= (f true) 0) :named p)))(assert p)",
        "(declare-fun f (Bool) Int)(assert (let ((f 0) (p (f true))) (= p 0)))",
    ] {
        let original = vec![forms(text)];
        let projected = vec![original[0][1..].to_vec()];
        assert!(
            verify(&original, &projected, &HashSet::new(), &control()).is_err(),
            "{text}"
        );
    }
}

#[test]
fn unread_or_malformed_declarations_cannot_be_omitted() {
    for declaration in [
        "(declare-fun f () Int)",
        "(declare-fun f (Int) Int)",
        "(declare-fun f (Bool) Other)",
        "(declare-fun f (Bool Other) Int)",
        "(declare-fun f Bool Int)",
        "(declare-fun f (Other) Int)",
        "(declare-fun f () Other)",
        "(declare-fun f () Int extra)",
        "(declare-const f Other)",
        "(declare-const f Int extra)",
        "(declare-fun f (|Bool|) Int)",
    ] {
        let original = vec![forms(&format!("{declaration}(assert true)"))];
        let projected = vec![original[0][1..].to_vec()];
        assert!(
            verify(&original, &projected, &HashSet::new(), &control()).is_err(),
            "{declaration}"
        );
    }
    let original = vec![forms(
        "(declare-fun f () Int)(declare-fun f () Int)(assert true)",
    )];
    let projected = vec![original[0][2..].to_vec()];
    assert!(verify(&original, &projected, &HashSet::new(), &control()).is_err());
}

#[test]
fn lexical_bindings_do_not_keep_an_unreferenced_declaration() {
    for text in [
        "(declare-fun f (Bool) Int)(assert (let ((f 0)) (= f 0)))",
        "(declare-fun f (Bool) Int)(define-fun p ((f Int)) Bool (= f 0))(assert (p 0))",
        "(declare-fun f (Bool) Int)(define-fun p () Bool (= (f true) 0))(assert true)",
    ] {
        let original = vec![forms(text)];
        let projected = vec![original[0][1..].to_vec()];
        let projected = if text.contains("p ()") {
            vec![original[0][2..].to_vec()]
        } else {
            projected
        };
        assert!(
            verify(&original, &projected, &HashSet::new(), &control()).is_ok(),
            "{text}"
        );
    }
}
