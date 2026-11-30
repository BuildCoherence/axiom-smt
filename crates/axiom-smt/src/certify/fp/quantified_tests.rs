use super::*;
use crate::query::CheckLimits;

fn accepts(script: &str, witnesses: &[Value]) -> bool {
    let commands = parse(script).unwrap();
    judge_with_witnesses(
        &commands.iter().collect::<Vec<_>>(),
        "()",
        witnesses,
        &CheckControl::new(&CheckLimits::default()),
    )
    .is_ok()
}

#[test]
fn existential_judge_checks_original_bodies_and_every_assertion() {
    let zero = Value::Float(Format::new(3, 3).unwrap(), 0);
    let one = Value::Float(Format::new(3, 3).unwrap(), 12);
    let assertion = "(assert (exists ((x (_ FloatingPoint 3 3))) (fp.isZero x)))";
    assert!(accepts(assertion, std::slice::from_ref(&zero)));
    assert!(!accepts(assertion, &[one]));
    assert!(!accepts(
        &format!("{assertion}(assert false)"),
        std::slice::from_ref(&zero)
    ));
    assert!(!accepts(assertion, &[]));
    assert!(!accepts(assertion, &[zero.clone(), zero]));
    assert!(!accepts(assertion, &[Value::Bits(6, Integer::from(0))]));
    assert!(!accepts(
        "(assert (or true (exists ((x Bool)) x)))",
        &[Value::Boolean(false)]
    ));
    assert!(!accepts(
        "(assert (exists ((x Bool)) (= x #b0)))",
        &[Value::Bits(1, Integer::from(0))]
    ));
}

#[test]
fn projected_witness_models_require_original_values_sorts_and_complete_witnesses() {
    let commands = parse("(declare-const a Float32)(assert (fp.isNaN a))(assert (exists ((x Float32)) (fp.isZero x)))").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let names = vec!["w".to_owned()];
    for model in [
        "((define-fun a () Float32 (_ NaN 8 24))(define-fun w () Float32 (_ +zero 8 24)))",
        "((define-fun w () Float32 (_ -zero 8 24))(define-fun a () Float32 (_ NaN 8 24)))",
    ] {
        let (text, _) = judge_projected_witnesses(&refs, model, &names, &control).unwrap();
        assert!(!model_values(&text, &control).unwrap().contains_key("w"));
    }
    for model in [
        "((define-fun a () Float32 (_ NaN 8 24)))",
        "((define-fun a () Float32 (_ NaN 8 24))(define-fun w () Bool true))",
        "((define-fun a () Float32 (_ NaN 8 24))(define-fun w () Float32 (_ +oo 8 24)))",
        "((define-fun a () Float32 (_ +zero 8 24))(define-fun w () Float32 (_ +zero 8 24)))",
        "((define-fun a () Float32 (_ NaN 8 24))(define-fun w () Float32 (_ +zero 8 24))(define-fun extra () Bool true))",
    ] {
        assert!(judge_projected_witnesses(&refs, model, &names, &control).is_err(), "{model}");
    }
}

#[test]
fn existential_judge_checks_polarity_before_evaluation() {
    for assertion in [
        "(forall ((x Bool)) x)",
        "(not (exists ((x Bool)) x))",
        "(= true (exists ((x Bool)) x))",
        "(ite (exists ((x Bool)) x) true true)",
        "(let ((p (exists ((x Bool)) x))) p)",
        "(or true (forall ((x Bool)) x))",
        "(exists ((x Bool)) (forall ((y Bool)) y))",
    ] {
        assert!(
            !accepts(
                &format!("(assert {assertion})"),
                &[Value::Boolean(true), Value::Boolean(true)]
            ),
            "{assertion}"
        );
    }
    assert!(accepts(
        "(assert (not (forall ((x Bool)) x)))",
        &[Value::Boolean(false)]
    ));
    assert!(accepts(
        "(assert (=> (forall ((x Bool)) x) false))",
        &[Value::Boolean(false)]
    ));
    assert!(!accepts(
        "(assert (not (forall ((x Bool)) x)))",
        &[Value::Boolean(true)]
    ));
    assert!(!accepts(
        "(assert (or true (forall ((x Bool)) x)))",
        &[Value::Boolean(false)]
    ));
}

#[test]
fn existential_judge_preserves_nested_and_simultaneous_local_bindings() {
    let script = "(assert (exists ((x Bool)) (and x (let ((a x) (x false)) (exists ((x Bool)) (and a x))))))";
    assert!(accepts(
        script,
        &[Value::Boolean(true), Value::Boolean(true)]
    ));
    assert!(!accepts(
        script,
        &[Value::Boolean(false), Value::Boolean(true)]
    ));
    assert!(!accepts(
        script,
        &[Value::Boolean(true), Value::Boolean(false)]
    ));
    assert!(accepts(
        "(define-sort B () Bool)(assert (! (ite true (exists ((x B)) x) false) :named a))",
        &[Value::Boolean(true)]
    ));
    for script in [
        "(assert (exists ((x Bool) (x Bool)) x))",
        "(assert (exists () true))",
        "(assert (exists ((x Bool Bool)) x))",
    ] {
        assert!(!accepts(
            script,
            &[Value::Boolean(true), Value::Boolean(true)]
        ));
    }
    assert!(!accepts("(define-fun |or| ((a Bool) (b Bool)) Bool (and a b))(assert (|or| true (exists ((x Bool)) x)))", &[Value::Boolean(true)]));
}
