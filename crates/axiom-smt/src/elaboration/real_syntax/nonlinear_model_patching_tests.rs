use super::*;
use crate::query::CheckLimits;

fn attempt(body: &str, fixed: &[(&str, i32)]) -> Option<RealModel> {
    let control = CheckControl::new(&CheckLimits::default());
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    let originals = super::super::tests::originals_of(&script, RealSyntaxLogic::QfNia, &control);
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let view = abstraction(&originals, true, &mut meter, None).unwrap();
    let constraints: Vec<_> = fixed
        .iter()
        .map(|&(name, value)| {
            let id = originals
                .symbols
                .iter()
                .position(|symbol| symbol.name == name)
                .unwrap();
            format!(
                "(= v{id} {})",
                super::super::super::script::integer(&value.into())
            )
        })
        .collect();
    let script = view.with_lemmas(&constraints);
    let row = int_lowering::run_relaxation(
        &mut script.as_bytes(),
        "integer model patching",
        RealSyntaxLogic::QfLia,
        Rc::new(control.within_work(limits.work)),
        limits,
        None,
    );
    let proposed = row.model.unwrap();
    let found = search(&originals, &view, &proposed, &control)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(&originals, &roots, &found, &limits, &control));
    Some(found)
}

#[test]
fn product_patching_isolates_an_exact_integer_factor() {
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 37))(assert (> x 0))(assert (> y 0))",
        &[("x", 1), ("y", 1)],
    )
    .is_some());
}

#[test]
fn product_patching_keeps_large_and_negative_values_exact() {
    let value = rug::Integer::from(1) << 80_u32;
    assert!(attempt(
        &format!(
            "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) (- {value})))(assert (< x 0))(assert (> y 0))"
        ),
        &[("x", -1), ("y", 1)],
    )
    .is_some());
}

#[test]
fn product_patching_preserves_guards_and_linear_dependencies() {
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (* x y) 37))(assert (= (+ x z) 40))\
         (assert (> x 0))(assert (> y 0))(assert (> z 0))\
         (assert (or (= y 1) (= z 3)))",
        &[("x", 1), ("y", 1), ("z", 39)],
    )
    .is_some());
}

#[test]
fn product_patching_never_publishes_a_false_original() {
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 37))(assert (= x 1))(assert (= y 1))",
        &[("x", 1), ("y", 1)],
    )
    .is_none());
}

#[test]
fn product_patching_handles_zero_and_refuses_fractional_isolation() {
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 0))(assert (= y 3))",
        &[("x", 1), ("y", 3)],
    )
    .is_some());
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 7))(assert (= y 3))",
        &[("x", 1), ("y", 3)],
    )
    .is_none());
}

#[test]
fn product_patching_does_not_treat_repeated_factors_as_linear() {
    assert!(attempt("(declare-const x Int)(assert (= (* x x) 7))", &[("x", 1)],).is_none());
}

#[test]
fn product_patching_respects_exhaustion() {
    let control = CheckControl::new(&CheckLimits::default());
    let originals = super::super::tests::originals_of(
        "(set-logic QF_NIA)(declare-const x Int)(assert (= (* x x) 7))(check-sat)",
        RealSyntaxLogic::QfNia,
        &control,
    );
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let view = abstraction(&originals, true, &mut meter, None).unwrap();
    let preferred = model_of(&originals, vec![RealEvalValue::Int(1.into())]);
    assert!(search(&originals, &view, &preferred, &control.within_work(0)).is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn product_patching_keeps_an_already_correct_shared_product() {
    assert!(attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (* y x) 6))(assert (= (* y z) 10))",
        &[("x", 1), ("y", 2), ("z", 5)],
    )
    .is_some());
}
