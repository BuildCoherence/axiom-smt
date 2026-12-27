use super::super::{
    candidate,
    pipe::{lower_prepared, prepare, read},
    tests::control,
    Breakage,
};
use crate::engine::theory::lra::join::Declared;

fn checked(extra: &str) -> bool {
    with_pivots(extra, 10000)
}

fn with_pivots(extra: &str, pivots: usize) -> bool {
    let script = format!(
        "(set-logic QF_LRA)
        (declare-fun x () Real)(declare-fun y () Real)
        (declare-fun z () Real)(declare-fun w () Real)
        (assert (> y 0))(assert (< w 0))
        (assert (or (and (= (* 2 z) y) (< y x) (> z 1))
                    (and (> w 0) (= z (+ 1 x)))))
        (assert (or (and (> x 2) (< x 4)) (<= x 0)))
        {extra}(check-sat)"
    );
    let control = control();
    let parsed = read(&mut script.as_bytes(), &control).unwrap();
    let prepared = prepare(&parsed, &control, usize::MAX).unwrap();
    let (context, arena, lowered, _) =
        lower_prepared(&parsed, &prepared, &control, usize::MAX, Breakage::Faithful).unwrap();
    let declared = lowered
        .variables
        .iter()
        .map(|v| Declared {
            name: v.name.clone(),
            node: v.node,
            real: true,
        })
        .collect::<Vec<_>>();
    candidate::checked(
        &arena,
        context.bool_sort(),
        &lowered.roots,
        &declared,
        &control,
        |p| super::propose(p, &control, pivots),
    )
    .is_some()
}

#[test]
fn join_shared_bounds_and_lift_through_disjunctions_without_simplex_pivots() {
    assert!(with_pivots("(assert (< (+ x w) 1))", 0));
    assert!(!with_pivots("(assert (> (+ x w) 4))", 0));
}

#[test]
fn recovers_equation_strict_interval_and_unused_bound() {
    assert!(checked(""));
}

#[test]
fn strict_endpoint_and_inconsistent_alternative_have_no_witness() {
    assert!(!checked("(assert (<= x 2))"));
}
