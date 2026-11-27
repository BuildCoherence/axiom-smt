use super::*;

fn sampled(
    body: &str,
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
) -> Option<Vec<RealEvalValue>> {
    let originals = originals(body);
    let sorts = sorts(&originals.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let control = CheckControl::new(&CheckLimits::default());
    super::super::parameter::search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        bits,
        &|assigned| {
            let truths = values(
                &originals.nodes,
                &[],
                &vec![false; originals.nodes.len()],
                &Default::default(),
                assigned,
                bits,
            );
            originals
                .roots
                .iter()
                .all(|r| matches!(truths[r.node as usize], Some(Value::Truth(true))))
                && accept(assigned)
        },
        &control,
    )
}

#[test]
fn normalized_inverse_equations_restore_the_original_symbol_order() {
    let found = sampled(
        "(declare-const inverse Real)(declare-const x Real)(declare-const shifted Real)\
         (assert (= (- (* inverse x) 1.0) 0.0))\
         (assert (= (- shifted x) 2.0))(assert (> x 0.0))(assert (< x 1.0))",
        256,
        &|_| true,
    )
    .expect("a completed inverse and affine coordinate");
    assert_eq!(number(&found[0]).unwrap() * number(&found[1]).unwrap(), 1);
    assert_eq!(number(&found[2]).unwrap() - number(&found[1]).unwrap(), 2);
}

#[test]
fn rational_quadratic_completion_keeps_both_signs_and_nondyadic_roots() {
    for sign in [">", "<"] {
        let body =
            format!("(declare-const x Real)(assert (= (* 9.0 x x) 4.0))(assert ({sign} x 0.0))");
        let found = sampled(&body, 256, &|_| true).expect("an exact rational quadratic root");
        assert_eq!(number(&found[0]).unwrap().abs(), q(2, 3));
    }
    assert!(sampled(
        "(declare-const x Real)(assert (= (* x x) 2.0))",
        256,
        &|_| true
    )
    .is_none());
    assert!(sampled(
        "(declare-const x Real)(assert (= (* x x) (- 1.0)))",
        256,
        &|_| true
    )
    .is_none());
}

#[test]
fn zero_symbolic_coefficient_is_not_divided() {
    let base =
        "(declare-const x Real)(declare-const y Real)(assert (= (* x y) 0.0))(assert (= x 0.0))";
    assert!(sampled(&format!("{base}(assert (> y 0.0))"), 256, &|_| true).is_some());
    assert!(sampled(
        "(declare-const x Real)(declare-const y Real)(assert (= (* x y) 1.0))(assert (= x 0.0))",
        256,
        &|_| true
    )
    .is_none());
}

#[test]
fn guarded_equations_never_become_unconditional_completion_rules() {
    let body =
        "(declare-const x Real)(declare-const y Real)(assert (or (= (* x y) 1.0) (= x 0.0)))";
    assert!(sampled(body, 256, &|_| true).is_none());
}

#[test]
fn coupled_equations_leave_a_free_parameter_instead_of_a_cycle() {
    assert!(sampled("(declare-const x Real)(declare-const y Real)(assert (= x (* y y)))(assert (= y (* x x)))(assert (> x 0.0))", 256, &|_| true).is_some());
}

#[test]
fn rejected_complete_candidates_do_not_stop_parameter_search() {
    let found = sampled(
        "(declare-const x Real)(assert (= (* x x) 1.0))",
        256,
        &|values| number(&values[0]) == Some(q(-1, 1)),
    )
    .expect("the other exact root");
    assert_eq!(number(&found[0]), Some(q(-1, 1)));
    assert!(sampled(
        "(declare-const x Real)(assert (= (* x x) 1.0))",
        256,
        &|_| false
    )
    .is_none());
}

#[test]
fn parameter_completion_obeys_rational_size_and_cancellation() {
    assert!(sampled(
        "(declare-const x Real)(assert (= (* x x) 1048576.0))",
        4,
        &|_| true
    )
    .is_none());
    let originals = originals("(declare-const x Real)(assert (= (* x x) 1.0))");
    let (control, token) = super::super::super::tests::cancel_after_polls(3);
    assert!(super::super::parameter::search(
        &originals.nodes,
        &originals.roots,
        &[RealSort::Real],
        &[RealEvalValue::Real(RealRational::from_parts(
            0.into(),
            1.into()
        ))],
        256,
        &|_| true,
        &control
    )
    .is_none());
    assert!(token.is_cancelled());
}

#[test]
fn geometric_parameters_complete_two_distances_and_a_circle() {
    let found = sampled(
        "(declare-const x Real)(declare-const y Real)(declare-const a Real)(declare-const b Real)\
         (assert (= (+ (* x x) (* y y)) x))\
         (assert (= (* a a) (+ (* x x) (* y y))))\
         (assert (= (* b b) (+ (* (- 1.0 x) (- 1.0 x)) (* y y))))\
         (assert (> x 0.0))(assert (< x 1.0))(assert (> y 0.0))\
         (assert (> a 0.0))(assert (> b 0.0))",
        256,
        &|_| true,
    )
    .expect("a rational geometric witness");
    assert_eq!(
        number(&found[2]).unwrap() * number(&found[2]).unwrap(),
        number(&found[0]).unwrap()
    );
}

#[test]
fn many_dependent_coordinates_do_not_use_the_free_symbol_cap() {
    let mut body = String::from("(declare-const x Real)(assert (> x 0.0))(assert (< x 1.0))");
    for i in 0..10 {
        body.push_str(&format!(
            "(declare-const y{i} Real)(assert (= (* x y{i}) 1.0))"
        ));
    }
    let found = sampled(&body, 256, &|_| true).expect("ten completed inverse coordinates");
    for value in &found[1..] {
        assert_eq!(number(value).unwrap() * number(&found[0]).unwrap(), 1);
    }
}
