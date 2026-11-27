use super::*;

#[test]
fn refined_cells_propose_points_close_to_both_sides_of_an_irrational_root() {
    let samples = cell_samples_refined(&[q(-2, 1), q(0, 1), q(1, 1)], 256, 16).unwrap();
    assert!(samples
        .iter()
        .any(|x| *x > 1 && Rational::from(x * x) < 2 && Rational::from(x * x) > q(1999, 1000)));
    assert!(samples
        .iter()
        .any(|x| *x > 1 && Rational::from(x * x) > 2 && Rational::from(x * x) < q(2001, 1000)));
}

fn bounded(body: &str, accept: &dyn Fn(&[RealEvalValue]) -> bool) -> Option<Vec<RealEvalValue>> {
    let originals = originals(body);
    let sorts = sorts(&originals.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let control = CheckControl::new(&CheckLimits::default());
    super::super::parameter::search_bounds(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        256,
        &|assigned| {
            let truths = values(
                &originals.nodes,
                &[],
                &vec![false; originals.nodes.len()],
                &Default::default(),
                assigned,
                256,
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
fn displaced_strict_bounds_supply_a_rational_interior() {
    let found = bounded("(declare-const x Real)(assert (> x 100.0))(assert (< x 101.0))(assert (> (* x x) 10000.0))", &|_| true).expect("a displaced interior");
    let x = number(&found[0]).unwrap();
    assert!(x > 100 && x < 101);
}

#[test]
fn negative_linear_coefficients_reverse_interval_directions() {
    let found = bounded("(declare-const x Real)(assert (< (* (- 2.0) x) (- 20.0)))(assert (> (* (- 3.0) x) (- 33.0)))", &|_| true).expect("reversed strict bounds");
    let x = number(&found[0]).unwrap();
    assert!(x > 10 && x < 11);
}

#[test]
fn negated_comparisons_keep_strict_endpoints() {
    let found = bounded(
        "(declare-const x Real)(assert (not (<= x 5.0)))(assert (not (>= x 6.0)))",
        &|_| true,
    )
    .expect("strict negated bounds");
    let x = number(&found[0]).unwrap();
    assert!(x > 5 && x < 6);
    assert!(bounded(
        "(declare-const x Real)(assert (> x 1.0))(assert (<= x 1.0))",
        &|_| true
    )
    .is_none());
}

#[test]
fn closed_singleton_and_negative_one_sided_bounds_are_admitted() {
    let singleton = bounded(
        "(declare-const x Real)(assert (>= x 7.0))(assert (<= x 7.0))",
        &|_| true,
    )
    .expect("closed singleton");
    assert_eq!(number(&singleton[0]), Some(q(7, 1)));
    let negative = bounded("(declare-const x Real)(assert (< x (- 5.0)))", &|_| true)
        .expect("negative one-sided interior");
    assert!(number(&negative[0]).unwrap() < -5);
}

#[test]
fn guarded_bounds_do_not_narrow_the_unconditional_interval() {
    let found = bounded("(declare-const x Real)(assert (> x 4.0))(assert (< x 5.0))(assert (or (< x 0.0) (> x 4.0)))", &|_| true).expect("the feasible disjunct");
    assert!(number(&found[0]).unwrap() > 4);
}

#[test]
fn inequality_only_products_start_away_from_zero() {
    let found = bounded("(declare-const x Real)(declare-const y Real)(assert (>= x 0.0))(assert (>= y 0.0))(assert (> (* x y) 0.0))", &|_| true).expect("a nonzero product seed");
    assert!(number(&found[0]).unwrap() * number(&found[1]).unwrap() > 0);
}

#[test]
fn unconstrained_factors_also_receive_a_nonzero_initial_value() {
    let found = bounded(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (>= x 0.0))(assert (> (* x y z) 0.0))",
        &|_| true,
    )
    .expect("a joint nonzero product seed");
    assert!(
        found
            .iter()
            .map(|value| number(value).unwrap())
            .product::<Rational>()
            > 0
    );
}

#[test]
fn equation_completion_uses_bounds_after_a_parameter_assignment() {
    let found = bounded("(declare-const x Real)(declare-const y Real)(assert (> x 10.0))(assert (< x 11.0))(assert (= (* x y) 1.0))(assert (> y 0.0))", &|_| true).expect("a bound-guided inverse");
    assert_eq!(number(&found[0]).unwrap() * number(&found[1]).unwrap(), 1);
}

#[test]
fn shared_bounded_inputs_remain_free_after_one_output_is_selected() {
    let body = "(declare-const next_x Real)(declare-const next_y Real)(declare-const x Real)(declare-const y Real)\
         (assert (= next_x (+ x (* (/ 1.0 100.0) y))))\
         (assert (= next_y (+ y (* x x))))\
         (assert (>= x (- (/ 1.0 4.0))))(assert (<= x (/ 1.0 4.0)))\
         (assert (>= y 3.0))(assert (<= y 3.0))(assert (> next_y 3.0))";
    let originals = originals(body);
    let named = |name: &str| {
        originals
            .symbols
            .iter()
            .position(|symbol| symbol.name == name)
            .unwrap()
    };
    let found = bounded(body, &|values| {
        number(&values[named("x")]) == Some(q(-1, 4))
    })
    .expect("reconstruct outputs from bounded inputs");
    assert_eq!(number(&found[named("next_x")]), Some(q(-11, 50)));
    assert_eq!(number(&found[named("next_y")]), Some(q(49, 16)));
}

#[test]
fn bound_search_never_skips_exact_rejection() {
    assert!(bounded(
        "(declare-const x Real)(assert (> x 2.0))(assert (< x 3.0))",
        &|_| false
    )
    .is_none());
}

#[test]
fn bound_search_observes_cancellation_and_symbol_limits() {
    let originals = originals("(declare-const x Real)(assert (> x 2.0))");
    let (control, token) = super::super::super::tests::cancel_after_polls(3);
    assert!(super::super::parameter::search_bounds(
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
    let control = CheckControl::new(&CheckLimits::default());
    assert!(super::super::parameter::search_bounds(
        &originals.nodes,
        &originals.roots,
        &[RealSort::Real; 41],
        &vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); 41],
        256,
        &|_| true,
        &control
    )
    .is_none());
}
