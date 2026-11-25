use super::*;

fn from_zero(body: &str) -> Option<Vec<RealEvalValue>> {
    let originals = originals(body);
    let control = CheckControl::new(&CheckLimits::default());
    let sorts = sorts(&originals.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let comparisons = comparisons(&originals.nodes, &polynomials(&originals.nodes, &control)?);
    let space = Space {
        nodes: &originals.nodes,
        roots: &originals.roots,
        sorts: &sorts,
        preferred: &preferred,
        atoms: atoms(&comparisons),
        comparisons,
        clauses: clauses(&originals.nodes, &originals.roots, &control)?,
        bits: 1 << 20,
        completion: None,
        bounds: None,
    };
    jump(&space, &|_| true, &control)
}

#[test]
fn a_negated_true_comparison_supplies_a_critical_move() {
    let found = from_zero("(declare-const x Real)(assert (not (<= (* x x) 4.0)))")
        .expect("a point outside the closed interval");
    let x = number(&found[0]).unwrap();
    assert!(Rational::from(&x * &x) > 4);
}

#[test]
fn joint_cells_find_a_point_between_comparison_boundaries() {
    let found =
        from_zero("(declare-const x Real)(assert (and (> x 2.0) (< x 4.0) (distinct x 3.0)))")
            .expect("an interior point distinct from three");
    let x = number(&found[0]).unwrap();
    assert!(x > 2 && x < 4 && x != 3);
}

#[test]
fn affine_coordinates_are_restored_before_original_evaluation() {
    let originals = originals(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (and (= z (+ y 1.0)) (= y (+ x 1.0)) (> (* x z) 4.0) (< x 3.0)))",
    );
    let sorts = sorts(&originals.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let control = CheckControl::new(&CheckLimits::default());
    let found = substitution::search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        1 << 20,
        &|values| {
            let truths = super::super::values(
                &originals.nodes,
                &[],
                &vec![false; originals.nodes.len()],
                &Default::default(),
                values,
                1 << 20,
            );
            originals
                .roots
                .iter()
                .all(|root| matches!(truths[root.node as usize], Some(Value::Truth(true))))
        },
        &control,
    )
    .expect("a lifted model");
    let named = |name: &str| {
        let id = originals
            .symbols
            .iter()
            .position(|s| s.name == name)
            .unwrap();
        number(&found[id]).unwrap()
    };
    assert_eq!(named("y"), named("x") + 1);
    assert_eq!(named("z"), named("y") + 1);
    assert!(named("x") * named("z") > 4 && named("x") < 3);
}

#[test]
fn guarded_and_cyclic_definitions_remain_unsubstituted() {
    let control = CheckControl::new(&CheckLimits::default());
    for body in [
        "(declare-const x Real)(declare-const y Real)(assert (or (= x y) (> x y)))",
        "(declare-const x Real)(declare-const y Real)(assert (= x y))(assert (= y x))",
        "(declare-const x Real)(declare-const y Real)(assert (= x (* y y)))(assert (= y (* x x)))",
        "(declare-const x Real)(assert (= x (+ x 1.0)))",
        "(declare-const x Real)(assert (= x (+ (- x x) 1.0)))",
        "(declare-const x Real)(declare-const y Real)\
         (assert (= x (+ (- y y) 1.0)))(assert (= y (+ x 1.0)))",
    ] {
        let originals = originals(body);
        let sorts = sorts(&originals.symbols);
        let preferred =
            vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
        assert!(substitution::search(
            &originals.nodes,
            &originals.roots,
            &sorts,
            &preferred,
            1 << 20,
            &|_| true,
            &control,
        )
        .is_none());
    }
}

#[test]
fn affine_search_observes_cancellation_before_rebuilding() {
    let originals = originals(
        "(declare-const x Real)(declare-const y Real)\
         (assert (and (= y (+ x 1.0)) (> (* x y) 2.0)))",
    );
    let sorts = sorts(&originals.symbols);
    let preferred =
        vec![RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())); sorts.len()];
    let (control, token) = super::super::super::tests::cancel_after_polls(3);
    assert!(substitution::search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        1 << 20,
        &|_| true,
        &control,
    )
    .is_none());
    assert!(token.is_cancelled());
}

#[test]
fn exact_rejection_backtracks_to_another_complete_leaf() {
    let originals = originals("(declare-const x Real)(assert (or (= x 0.0) (= x 1.0)))");
    let sorts = sorts(&originals.symbols);
    let preferred = vec![RealEvalValue::Real(RealRational::from_parts(
        0.into(),
        1.into(),
    ))];
    let control = CheckControl::new(&CheckLimits::default());
    let found = search_raw(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        1 << 20,
        &|values| number(&values[0]) == Some(Rational::from(1)),
        &control,
    )
    .expect("the next complete candidate");
    assert_eq!(number(&found[0]), Some(Rational::from(1)));
}

#[test]
fn polynomial_reconstruction_bounds_each_product_and_observes_stops() {
    let p = Polynomial(BTreeMap::from([(vec![(0, 8)], Rational::from(1))]));
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        p.value(&[Rational::from(2)], 16, &control),
        Some(Rational::from(256))
    );
    assert!(p.value(&[Rational::from(2)], 8, &control).is_none());
    let (control, token) = super::super::super::tests::cancel_after_polls(3);
    assert!(p.value(&[Rational::from(2)], 16, &control).is_none());
    assert!(token.is_cancelled());
}
