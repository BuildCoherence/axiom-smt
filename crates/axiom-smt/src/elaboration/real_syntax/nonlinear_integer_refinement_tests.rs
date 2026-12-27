use super::*;
use crate::certify::real_eval::RealSymbol;
use crate::query::CheckLimits;

fn magnitude_at(
    factors: [Rational; 2],
    product: Rational,
    bits: usize,
    allowance: usize,
) -> Vec<(String, Claim)> {
    magnitude_mode_at(
        factors,
        product,
        bits,
        allowance,
        magnitude::Mode::Magnitude,
    )
}

fn magnitude_mode_at(
    factors: [Rational; 2],
    product: Rational,
    bits: usize,
    allowance: usize,
    mode: magnitude::Mode,
) -> Vec<(String, Claim)> {
    let (original, abstraction, reachable) =
        capture("(declare-const x Int)(declare-const y Int)(assert (= (* x y) 1))");
    let id = products(&original)[0];
    let args = &original.nodes[id as usize].args;
    let mut values = vec![None; original.nodes.len()];
    for (&arg, value) in args.iter().zip(factors) {
        values[arg as usize] = Some(refinement::Value::Number(value));
    }
    values[id as usize] = Some(refinement::Value::Number(product));
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits,
    };
    let mut remaining = allowance;
    magnitude::planes(
        &original,
        &abstraction,
        &reachable,
        &values,
        &mut remaining,
        &mut meter,
        mode,
    )
    .unwrap()
}

#[test]
fn integer_magnitude_uses_four_existing_sign_quadrant_planes() {
    let generated = magnitude_at([(-2).into(), 3.into()], 1.into(), 4096, PAIRS);
    let anchors = generated
        .iter()
        .map(|(_, claim)| match &claim.schema {
            Schema::ProductPlane { lower, a, b } => (*lower, a.clone(), b.clone()),
            _ => panic!("expected a product plane"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        anchors,
        vec![
            (true, 2.into(), 0.into()),
            (false, 2.into(), 0.into()),
            (true, (-2).into(), 0.into()),
            (false, (-2).into(), 0.into()),
        ]
    );
}

#[test]
fn integer_magnitude_rounds_outward_bounds_toward_zero() {
    let generated = magnitude_at(
        [Rational::from((3, 2)), Rational::from((5, 2))],
        1.into(),
        4096,
        PAIRS,
    );
    assert_eq!(generated.len(), 4);
    assert!(generated.iter().all(|(_, claim)| matches!(&claim.schema,
        Schema::ProductPlane { a, b, .. } if a.clone().abs() == 1 && b == &0)));
    assert!(magnitude_at(
        [Rational::from((3, 2)), Rational::from((5, 2))],
        2.into(),
        4096,
        PAIRS
    )
    .is_empty());
}

#[test]
fn integer_magnitude_skips_unviolated_and_zero_bounds() {
    for (factors, product) in [
        ([2.into(), 3.into()], 6.into()),
        ([2.into(), 3.into()], 7.into()),
        ([0.into(), 3.into()], 1.into()),
        ([Rational::from((1, 2)), 3.into()], 0.into()),
    ] {
        assert!(magnitude_at(factors, product, 4096, PAIRS).is_empty());
    }
}

#[test]
fn integer_magnitude_obeys_coefficient_and_pair_limits() {
    assert!(magnitude_at([2048.into(), 2048.into()], 1.into(), 10, PAIRS).is_empty());
    assert!(magnitude_at([2.into(), 3.into()], 1.into(), 4096, 0).is_empty());
    assert_eq!(
        magnitude_at([2.into(), 3.into()], 1.into(), 4096, 1).len(),
        1
    );
}

#[test]
fn integer_magnitude_can_use_the_right_factor_and_nonzero_corners() {
    let generated = magnitude_at([3.into(), 2.into()], 1.into(), 4096, PAIRS);
    assert_eq!(generated.len(), 4);
    assert!(generated.iter().all(|(_, claim)| matches!(&claim.schema,
        Schema::ProductPlane { a, b, .. } if a == &0 && b.clone().abs() == 2)));
    let generated = magnitude_mode_at(
        [(-2).into(), 3.into()],
        1.into(),
        4096,
        PAIRS,
        magnitude::Mode::Corners,
    );
    assert_eq!(generated.len(), 4);
    assert!(generated.iter().all(|(_, claim)| matches!(&claim.schema,
        Schema::ProductPlane { a, b, lower } if a.clone().abs() == 2 && b.clone().abs() == 3 && *lower == (Rational::from(a*b) > 0))));
    assert!(magnitude_mode_at(
        [2.into(), 3.into()],
        7.into(),
        4096,
        PAIRS,
        magnitude::Mode::Corners
    )
    .is_empty());
}

#[test]
fn integer_magnitude_does_not_claim_nary_or_missing_product_values() {
    for body in [
        "(declare-const x Int)(declare-const y Int)(assert (= (* x y) 1))",
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (= (* x y z) 1))",
    ] {
        let (original, abstraction, reachable) = capture(body);
        let control = control();
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: 4096,
        };
        assert!(magnitude::planes(
            &original,
            &abstraction,
            &reachable,
            &vec![None; original.nodes.len()],
            &mut { PAIRS },
            &mut meter,
            magnitude::Mode::Magnitude,
        )
        .unwrap()
        .is_empty());
    }
}

#[test]
fn integer_refinement_refutes_products_with_magnitude_planes() {
    let text = include_str!("../../../tests/fixtures/integer_magnitude_products.smt2");
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_monotonicity_uses_zero_coordinate_planes_for_inward_bounds() {
    for (a, b, lower) in [(2, 3, false), (-2, 3, true), (2, -3, true), (-2, -3, false)] {
        let generated = magnitude_mode_at(
            [a.into(), b.into()],
            if a * b > 0 { 7.into() } else { (-7).into() },
            4096,
            PAIRS,
            magnitude::Mode::Monotonicity,
        );
        assert_eq!(generated.len(), 1);
        assert!(
            matches!(&generated[0].1.schema, Schema::ProductPlane { a: anchor, b, lower: direction }
            if anchor == &a && b == &0 && *direction == lower)
        );
    }
    let generated = magnitude_mode_at(
        [(-2).into(), 3.into()],
        1.into(),
        4096,
        PAIRS,
        magnitude::Mode::Monotonicity,
    );
    assert_eq!(generated.len(), 1);
    assert!(
        matches!(&generated[0].1.schema, Schema::ProductPlane { a, b, lower: false } if a == &(-2) && b == &3)
    );
}

#[test]
fn integer_monotonicity_rounds_inward_bounds_away_from_zero() {
    let generated = magnitude_mode_at(
        [Rational::from((3, 2)), Rational::from((5, 2))],
        7.into(),
        4096,
        PAIRS,
        magnitude::Mode::Monotonicity,
    );
    assert_eq!(generated.len(), 1);
    assert!(
        matches!(&generated[0].1.schema, Schema::ProductPlane { a, b, lower: false } if a == &2 && b == &0)
    );
    assert!(magnitude_mode_at(
        [Rational::from((3, 2)), Rational::from((5, 2))],
        6.into(),
        4096,
        PAIRS,
        magnitude::Mode::Monotonicity
    )
    .is_empty());
    assert!(magnitude_mode_at(
        [2.into(), 3.into()],
        6.into(),
        4096,
        PAIRS,
        magnitude::Mode::Monotonicity
    )
    .is_empty());
    assert!(magnitude_mode_at(
        [0.into(), 3.into()],
        1.into(),
        4096,
        PAIRS,
        magnitude::Mode::Monotonicity
    )
    .is_empty());
}

#[test]
fn integer_refinement_refutes_products_with_monotonic_planes() {
    let text = include_str!("../../../tests/fixtures/integer_monotonic_products.smt2");
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_planes_leave_oversized_focused_coefficients_unclaimed() {
    let (original, abstraction, reachable, narrow) = narrow_domains(
        "(declare-const x Int)(declare-const y Int)(assert (= x 64))(assert (= (* x y) 1))",
    );
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("x", 64.into()), ("y", 64.into())],
        &[(p[0], 1.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 10,
    };
    let mut allowance = PAIRS;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &narrow,
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert!(generated.is_empty());
}

#[test]
fn integer_planes_refine_left_associated_products() {
    let (original, abstraction, reachable, narrow) = narrow_domains(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (= x 1))(assert (= (* x y z) 2))",
    );
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("x", 1.into()), ("y", 1.into()), ("z", 1.into())],
        &[(p[0], 2.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut allowance = PAIRS;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &narrow,
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert!(!generated.is_empty());
    let (texts, claims): (Vec<_>, Vec<_>) = generated.into_iter().unzip();
    let refined = super::super::tests::originals_of(
        &abstraction.with_lemmas(&texts).replace("QF_LIA", "QF_NIA"),
        RealSyntaxLogic::QfNia,
        &control,
    );
    use crate::certify::real_relaxation::{refinement as schemas, RealGraph};
    assert!(schemas::check(
        &RealGraph {
            nodes: &original.nodes,
            roots: &original.roots,
            symbols: &original.symbols,
        },
        &RealGraph {
            nodes: &refined.nodes,
            roots: &refined.roots,
            symbols: &refined.symbols,
        },
        &claims,
        100_000,
        4096,
        &control,
    )
    .is_ok());
}

fn narrow_domains(body: &str) -> (Originals, Abstraction, Vec<bool>, Vec<bool>) {
    let (original, abstraction, reachable) = capture(body);
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let narrow = bounds::narrow(&original, &mut meter).unwrap();
    (original, abstraction, reachable, narrow)
}

#[test]
fn integer_factor_domains_use_only_unconditional_integer_intervals() {
    for (constraints, expected) in [
        ("(assert (and (<= x 2) (>= x (- 2))))", true),
        ("(assert (and (> x (- 3)) (< x 3)))", true),
        ("(assert (and (not (<= x (- 3))) (not (>= x 3))))", true),
        ("(assert (and (not (< x (- 2))) (not (> x 2))))", true),
        ("(assert (and (>= 2 x) (<= (- 2) x)))", true),
        ("(assert (= x 17))", true),
        ("(assert (and (>= x (- 2)) (<= x 3)))", false),
        ("(assert (<= x 2))", false),
        ("(assert (>= x (- 2)))", false),
        ("(assert (or (and (>= x (- 2)) (<= x 2)) true))", false),
        ("(assert (=> false (and (>= x (- 2)) (<= x 2))))", false),
        ("(assert (not (= x 0)))", false),
        ("(assert (and (>= x 2) (<= x 1)))", false),
        ("(assert (= x y))", false),
        ("(assert (<= 0 1))", false),
        ("(assert (<= (- 2) x 2))", false),
    ] {
        let text = format!(
            "(declare-const x Int)(declare-const y Int){constraints}(assert (= (* x y) 7))"
        );
        let (original, _, _, narrow) = narrow_domains(&text);
        for (id, node) in original.nodes.iter().enumerate() {
            if let K::Variable(symbol) = node.kind {
                if original.symbols[symbol as usize].name == "x" {
                    assert_eq!(narrow[id], expected, "{constraints}");
                }
            }
        }
    }
}

#[test]
fn integer_factor_domains_preserve_unit_affine_wrappers() {
    for (term, expected) in [
        ("x", true),
        ("(- x)", true),
        ("(+ 7 x)", true),
        ("(- 7 x)", true),
        ("(- x 7)", true),
        ("(- x)", true),
        ("(* (- 1) x)", true),
        ("(* x 1)", true),
        ("(* x 2)", false),
        ("(+ x x)", false),
        ("(+ x y)", false),
        ("(* x x)", false),
        ("7", false),
    ] {
        let text = format!("(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (and (>= x (- 2)) (<= x 2)))(assert (= (* {term} z) 7))");
        let (original, _, _, narrow) = narrow_domains(&text);
        let comparison = &original.nodes[original.roots.last().unwrap().node as usize];
        let product = &original.nodes[comparison.args[0] as usize];
        assert_eq!(narrow[product.args[0] as usize], expected, "{term}");
    }
}

#[test]
fn integer_factor_intervals_lift_one_variable_with_exact_endpoint_orientation() {
    for (term, expected) in [
        ("(+ x 0)", Some((2, 4))),
        ("(+ 0 x)", Some((2, 4))),
        ("(+ x 7)", Some((9, 11))),
        ("(+ 7 x)", Some((9, 11))),
        ("(- x 7)", Some((-5, -3))),
        ("(- 7 x)", Some((3, 5))),
        ("(- x 2 3)", Some((-3, -1))),
        ("(- 2 x 3)", Some((-5, -3))),
        ("(- x)", Some((-4, -2))),
        ("(* x 1)", Some((2, 4))),
        ("(* 1 x)", Some((2, 4))),
        ("(* x (- 1))", Some((-4, -2))),
        ("(* (- 1) x)", Some((-4, -2))),
        ("(* x (- 1) (- 1))", Some((2, 4))),
        ("(+ x x)", None),
        ("(+ x y)", None),
        ("(+ x z)", None),
        ("(* x 2)", None),
        ("(* x x)", None),
        ("7", None),
    ] {
        let body = format!("(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (>= x 2))(assert (<= x 4))(assert (>= y 5))(assert (<= y 6))(assert (= (* {term} z) 1))");
        let (original, _, _) = capture(&body);
        let held = control();
        let mut meter = Meter {
            control: &held,
            used: 0,
            bound: usize::MAX,
            bits: 4096,
        };
        let intervals = bounds::node_intervals(&original, &mut meter).unwrap();
        let comparison = &original.nodes[original.roots.last().unwrap().node as usize];
        let product = &original.nodes[comparison.args[0] as usize];
        assert_eq!(
            intervals[product.args[0] as usize],
            expected.map(|(low, high)| (Rational::from(low), Rational::from(high))),
            "{term}"
        );
        for (id, node) in original.nodes.iter().enumerate() {
            if node.constant.is_some() {
                assert!(intervals[id].is_none(), "{term}");
            }
        }
    }
}

#[test]
fn integer_factor_intervals_handle_singleton_sub_and_endpoint_budgets() {
    let (mut original, _, _) = capture("(declare-const x Int)(declare-const y Int)(assert (>= x 2))(assert (<= x 4))(assert (= (* (- x) y) 1))");
    let negation = original
        .nodes
        .iter()
        .position(|node| node.kind == K::UnaryMinus)
        .unwrap();
    original.nodes[negation].kind = K::Sub;
    let held = control();
    let mut meter = Meter {
        control: &held,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    assert_eq!(
        bounds::node_intervals(&original, &mut meter).unwrap()[negation],
        Some((Rational::from(-4), Rational::from(-2)))
    );
    let (original, _, _) = capture("(declare-const x Int)(declare-const y Int)(assert (>= x 2))(assert (<= x 4))(assert (= (* (+ x 7) y) 1))");
    meter.bits = 4;
    let intervals = bounds::node_intervals(&original, &mut meter).unwrap();
    let comparison = &original.nodes[original.roots.last().unwrap().node as usize];
    let product = &original.nodes[comparison.args[0] as usize];
    assert!(intervals[product.args[0] as usize].is_none());
    meter.bound = 0;
    assert!(bounds::node_intervals(&original, &mut meter).is_err());
    assert!(held.poll().is_ok());
}

#[test]
fn integer_factor_domains_are_bounded_and_do_not_consume_the_parent() {
    let (original, _, _) = capture(
        "(declare-const x Int)(assert (and (>= x 1024) (<= x 1025)))(assert (= (* x x) 7))",
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: 0,
        bits: 4096,
    };
    assert!(bounds::narrow(&original, &mut meter).is_err());
    assert!(control.poll().is_ok());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4,
    };
    assert!(bounds::narrow(&original, &mut meter)
        .unwrap()
        .iter()
        .all(|narrow| !narrow));
}

#[test]
fn integer_planes_focus_narrow_factors_before_other_products() {
    let text = "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (and (>= x (- 1)) (<= x 1)))(assert (> (* y z) (* x y)))";
    let (original, abstraction, reachable, narrow) = narrow_domains(text);
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("x", 1.into()), ("y", 2.into()), ("z", 3.into())],
        &[(p[0], 5.into()), (p[1], 3.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut allowance = PAIRS;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &narrow,
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert_eq!(generated.len(), 2);
    assert!(generated.iter().all(
        |(_, claim)| claim.node == p[1] && matches!(claim.schema, Schema::ProductPlane { .. })
    ));
    let anchors: Vec<_> = generated
        .iter()
        .map(|(_, claim)| match &claim.schema {
            Schema::ProductPlane { lower, a, b } => (*lower, a.clone(), b.clone()),
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(
        anchors,
        vec![(true, 1.into(), 2.into()), (false, 1.into(), 2.into())]
    );

    let fractional = point(
        &original,
        &abstraction,
        &[
            ("x", Rational::from((1, 2))),
            ("y", 2.into()),
            ("z", 3.into()),
        ],
        &[(p[0], 5.into()), (p[1], 3.into())],
    );
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &narrow,
            order: true,
            magnitude: None,
        },
        &fractional,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert_eq!(generated[0].1.node, p[0]);
}

#[test]
fn integer_planes_focus_a_right_hand_factor_through_an_affine_wrapper() {
    let (original, abstraction, reachable, narrow) = narrow_domains("(declare-const x Int)(declare-const y Int)(assert (and (>= x (- 1)) (<= x 1)))(assert (= (* y (+ x 7)) 17))");
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("x", 1.into()), ("y", 2.into())],
        &[(p[0], 17.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut allowance = PAIRS;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &narrow,
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert_eq!(generated.len(), 2);
    assert!(generated.iter().all(|(_, claim)| matches!(&claim.schema,
        Schema::ProductPlane { a, b, .. } if a == &2 && b == &8)));
}

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(body: &str) -> String {
    format!("(set-logic QF_NIA){body}(check-sat)")
}

fn capture(body: &str) -> (Originals, Abstraction, Vec<bool>) {
    let control = control();
    let original = super::super::super::nonlinear_bounded::read_originals(
        &script(body),
        RealSyntaxLogic::QfNia,
        &control,
    )
    .unwrap();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let reachable = polynomial(&original, &mut meter).unwrap();
    let abstraction = abstraction(&original, true, &mut meter, None).unwrap();
    (original, abstraction, reachable)
}

fn point(
    original: &Originals,
    abstraction: &Abstraction,
    variables: &[(&str, Rational)],
    products: &[(u32, Rational)],
) -> RealModel {
    let mut assigned = BTreeMap::new();
    for (id, symbol) in original.symbols.iter().enumerate() {
        let value = variables
            .iter()
            .find(|(name, _)| *name == symbol.name)
            .unwrap()
            .1
            .clone();
        assigned.insert(format!("v{id}"), value);
    }
    for (id, value) in products {
        assigned.insert(abstraction.names[*id as usize].clone(), value.clone());
    }
    let symbols: Vec<_> = assigned
        .keys()
        .map(|name| RealSymbol {
            name: name.clone(),
            result_sort: RealSort::Real,
            argument_sorts: Box::new([]),
        })
        .collect();
    let values: Vec<_> = assigned
        .values()
        .map(|value| {
            RealEvalValue::Real(RealRational::from_parts(
                value.numer().clone(),
                value.denom().clone(),
            ))
        })
        .collect();
    RealModel {
        symbol_values: (0..symbols.len()).map(|id| Some(id as u32)).collect(),
        interpretations: vec![None; symbols.len()].into(),
        symbols: symbols.into(),
        values: values.into(),
        exceptional: Box::new([]),
    }
}

fn products(original: &Originals) -> Vec<u32> {
    original
        .nodes
        .iter()
        .enumerate()
        .filter_map(|(id, node)| (node.kind == K::Mul).then_some(id as u32))
        .collect()
}

#[test]
fn integer_refinement_publishes_checked_sign_zero_plane_and_order_refutations() {
    for body in [
        "(declare-const x Int)(declare-const y Int)(assert (> x 0))(assert (> y 0))(assert (<= (* x y) 0))",
        "(declare-const x Int)(declare-const y Int)(assert (= x 0))(assert (= (* x y) 1))",
        "(declare-const x Int)(declare-const y Int)(assert (= x 2))(assert (= y 3))(assert (= (* x y) 7))",
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)(assert (> a 0))(assert (< b c))(assert (> (* a b) (* c a)))",
        "(declare-const a Int)(declare-const b Int)(declare-const c Int)(assert (< a 0))(assert (< b c))(assert (< (* b a) (* a c)))",
    ] {
        let (answer, model) = check(&script(body), RealSyntaxLogic::QfNia, control());
        assert_eq!(answer, ScriptAnswer::Unsat, "{body}");
        assert!(model.is_none());
    }
}

#[test]
fn singleton_factor_bounds_transfer_to_shared_product_sums() {
    for term in ["(* (+ x 0) y)", "(* y (+ x 0))"] {
        let text = script(&format!(
            "(declare-const p Int)(declare-const x Int)
            (declare-const y Int)(declare-const z Int)
            (assert (>= p 0))(assert (<= x 0))(assert (<= y 17))
            (assert (<= (+ z {term}) 0))
            (assert (> (+ (* p z) (* 17 (* x p))) 0))"
        ));
        let (answer, model) = check_with_strategy(
            &text,
            RealSyntaxLogic::QfNia,
            control(),
            WORK,
            PAIRS,
            Strategy::Combinations,
        );
        assert_eq!(answer, ScriptAnswer::Unsat, "{term}");
        assert!(model.is_none());
    }
}

#[test]
fn integer_refinement_uses_integer_points_for_shared_products() {
    let text = include_str!("../../../tests/fixtures/integer_shared_products.smt2");
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_refinement_publishes_only_exact_integral_models() {
    let text = script("(declare-const x Int)(declare-const y Int)(assert (= x 2))(assert (= y 3))(assert (= (* x y) 6))");
    let (answer, model) = check(&text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Sat);
    let model = model.unwrap();
    assert!(model
        .values
        .iter()
        .all(|value| matches!(value, RealEvalValue::Int(_))));
    let (original, abstraction, _) =
        capture("(declare-const x Int)(declare-const y Int)(assert (= (* x y) 1))");
    let id = products(&original)[0];
    let fractional = point(
        &original,
        &abstraction,
        &[("x", Rational::from((1, 2))), ("y", 2.into())],
        &[(id, 1.into())],
    );
    assert!(integer_candidate(&original, &fractional).is_none());
}

#[test]
fn integer_refinement_work_exhaustion_leaves_the_parent_available() {
    let parent = control();
    let text = script("(declare-const x Int)(assert (= (* x x) 2))");
    let (answer, model) =
        check_with_limits(&text, RealSyntaxLogic::QfNia, parent.clone(), 0, PAIRS);
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(model.is_none());
    assert!(parent.poll().is_ok());
    let (answer, _) = check_with_limits(&text, RealSyntaxLogic::QfNia, parent.clone(), 32, PAIRS);
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(parent.poll().is_ok());
}

#[test]
fn integer_refinement_declines_nonpolynomial_and_noninteger_inputs() {
    for term in ["(div x y)", "(mod x y)", "(abs x)"] {
        let text = script(&format!(
            "(declare-const x Int)(declare-const y Int)(assert (= {term} 1))"
        ));
        let (answer, model) = check(&text, RealSyntaxLogic::QfNia, control());
        assert!(matches!(answer, ScriptAnswer::Unknown(_)), "{term}");
        assert!(model.is_none());
    }
    let (answer, _) = check(
        "(set-logic QF_NRA)(assert false)",
        RealSyntaxLogic::QfNra,
        control(),
    );
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
}

#[test]
fn integer_planes_round_fractional_negative_anchors_and_check_coefficients() {
    let names = vec!["x".into(), "y".into(), "t".into()];
    let generated = refinement::integer_planes(
        &names,
        2,
        [0, 1],
        [&Rational::from((-3, 2)), &Rational::from((5, 2))],
        128,
    );
    assert_eq!(generated.len(), 8);
    let mut anchors = Vec::new();
    for (_, claim) in generated {
        let Schema::ProductPlane { a, b, .. } = claim.schema else {
            panic!("plane required")
        };
        assert_eq!(a.denom(), &1);
        assert_eq!(b.denom(), &1);
        anchors.push((a, b));
    }
    anchors.sort();
    anchors.dedup();
    assert_eq!(
        anchors,
        vec![
            ((-2).into(), 2.into()),
            ((-2).into(), 3.into()),
            ((-1).into(), 2.into()),
            ((-1).into(), 3.into())
        ]
    );
    assert_eq!(
        refinement::integer_planes(&names, 2, [0, 1], [&2.into(), &3.into()], 128).len(),
        2
    );
    assert!(refinement::integer_planes(&names, 2, [0, 1], [&64.into(), &64.into()], 10).is_empty());
}

#[test]
fn integer_order_uses_shared_identity_and_obeys_the_pair_allowance() {
    let (original, abstraction, reachable) = capture("(declare-const a Int)(declare-const b Int)(declare-const c Int)(assert (> (* a b) (* c a)))");
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("a", 2.into()), ("b", 0.into()), ("c", 1.into())],
        &[(p[0], 3.into()), (p[1], 1.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    let mut allowance = 1;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &[],
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert_eq!(allowance, 0);
    let orders: Vec<_> = generated
        .iter()
        .filter_map(|(_, claim)| match claim.schema {
            Schema::ProductOrder {
                other,
                shared_left,
                shared_right,
                positive,
            } => Some((claim.node, other, shared_left, shared_right, positive)),
            _ => None,
        })
        .collect();
    assert_eq!(orders, vec![(p[0], p[1], 0, 1, true)]);
    let mut allowance = 0;
    let generated = guided(
        &original,
        &abstraction,
        &reachable,
        Guidance {
            factors: &[],
            order: true,
            magnitude: None,
        },
        &model,
        &mut allowance,
        &mut meter,
    )
    .unwrap();
    assert!(generated
        .iter()
        .all(|(_, claim)| !matches!(claim.schema, Schema::ProductOrder { .. })));
    assert!(generated
        .iter()
        .any(|(_, claim)| matches!(claim.schema, Schema::ProductPlane { .. })));
}

#[test]
fn integer_order_does_not_share_equal_values_or_zero_factors() {
    for (body, variables) in [
        ("(declare-const a Int)(declare-const b Int)(declare-const c Int)(declare-const d Int)(assert (> (* a b) (* d c)))", vec![("a", 1.into()), ("b", 0.into()), ("c", 1.into()), ("d", 1.into())]),
        ("(declare-const a Int)(declare-const b Int)(declare-const c Int)(assert (> (* a b) (* c a)))", vec![("a", 0.into()), ("b", 0.into()), ("c", 1.into())]),
    ] {
        let (original, abstraction, reachable) = capture(body);
        let p = products(&original);
        let model = point(&original, &abstraction, &variables, &[(p[0], 3.into()), (p[1], 1.into())]);
        let control = control();
        let mut meter = Meter { control: &control, used: 0, bound: usize::MAX, bits: 4096 };
        let mut allowance = PAIRS;
        let generated = guided(&original, &abstraction, &reachable, Guidance { factors: &[], order: true, magnitude: None }, &model, &mut allowance, &mut meter).unwrap();
        assert!(generated.iter().all(|(_, claim)| !matches!(claim.schema, Schema::ProductOrder { .. })));
    }
}

#[test]
fn integer_refinement_keeps_claims_aligned_while_deduplicating_lemmas() {
    let claim = Claim {
        node: 7,
        schema: Schema::ProductZero,
    };
    let mut lemmas = Vec::new();
    let mut claims = Vec::new();
    let mut seen = HashSet::new();
    assert!(append(
        vec![
            ("true".into(), claim.clone()),
            ("true".into(), claim.clone())
        ],
        &mut lemmas,
        &mut claims,
        &mut seen
    ));
    assert_eq!(lemmas, vec!["true"]);
    assert_eq!(claims, vec![claim.clone()]);
    assert!(!append(
        vec![("true".into(), claim)],
        &mut lemmas,
        &mut claims,
        &mut seen
    ));
}

#[test]
fn integer_refinement_refutes_narrow_products_after_the_general_attempt() {
    let text = include_str!("../../../tests/fixtures/integer_narrow_products.smt2");
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_planes_can_defer_order_proposals_to_the_following_attempt() {
    let (original, abstraction, reachable, narrow) = narrow_domains(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (and (>= x (- 1)) (<= x 1)))(assert (> (* y z) (* x y)))",
    );
    let p = products(&original);
    let model = point(
        &original,
        &abstraction,
        &[("x", 1.into()), ("y", 2.into()), ("z", 3.into())],
        &[(p[0], 5.into()), (p[1], 6.into())],
    );
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4096,
    };
    for order in [false, true] {
        let mut allowance = PAIRS;
        let generated = guided(
            &original,
            &abstraction,
            &reachable,
            Guidance {
                factors: &narrow,
                order,
                magnitude: None,
            },
            &model,
            &mut allowance,
            &mut meter,
        )
        .unwrap();
        assert_eq!(generated.len(), if order { 4 } else { 2 });
        assert_eq!(
            generated
                .iter()
                .filter(|(_, claim)| matches!(claim.schema, Schema::ProductOrder { .. }))
                .count(),
            if order { 2 } else { 0 }
        );
    }
}

#[test]
fn integer_model_linearization_patches_an_integral_abstraction_point() {
    let text = script("(declare-const x Int)(declare-const y Int)(assert (> x 0))(assert (> y 0))(assert (= (* x y) 37))");
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        control(),
        Limits::corpus().work,
        PAIRS,
        Strategy::Models,
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    let original = super::super::tests::originals_of(&text, RealSyntaxLogic::QfNia, &control());
    let roots = RealRoots {
        assertions: original.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &original,
        &roots,
        &model.unwrap(),
        &Limits::corpus(),
        &control()
    ));
}

#[test]
fn integer_model_linearization_refines_repeated_factors_to_an_exact_model() {
    let text = script("(declare-const x Int)(assert (> x 0))(assert (= (* x x) 4))");
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        control(),
        Limits::corpus().work,
        PAIRS,
        Strategy::Models,
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(
        model.unwrap().values.as_ref(),
        &[RealEvalValue::Int(2.into())]
    );
}

#[test]
fn integer_model_linearization_rechecks_refutations_through_existing_receipts() {
    let text =
        script("(declare-const x Int)(declare-const y Int)(assert (= x 0))(assert (= (* x y) 1))");
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        control(),
        Limits::corpus().work,
        PAIRS,
        Strategy::Models,
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_model_linearization_accepts_exact_nary_products_without_binary_lemmas() {
    let text = script("(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (= x 2))(assert (= y 3))(assert (= z 5))(assert (= (* x y z) 30))");
    let (answer, model) = check(&text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Sat);
    assert!(model.is_some());
}

#[test]
fn integer_model_linearization_stops_without_new_admitted_guidance() {
    let text = script("(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (= x 1))(assert (= y 1))(assert (= z 1))(assert (= (* x y z) 2))");
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        control(),
        Limits::corpus().work,
        PAIRS,
        Strategy::Models,
    );
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(model.is_none());
}

#[test]
fn integer_general_refinement_refutes_nary_positive_products() {
    let text = script(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
        (assert (>= x 1))(assert (>= y 1))(assert (>= z 1))\
        (assert (< (* x y z) 1))",
    );
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        control(),
        Limits::corpus().work,
        PAIRS,
        Strategy::General,
    );
    assert_eq!(answer, ScriptAnswer::Unsat);
    assert!(model.is_none());
}

#[test]
fn integer_model_linearization_exhaustion_leaves_the_parent_available() {
    let parent = control();
    let text = script("(declare-const x Int)(assert (= (* x x) 2))");
    let (answer, model) = check_with_strategy(
        &text,
        RealSyntaxLogic::QfNia,
        parent.clone(),
        0,
        PAIRS,
        Strategy::Models,
    );
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(model.is_none());
    assert!(parent.poll().is_ok());
}

fn finite_planes_at(
    body: &str,
    allowance: usize,
    bits: usize,
    work: usize,
) -> Result<Vec<(String, Claim)>, String> {
    let (original, abstraction, reachable) = capture(body);
    let held = control();
    let mut remaining = allowance;
    domain_planes(
        &original,
        &abstraction,
        &reachable,
        &mut remaining,
        &mut Meter {
            control: &held,
            used: 0,
            bound: work,
            bits,
        },
    )
}

#[test]
fn integer_finite_domains_cover_both_factor_orientations_and_shifted_intervals() {
    for product in ["(* x y)", "(* y x)"] {
        for (low, high, expected) in [(-1, 1, vec![-1, 1]), (5, 7, vec![5, 6, 7])] {
            let low = if low < 0 {
                format!("(- {})", -low)
            } else {
                low.to_string()
            };
            let body = format!("(declare-const x Int)(declare-const y Int)(assert (>= x {low}))(assert (<= x {high}))(assert (= {product} 1))");
            let generated = finite_planes_at(&body, PAIRS, 4096, usize::MAX).unwrap();
            let anchors: Vec<_> = generated
                .iter()
                .map(|(_, claim)| match &claim.schema {
                    Schema::ProductPlane { a, b, .. } => {
                        if product == "(* x y)" {
                            assert_eq!(b, &0);
                            a.clone()
                        } else {
                            assert_eq!(a, &0);
                            b.clone()
                        }
                    }
                    _ => panic!("expected a product plane"),
                })
                .collect();
            let expected: Vec<_> = expected
                .into_iter()
                .flat_map(|value| [Rational::from(value), Rational::from(value)])
                .collect();
            assert_eq!(anchors, expected, "{body}");
        }
    }
}

#[test]
fn integer_finite_domains_require_a_narrow_unconditional_factor() {
    for constraints in [
        "(assert (<= x 2))",
        "(assert (>= x (- 2)))",
        "(assert (and (>= x (- 2)) (<= x 3)))",
        "(assert (and (>= x 2) (<= x 1)))",
        "(assert (or (and (>= x (- 1)) (<= x 1)) true))",
        "(assert (=> false (and (>= x (- 1)) (<= x 1))))",
    ] {
        let body = format!(
            "(declare-const x Int)(declare-const y Int){constraints}(assert (= (* x y) 1))"
        );
        assert!(
            finite_planes_at(&body, PAIRS, 4096, usize::MAX)
                .unwrap()
                .is_empty(),
            "{body}"
        );
    }
    let body = "(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (= x 1))(assert (= (* x y z) 1))";
    assert!(!finite_planes_at(body, PAIRS, 4096, usize::MAX)
        .unwrap()
        .is_empty());
}

#[test]
fn integer_finite_domains_obey_pair_coefficient_and_work_limits() {
    let body = "(declare-const x Int)(declare-const y Int)(assert (>= x 5))(assert (<= x 7))(assert (= (* x y) 1))";
    assert!(finite_planes_at(body, 0, 4096, usize::MAX)
        .unwrap()
        .is_empty());
    assert_eq!(
        finite_planes_at(body, 1, 4096, usize::MAX).unwrap().len(),
        2
    );
    assert!(finite_planes_at(body, PAIRS, 2, usize::MAX)
        .unwrap()
        .is_empty());
    assert!(finite_planes_at(body, PAIRS, 4096, 0).is_err());
    let parent = control();
    let (answer, model) = check_with_strategy(
        &script(body),
        RealSyntaxLogic::QfNia,
        parent.clone(),
        0,
        PAIRS,
        Strategy::NarrowPlanes,
    );
    assert!(matches!(answer, ScriptAnswer::Unknown(_)));
    assert!(model.is_none());
    assert!(parent.poll().is_ok());
}

#[test]
fn integer_finite_domain_batch_cap_accepts_the_boundary_and_rejects_the_whole_overflow() {
    for count in [8, 9] {
        let mut body = String::new();
        for index in 0..count {
            body.push_str(&format!("(declare-const x{index} Int)(declare-const y{index} Int)(assert (>= x{index} (- 1)))(assert (<= x{index} 1))(assert (= (* x{index} y{index}) 1))"));
        }
        let (original, view, reachable) = capture(&body);
        let held = control();
        let mut meter = Meter {
            control: &held,
            used: 0,
            bound: WORK,
            bits: 4096,
        };
        let mut remaining = PAIRS;
        let generated =
            domain_planes(&original, &view, &reachable, &mut remaining, &mut meter).unwrap();
        if count == 8 {
            assert_eq!(generated.len(), DOMAIN_PLANES);
            assert_eq!(remaining, PAIRS - 16);
        } else {
            assert!(generated.is_empty());
            assert_eq!(remaining, PAIRS);
        }
        assert!(meter.used > 0);
        assert!(held.poll().is_ok());
    }
}

#[test]
fn integer_finite_domain_batches_pass_independent_schema_admission() {
    use crate::certify::real_relaxation::{refinement as schemas, RealGraph};
    for term in [
        "x",
        "(+ x 0)",
        "(+ 0 x)",
        "(+ x 7)",
        "(- x 7)",
        "(- 7 x)",
        "(- x)",
        "(* x 1)",
        "(* (- 1) x)",
    ] {
        for product in [
            format!("(* {term} y)"),
            format!("(* y {term})"),
            format!("(* {term} y z)"),
            format!("(* z {term} y)"),
        ] {
            let body = format!("(declare-const x Int)(declare-const y Int)(declare-const z Int)(assert (>= x 5))(assert (<= x 7))(assert (= {product} 1))");
            let (original, abstraction, reachable) = capture(&body);
            let held = control();
            let mut meter = Meter {
                control: &held,
                used: 0,
                bound: usize::MAX,
                bits: 4096,
            };
            let mut generated = basics(&original, &abstraction, &reachable, &mut meter).unwrap();
            let mut remaining = PAIRS;
            generated.extend(
                domain_planes(
                    &original,
                    &abstraction,
                    &reachable,
                    &mut remaining,
                    &mut meter,
                )
                .unwrap(),
            );
            let (texts, claims): (Vec<_>, Vec<_>) = generated.into_iter().unzip();
            let refined = super::super::tests::originals_of(
                &abstraction.with_lemmas(&texts).replace("QF_LIA", "QF_NIA"),
                RealSyntaxLogic::QfNia,
                &held,
            );
            assert!(schemas::check(
                &RealGraph {
                    nodes: &original.nodes,
                    roots: &original.roots,
                    symbols: &original.symbols,
                },
                &RealGraph {
                    nodes: &refined.nodes,
                    roots: &refined.roots,
                    symbols: &refined.symbols,
                },
                &claims,
                100_000,
                4096,
                &held,
            )
            .is_ok());
        }
    }
}

#[test]
fn integer_finite_domains_publish_checked_refutations_and_preserve_exact_models() {
    for product in ["(* x y)", "(* y x)"] {
        for (bounds, product_value, expected) in [
            (
                "(assert (>= x (- 1)))(assert (<= x 1))",
                7,
                ScriptAnswer::Sat,
            ),
            (
                "(assert (>= x (- 1)))(assert (<= x 1))",
                0,
                ScriptAnswer::Sat,
            ),
            ("(assert (>= x 5))(assert (<= x 7))", 35, ScriptAnswer::Sat),
            ("(assert (>= x 5))(assert (<= x 7))", 1, ScriptAnswer::Unsat),
        ] {
            let text = script(&format!("(declare-const x Int)(declare-const y Int){bounds}(assert (>= y 1))(assert (<= y 10))(assert (= {product} {product_value}))"));
            let (answer, model) = check_with_strategy(
                &text,
                RealSyntaxLogic::QfNia,
                control(),
                WORK,
                PAIRS,
                Strategy::NarrowPlanes,
            );
            assert_eq!(answer, expected, "{text}");
            if let Some(model) = model {
                let original =
                    super::super::tests::originals_of(&text, RealSyntaxLogic::QfNia, &control());
                let roots = RealRoots {
                    assertions: original.roots.clone().into(),
                    assumptions: Box::new([]),
                };
                assert!(satisfies(
                    &original,
                    &roots,
                    &model,
                    &Limits::corpus(),
                    &control()
                ));
            } else {
                assert_eq!(expected, ScriptAnswer::Unsat);
            }
        }
    }
}

#[test]
fn integer_finite_domains_check_models_and_refutations_through_unit_affine_factors() {
    for (term, value) in [
        ("(+ x 0)", 3),
        ("(+ 0 x)", 3),
        ("(+ x 7)", 10),
        ("(+ 7 x)", 10),
        ("(- x 7)", -4),
        ("(- 7 x)", 4),
        ("(- x)", -3),
        ("(* x 1)", 3),
        ("(* 1 x)", 3),
        ("(* x (- 1))", -3),
        ("(* (- 1) x)", -3),
    ] {
        for product in [format!("(* {term} y)"), format!("(* y {term})")] {
            for (target, expected) in [(0, ScriptAnswer::Unsat), (value * 2, ScriptAnswer::Sat)] {
                let target = if target < 0 {
                    format!("(- {})", -target)
                } else {
                    target.to_string()
                };
                let text = script(&format!("(declare-const x Int)(declare-const y Int)(assert (>= x 2))(assert (<= x 4))(assert (>= y 1))(assert (<= y 10))(assert (= {product} {target}))"));
                let held = control();
                let (answer, model) = check_with_strategy(
                    &text,
                    RealSyntaxLogic::QfNia,
                    held.clone(),
                    WORK,
                    PAIRS,
                    Strategy::NarrowPlanes,
                );
                assert_eq!(answer, expected, "{text}");
                if let Some(model) = model {
                    let original =
                        super::super::tests::originals_of(&text, RealSyntaxLogic::QfNia, &held);
                    let roots = RealRoots {
                        assertions: original.roots.clone().into(),
                        assumptions: Box::new([]),
                    };
                    assert!(satisfies(
                        &original,
                        &roots,
                        &model,
                        &Limits::corpus(),
                        &held
                    ));
                } else {
                    assert_eq!(expected, ScriptAnswer::Unsat);
                }
            }
        }
    }
}

#[test]
fn integer_finite_domains_link_wrapped_coefficients_to_linear_witnesses() {
    for product in ["(* x (+ a 0))", "(* (+ 0 a) x)"] {
        let text = script(&format!("(declare-const a Int)(declare-const x Int)(declare-const b Int)(declare-const w Int)(declare-const p Int)(assert (>= a (- 1)))(assert (<= a 1))(assert (>= x 6))(assert (= w 1))(assert (>= p 0))(assert (= p (* a w)))(assert (<= (+ {product} b) 0))(assert (> (+ (* w b) (* 6 p)) 1))"));
        let (answer, model) = check_with_strategy(
            &text,
            RealSyntaxLogic::QfNia,
            control(),
            WORK,
            PAIRS,
            Strategy::NarrowPlanes,
        );
        assert_eq!(answer, ScriptAnswer::Unsat, "{text}");
        assert!(model.is_none());
    }
}

#[test]
fn integer_finite_domains_refute_wrapped_coefficient_witnesses() {
    let text = r#"
(set-option :print-success false)
(set-logic QF_NIA)
(declare-fun x6 () Int)
(declare-fun x18 () Int)
(declare-fun x2 () Int)
(declare-fun x19 () Int)
(declare-fun x1 () Int)
(declare-fun x3 () Int)
(declare-fun x7 () Int)
(declare-fun x12 () Int)
(declare-fun x4 () Int)
(declare-fun x9 () Int)
(declare-fun x17 () Int)
(declare-fun x16 () Int)
(declare-fun x5 () Int)
(declare-fun x8 () Int)
(declare-fun x13 () Int)
(declare-fun x11 () Int)
(declare-fun x10 () Int)
(declare-fun x14 () Int)
(declare-fun x15 () Int)
(assert (or (and (and (= (+ (* x6 x2) (* x12 (- 1)) (- (- (+ 0 (* x19 1)) x19))) 0) (> (+ (* 50001 x12) (- 1 (- (+ (* 1 x19) x5) x5)) (* x2 x8)) 0) (<= 0 x12) (>= x2 0)) (and (and (< 0 (+ (- 1 (+ 1 (- (+ (* x19 1) x5) x5))) (* 50001 x13) (* x8 x11))) (>= x11 0) (= (+ (* x13 (- 1)) (- (- (+ 0 (* 1 x19)) x19)) (* x6 x11)) 0) (<= 0 x13)) (and (< 0 (+ (* x3 50001) (* x8 x4) (- 1 (- x5)))) (= 0 (+ (- (- x19)) (* (- 1) x3) (* x6 x4))) (<= 0 x3) (<= 0 x4)))) (and (< 0 (+ (* 50001 x15) (* x8 x14) (- 1))) (<= 0 x14) (= (+ (* x15 (- 1)) (* x6 x14)) 0) (>= x15 0))))
(assert (or (and (<= 0 x9) (>= x7 0) (= 0 (+ (* x9 x6) (* x7 (- 1)))) (> (+ (- 1) (* x9 x8) (* x7 6)) 0)) (and (<= 0 x17) (= 0 (+ (- (+ 0 (* 1 x6))) (* (- 1) x16) (* x6 x17))) (> (+ (* 6 x16) (- 1 (+ x8 (* x6 1))) (* x8 x17)) 0) (>= x16 0))))
(assert (and (<= (+ 6 (* x1 (- 1))) 0) (<= (+ (* x1 (+ x6 0)) x8) 0) (= 0 (+ (* x10 (- 1)) x1))))
(assert (and (<= x6 1) (>= x6 (- 1))))
(check-sat)
(exit)
"#;
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, control());
    assert_eq!(answer, ScriptAnswer::Unsat, "{answer:?}");
    assert!(model.is_none());
}

#[test]
fn integer_refinement_preserves_unsat_with_many_narrow_factors() {
    let text = r#"
(set-option :print-success false)
(set-logic QF_NIA)
(declare-fun x111 () Int)
(declare-fun x44 () Int)
(declare-fun x50 () Int)
(declare-fun x51 () Int)
(declare-fun x97 () Int)
(declare-fun x55 () Int)
(declare-fun x67 () Int)
(declare-fun x92 () Int)
(declare-fun x108 () Int)
(declare-fun x78 () Int)
(declare-fun x74 () Int)
(declare-fun x70 () Int)
(declare-fun x61 () Int)
(declare-fun x30 () Int)
(declare-fun x75 () Int)
(declare-fun x52 () Int)
(declare-fun x36 () Int)
(declare-fun x13 () Int)
(declare-fun x99 () Int)
(declare-fun x112 () Int)
(declare-fun x59 () Int)
(declare-fun x110 () Int)
(declare-fun x83 () Int)
(declare-fun x12 () Int)
(declare-fun x54 () Int)
(declare-fun x80 () Int)
(declare-fun x24 () Int)
(declare-fun x31 () Int)
(declare-fun x29 () Int)
(declare-fun x9 () Int)
(declare-fun x2 () Int)
(declare-fun x1 () Int)
(declare-fun x3 () Int)
(declare-fun x106 () Int)
(declare-fun x34 () Int)
(declare-fun x90 () Int)
(declare-fun x5 () Int)
(declare-fun x46 () Int)
(declare-fun x23 () Int)
(declare-fun x107 () Int)
(declare-fun x38 () Int)
(declare-fun x15 () Int)
(declare-fun x65 () Int)
(declare-fun x45 () Int)
(declare-fun x66 () Int)
(declare-fun x28 () Int)
(declare-fun x88 () Int)
(declare-fun x26 () Int)
(declare-fun x79 () Int)
(declare-fun x103 () Int)
(declare-fun x43 () Int)
(declare-fun x21 () Int)
(declare-fun x102 () Int)
(declare-fun x48 () Int)
(declare-fun x109 () Int)
(declare-fun x64 () Int)
(declare-fun x82 () Int)
(declare-fun x41 () Int)
(declare-fun x39 () Int)
(declare-fun x57 () Int)
(declare-fun x68 () Int)
(declare-fun x96 () Int)
(declare-fun x18 () Int)
(declare-fun x35 () Int)
(declare-fun x94 () Int)
(declare-fun x27 () Int)
(declare-fun x25 () Int)
(declare-fun x104 () Int)
(declare-fun x4 () Int)
(declare-fun x56 () Int)
(declare-fun x14 () Int)
(declare-fun x87 () Int)
(declare-fun x37 () Int)
(declare-fun x63 () Int)
(declare-fun x69 () Int)
(declare-fun x47 () Int)
(declare-fun x20 () Int)
(declare-fun x86 () Int)
(declare-fun x77 () Int)
(declare-fun x53 () Int)
(declare-fun x33 () Int)
(declare-fun x62 () Int)
(declare-fun x10 () Int)
(declare-fun x95 () Int)
(declare-fun x42 () Int)
(declare-fun x17 () Int)
(declare-fun x73 () Int)
(declare-fun x101 () Int)
(declare-fun x16 () Int)
(declare-fun x32 () Int)
(declare-fun x49 () Int)
(declare-fun x91 () Int)
(declare-fun x8 () Int)
(declare-fun x85 () Int)
(declare-fun x60 () Int)
(declare-fun x81 () Int)
(declare-fun x71 () Int)
(declare-fun x76 () Int)
(declare-fun x89 () Int)
(declare-fun x19 () Int)
(declare-fun x58 () Int)
(declare-fun x6 () Int)
(declare-fun x11 () Int)
(declare-fun x93 () Int)
(declare-fun x72 () Int)
(declare-fun x100 () Int)
(declare-fun x105 () Int)
(declare-fun x40 () Int)
(declare-fun x84 () Int)
(declare-fun x7 () Int)
(declare-fun x98 () Int)
(declare-fun x22 () Int)
(assert (and (= 0 (+ x95 (* (- 1) x49))) (<= (+ (* x28 (- 1)) 1 x33) 0) (<= (+ 1 (* x50 (- 1))) 0) (<= (* x33 (- 1)) 0) (not (>= 0 (+ x38 (- 2)))) (= (+ x11 (* x43 (- 1))) 0) (<= (+ 1 (* (- 1) x28)) 0) (<= (* (- 1) x64) 0) (>= 0 (+ 3 (* x39 (- 1)))) (= (+ x58 (- 1)) 0) (= 0 (+ x32 (* (- 1) x106))) (>= 0 (+ x49 (* (- 1) x28))) (>= 0 (+ (* x49 (- 1)) 1)) (= 0 (+ (* (- 1) x33) x22)) (<= (+ (* (+ 0 x51) x108) (* x95 (+ x48 0)) (* x58 (+ x34 0)) x19 (* x11 (+ x90 0)) (* (+ 0 x93) x22) (* (+ x84 0) x32)) 0) (= (+ (* x25 (- 1)) x108) 0) (>= 0 (* (- 1) x43)) (not (>= 0 (+ x11 x22)))))
(assert (or (and (<= 0 x14) (<= 0 x7) (= (* x79 x84) 0) (> (+ (* 3 x81) (* 1 x41) (* x7 (- 1)) (* 1 x68) (- 1) (* x12 1) (* x19 x79) (* 3 x5) (* 3 x6) (* 1 x26) (* x55 1) (* 1 x72)) 0) (<= 0 x12) (= 0 (* x51 x79)) (= (+ (* x26 (- 1)) (* x48 x79) (* x14 (- 1))) 0) (>= x6 0) (>= x68 0) (>= x72 0) (= (+ (* (- 1) x72) (* x90 x79) (* (- 1) x12)) 0) (= (* x34 x79) 0) (>= x5 0) (= 0 (* (- 1) x5)) (= (* (- 1) x6) 0) (= (* (- 1) x41) 0) (<= 0 x81) (= 0 (+ (* x7 (- 1)) (* x72 (- 1)) (* (- 1) x17) (* x93 x79))) (<= 0 x55) (<= 0 x79) (<= 0 x41) (= 0 (* x81 (- 1))) (= 0 (+ (* x7 1) (* x14 1) (* x55 (- 1)))) (>= x17 0) (>= x26 0) (= (* x68 (- 1)) 0)) (and (= (* x35 x84) 0) (>= x104 0) (= 0 (- (+ 0 (* 1 x51)))) (= (* x10 (- 1)) 0) (= 0 (* x15 (- 1))) (>= x46 0) (= (+ (- (+ 0 (* x93 1))) (* (- 1) x46)) 0) (>= x29 0) (= (* x34 x35) 0) (= 0 (+ (* (- 1) x74) (* x35 x90) (- (+ 0 (* x90 1))) (* x97 (- 1)))) (>= x10 0) (= 0 (- (+ 0 (* x34 1)))) (>= x66 0) (>= x97 0) (>= x20 0) (= 0 (+ (* x104 (- 1)) (* x66 (- 1)) (* x35 x48))) (= 0 (+ (* (- 1) x36) (* x20 (- 1)) (* x35 x93) (* x97 (- 1)))) (<= 0 x15) (= (+ (* 1 x66) (* 1 x36) (- (+ (* 1 x48) 0)) (* (- 1) x29)) 0) (< 0 (+ (* 3 x94) (* x74 1) (* (- 1) x36) (* x83 3) (* x19 x35) (* 1 x10) (* 1 x97) (* x104 1) (* x29 1) (* x46 3) (- 1 (+ (* x84 0) (+ (+ (* 0 x34) (+ (* (- 1) x90) (+ (+ x19 (* 0 x48)) (* x93 0)))) (* 0 x51)))) (* 1 x15))) (<= 0 x83) (<= 0 x74) (>= x36 0) (>= x35 0) (<= 0 x94) (= (* x35 x51) 0) (= 0 (* x94 (- 1))) (= (* x83 (- 1)) 0) (= 0 (- (+ 0 (* x84 1)))))))
(assert (or (and (>= x52 0) (= 0 (+ (* x48 x57) (* x42 (- 1)) (* x16 (- 1)))) (= (- (+ 0 (* x34 1))) 0) (<= 0 x88) (>= x86 0) (= (* x84 x57) 0) (= (* (- 1) x110) 0) (<= 0 x27) (<= 0 x77) (>= x42 0) (= (+ (- (+ 0 (* x90 1))) (* (- 1) x63) (* x57 x90) (* x88 (- 1))) 0) (<= 0 x63) (= 0 (+ (* x93 x57) (* (- 1) x80) (* (- 1) x77) (* x86 (- 1)) (* x63 (- 1)))) (= 0 (- (+ (* 1 x84) 0))) (= (* x27 (- 1)) 0) (= 0 (* x34 x57)) (= 0 (+ (* x80 1) (* x52 (- 1)) (- (+ (* x48 1) 0)) (* 1 x16))) (>= x57 0) (<= 0 x110) (<= 0 x103) (= (* (- 1) x103) 0) (> (+ (* 1 x42) (* 1 x103) (* x98 2) (* 3 x27) (* x57 x19) (* 1 x88) (- 1 (+ (* 0 x84) (+ (+ (* 0 x34) (+ (* x90 (- 1)) (+ (+ x19 (* 0 x48)) (* 0 x93)))) (* x51 0)))) (* 3 x110) (* x52 1) (* x63 1) (* x86 (- 2)) (* x80 (- 1)) (* x62 1)) 0) (= (- (+ (* 1 x51) 0)) 0) (>= x80 0) (= 0 (+ (- (+ 0 (* 1 x93))) (* (- 1) x98) (* 1 x86))) (= 0 (* (- 1) x62)) (<= 0 x16) (= 0 (* x51 x57)) (>= x98 0) (>= x62 0)) (and (= (+ (* (- 1) x105) (* x61 1)) 0) (= 0 (* x34 x78)) (= (* x100 (- 1)) 0) (>= x60 0) (= (+ (* x44 (- 1)) (* x93 x78) (* (- 1) x107) (* (- 1) x24) (* x61 (- 1))) 0) (= (+ (* x78 x48) (* x37 (- 1)) (* (- 1) x60)) 0) (>= x61 0) (< 0 (+ (* x85 1) (* x61 (- 2)) (* 3 x100) (- 1) (* x8 1) (* x44 1) (* x105 2) (* x89 1) (* x60 1) (* x24 (- 1)) (* x1 3) (* x19 x78) (* x70 1))) (>= x107 0) (<= 0 x8) (<= 0 x78) (= (+ (* x44 (- 1)) (* x78 x90) (* x8 (- 1))) 0) (>= x24 0) (<= 0 x44) (<= 0 x85) (>= x70 0) (= 0 (* x84 x78)) (= (* x1 (- 1)) 0) (= (* x70 (- 1)) 0) (<= 0 x100) (= (* (- 1) x85) 0) (= (+ (* x89 (- 1)) (* 1 x37) (* 1 x24)) 0) (>= x1 0) (<= 0 x89) (= (* x51 x78) 0) (>= x105 0) (<= 0 x37))))
(assert (or (or (and (= 0 (* x51 x45)) (<= 0 x13) (>= x112 0) (= (* x45 x34) 0) (= (+ (* x102 (- 1)) (* x45 x93) (* x40 (- 1)) (* (- 1) x112)) 0) (> (+ 3 (* x87 3) (* x45 x19) (* 1 x13) (* x96 2) (* 1 x56)) 0) (>= x56 0) (<= 0 x45) (= 0 (+ (- 1) (* x96 (- 1)) (* 1 x40))) (<= 0 x102) (= 0 (+ (* x90 x45) (* 1 x53))) (>= x96 0) (<= 0 x87) (<= 0 x40) (= (+ (* x13 (- 1)) (* x48 x45)) 0) (= 0 (* x84 x45)) (= 0 (* x56 (- 1))) (= 0 (+ (* 1 x112) (* x87 (- 1))))) (and (= 0 (+ (* x47 (- 1)) (* x23 x48))) (= 0 (+ (* x21 (- 1)) (* 1 x91))) (<= 0 x92) (<= 0 x109) (>= x31 0) (= 0 (* x23 x34)) (= 0 (+ (* x90 x23) (* 1 x65))) (= (* x109 (- 1)) 0) (>= x47 0) (<= 0 x21) (= (+ (* x31 (- 1)) (* x23 x93) (* (- 1) x91) (* (- 1) x92)) 0) (= (* x23 x51) 0) (>= x82 0) (< 0 (+ (- 1) (* 1 x109) (* x23 x19) (* x82 3) (* x21 2) (* x47 1))) (= (* x84 x23) 0) (= 0 (+ (* x82 (- 1)) (* x31 1))) (>= x23 0) (>= x91 0))) (and (or (and (= (* x1 (- 1)) 0) (<= 0 x8) (>= x24 0) (= 0 (* (- 1) x85)) (<= 0 x1) (<= 0 x107) (<= 0 x85) (= (* x34 x78) 0) (<= 0 x37) (= (+ (* x90 x78) (* x8 (- 1)) (* x44 (- 1))) 0) (<= 0 x61) (= (+ (* (- 1) x105) (* x61 1)) 0) (= 0 (+ (* x48 x78) (* x60 (- 1)) (* x37 (- 1)))) (>= x60 0) (>= x105 0) (< 0 (+ (* x70 1) (* 1 x44) (* x19 x78) (* x105 2) (* 1 x89) (* 3 x1) (* x8 1) (* x24 (- 1)) (* 1 x60) (* 1 x85) (- 1) (* x100 3) (* (- 2) x61))) (>= x100 0) (= (* x70 (- 1)) 0) (= (* x100 (- 1)) 0) (= (+ (* (- 1) x89) (* 1 x37) (* 1 x24)) 0) (= 0 (* x78 x84)) (= 0 (* x78 x51)) (>= x89 0) (>= x44 0) (>= x78 0) (<= 0 x70) (= 0 (+ (* (- 1) x24) (* (- 1) x44) (* (- 1) x61) (* x93 x78) (* (- 1) x107)))) (and (= (* (- 1) x6) 0) (<= 0 x72) (= (+ (* 1 x14) (* (- 1) x55) (* 1 x7)) 0) (<= 0 x79) (= (+ (* (- 1) x26) (* x48 x79) (* x14 (- 1))) 0) (>= x81 0) (<= 0 x12) (= 0 (* x68 (- 1))) (= 0 (* x81 (- 1))) (<= 0 x6) (= (* x5 (- 1)) 0) (>= x41 0) (= (+ (* x93 x79) (* (- 1) x7) (* x72 (- 1)) (* (- 1) x17)) 0) (>= x7 0) (< 0 (+ (* x6 3) (* x68 1) (* x7 (- 1)) (* x26 1) (* x81 3) (* x72 1) (* 1 x55) (* x19 x79) (* x12 1) (* 3 x5) (* 1 x41) (- 1))) (= 0 (+ (* x79 x90) (* x72 (- 1)) (* (- 1) x12))) (= 0 (* x79 x51)) (= 0 (* x34 x79)) (>= x5 0) (>= x26 0) (>= x14 0) (<= 0 x55) (>= x68 0) (= 0 (* (- 1) x41)) (<= 0 x17) (= (* x84 x79) 0))) (and (= (* x76 (- 1)) 0) (>= x69 0) (<= 0 x101) (= (* x71 (- 1)) 0) (< 0 (+ (* 1 x18) (* x75 3) (* 1 x4) (- 1 x19) (* 1 x111) (* 1 x9) (* x99 1) (* x30 3) (* (- 1) x73))) (= 0 (+ (* (- 1) x3) (* x9 1) (* (- 1) x54))) (= 0 (+ (* (- 1) x67) (* x2 (- 1)))) (= (* (- 1) x75) 0) (<= 0 x111) (>= x9 0) (= 0 (* x69 (- 1))) (= 0 (* (- 1) x99)) (<= 0 x75) (= (+ (* 1 x76) (- (+ x51 0))) 0) (= 0 (* x30 (- 1))) (= (+ (- (+ 0 x34)) (* 1 x73)) 0) (= (+ (* 1 x3) (* (- 1) x18) (- (+ x93 0))) 0) (<= 0 x18) (= 0 (+ (- (+ x84 0)) (* 1 x71))) (= 0 (+ (* (- 1) x59) (* (- 1) x111) (* x101 1))) (>= x54 0) (<= 0 x99) (= (+ (- (+ x48 0)) (* 1 x59)) 0) (= 0 (+ (* (- 1) x18) (- (+ 0 x90)) (* 1 x2))) (<= 0 x67) (= 0 (+ (* (- 1) x9) (* x101 (- 1)) (* (- 1) x4))) (>= x4 0) (<= 0 x30)))))
(assert (and (>= x48 (- 1)) (<= x84 1) (>= 1 x90) (<= (- 1) x84) (<= x51 1) (<= x48 1) (<= x34 1) (>= 1 x93) (<= (- 1) x90) (<= (- 1) x51) (>= x34 (- 1)) (<= (- 1) x93)))
(check-sat)
(exit)
"#;
    let held = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(60)),
        ..CheckLimits::default()
    }));
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, held);
    assert_eq!(answer, ScriptAnswer::Unsat, "{answer:?}");
    assert!(model.is_none());
}

#[test]
fn integer_refinement_preserves_sat_with_boolean_guards() {
    let text = r#"
(set-option :print-success false)
(set-logic QF_NIA)
(declare-fun x161 () Int)
(declare-fun x76 () Int)
(declare-fun x73 () Int)
(declare-fun x160 () Int)
(declare-fun x147 () Int)
(declare-fun x77 () Int)
(declare-fun x74 () Int)
(declare-fun x173 () Bool)
(declare-fun x79 () Int)
(declare-fun x39 () Int)
(declare-fun x148 () Int)
(declare-fun x55 () Int)
(declare-fun x7 () Bool)
(declare-fun x51 () Int)
(declare-fun x179 () Int)
(declare-fun x83 () Int)
(declare-fun x69 () Int)
(declare-fun x19 () Int)
(declare-fun x128 () Int)
(declare-fun x56 () Int)
(declare-fun x2 () Int)
(declare-fun x142 () Int)
(declare-fun x145 () Int)
(declare-fun x91 () Int)
(declare-fun x135 () Int)
(declare-fun x109 () Int)
(declare-fun x50 () Int)
(declare-fun x44 () Int)
(declare-fun x96 () Int)
(declare-fun x120 () Int)
(declare-fun x138 () Int)
(declare-fun x116 () Int)
(declare-fun x20 () Int)
(declare-fun x99 () Int)
(declare-fun x40 () Int)
(declare-fun x43 () Int)
(declare-fun x84 () Int)
(declare-fun x72 () Int)
(declare-fun x88 () Int)
(declare-fun x175 () Int)
(declare-fun x106 () Int)
(declare-fun x41 () Int)
(declare-fun x6 () Int)
(declare-fun x95 () Int)
(declare-fun x10 () Int)
(declare-fun x118 () Int)
(declare-fun x53 () Int)
(declare-fun x182 () Int)
(declare-fun x180 () Int)
(declare-fun x3 () Int)
(declare-fun x174 () Int)
(declare-fun x171 () Int)
(declare-fun x62 () Int)
(declare-fun x49 () Int)
(declare-fun x60 () Int)
(declare-fun x5 () Int)
(declare-fun x177 () Int)
(declare-fun x132 () Int)
(declare-fun x85 () Int)
(declare-fun x32 () Int)
(declare-fun x133 () Int)
(declare-fun x178 () Int)
(declare-fun x129 () Int)
(declare-fun x65 () Int)
(declare-fun x16 () Int)
(declare-fun x162 () Int)
(declare-fun x34 () Int)
(declare-fun x140 () Int)
(declare-fun x100 () Int)
(declare-fun x113 () Int)
(declare-fun x124 () Int)
(declare-fun x136 () Int)
(declare-fun x30 () Int)
(declare-fun x52 () Int)
(declare-fun x63 () Int)
(declare-fun x114 () Int)
(declare-fun x35 () Int)
(declare-fun x163 () Int)
(declare-fun x14 () Int)
(declare-fun x28 () Int)
(declare-fun x89 () Int)
(declare-fun x80 () Int)
(declare-fun x155 () Int)
(declare-fun x66 () Bool)
(declare-fun x167 () Int)
(declare-fun x111 () Int)
(declare-fun x181 () Int)
(declare-fun x122 () Int)
(declare-fun x71 () Int)
(declare-fun x121 () Int)
(declare-fun x144 () Int)
(declare-fun x154 () Int)
(declare-fun x102 () Bool)
(declare-fun x17 () Int)
(declare-fun x48 () Int)
(declare-fun x176 () Bool)
(declare-fun x64 () Int)
(declare-fun x119 () Int)
(declare-fun x15 () Int)
(declare-fun x13 () Int)
(declare-fun x81 () Int)
(declare-fun x141 () Int)
(declare-fun x110 () Int)
(declare-fun x67 () Int)
(declare-fun x37 () Int)
(declare-fun x38 () Int)
(declare-fun x150 () Int)
(declare-fun x75 () Int)
(declare-fun x143 () Int)
(declare-fun x158 () Int)
(declare-fun x54 () Int)
(declare-fun x164 () Int)
(declare-fun x1 () Int)
(declare-fun x94 () Int)
(declare-fun x130 () Int)
(declare-fun x4 () Int)
(declare-fun x18 () Int)
(declare-fun x42 () Int)
(declare-fun x45 () Int)
(declare-fun x146 () Int)
(declare-fun x27 () Int)
(declare-fun x29 () Bool)
(declare-fun x9 () Int)
(declare-fun x104 () Int)
(declare-fun x47 () Bool)
(declare-fun x152 () Int)
(declare-fun x59 () Int)
(declare-fun x156 () Int)
(declare-fun x92 () Int)
(declare-fun x24 () Int)
(declare-fun x153 () Int)
(declare-fun x82 () Int)
(declare-fun x115 () Int)
(declare-fun x172 () Int)
(declare-fun x33 () Int)
(declare-fun x31 () Bool)
(declare-fun x86 () Int)
(declare-fun x105 () Int)
(declare-fun x107 () Int)
(declare-fun x112 () Int)
(declare-fun x166 () Int)
(declare-fun x159 () Bool)
(declare-fun x8 () Int)
(declare-fun x46 () Int)
(declare-fun x68 () Int)
(declare-fun x87 () Int)
(declare-fun x90 () Int)
(declare-fun x23 () Int)
(declare-fun x78 () Int)
(declare-fun x21 () Int)
(declare-fun x117 () Int)
(declare-fun x151 () Int)
(declare-fun x137 () Int)
(declare-fun x97 () Int)
(declare-fun x101 () Int)
(declare-fun x103 () Int)
(declare-fun x149 () Int)
(declare-fun x165 () Int)
(declare-fun x36 () Int)
(declare-fun x26 () Int)
(declare-fun x93 () Int)
(declare-fun x157 () Int)
(declare-fun x131 () Int)
(declare-fun x169 () Int)
(declare-fun x134 () Int)
(declare-fun x61 () Int)
(declare-fun x57 () Int)
(declare-fun x123 () Int)
(declare-fun x168 () Int)
(declare-fun x139 () Int)
(declare-fun x22 () Bool)
(declare-fun x25 () Int)
(declare-fun x58 () Int)
(declare-fun x126 () Int)
(declare-fun x70 () Int)
(declare-fun x98 () Int)
(declare-fun x127 () Int)
(declare-fun x125 () Int)
(declare-fun x108 () Int)
(declare-fun x12 () Int)
(declare-fun x170 () Int)
(declare-fun x11 () Int)
(assert (and (= x22 (and (= x108 0) x66)) (or x173 x102 x176) (or (= x24 0) (and (>= 0 (+ 46 (* (- 1) x6))) (>= 0 (+ (* (- 1) x6) 1)) (>= 0 (+ (* x6 (- 1)) 48)) (>= 0 (+ 69 (* x6 (- 1)))) (>= 0 (+ (* x6 (- 1)) 100)) (>= 0 (+ (* (- 1) x6) 61)) (<= (+ (* x6 (- 1)) 2) 0) (not (<= (+ (* x24 x6) x35) 0)) (>= 0 (+ (* (- 1) x6) 49)) (>= 0 (+ (* (- 1) x6) 51)) (<= (+ 28 (* (- 1) x6)) 0) (<= (+ 40 (* (- 1) x6)) 0) (<= (+ (* x6 (- 1)) 101) 0) (<= (+ (* x6 (- 1)) 47) 0) (<= (+ (* x6 (- 1)) 90) 0) (<= (+ (* x6 (- 1)) 50) 0))) (= (and (<= 0 x37) (>= x165 0) (>= x89 0) (<= 0 x82) (<= 0 x120) (<= 0 x107) (>= x46 0) (>= x97 0) (>= x151 0) (<= 0 x161) (>= x9 0) (and (= (+ (* 90 x88) (* x140 700) (* x9 138) (* 50001 x26) (* 124 x150) (* 46 x151) (* (- 599) x106) (* x97 x35) (* 284 x113) (* 49 x165) (* 48 x175) (* (- 1) x120) (* 101 x100) (* 61 x37) (* 51 x144) (* 2 x121) (* 100 x161) (* x107 237) (* x4 28) (* x30 293) (* x63 69) (* x56 50) (* x110 x160) (* x46 (- 199)) (* 269 x3) (* 202 x89) (* 47 x38) (* 90 x60) (* x138 102) (* x82 189) (* x78 1) (* 40 x127)) (+ 1 (* x124 (- 1)))) (= (* x140 (- 1)) x129) (= (+ (* 1 x140) (* x160 x163) (* x37 (- 1)) (* x144 (- 1)) (* x138 (- 1)) (* x89 (- 1)) (* (- 1) x121) (* (- 1) x127) (* (- 1) x78) (* (- 1) x88) (* x97 x24) (* (- 1) x151) (* x150 (- 1)) (* x56 (- 1)) (* (- 1) x175) (* (- 1) x106) (* x113 (- 1)) (* (- 1) x161) (* (- 1) x60) (* x3 (- 1)) (* x4 (- 1)) (* (- 1) x30) (* (- 1) x100) (* (- 1) x26) (* x46 (- 1)) (* (- 1) x82) (* (- 1) x38) (* x165 (- 1)) (* x107 (- 1)) (* (- 1) x9) (* x63 (- 1))) (* x129 (- 1)))) (<= 0 x175) (<= 0 x38) (>= x88 0) (<= 0 x138) (>= x100 0) (<= 0 x3) (<= 0 x26) (<= 0 x63) (<= 0 x113) (>= x56 0) (>= x160 0) (< x124 1) (>= x60 0) (<= 0 x4) (>= x78 0) (<= 0 x127) (>= x121 0) (>= x144 0) (>= x106 0) (>= x124 0) (>= x150 0) (>= x30 0)) x7) (= (and (>= x131 0) (<= 0 x87) (<= 0 x52) (and (= (+ (* x76 (- 1)) (* x108 (* (- 1) x129))) 0) (= (+ (* (- 1) x41) (* (- 1) x148) (* (- 1) x152) (* (- 1) x59) (* (- 1) x132) (* x179 (- 1)) (* x14 (- 1)) (* x10 (- 1)) (* x48 x163) (* x27 (- 1)) (* x76 1) (* (- 1) x146) (* x129 x108) (* (- 1) x87) (* (- 1) x154) (* (- 1) x131) (* x24 x74) (* x171 (- 1)) (* x174 (- 1)) (* x139 (- 1)) (* x167 (- 1)) (* (- 1) x114) (* (- 1) x133) (* (- 1) x53) (* (- 1) x65) (* (- 1) x118) (* (- 1) x70) (* (- 1) x86) (* (- 1) x155) (* (- 1) x52) (* (- 1) x125) (* x72 (- 1))) 0) (< 0 (+ (* 90 x167) (* 138 x179) (* (- 1) x153) (* 101 x133) (* x110 x48) (* x171 46) (* 100 x72) (* x131 28) (* 102 x125) (* 202 x52) (* x114 189) (* x65 69) (* 284 x155) (* x35 x74) (* x139 50) (* x10 51) (* 124 x118) (* 2 x27) (* x87 50001) (* 47 x148) (* (- 599) x41) (* x108 (+ (* x54 (- 1)) 1)) (* 269 x146) (* 293 x152) (* x154 40) (* 48 x53) (* 90 x70) (* 237 x132) (* 61 x86) (* x76 700) (* 1 x59) (* x14 49) (* (- 199) x174)))) (>= x132 0) (<= 0 x41) (<= 0 x54) (>= x148 0) (<= 0 x155) (>= x86 0) (< x54 1) (<= 0 x65) (>= x70 0) (<= x108 1) (>= x108 0) (<= 0 x146) (<= 0 x152) (>= x171 0) (<= 0 x133) (<= 0 x27) (>= x118 0) (<= 0 x179) (>= x72 0) (>= x114 0) (<= 0 x139) (>= x167 0) (<= 0 x125) (>= x153 0) (>= x154 0) (>= x53 0) (>= x74 0) (>= x10 0) (>= x174 0) (<= 0 x14) (>= x48 0) (>= x59 0)) x66) (and (>= x18 0) (> 1 x16) (>= x103 0) (<= 0 x172) (>= x157 0) (>= x156 0) (>= x25 0) (<= 0 x58) (>= x91 0) (>= x93 0) (<= 0 x143) (<= 0 x109) (<= 0 x130) (<= 0 x71) (<= 0 x20) (and (= (* x123 (- 1)) x163) (= 0 (+ (* (- 1) x177) (* x45 x24) (* x25 (- 1)) (* (- 1) x103) (* (- 1) x39) (* x84 (- 1)) (* (- 1) x156) (* (- 1) x181) (* (- 1) x12) (* (- 1) x147) (* (- 1) x172) (* (- 1) x134) (* (- 1) x20) (* (- 1) x73) (* x123 1) (* x91 (- 1)) (* (- 1) x67) (* x130 (- 1)) (* (- 1) x93) (* (- 1) x71) (* x2 (- 1)) (* x18 (- 1)) (* x58 (- 1)) (* (- 1) x162) (* (- 1) x94) (* x143 (- 1)) (* x109 (- 1)) (* x83 (- 1)) (* x23 (- 1)) (* (- 1) x157))) (= (+ (* x172 61) (* x84 102) (* x130 48) (* x91 28) (* x156 50001) (* 124 x71) (* x12 284) (* x39 47) (* x147 202) (* x109 101) (* 138 x67) (* x103 90) (* 50 x181) (* 90 x83) (* 40 x162) (* 2 x134) (* 189 x20) (* 237 x177) (* 269 x23) (* 1 x94) (* 293 x73) (* 100 x143) (* x90 (- 1)) (* x58 49) (* x157 (- 599)) (* (- 199) x93) (* x2 51) (* x25 69) (* 700 x123) (* 46 x18) (* x35 x45)) (+ x110 (* x16 (- 1))))) (<= 0 x181) (>= x83 0) (>= x94 0) (<= 0 x2) (<= 0 x134) (>= x147 0) (<= 0 x23) (>= x39 0) (>= x90 0) (>= x73 0) (<= 0 x84) (>= x67 0) (>= x177 0) (<= 0 x162) (<= 0 x45) (<= 0 x16) (<= 0 x12)) (<= x24 1) (= (not (= x24 0)) x176) (= (and x7 x29) x31) (and (< x164 1) (and (= (* x166 (- 1)) x24) (= (+ (* (- 1) x75) (* 1 x166)) 0) (= (+ (* x164 (- 1)) x35) (+ (* x75 (- 99)) (* (- 1) x135) (* 200 x166)))) (>= x164 0) (>= x135 0) (>= x75 0)) (= (and (> 1 x142) (<= 0 x92) (<= 0 x98) (>= x44 0) (>= x5 0) (>= x11 0) (>= x62 0) (<= 0 x36) (>= x115 0) (>= x1 0) (<= 0 x168) (and (= (+ (* 28 x19) (* x17 (- 599)) (* 269 x11) (* x115 51) (* x110 x95) (* x69 284) (* x8 700) (* x5 90) (* 100 x137) (* 101 x92) (* 90 x62) (* 47 x44) (* x128 49) (* x1 50) (* 40 x49) (* 189 x79) (* 61 x43) (* x168 1) (* x149 124) (* 48 x99) (* 46 x112) (* x35 x36) (* 2 x15) (* 237 x28) (* (- 199) x158) (* 202 x64) (* x122 50001) (* 138 x51) (* 69 x81) (* x117 102) (* 293 x98) (* x68 (- 1))) (+ (* x142 (- 1)) (* x116 (- 1)))) (= 0 (* x8 (- 1))) (= (+ (* x137 (- 1)) (* (- 1) x158) (* x122 (- 1)) (* x8 1) (* x81 (- 1)) (* (- 1) x62) (* x44 (- 1)) (* x168 (- 1)) (* x95 x163) (* x5 (- 1)) (* (- 1) x19) (* (- 1) x128) (* (- 1) x17) (* x79 (- 1)) (* x49 (- 1)) (* x43 (- 1)) (* (- 1) x92) (* x117 (- 1)) (* x64 (- 1)) (* (- 1) x112) (* (- 1) x149) (* x36 x24) (* x99 (- 1)) (* x69 (- 1)) (* x11 (- 1)) (* x98 (- 1)) (* x115 (- 1)) (* x28 (- 1)) (* (- 1) x1) (* x51 (- 1)) (* (- 1) x15)) (* (- 1) x129))) (>= x51 0) (>= x64 0) (<= 0 x149) (<= 0 x81) (>= x142 0) (<= 0 x19) (>= x112 0) (>= x17 0) (>= x137 0) (>= x68 0) (>= x122 0) (>= x99 0) (>= x69 0) (<= 0 x158) (>= x49 0) (>= x79 0) (<= 0 x95) (>= x117 0) (<= 0 x43) (>= x15 0) (>= x128 0) (<= 0 x28)) x29) (<= x163 1) (>= x163 (- 1)) (and (> 1 x50) (<= 0 x32) (>= x85 0) (<= 0 x42) (>= x50 0) (<= 0 x57) (<= 0 x21) (>= x182 0) (>= x136 0) (<= 0 x55) (and (= (+ (* x104 700) (* 90 x77) (* x182 101) (* x96 51) (* x21 69) (* x32 50) (* x80 28) (* x61 46) (* x180 49) (* x126 (- 199)) (* x35 x85) (* 61 x55) (* (- 599) x57) (* 2 x33) (* x141 100) (* x13 (- 1)) (* x145 40) (* 48 x42) (* 1 x34) (* x136 47)) (+ (* (- 1) x50) x35)) (= x24 (* (- 1) x104)) (= 0 (+ (* x180 (- 1)) (* x57 (- 1)) (* (- 1) x21) (* x24 x85) (* (- 1) x55) (* (- 1) x182) (* x33 (- 1)) (* x42 (- 1)) (* x141 (- 1)) (* (- 1) x61) (* (- 1) x32) (* (- 1) x136) (* (- 1) x34) (* (- 1) x80) (* x104 1) (* x96 (- 1)) (* (- 1) x145) (* x126 (- 1)) (* x77 (- 1))))) (<= 0 x80) (>= x96 0) (<= 0 x33) (>= x77 0) (>= x126 0) (<= 0 x13) (>= x145 0) (<= 0 x34) (<= 0 x141) (<= 0 x180) (>= x61 0)) (= x159 x31) (<= (- 1) x24) (or (and (<= (- 2) x129) (>= 2 x129) (>= x116 0) (not (= 0 x129)) (or (or (and (>= (* x101 (- 1)) (* (- 1) x111)) (<= (+ (* x101 x129) 1) (* x129 x111))) (= 0 x129)) x159)) (not x173)) (or (= x163 0) (and (not (<= (+ (* x163 x170) x110) 0)) (<= (+ 124 (* x170 (- 1))) 0) (>= 0 (+ (* (- 1) x170) 49)) (<= (+ 40 (* (- 1) x170)) 0) (<= (+ 51 (* (- 1) x170)) 0) (<= (+ 102 (* (- 1) x170)) 0) (>= 0 (+ 90 (* x170 (- 1)))) (<= (+ 284 (* x170 (- 1))) 0) (>= 0 (+ (* (- 1) x170) 100)) (>= 0 (+ 46 (* (- 1) x170))) (<= (+ (* (- 1) x170) 1) 0) (>= 0 (+ (* (- 1) x170) 237)) (>= 0 (+ 101 (* x170 (- 1)))) (<= (+ 90 (* x170 (- 1))) 0) (>= 0 (+ (* x170 (- 1)) 293)) (>= 0 (+ 61 (* x170 (- 1)))) (>= 0 (+ 269 (* (- 1) x170))) (<= (+ 47 (* (- 1) x170)) 0) (<= (+ (* (- 1) x170) 189) 0) (<= (+ 48 (* (- 1) x170)) 0) (>= 0 (+ 202 (* x170 (- 1)))) (<= (+ (* (- 1) x170) 69) 0) (>= 0 (+ 50 (* (- 1) x170))) (<= (+ 138 (* x170 (- 1))) 0) (>= 0 (+ 28 (* x170 (- 1)))) (>= 0 (+ 2 (* x170 (- 1)))))) (= x66 x173) (= (not (= x163 0)) x102) (= (or x173 x22) x47) (and (> 1 x40) (<= 0 x169) (<= 0 x105) (and (= (+ (* 1 x178) (* x169 (- 1)) (* (- 1) x119)) 0) (= x24 (* x178 (- 1))) (= (+ (* x40 (- 1)) x35) (+ (* 1 x119) (* x105 (- 1)) (* x178 500) (* (- 399) x169)))) (>= x119 0) (<= 0 x40))))
(check-sat)
(exit)
"#;
    let held = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::from_secs(60)),
        ..CheckLimits::default()
    }));
    let (answer, model) = check(text, RealSyntaxLogic::QfNia, held);
    assert_eq!(answer, ScriptAnswer::Sat, "{answer:?}");
    assert!(model.is_some());
}
