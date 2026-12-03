use super::*;
use crate::query::CheckLimits;

fn originals(body: &str) -> Originals {
    super::tests::originals_of(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        super::super::RealSyntaxLogic::QfNra,
        &CheckControl::new(&CheckLimits::default()),
    )
}

fn zeroes(originals: &Originals) -> RealModel {
    model_of(
        originals,
        vec![
            RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()));
            originals.symbols.len()
        ],
    )
}

#[test]
fn cyclic_linear_coordinates_are_reconstructed_without_a_rational_seed() {
    let body = "(declare-fun a () Real)(declare-fun u () Real)(declare-fun v () Real)\
        (assert (= (* 4.0 a a) 3.0))(assert (> a 0.0))\
        (assert (= (+ u (* 2.0 a v)) 1.0))\
        (assert (= v (* 2.0 a u)))(assert (> u 0.0))(assert (> v 0.0))";
    assert!(lift(body).is_some());
    assert!(lift(&format!("{body}(assert (> u 0.5))")).is_none());
    assert!(lift(
        "(declare-fun a () Real)(declare-fun u () Real)(declare-fun v () Real)\
         (assert (= (* a a) 2.0))(assert (> a 0.0))\
         (assert (= u v))(assert (= u v))"
    )
    .is_some());
}

#[test]
fn initial_points_reconstruct_rational_and_algebraic_models() {
    for (body, algebraic) in [
        (
            "(declare-const x Real)(assert (= (* x x) 4.0))(assert (> x 0.0))",
            false,
        ),
        (
            "(declare-const x Real)(declare-const y Real)(assert (= y (* x x)))\
          (assert (> x 2.0))(assert (< y 5.0))",
            false,
        ),
        (
            "(declare-const x Real)(declare-const y Real)(assert (= (* x x) 2.0))\
          (assert (> x 0.0))(assert (= y (+ x 1.0)))",
            true,
        ),
    ] {
        let originals = originals(body);
        let roots = RealRoots {
            assertions: originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        let control = CheckControl::new(&CheckLimits::default());
        let (model, printed) = initial_point(&originals, &roots, &Limits::corpus(), &control)
            .expect("construction before linear relaxation");
        assert_eq!(printed.is_some(), algebraic);
        if !algebraic {
            assert!(satisfies(
                &originals,
                &roots,
                &model,
                &Limits::corpus(),
                &control
            ));
        }
    }
}

#[test]
fn initial_point_budget_exhaustion_preserves_the_parent() {
    let originals = originals("(declare-const x Real)(assert (= (* x x) 2.0))");
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let limits = Limits {
        work: 0,
        ..Limits::corpus()
    };
    assert!(initial_point(&originals, &roots, &limits, &control).is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn sampled_parameter_points_pass_the_original_assertion_authority() {
    let originals = originals(
        "(declare-const x Real)(declare-const inverse Real)\
         (assert (= (- (* x inverse) 1.0) 0.0))(assert (> x 0.0))(assert (< x 1.0))",
    );
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let limits = Limits::corpus();
    let model =
        parameter_point(&originals, &roots, &limits, &control).expect("an exact sampled model");
    assert!(satisfies(&originals, &roots, &model, &limits, &control));
    assert!(parameter_point(&originals, &roots, &Limits { work: 0, ..limits }, &control).is_none());
    assert!(control.poll().is_ok());
}

#[test]
fn initial_points_require_real_or_boolean_constants() {
    let mut originals = originals("(declare-const x Real)(assert (= x 1.0))");
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let control = CheckControl::new(&CheckLimits::default());
    originals.symbols[0].result_sort = RealSort::Int;
    assert!(initial_point(&originals, &roots, &Limits::corpus(), &control).is_none());
    originals.symbols[0].result_sort = RealSort::Real;
    originals.symbols[0].argument_sorts = Box::new([RealSort::Real]);
    assert!(initial_point(&originals, &roots, &Limits::corpus(), &control).is_none());
}

#[test]
fn late_linear_coordinates_survive_many_quadratic_equalities() {
    let mut body = "(declare-const x Real)(declare-const z Real)".to_owned();
    for i in 1..=16 {
        body.push_str(&format!("(assert (= (* {i}.0 x x) {}.0))", 2 * i));
    }
    body.push_str("(assert (> x 0.0))(assert (> z 2.0))(assert (< z 3.0))(assert (= z (+ x 1.0)))");
    assert!(
        lift(&body).is_some(),
        "z must be reconstructed at 1 + sqrt(2), after the earlier quadratic clauses"
    );
    assert!(
        lift(&body.replace("(= z (+ x 1.0))", "(= z (+ x 0.5))")).is_none(),
        "the original bounds still reject the smaller linear extension"
    );
}

#[test]
fn linear_extensions_preserve_coordinates_without_quadratic_definitions() {
    let body = "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
        (assert (= (* x x) 2.0))(assert (= z (+ x y)))(assert (= (* y y) 3.0))\
        (assert (> x 0.0))(assert (> y 0.0))(assert (> z 0.0))";
    assert!(
        lift(body).is_some(),
        "the sum z must remain an algebraic coordinate while y uses its quadratic definition"
    );
    assert!(
        lift(&format!("{body}(assert (< z x))")).is_none(),
        "both original positivity and the asserted order must hold on the reconstructed point"
    );
}

#[test]
fn initial_substitution_requires_an_acyclic_nonlinear_definition() {
    let control = CheckControl::new(&CheckLimits::default());
    for (body, expected) in [
        ("(declare-const x Real)(declare-const y Real)(assert (= y (+ x 1.0)))", false),
        ("(declare-const x Real)(declare-const y Real)(assert (= y (* x x)))", true),
        ("(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert (= z (* x y)))", true),
        ("(declare-const x Real)(declare-const y Real)(assert (= y (* x x)))(assert (= x y))", false),
        ("(declare-const x Real)(declare-const y Real)(assert (or (= y (* x x)) (> x 0.0)))", false),
    ] {
        let originals = originals(body);
        assert_eq!(
            search::substitution::has_nonlinear_definition(&originals.nodes, &originals.roots, &control),
            expected,
        );
    }
}

fn lift(body: &str) -> Option<Printed> {
    let originals = originals(body);
    let control = CheckControl::new(&CheckLimits::default());
    multiple_algebraic_point(
        &originals,
        &vec![RealSort::Real; originals.symbols.len()],
        &zeroes(&originals),
        &Limits::corpus(),
        &control,
    )
    .map(|(_, printed)| printed)
}

#[test]
fn bounded_parameter_cells_reconstruct_roots_and_reject_false_constraints() {
    for assertions in [
        "(assert (= (* x x) (+ 1.0 (* y y))))(assert (> x 2.0))(assert (> y 1.0))(assert (< y 2.0))",
        "(assert (> y 1.0))(assert (< y 2.0))(assert (> x 2.0))(assert (= (* x x) (+ 1.0 (* y y))))",
    ] {
        let body = format!(
            "(declare-const x Real)(declare-const y Real){assertions}"
        );
        assert!(
            lift(&body).is_some(),
            "a reconstructed point inside the open parameter bounds: {body}"
        );
        assert!(
            lift(&body.replace("(> x 2.0)", "(> x 3.0)")).is_none(),
            "rational stand-ins cannot justify a false algebraic constraint"
        );
    }
}

#[test]
fn guided_parameter_definition_reconstructs_nearby_distance_roots() {
    let body = "(declare-const r Real)(declare-const c Real)\
        (declare-const x Real)(declare-const z Real)\
        (assert (> r 0.0))(assert (< r (/ 1.0 100.0)))(assert (> c 0.0))\
        (assert (> x 0.0))(assert (> z 0.0))\
        (assert (= (* r r) c))(assert (= (* x x) (+ c 1.0)))\
        (assert (= (* z z) (+ c 2.0)))";
    assert!(
        lift(body).is_some(),
        "the narrow rational parameter completes c before root reconstruction"
    );
    assert!(
        lift(&format!("{body}(assert (< x 1.0))")).is_none(),
        "every assertion must still hold at the reconstructed roots"
    );
}

#[test]
fn polynomial_definitions_reconstruct_a_coupled_rational_point() {
    let originals = originals(
        "(declare-const x Real)(declare-const y Real)\
        (declare-const z Real)(assert (= y (* x x)))(assert (= z (* x y)))\
        (assert (> x 2.0))(assert (< y 5.0))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let accept = |values: &[RealEvalValue]| {
        satisfies(
            &originals,
            &roots,
            &model_of(&originals, values.to_vec()),
            &Limits::corpus(),
            &control,
        )
    };
    let found = search::search_substitution(
        &originals.nodes,
        &originals.roots,
        &[RealSort::Real; 3],
        &zeroes(&originals).values,
        1 << 20,
        &accept,
        &control,
    )
    .expect("a point on both polynomial definitions");
    assert!(accept(&found));
}

#[test]
fn substitution_searches_only_free_coordinates_and_restores_constants() {
    let mut bodies = vec![
        "(declare-const x Real)(declare-const y Real)(assert (= x 2.0))(assert (= y (* x x)))"
            .to_owned(),
    ];
    let mut body = String::from("(declare-const x Real)(assert (> x 1.0))(assert (< x 2.0))");
    for index in 0..10 {
        body.push_str(&format!(
            "(declare-const y{index} Real)(assert (= y{index} (+ (* x x) {index}.0)))"
        ));
    }
    bodies.push(body);
    for body in bodies {
        let originals = originals(&body);
        let control = CheckControl::new(&CheckLimits::default());
        let roots = RealRoots {
            assertions: originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        let accept = |values: &[RealEvalValue]| {
            satisfies(
                &originals,
                &roots,
                &model_of(&originals, values.to_vec()),
                &Limits::corpus(),
                &control,
            )
        };
        let found = search::search_substitution(
            &originals.nodes,
            &originals.roots,
            &vec![RealSort::Real; originals.symbols.len()],
            &zeroes(&originals).values,
            1 << 20,
            &accept,
            &control,
        )
        .expect("a reconstructed assignment in the original symbol order");
        assert!(accept(&found));
    }
}

#[test]
fn one_irrational_root_extends_a_linear_coordinate() {
    let body = "(declare-const x Real)(declare-const y Real)\
        (assert (= (* x x) 2.0))(assert (> x 0.0))(assert (= y (+ x 1.0)))";
    let printed = lift(body).expect("a correlated algebraic point");
    assert_eq!(printed.additional.len(), 1);
    let (answer, _, printed) = check_printed(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        super::super::RealSyntaxLogic::QfNra,
        Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_eq!(answer, ScriptAnswer::Sat);
    assert_eq!(printed.unwrap().additional.len(), 1);
}

#[test]
fn one_pivot_per_equation_preserves_rational_parameters() {
    let printed = lift(
        "(declare-const a Real)(declare-const b Real)(declare-const x Real)\
        (declare-const y Real)(assert (= a 2.0))(assert (= b 3.0))\
        (assert (= (* x x) (+ (* a a) (* b b))))(assert (> x 0.0))\
        (assert (= y (+ x a)))",
    )
    .expect("one distance root and its dependent coordinate");
    let mut names = vec![printed.name];
    names.extend(printed.additional.into_iter().map(|(name, _)| name));
    names.sort();
    assert_eq!(names, ["x", "y"]);
}

#[test]
fn polynomial_and_linear_dependents_extend_a_single_root() {
    let printed = lift(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
        (declare-const w Real)(declare-const a Real)(declare-const b Real)(declare-const c Real)\
        (assert (= (* x x) 2.0))(assert (> x 0.0))(assert (= y (+ x 1.0)))\
        (assert (= z (* y y)))(assert (= w (+ z 1.0)))(assert (= a (* 2.0 w)))\
        (assert (= b (+ a 2.0)))(assert (= c (* b b)))",
    )
    .expect("a triangular chain of algebraic coordinates");
    assert_eq!(printed.additional.len(), 6);
}

#[test]
fn ready_equations_precede_earlier_equations_with_free_parameters() {
    let printed = lift(
        "(declare-const a Real)(declare-const z Real)(declare-const x Real)\
         (assert (= (* x x) 2.0))(assert (> x 0.0))\
         (assert (= (* a a) (+ (* z z) 1.0)))\
         (assert (= (* z z) (+ (* x x) 1.0)))(assert (> z 0.0))(assert (> a 0.0))",
    )
    .expect("each algebraic coordinate follows its dependencies");
    assert_eq!(printed.additional.len(), 2);
}

#[test]
fn a_correlated_quartic_beyond_the_exact_degree_bound_is_refused() {
    assert!(lift(
        "(declare-const a Real)(declare-const z Real)(declare-const x Real)\
         (assert (= (* x x) 2.0))(assert (> x 0.0))\
         (assert (= (* a a) (+ (* z z) x)))\
         (assert (= (* z z) (+ x 1.0)))(assert (> z 0.0))(assert (> a 0.0))",
    )
    .is_none());
}

#[test]
fn incompatible_conjugates_are_filtered_before_the_combination_cap() {
    let printed = lift(
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)\
        (declare-const w Real)(declare-const t Real)\
        (assert (= (+ (* x x x x) (* (- 10.0) x x) 1.0) 0.0))(assert (> x 0.0))\
        (assert (= y (+ x 1.0)))(assert (= z (+ y 1.0)))\
        (assert (= w (+ z 1.0)))(assert (= t (+ w 1.0)))",
    )
    .expect("compatible conjugates fit within the root-combination bound");
    assert_eq!(printed.additional.len(), 4);
}

#[test]
fn lifted_points_still_require_all_original_inequalities() {
    assert!(lift(
        "(declare-const x Real)(declare-const y Real)\
        (assert (= (* x x) 2.0))(assert (> x 0.0))(assert (= y (+ x 1.0)))\
        (assert (< y 0.0))"
    )
    .is_none());
}

#[test]
fn too_many_independent_coordinates_refuse_a_partial_lift() {
    let mut body = String::new();
    for i in 0..=algebraic::point::COORDINATES {
        body.push_str(&format!(
            "(declare-const x{i} Real)(assert (= (* x{i} x{i}) 2.0))"
        ));
    }
    assert!(lift(&body).is_none());
}
