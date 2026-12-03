use super::super::tests::{originals, real, symbol};
use super::*;
use crate::query::{CancellationToken, CheckLimits};

const DEPENDENT: &str = "(declare-fun x () Real)(declare-fun y () Real)\
    (assert (= (* x x) 2.0))(assert (> x 0.0))\
    (assert (= (* y y) x))(assert (> y 0.0))";

fn pair(script: &super::super::super::Originals) -> Vec<Root> {
    let control = CheckControl::new(&CheckLimits::default());
    let equalities = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let values = vec![real(0, 1); script.symbols.len()];
    let mut roots = Vec::new();
    for name in ["x", "y"] {
        let equality = equalities
            .iter()
            .find(|equality| equality.symbol as usize == symbol(script, name))
            .unwrap();
        roots.push(
            roots_after(equality, &values, &roots, &control)
                .pop()
                .unwrap(),
        );
    }
    roots
}

#[test]
fn rational_quadratic_coordinates_use_exact_linear_roots_and_reject_wrong_conjugates() {
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) (/ 1.0 16.0)))(assert (= (* y y) x))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let equalities = super::super::equalities(&script.nodes, &script.roots, &control);
    let values = vec![real(0, 1); script.symbols.len()];
    let equality = |name| {
        equalities
            .iter()
            .find(|e| e.symbol as usize == symbol(&script, name))
            .unwrap()
    };
    let roots = roots_after(equality("x"), &values, &[], &control);
    assert_eq!(roots.len(), 2);
    for (root, expected) in roots
        .iter()
        .zip([Rational::from((-1, 4)), Rational::from((1, 4))])
    {
        assert_eq!(root.value.polynomial().degree(), 1);
        assert_eq!(root.stand_in, expected);
        assert!(super::super::printed(&root.value, &control).is_some());
    }
    let ys = roots_after(equality("y"), &values, &roots[1..], &control);
    assert_eq!(ys.len(), 2);
    for (y, expected) in ys
        .into_iter()
        .zip([Rational::from((-1, 2)), Rational::from((1, 2))])
    {
        assert_eq!(y.value.polynomial().degree(), 1);
        assert_eq!(y.stand_in, expected);
        assert!(super::super::printed(&y.value, &control).is_some());
        assert!(holds(
            &script.nodes,
            &script.roots,
            &values,
            &[roots[1].clone(), y.clone()],
            1 << 20,
            &control
        ));
        assert!(!holds(
            &script.nodes,
            &script.roots,
            &values,
            &[roots[0].clone(), y],
            1 << 20,
            &control
        ));
    }
}

#[test]
fn equal_root_coordinates_share_elimination_without_collapsing_opposite_conjugates() {
    let body = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
        (assert (= (* x x) 2.0))(assert (= (* y y) 2.0))(assert (= z (+ x y)))";
    let script = originals(body);
    let control = CheckControl::new(&CheckLimits::default());
    let values = vec![real(0, 1); script.symbols.len()];
    let mut roots = pair(&script);
    let y = &mut roots[1];
    let p = y.value.polynomial();
    y.value = crate::engine::num::value::validate_parts(
        &control,
        &budget(),
        (0..=p.degree())
            .rev()
            .map(|i| p.coefficient(i).clone())
            .collect(),
        ExactRational::from_rug(Rational::from(1)),
        ExactRational::from_rug(Rational::from(2)),
        y.value.root_index(),
    )
    .unwrap();
    assert_ne!(roots[0].value.interval(), roots[1].value.interval());
    let linear = super::super::linear_equalities(&script.nodes, &script.roots, &control);
    let equality = linear
        .iter()
        .find(|e| e.symbol as usize == symbol(&script, "z"))
        .unwrap();
    let z = roots_after(equality, &values, &roots, &control)
        .pop()
        .unwrap();
    assert_eq!(z.value.polynomial().degree(), 2);
    roots.push(z.clone());
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    roots.pop();
    let quadratics = super::super::equalities(&script.nodes, &script.roots, &control);
    let y = quadratics
        .iter()
        .find(|e| e.symbol as usize == symbol(&script, "y"))
        .unwrap();
    roots[1] = roots_after(y, &values, &roots[..1], &control).remove(0);
    let zero = integral(&[Rational::from(0), Rational::from(1)]).unwrap();
    let zs = roots_after(equality, &values, &roots, &control);
    let at_zero = zs
        .into_iter()
        .find(|r| sign_at(&control, &budget(), &r.value, &zero).ok() == Some(0))
        .unwrap();
    roots.push(at_zero);
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    roots[2] = z;
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    let (answer, _, printing) = super::super::super::check_printed(
        &format!("(set-logic QF_NRA){body}(assert (> x 0.0))(assert (> y 0.0))(check-sat)"),
        super::super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(control),
    );
    assert_eq!(answer, super::super::super::ScriptAnswer::Sat);
    assert!(printing.is_some());
}

#[test]
fn scaled_quadratic_roots_preserve_signs_with_opposite_conjugates() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    for scale in [
        Rational::from(2),
        Rational::from((1, 2)),
        Rational::from((3, 7)),
        Rational::from((7, 2)),
    ] {
        let square: Rational = Rational::from(&scale * &scale) * 2u32;
        let script = originals(&format!(
            "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
             (assert (= (* x x) 2.0))(assert (= (* y y) (/ {} {})))\
             (assert (= z (+ x y)))",
            square.numer(),
            square.denom()
        ));
        let control = CheckControl::new(&CheckLimits::default());
        let equalities = super::super::equalities(&script.nodes, &script.roots, &control);
        let values = vec![real(0, 1); script.symbols.len()];
        let make_roots = |name| {
            let equality = equalities
                .iter()
                .find(|e| e.symbol as usize == symbol(&script, name))
                .unwrap();
            roots_after(equality, &values, &[], &control)
        };
        let xs = make_roots("x");
        let ys = make_roots("y");
        let linear = super::super::linear_equalities(&script.nodes, &script.roots, &control);
        let sum = linear
            .iter()
            .find(|e| e.symbol as usize == symbol(&script, "z"))
            .unwrap();
        let p = ExactPolynomial::from_terms(
            &[
                (
                    ExactRational::from_rug(Rational::from((1, 100))),
                    vec![(symbol(&script, "x") as u32, 1)],
                ),
                (
                    ExactRational::from_rug(-Rational::from((1, 100)) / &scale),
                    vec![(symbol(&script, "y") as u32, 1)],
                ),
            ],
            &polynomial_budget(),
            &control,
        )
        .unwrap();
        for (i, x) in xs.iter().enumerate() {
            for (j, y) in ys.iter().enumerate() {
                let mut roots = vec![x.clone(), y.clone()];
                for (root, factor) in roots.iter_mut().zip([Rational::from(1), scale.clone()]) {
                    let p = root.value.polynomial();
                    let edge: Rational = factor * 3u32;
                    let (low, high) = if root.value.root_index() == 0 {
                        (-edge, Rational::new())
                    } else {
                        (Rational::new(), edge)
                    };
                    root.value = crate::engine::num::value::validate_parts(
                        &control,
                        &budget(),
                        (0..=p.degree())
                            .rev()
                            .map(|n| p.coefficient(n).clone())
                            .collect(),
                        ExactRational::from_rug(low),
                        ExactRational::from_rug(high),
                        root.value.root_index(),
                    )
                    .unwrap();
                }
                let expected = if i == j {
                    Equal
                } else if i == 0 {
                    Less
                } else {
                    Greater
                };
                if i != j {
                    assert_eq!(sign_with_refinements(&p, &roots, 0, &control), None);
                }
                assert_eq!(
                    sign_with_refinements(&p, &roots, SIGN_REFINEMENTS, &control),
                    Some(expected)
                );
                let sums = roots_after(sum, &values, &roots, &control);
                assert!(!sums.is_empty());
                assert!(sums.iter().all(|sum| sum.value.polynomial().degree() == 2));
                assert!(sums.into_iter().any(|sum| {
                    let mut point = roots.clone();
                    point.push(sum);
                    holds(
                        &script.nodes,
                        &script.roots,
                        &values,
                        &point,
                        1 << 20,
                        &control,
                    )
                }));
            }
        }
    }
}

#[test]
fn a_later_coordinate_uses_exact_elimination_of_the_earlier_root() {
    let script = originals(DEPENDENT);
    let control = CheckControl::new(&CheckLimits::default());
    let roots = pair(&script);
    let p = roots[1].value.polynomial();
    assert_eq!(p.degree(), 4);
    assert_eq!(p.coefficient(0), &ExactInteger::from(-2));
    assert_eq!(p.coefficient(4), &ExactInteger::from(1));
    assert!(holds(
        &script.nodes,
        &script.roots,
        &vec![real(0, 1); script.symbols.len()],
        &roots,
        1 << 20,
        &control
    ));
}

#[test]
fn the_original_relation_rejects_a_conjugate_of_the_first_coordinate() {
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)\
         (assert (= (* x x) 2.0))(assert (= (* y y) x))(assert (> y 0.0))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let mut roots = pair(&script);
    let equality = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    )
    .remove(0);
    roots[0] = roots_after(
        &equality,
        &vec![real(0, 1); script.symbols.len()],
        &[],
        &control,
    )
    .remove(0);
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &vec![real(0, 1); script.symbols.len()],
        &roots,
        1 << 20,
        &control
    ));
}

#[test]
fn signs_use_exact_zero_and_separate_nearby_coordinates() {
    let control = CheckControl::new(&CheckLimits::default());
    for (condition, expected) in [
        ("(= (* y y) x)", true),
        ("(> (* y y) x)", false),
        ("(< y x)", true),
        ("(<= x y)", false),
        ("(>= x y)", true),
        ("(> y x)", false),
        ("(distinct x y 1.0)", true),
        ("(distinct x x y)", false),
        ("(< (- x) (- y))", true),
        ("(= (/ (* 2.0 y y) 2.0) x)", true),
        ("(= (+ x y) (+ y x))", true),
        ("(not (=> (< y x) (> y x)))", true),
        ("(xor (> x y) (< x y))", true),
        ("(= true (ite (> x y) (<= y x) false))", true),
        ("(> (/ 1.0 y) 0.0)", false),
    ] {
        let script = originals(&format!("{DEPENDENT}(assert {condition})"));
        let roots = pair(&script);
        assert_eq!(
            holds(
                &script.nodes,
                &script.roots,
                &vec![real(0, 1); script.symbols.len()],
                &roots,
                1 << 20,
                &control
            ),
            expected,
            "{condition}"
        );
    }
}

#[test]
fn an_unresolved_interval_or_stop_refuses_instead_of_guessing_zero() {
    let script = originals(DEPENDENT);
    let roots = pair(&script);
    let control = CheckControl::new(&CheckLimits::default());
    let equalities = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let p = exact(
        &equalities
            .iter()
            .find(|equality| equality.symbol == roots[1].symbol)
            .unwrap()
            .difference,
        &control,
    )
    .unwrap();
    assert_eq!(sign_with_refinements(&p, &roots, 0, &control), None);
    assert_eq!(
        sign_with_refinements(&p, &roots, SIGN_REFINEMENTS, &control),
        Some(std::cmp::Ordering::Equal)
    );
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &vec![real(0, 1); script.symbols.len()],
        &roots,
        1 << 20,
        &control
    ));
    assert!(roots_after(
        &equalities[1],
        &vec![real(0, 1); script.symbols.len()],
        &roots[..1],
        &control
    )
    .is_empty());
}

#[test]
fn independent_coordinates_and_rationals_satisfy_each_original_assertion() {
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
        (assert (= (* x x) 2.0))(assert (= (* y y) 3.0))(assert (> x 0.0))\
        (assert (> y 0.0))(assert (< x y z))(assert (= (+ (* x x) (* y y)) 5.0))",
    );
    let roots = pair(&script);
    let mut values = vec![real(0, 1); script.symbols.len()];
    values[symbol(&script, "z")] = real(2, 1);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    values[symbol(&script, "z")] = real(1, 1);
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &[],
        &roots,
        1 << 20,
        &control
    ));
}

#[test]
fn every_coordinate_prints_the_root_that_the_guard_accepted() {
    use crate::elaboration::real_syntax::script::ArithmeticScript;
    use crate::reader::{FormReader, ReadOutcome};
    let mut script = ArithmeticScript::new("QF_NRA").unwrap();
    let mut reader = FormReader::new("script");
    reader.feed(DEPENDENT.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        script.command(form);
    }
    let (answer, model) =
        script.check_model(std::rc::Rc::new(CheckControl::new(&CheckLimits::default())));
    assert_eq!(answer, super::super::super::ScriptAnswer::Sat);
    let model = model.unwrap();
    for root in pair(&originals(DEPENDENT)) {
        let name = if root.symbol as usize == symbol(&originals(DEPENDENT), "x") {
            "x"
        } else {
            "y"
        };
        let expected =
            super::super::printed(&root.value, &CheckControl::new(&CheckLimits::default()))
                .unwrap();
        assert_eq!(model.value(name), Some(expected.as_str()));
        assert!(model
            .text()
            .contains(&format!("(define-fun |{name}| () Real {expected})")));
    }
}

#[test]
fn strict_order_separates_roots_with_identical_rational_stand_ins() {
    let script = originals(
        "(declare-fun x () Real)(declare-fun y () Real)\
        (assert (= (* x x) 2.0))\
        (assert (= (* y y) 2.00000000000000000000000000000000000000000000000001))\
        (assert (> x 0.0))(assert (> y 0.0))(assert (< x y))",
    );
    let mut roots = pair(&script);
    roots[1].stand_in = roots[0].stand_in.clone();
    assert_eq!(roots[0].stand_in, roots[1].stand_in);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(holds(
        &script.nodes,
        &script.roots,
        &vec![real(0, 1); script.symbols.len()],
        &roots,
        1 << 20,
        &control
    ));
}

#[test]
fn a_root_combination_publishes_only_after_every_original_assertion_holds() {
    let (answer, model, printing) = super::super::super::check_printed(
        &format!("(set-logic QF_NRA){DEPENDENT}(assert (> y x))(check-sat)"),
        super::super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_ne!(answer, super::super::super::ScriptAnswer::Sat);
    assert!(model.is_none());
    assert!(printing.is_none());
}

#[test]
fn coordinate_and_combination_caps_refuse_without_a_partial_point() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut body = String::new();
    for name in ["a", "b", "c", "d", "e"] {
        body.push_str(&format!(
            "(declare-fun {name} () Real)(assert (= (+ (* {name} {name} {name} {name}) (* (- 5.0) {name} {name}) 4.0) 0.0))"
        ));
    }
    let script = originals(&body);
    let equalities = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let values = vec![real(0, 1); script.symbols.len()];
    assert!(combinations(
        &equalities[..4].iter().collect::<Vec<_>>(),
        &values,
        &control
    )
    .is_none());
    let model = super::super::super::model_of(&script, values);
    assert!(super::super::super::multiple_algebraic_point(
        &script,
        &vec![RealSort::Real; script.symbols.len()],
        &model,
        &super::super::super::Limits::corpus(),
        &control,
    )
    .is_none());
}

#[test]
fn a_linear_coordinate_extends_two_roots_without_replacing_a_rational_parameter() {
    let body = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
        (declare-fun w () Real)(assert (= (* x x) 2.0))(assert (= (* y y) 3.0))\
        (assert (> x 0.0))(assert (> y 0.0))(assert (= z (+ x y)))(assert (= w 5.0))";
    let script = originals(body);
    let control = CheckControl::new(&CheckLimits::default());
    let mut roots = pair(&script);
    let equalities = super::super::linear_equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let equality = equalities
        .iter()
        .find(|equality| equality.symbol as usize == symbol(&script, "z"))
        .unwrap();
    let mut values = vec![real(0, 1); script.symbols.len()];
    values[symbol(&script, "w")] = real(5, 1);
    roots.push(
        roots_after(equality, &values, &roots, &control)
            .pop()
            .unwrap(),
    );
    assert_eq!(roots[2].value.polynomial().degree(), 4);
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &roots,
        1 << 20,
        &control
    ));
    let (answer, _, printing) = super::super::super::check_printed(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        super::super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(control),
    );
    assert_eq!(answer, super::super::super::ScriptAnswer::Sat);
    let printing = printing.unwrap();
    assert_eq!(printing.additional.len(), 2);
    assert!(printing.additional.iter().all(|(name, _)| name != "w"));
}

#[test]
fn a_root_with_only_rational_parameters_precedes_its_dependent_coordinate() {
    let body = "(declare-fun y () Real)(declare-fun x () Real)(declare-fun a () Real)\
        (assert (= (* y y) (+ x 1.0)))(assert (= (* x x) a))\
        (assert (= a 2.0))(assert (> x 0.0))(assert (> y 0.0))";
    let script = originals(body);
    let equalities = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let ordered = ordered(
        equalities.iter().collect(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(ordered[0].symbol as usize, symbol(&script, "x"));
    assert_eq!(ordered[1].symbol as usize, symbol(&script, "y"));
    let (answer, _, printing) = super::super::super::check_printed(
        &format!("(set-logic QF_NRA){body}(check-sat)"),
        super::super::super::RealSyntaxLogic::QfNra,
        std::rc::Rc::new(CheckControl::new(&CheckLimits::default())),
    );
    assert_eq!(answer, super::super::super::ScriptAnswer::Sat);
    assert_eq!(printing.unwrap().additional.len(), 1);
}

#[test]
fn a_dependency_cycle_retains_a_deterministic_proposal_order() {
    let script =
        originals("(declare-fun x () Real)(declare-fun y () Real)(assert (= (* x x) (* y y)))");
    let equalities = super::super::equalities(
        &script.nodes,
        &script.roots,
        &CheckControl::new(&CheckLimits::default()),
    );
    let ordered = ordered(
        equalities.iter().collect(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(ordered[0].symbol as usize, symbol(&script, "x"));
    assert_eq!(ordered[1].symbol as usize, symbol(&script, "y"));
}

#[test]
fn dependency_ordering_observes_interior_cancellation() {
    let script = originals(DEPENDENT);
    let control = CheckControl::new(&CheckLimits::default());
    let equalities = super::super::equalities(&script.nodes, &script.roots, &control);
    assert_eq!(
        ordered(equalities.iter().collect(), &control)
            .unwrap()
            .len(),
        2
    );
    let (control, token) = super::super::super::tests::cancel_after_polls(2);
    assert!(ordered(equalities.iter().collect(), &control).is_none());
    assert!(token.is_cancelled());
}

#[test]
fn exact_term_conversion_observes_interior_cancellation() {
    let p = Polynomial(std::collections::BTreeMap::from([
        (vec![], Rational::from(1)),
        (vec![(0, 1), (1, 1)], Rational::from(3)),
        (vec![(0, 2), (1, 1)], Rational::from(5)),
    ]));
    let control = CheckControl::new(&CheckLimits::default());
    let converted = terms(&p, &control).unwrap();
    assert_eq!(converted.len(), 3);
    assert_eq!(converted[1].1, vec![(0, 1), (1, 1)]);
    assert!(exact(&p, &control).is_some());
    for after in [2, 3, 4] {
        let (control, token) = super::super::super::tests::cancel_after_polls(after);
        assert!(terms(&p, &control).is_none());
        assert!(token.is_cancelled());
    }
}

#[test]
fn interval_power_observes_interior_cancellation() {
    let interval = Interval {
        low: Rational::from(-2),
        high: Rational::from(3),
    };
    let control = CheckControl::new(&CheckLimits::default());
    let identity = interval.power(0, &control).unwrap();
    assert_eq!(identity.low, 1);
    assert_eq!(identity.high, 1);
    let fifth = interval.power(5, &control).unwrap();
    assert!(fifth.low <= -32 && fifth.high >= 243);
    let (control, token) = super::super::super::tests::cancel_after_polls(2);
    assert!(interval.power(63, &control).is_none());
    assert!(token.is_cancelled());
    token.cancel();
    assert!(interval.power(0, &control).is_none());
}

#[test]
fn original_guard_refuses_a_cancelled_polynomial_rebuild() {
    let script = originals("(declare-const x Real)(assert (= x x))");
    let values = [real(0, 1)];
    let control = CheckControl::new(&CheckLimits::default());
    assert!(holds(
        &script.nodes,
        &script.roots,
        &values,
        &[],
        1 << 20,
        &control
    ));
    let (control, token) = super::super::super::tests::cancel_after_polls(2);
    assert!(!holds(
        &script.nodes,
        &script.roots,
        &values,
        &[],
        1 << 20,
        &control
    ));
    assert!(token.is_cancelled());
}
