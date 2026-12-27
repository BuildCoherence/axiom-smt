use super::*;
use crate::elaboration::real_syntax::{
    int_lowering::original::Originals,
    lowering::NonlinearSource,
    nonlinear_abstraction::{self, interval_proposal},
    nonlinear_bounded,
    script::ScriptAnswer,
    RealSyntaxLogic,
};
use crate::query::CheckLimits;
use std::rc::Rc;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn capture(script: &str, logic: RealSyntaxLogic) -> Originals {
    nonlinear_bounded::read_originals(script, logic, &control())
        .unwrap_or_else(|| panic!("{script}"))
}

fn assert_original_sat(text: &str, logic: RealSyntaxLogic) {
    use crate::certify::real_eval::{evaluate_originals, RealEvaluation, RealLimits, RealRoots};
    let (answer, model) = nonlinear_abstraction::check(text, logic, Rc::new(control()));
    assert_eq!(answer, ScriptAnswer::Sat, "{text}");
    let model = model.expect("a published model");
    let source = NonlinearSource::read(text, logic, &model.symbols, &control()).unwrap();
    let roots = RealRoots {
        assertions: source.originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let result = evaluate_originals(
        &source.originals.nodes,
        &roots,
        &model,
        &RealLimits::unbounded(),
        &control(),
    );
    assert!(
        matches!(result, RealEvaluation::Decided(verdict) if verdict.first_false.is_none() && verdict.assertions.iter().all(|truth| *truth)),
        "{text}"
    );
}

fn script(integer: bool, body: &str) -> (String, RealSyntaxLogic) {
    let (logic, name, sort) = if integer {
        (RealSyntaxLogic::QfNia, "QF_NIA", "Int")
    } else {
        (RealSyntaxLogic::QfNra, "QF_NRA", "Real")
    };
    (format!("(set-logic {name})(declare-const x {sort})(declare-const y {sort})(declare-const z {sort}){body}(check-sat)"), logic)
}

#[test]
fn nonlinear_interval_refutations_cross_the_source_and_publication_boundaries() {
    for integer in [false, true] {
        for body in [
            "(assert (< (* x x) 0))",
            "(assert (> x 0))(assert (> y 0))(assert (<= (* x y) 0))",
            "(assert (>= x 2))(assert (<= x 3))(assert (>= y 4))(assert (> (* x y) 15))(assert (<= y 5))",
            "(assert (>= x 0))(assert (= (+ x y) 1))(assert (> y 2))",
            "(assert (< (+ (* x x) (* 2 x) 2) 0))",
            "(assert (> (+ (* x x) (* 2 x) 1) 0))(assert (= x (- 1)))",
            "(assert (distinct (+ (* x y z) (* y x) (- (* z y x))) (* x y)))",
            "(assert (= x 0))(assert (or (> (* x x) 0) (> y 1)))(assert (<= y 1))",
            "(assert (not (>= x 2)))(assert (not (< x 2)))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control()).unwrap_or_else(|| panic!("{body}"));
            let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()), "{body}");
            assert_eq!(nonlinear_abstraction::check(&text, logic, Rc::new(control())).0, ScriptAnswer::Unsat, "{body}");
            if integer {
                assert_eq!(nonlinear_abstraction::check_integer_refinement(&text, logic, Rc::new(control())).0, ScriptAnswer::Unsat, "{body}");
            }
        }
    }
}

#[test]
fn guarded_remainders_require_both_branches_and_the_same_modulus() {
    let body = |rhs: &str| format!("(assert (distinct (ite (= x 0) y (mod y x)) {rhs}))");
    let (text, logic) = script(
        true,
        &body("(ite (= 0 x) (+ y (* x z)) (mod (+ (* x z) (ite (= x 0) y (mod y x))) x))"),
    );
    let original = capture(&text, logic);
    let proof = interval_proposal::propose(&original, &control()).unwrap();
    let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
    assert!(source.check_interval_proof(&original, &proof, &control()));

    for rhs in [
        "(ite (= x 0) (+ y 1) (mod y x))",
        "(ite (= x 0) y (mod (+ y 1) x))",
        "(ite (= x 0) y (mod y z))",
        "(ite (= z 0) y (mod y x))",
        "(ite (= x 0) y (mod (ite (= z 0) y (mod y z)) x))",
        "(ite (= x 0) y (mod (div y 2) x))",
        "(+ y x)",
    ] {
        let (other, logic) = script(true, &body(rhs));
        let original = capture(&other, logic);
        let mut source =
            NonlinearSource::read(&other, logic, &original.symbols, &control()).unwrap();
        assert!(
            !source.check_interval_proof(&original, &proof, &control()),
            "{rhs}"
        );
        assert!(
            interval_proposal::propose(&original, &control()).is_none(),
            "{rhs}"
        );
    }
}

#[test]
fn nonlinear_interval_split_search_refutes_unbounded_product() {
    // z = x*y, x + y = 1, z = 2 has no real solution, but seed propagation
    // leaves every domain unbounded; only splitting x refutes each branch.
    let (text, logic) = script(
        false,
        "(assert (= z (* x y)))(assert (= (+ x y) 1))(assert (= z 2))",
    );
    let original = capture(&text, logic);
    let proof = interval_proposal::propose(&original, &control()).expect("split search refutes");
    let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
    assert!(source.check_interval_proof(&original, &proof, &control()));
    assert_eq!(
        nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
        ScriptAnswer::Unsat
    );
}

#[test]
fn nonlinear_interval_proofs_reject_planted_faults_and_other_sources() {
    let (text, logic) = script(false, "(assert (> x 1))(assert (<= x 1))");
    let original = capture(&text, logic);
    let proof = interval_proposal::propose(&original, &control()).unwrap();
    assert!(check(&original.nodes, &original.roots, &proof, &control()));
    let mut mutations = Vec::new();
    let mut changed = proof.clone();
    changed.last_mut().unwrap().value = Domain::Truth(Some(true));
    mutations.push(changed);
    let mut changed = proof.clone();
    changed[0].rule = Rule::Assertion(usize::MAX);
    mutations.push(changed);
    let mut changed = proof.clone();
    changed[0].node = u32::MAX;
    mutations.push(changed);
    let mut changed = proof.clone();
    changed.remove(0);
    mutations.push(changed);
    let mut changed = proof.clone();
    changed.pop();
    mutations.push(changed);
    let mut changed = proof.clone();
    changed.push(proof[0].clone());
    mutations.push(changed);
    for changed in mutations {
        assert!(!check(
            &original.nodes,
            &original.roots,
            &changed,
            &control()
        ));
    }
    let other = text.replace("(<= x 1)", "(<= x 2)");
    let mut source = NonlinearSource::read(&other, logic, &original.symbols, &control()).unwrap();
    assert!(!source.check_interval_proof(&original, &proof, &control()));
    let stopped = control().within_work(0);
    assert!(!check(&original.nodes, &original.roots, &proof, &stopped));
}

#[test]
fn nonlinear_interval_preserves_strict_endpoints_integer_rounding_and_boolean_equalities() {
    for integer in [false, true] {
        for body in [
            "(assert (= x 0))(assert (= (* x y) 0))",
            "(assert (= x (- 1)))(assert (= (+ (* x x) (* 2 x) 1) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (= (* x x) x))",
            "(assert (= (> x 0) (> y 0)))(assert (= x 1))(assert (= y 2))",
            "(assert (not (= (< x 0) (> x 0))))(assert (= x 1))",
            "(assert (> (* x y) 0))(assert (< x 0))(assert (< y 0))",
            "(assert (<= x 2))(assert (>= x 2))",
            "(assert (= (* x x y y) 0))(assert (= x 0))(assert (= y 1))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            assert!(
                interval_proposal::propose(&original, &control()).is_none(),
                "{text}"
            );
            assert_original_sat(&text, logic);
        }
    }
    let (text, logic) = script(true, "(assert (> x 0))(assert (< x 1))");
    assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_some());
    let (text, logic) = script(false, "(assert (> x 0))(assert (< x 1))");
    assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
}

fn contains(interval: &Interval, value: &Rational) -> bool {
    interval
        .low
        .as_ref()
        .is_none_or(|a| *value > a.value || (*value == a.value && !a.open))
        && interval
            .high
            .as_ref()
            .is_none_or(|a| *value < a.value || (*value == a.value && !a.open))
}

#[test]
fn nonlinear_interval_arithmetic_encloses_exact_rational_values() {
    let mut ends = vec![None];
    for value in -2..=2 {
        for open in [false, true] {
            ends.push(Some(Bound {
                value: Rational::from(value),
                open,
            }));
        }
    }
    let intervals = ends
        .iter()
        .flat_map(|low| {
            ends.iter().map(move |high| Interval {
                low: low.clone(),
                high: high.clone(),
            })
        })
        .filter(|v| !v.empty())
        .collect::<Vec<_>>();
    let samples = (-8..=8).map(|v| Rational::from((v, 2))).collect::<Vec<_>>();
    for a in &intervals {
        for x in samples.iter().filter(|v| contains(a, v)) {
            for exponent in 0..=5 {
                assert!(
                    contains(&a.power(exponent).unwrap(), &x.clone().pow(exponent)),
                    "{a:?} {x} ^ {exponent}"
                );
            }
            if let Some(inverse) = a.reciprocal() {
                assert_ne!(*x, 0);
                assert!(contains(&inverse, &(Rational::from(1) / x)));
            }
            for b in &intervals {
                let product = a.mul(b);
                let sum = a.add(b);
                for y in samples.iter().filter(|v| contains(b, v)) {
                    assert!(
                        contains(&product, &Rational::from(x * y)),
                        "{a:?} * {b:?}: {x} * {y} in {product:?}"
                    );
                    assert!(contains(&sum, &Rational::from(x + y)));
                }
            }
        }
    }
}

#[test]
fn nonlinear_interval_univariate_sign_checks_even_multiplicities_and_cancellation() {
    for integer in [false, true] {
        for body in [
            "(assert (< (+ (* x x x x) (* (- 2) x x) 1) 0))",
            "(assert (= (+ (* x x x x) 1) 0))",
            "(assert (> (- (* x x x x) (* x x x x x x) (* x x) 1) 0))",
            "(assert (<= (+ (* x x x x x x) (* (- 2) x x x) 2) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("{text}"));
            assert!(check(&original.nodes, &original.roots, &proof, &control()));
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat,
                "{text}"
            );
            let mut corrupt = proof.clone();
            if let Some(step) = corrupt
                .iter_mut()
                .find(|step| step.rule == Rule::Univariate)
            {
                step.rule = Rule::Polynomial;
                assert!(!check(
                    &original.nodes,
                    &original.roots,
                    &corrupt,
                    &control()
                ));
            }
        }
        for body in [
            "(assert (= (+ (* x x x x) (* (- 2) x x) 1) 0))(assert (= x 1))",
            "(assert (= (* x x x) 1))(assert (= x 1))",
            "(assert (= (+ (* x x x x) (* (- 2) x x) 1) 0))(assert (= x (- 1)))",
        ] {
            let (text, logic) = script(integer, body);
            assert!(
                interval_proposal::propose(&capture(&text, logic), &control()).is_none(),
                "{text}"
            );
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_univariate_sign_uses_checked_finite_bounds() {
    for integer in [false, true] {
        for body in [
            "(assert (>= x 0))(assert (<= x 1))(assert (<= (+ (* 1000 x x x) (* (- 2000) x x) (* 1000 x) 1) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (>= (- (+ (* 1000 x x x) (* (- 2000) x x) (* 1000 x) 1)) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (= (+ (* 1000 x x x) (* (- 2000) x x) (* 1000 x) 1) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (not (distinct (+ (* 1000 x x x) (* (- 2000) x x) (* 1000 x) 1) 0)))",
            "(assert (>= x 0))(assert (<= x 1))(assert (<= (+ (* x x x) (- x) 1) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (>= (- (+ (* x x x) (- x) 1)) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (<= (* (+ (* x x x) (- x) 1) (+ (* x x x) (- x) 1)) 0))",
            "(assert (> x 0))(assert (<= (* 2 x) 1))(assert (>= (- (* x x x) x) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("bounded univariate sign: {text}"));
            let mut source =
                NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()));
            assert!(!source.check_interval_proof(&original, &proof, &control().within_work(0)));
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat,
                "{text}"
            );
            let mut changed = proof.clone();
            changed.last_mut().unwrap().value = Domain::Truth(None);
            assert!(!check(&original.nodes, &original.roots, &changed, &control()));
        }
    }
    let (text, logic) = script(
        false,
        "(assert (>= x 0))(assert (<= x 1))(assert (<= (+ (* x x x) (- x) 1) 0))",
    );
    let original = capture(&text, logic);
    let proof = interval_proposal::propose(&original, &control()).unwrap();
    let changed = text.replace("(>= x 0)", "(>= x (- 2))");
    let original = capture(&changed, logic);
    let mut source = NonlinearSource::read(&changed, logic, &original.symbols, &control()).unwrap();
    assert!(!source.check_interval_proof(&original, &proof, &control()));
    assert_original_sat(&changed, logic);
}

#[test]
fn nonlinear_interval_univariate_sign_keeps_closed_boundary_and_repeated_roots() {
    for integer in [false, true] {
        for body in [
            "(assert (>= x 0))(assert (<= x 1))(assert (>= (- (* x x x) x) 0))",
            "(assert (>= x 0))(assert (<= (* 2 x) 1))(assert (>= (- (* x x x) x) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (>= (+ (* x x x) (* (- 3) x x) (* 3 x) (- 1)) 0))",
            "(assert (>= x 0))(assert (<= x 1))(assert (<= (* x x (- x 1) (- x 1)) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            assert!(interval_proposal::propose(&original, &control()).is_none(), "{text}");
            assert_original_sat(&text, logic);
        }
    }
    for body in [
        "(assert (> x 0))(assert (< x 1))(assert (<= (* (- (* 2 x) 1) (- (* 2 x) 1) (+ x 1) (+ x 1)) 0))",
        "(assert (>= x 0))(assert (<= x 1))(assert (< (- (* x x x) x) 0))",
    ] {
        let (text, logic) = script(false, body);
        let original = capture(&text, logic);
        assert!(interval_proposal::propose(&original, &control()).is_none());
        assert_original_sat(&text, logic);
    }
}

#[test]
fn nonlinear_interval_equality_elimination_is_checked_and_requires_a_true_equation() {
    for integer in [false, true] {
        let (text, logic) = script(
            integer,
            "(assert (= z (+ (* x y) x)))(assert (< (- z (* x y)) x))",
        );
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control()).unwrap();
        assert!(check(&original.nodes, &original.roots, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
        let mut corrupt = proof.clone();
        let step = corrupt
            .iter_mut()
            .find(|step| matches!(step.rule, Rule::Substitute { .. }))
            .unwrap();
        let Rule::Substitute { variable, .. } = step.rule else {
            unreachable!()
        };
        step.rule = Rule::Substitute {
            equation: u32::MAX,
            variable,
        };
        assert!(!check(
            &original.nodes,
            &original.roots,
            &corrupt,
            &control()
        ));
        let mut corrupt = proof.clone();
        let step = corrupt
            .iter_mut()
            .find(|step| matches!(step.value, Domain::Polynomial(_)))
            .unwrap();
        step.value = Domain::Polynomial(
            Polynomial::from_terms(&[], &POLYNOMIAL_BUDGET, &control()).unwrap(),
        );
        assert!(!check(
            &original.nodes,
            &original.roots,
            &corrupt,
            &control()
        ));
        for body in [
            "(assert (= z (+ (* x y) x)))(assert (= (- z (* x y)) x))",
            "(assert (or (= z (+ (* x y) x)) true))(assert (< (- z (* x y)) x))",
            "(assert (= (+ x y) z))(assert (> z 0))",
        ] {
            let (text, logic) = script(integer, body);
            assert!(
                interval_proposal::propose(&capture(&text, logic), &control()).is_none(),
                "{text}"
            );
        }
    }
}

#[test]
fn nonlinear_interval_nonlinear_equalities_reduce_checked_polynomials() {
    for integer in [false, true] {
        let mut equations = vec![
            "(= (* x x) 4)",
            "(= 8 (* 2 x x))",
            "(= (- 12) (* (- 3) x x))",
        ];
        if !integer {
            equations.push("(= (* (/ 1 2) x x) 2)");
        }
        for equation in equations {
            for polynomial in [
                "(+ (* x x x x x x) (* (- 4) x x x x) (* y y))",
                "(+ (* x x x) (* (- 4) x) (* y y))",
            ] {
                let body =
                    format!("(assert {equation})(assert (> y 0))(assert (<= {polynomial} 0))");
                let (text, logic) = script(integer, &body);
                let original = capture(&text, logic);
                let proof = interval_proposal::propose(&original, &control())
                    .unwrap_or_else(|| panic!("nonlinear equality reduction: {text}"));
                let mut source =
                    NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
                assert!(source.check_interval_proof(&original, &proof, &control()));
                assert_eq!(
                    nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                    ScriptAnswer::Unsat
                );
                let position = proof
                    .iter()
                    .position(|step| matches!(step.rule, Rule::Substitute { .. }))
                    .expect("a checked polynomial reduction");
                let mut forged = proof.clone();
                let Domain::Polynomial(value) = &forged[position].value else {
                    unreachable!()
                };
                forged[position].value = Domain::Polynomial(value.negate());
                assert!(!source.check_interval_proof(&original, &forged, &control()));
                let mut forged = proof.clone();
                let Rule::Substitute { variable, .. } = forged[position].rule else {
                    unreachable!()
                };
                forged[position].rule = Rule::Substitute {
                    equation: u32::MAX,
                    variable,
                };
                assert!(!source.check_interval_proof(&original, &forged, &control()));
                let parent = control();
                assert!(!source.check_interval_proof(&original, &proof, &parent.within_work(0)));
                assert!(parent.poll().is_ok());
                let changed = text.replace(equation, "(= (* x x) 1)");
                let changed_original = capture(&changed, logic);
                let mut changed_source =
                    NonlinearSource::read(&changed, logic, &changed_original.symbols, &control())
                        .unwrap();
                assert!(!changed_source.check_interval_proof(
                    &changed_original,
                    &proof,
                    &control()
                ));
                assert_original_sat(&changed, logic);
            }
        }
        let (text, logic) = script(
            integer,
            "(assert (= (+ (* x x) x) 2))(assert (> y 0))\
             (assert (<= (+ (* x x x x) (* 2 x x x) (- (* x x)) (* (- 2) x) (* y y)) 0))",
        );
        let original = capture(&text, logic);
        let proof =
            interval_proposal::propose(&original, &control()).expect("a non-monomial divisor");
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        let (text, logic) = script(
            integer,
            "(assert (= (* x x) 4))(assert (>= x (- 2)))(assert (<= x 2))(assert (> y 0))\
             (assert (<= (+ (* x x x x) x (* y y)) 0))",
        );
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control())
            .expect("an odd residual in a checked interval");
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
    }
}

#[test]
fn nonlinear_interval_nonlinear_equalities_keep_false_and_unproven_models() {
    for integer in [false, true] {
        for (equation, target) in [
            ("(= (* x x) 4)", ">="),
            ("(not (= (* x x) 4))", "<="),
            ("(or true (= (* x x) 4))", "<="),
        ] {
            let body = format!(
                "(assert {equation})(assert (> y 0))\
                (assert ({target} (+ (* x x x x x x) (* (- 4) x x x x) (* y y)) 0))"
            );
            let (text, logic) = script(integer, &body);
            assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
            assert_original_sat(&text, logic);
        }
        for sign in [">", "<"] {
            let body = format!("(assert (= (* x x) 4))(assert ({sign} x 0))");
            let (text, logic) = script(integer, &body);
            assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
            assert_original_sat(&text, logic);
        }
        for polynomial in ["(+ (* x x x) (* y y))", "(+ x (* y y))"] {
            let body =
                format!("(assert (= (* x x) 4))(assert (> y 0))(assert (<= {polynomial} 0))");
            let (text, logic) = script(integer, &body);
            assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
            // x=-2,y=1 satisfies both; the odd residual must retain the negative root.
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_modular_refutations_preserve_integer_and_real_models() {
    for constant in [58, 644, 833, 932, 959] {
        let body = format!("(assert (= (+ (* x x x) (* y y y) (* z z z)) {constant}))");
        let (text, logic) = script(true, &body);
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control()).unwrap();
        assert!(proof.iter().any(|step| step.rule == Rule::Modular(9)));
        assert!(check(&original.nodes, &original.roots, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check_integer_refinement(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
        let mut corrupt = proof.clone();
        corrupt
            .iter_mut()
            .find(|step| step.rule == Rule::Modular(9))
            .unwrap()
            .rule = Rule::Modular(3);
        assert!(!check(
            &original.nodes,
            &original.roots,
            &corrupt,
            &control()
        ));
        let (text, logic) = script(false, &body);
        assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
    }
    for constant in [-3, -2, -1, 0, 1, 2, 3] {
        let constant = if constant < 0 {
            format!("(- {})", -constant)
        } else {
            constant.to_string()
        };
        let (text, logic) = script(
            true,
            &format!("(assert (= (+ (* x x x) (* y y y) (* z z z)) {constant}))"),
        );
        assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
    }
}

#[test]
fn nonlinear_interval_keeps_zero_division_and_integer_quotients_out_of_polynomials() {
    for (integer, body) in [
        (false, "(assert (= x 0))(assert (> (/ x x) 0))"),
        (false, "(assert (= x 0))(assert (distinct (/ (* x x) x) x))"),
        (true, "(assert (= x (- 1)))(assert (= (div x 2) (- 1)))"),
        (true, "(assert (= x (- 1)))(assert (= (mod x (- 2)) 1))"),
        (true, "(assert (= x 0))(assert (> (div y x) 0))"),
    ] {
        let (text, logic) = script(integer, body);
        assert!(
            interval_proposal::propose(&capture(&text, logic), &control()).is_none(),
            "{text}"
        );
    }
}

#[test]
fn nonlinear_interval_ignores_detached_nodes_when_replaying_a_bound_source() {
    use crate::certify::real_eval::RealRational;
    let (text, logic) = script(false, "(assert (= x (/ 1 2)))");
    let mut original = capture(&text, logic);
    let variable = original
        .nodes
        .iter()
        .find(|node| matches!(node.kind, K::Variable(_)))
        .unwrap()
        .clone();
    let detached = original.nodes.len() as u32;
    let mut forged = variable;
    forged.sort = RealSort::Int;
    original.nodes.push(forged);
    original.nodes.push(RealNode {
        kind: K::IntNumeral,
        sort: RealSort::Int,
        args: Box::new([]),
        constant: Some(RealRational::from_parts(1.into(), 2.into())),
    });
    let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
    assert!(source.matches(&original, &control()).is_ok());
    assert!(interval_proposal::propose(&original, &control()).is_none());
    for node in [detached, detached + 1] {
        let forged = vec![Step {
            node,
            rule: Rule::Forward,
            value: Domain::Empty,
            split: None,
        }];
        assert!(!source.check_interval_proof(&original, &forged, &control()));
    }
    let active = control();
    let state = State::new(&original.nodes, &original.roots, &active).unwrap();
    assert!(state.target(detached as usize).is_none());
    assert!(state.polynomials[detached as usize].is_none());
}

#[test]
fn nonlinear_interval_alias_domains_preserve_cross_assertion_truth_and_stop_inner_work() {
    let (text, logic) = script(false, "(assert (> x 2))(assert (< x 1))");
    let original = capture(&text, logic);
    let proof = interval_proposal::propose(&original, &control()).unwrap();
    assert!(check(&original.nodes, &original.roots, &proof, &control()));
    let (text, logic) = script(
        true,
        "(assert (= x 2))(assert (= y 3))(assert (= z (+ x y x y x y x y)))",
    );
    let original = capture(&text, logic);
    let active = control();
    let mut state = State::new(&original.nodes, &original.roots, &active).unwrap();
    let sum = original
        .nodes
        .iter()
        .position(|node| node.kind == K::Add)
        .unwrap();
    let limited = active.within_work(2);
    state.control = &limited;
    assert!(state.propose(sum as u32, Rule::Backward(0)).is_none());
    assert!(limited.work_exhausted());
    assert!(active.poll().is_ok());
}

#[test]
fn nonlinear_interval_every_proof_rule_rejects_a_corrupted_claim_after_source_binding() {
    let cases = [
        (false, "(assert (> x 1))(assert (< x 1))"),
        (
            false,
            "(assert (distinct (+ (* x y z) (* y x) (- (* z y x))) (* x y)))",
        ),
        (
            false,
            "(assert (<= (+ (* x y) z) (+ (* y x) 1)))(assert (> z 2))",
        ),
        (
            false,
            "(assert (> (* z z) 0))(assert (<= (+ (* x y) z) (* x y)))(assert (>= (+ (* x y) z) (* x y)))",
        ),
        (false, "(assert (< (+ (* x x x x) (* (- 2) x x) 1) 0))"),
        (false, positive_sum_body()),
        (true, "(assert (= (+ (* x x x) (* y y y) (* z z z)) 58))"),
        (
            false,
            "(assert (= z (+ (* x y) x)))(assert (< (- z (* x y)) x))",
        ),
    ];
    let mut covered = std::collections::BTreeSet::new();
    for (integer, body) in cases {
        let (text, logic) = script(integer, body);
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control()).unwrap();
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        for (position, step) in proof.iter().enumerate() {
            let label = match step.rule {
                Rule::Assertion(_) => "assertion",
                Rule::Forward => "forward",
                Rule::Backward(_) => "backward",
                Rule::Polynomial => "polynomial",
                Rule::PolynomialBound(_) => "polynomial-bound",
                Rule::Univariate => "univariate",
                Rule::Modular(_) => "modular",
                Rule::Substitute { .. } => "substitute",
                Rule::PositiveSum { .. } => "positive-sum",
                Rule::PolynomialInequality { .. } => "polynomial-inequality",
            };
            if !covered.insert(label) {
                continue;
            }
            let mut corrupt = proof.clone();
            corrupt[position].value = match &step.value {
                Domain::Truth(Some(value)) => Domain::Truth(Some(!value)),
                Domain::Number(interval) => {
                    let mut interval = interval.clone();
                    if let Some(low) = &mut interval.low {
                        low.value += 1;
                    } else {
                        interval.low = Some(Bound {
                            value: Rational::new(),
                            open: false,
                        });
                    }
                    Domain::Number(interval)
                }
                Domain::Polynomial(p) => {
                    let one = Polynomial::from_terms(
                        &[(ExactRational::from_integer(ExactInteger::from(1)), vec![])],
                        &POLYNOMIAL_BUDGET,
                        &control(),
                    )
                    .unwrap();
                    Domain::Polynomial(p.add(&one, &POLYNOMIAL_BUDGET, &control()).unwrap())
                }
                _ => Domain::Truth(None),
            };
            assert!(
                !source.check_interval_proof(&original, &corrupt, &control()),
                "{label}"
            );
        }
    }
    assert_eq!(
        covered,
        std::collections::BTreeSet::from([
            "assertion",
            "forward",
            "backward",
            "polynomial",
            "polynomial-bound",
            "univariate",
            "modular",
            "substitute",
            "positive-sum"
        ])
    );
}

#[test]
fn nonlinear_interval_multivariate_squares_replay_and_reject_corrupted_bounds() {
    for integer in [false, true] {
        for body in [
            "(assert (< (+ (* x x) (* 2 x y) (* y y)) 0))",
            "(assert (> (+ (- (* x x)) (* 2 x y) (- (* y y))) 0))",
            "(assert (< (+ (* 2 x x) (* 4 x y) (* 3 y y) (* 2 y z) (* z z) 1) 0))",
            "(assert (< (+ (* x x) (* 2 x y) (* y y) (* 2 x) (* 2 y) 1) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("{body}"));
            let mut source =
                NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()));
            let mut corrupt = proof.clone();
            let step = corrupt
                .iter_mut()
                .find(|step| step.rule == Rule::Polynomial)
                .unwrap();
            step.value = Domain::Empty;
            assert!(!source.check_interval_proof(&original, &corrupt, &control()));
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat
            );
        }
        let (text, logic) = script(
            integer,
            "(assert (= x 1))(assert (= y (- 1)))(assert (< (+ (* x x) (* 3 x y) (* y y)) 0))",
        );
        assert_original_sat(&text, logic);
    }
}

#[test]
fn nonlinear_interval_higher_squares_replay_and_reject_corrupted_claims() {
    for integer in [false, true] {
        for body in [
            "(assert (< (+ (* x x x x) (* (- 2) x x y y) (* y y y y)) 0))",
            "(assert (> (- (+ (* x x y y) (* (- 2) x x y) (* x x))) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("{body}"));
            let mut source =
                NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()));
            let mut corrupt = proof.clone();
            let step = corrupt
                .iter_mut()
                .find(|step| {
                    step.rule == Rule::Polynomial && matches!(step.value, Domain::Number(_))
                })
                .unwrap();
            step.value = Domain::Empty;
            assert!(!source.check_interval_proof(&original, &corrupt, &control()));
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat
            );
        }
        for body in [
            "(assert (= x 1))(assert (= y 1))(assert (< (+ (* x x x x) (* (- 2) x x y y) (* y y y y) (- 1)) 0))",
            "(assert (= x 1))(assert (= y 2))(assert (< (- (* x x x x) (* y y y y)) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            assert!(interval_proposal::propose(&original, &control()).is_none());
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_atan_sextic_squares_are_bound_to_the_original_source() {
    let text = concat!(
        "(set-logic QF_NRA)(declare-fun x1 () Real)(declare-fun x3 () Real)(declare-fun x2 () Real)",
        "(assert (let ((x4 (* x1 2))) (and (and (and (and (and (not (<= x3 x1)) (not (<= 1 x3))) (not (<= x1 (- 1)))) (not (>= 0 x2))) ",
        "(not (>= (+ (* x3 (+ (* x1 (- 4)) (* x3 (+ (* x1 (* x1 3)) 1)))) (+ 3 (* x1 x1))) ",
        "(* x2 (+ (+ (* x3 (+ (* x3 x4) (+ (* x4 x1) (- 2)))) (* (- 2) x1)) ",
        "(* (+ (* (+ (* (* (* (- 1) x1) x1) x3) x4) x3) (- 1)) x2)))))) (not (>= x3 0))))) (check-sat)"
    );
    let logic = RealSyntaxLogic::QfNra;
    let original = capture(text, logic);
    let proof = interval_proposal::propose(&original, &control()).unwrap();
    let mut source = NonlinearSource::read(text, logic, &original.symbols, &control()).unwrap();
    assert!(source.check_interval_proof(&original, &proof, &control()));
    let mut corrupt = proof.clone();
    let step = corrupt
        .iter_mut()
        .find(|step| step.rule == Rule::Polynomial && matches!(step.value, Domain::Number(_)))
        .unwrap();
    step.value = Domain::Empty;
    assert!(!source.check_interval_proof(&original, &corrupt, &control()));
    let changed = text.replacen("(+ 3 (* x1 x1))", "(+ 2 (* x1 x1))", 1);
    let mut other = NonlinearSource::read(&changed, logic, &original.symbols, &control()).unwrap();
    assert!(!other.check_interval_proof(&original, &proof, &control()));
    assert_eq!(
        nonlinear_abstraction::check(text, logic, Rc::new(control())).0,
        ScriptAnswer::Unsat
    );
}

#[test]
fn nonlinear_interval_higher_square_completion_observes_its_work_slice() {
    let (text, logic) = script(
        false,
        "(assert (< (+ (* x x x x) (* (- 2) x x y y) (* y y y y)) 0))",
    );
    let original = capture(&text, logic);
    let parent = control();
    let limited = parent.within_work(8);
    let mut state = State::new(&original.nodes, &original.roots, &parent).unwrap();
    let comparison = original
        .nodes
        .iter()
        .position(|node| node.kind == K::LessThan)
        .unwrap();
    let polynomial = state.polynomials[comparison].as_ref().unwrap().clone();
    state.control = &limited;
    assert!(state.higher_square_interval(&polynomial).is_none());
    assert!(limited.work_exhausted());
    assert!(parent.poll().is_ok());
    state.control = &parent;
    assert!(state
        .higher_square_interval(&polynomial)
        .unwrap()
        .nonnegative());
}

// (z + 1) * ((z + 2)xy - x) = z^2xy + 3zxy + 2xy - zx - x, with t = xy and
// P = (z + 1)xy - x, so the target is (z + 1) * (P + t).
fn positive_sum_body() -> &'static str {
    "(assert (> (* x y) 0))\
     (assert (> (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))\
     (assert (>= z 2))\
     (assert (<= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))"
}

fn numeric_positive_sum_body(factor: &str) -> String {
    format!(
        "(assert (let ((t (* x (- x (* 2 y)))) (v (- (* z z))) (u (- 1 y)))\
         (and (>= y 0) (<= t (+ 1 (- (* y y)) v)) (<= t v) {factor})))"
    )
}

#[test]
fn nonlinear_interval_positive_sum_numeric_bounds_replay_and_reject_forgery() {
    for integer in [false, true] {
        let body = numeric_positive_sum_body("(not (<= t (+ v (* u y))))");
        let (text, logic) = script(integer, &body);
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control())
            .unwrap_or_else(|| panic!("numeric signed-sum bridge: {text}"));
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
        let position = proof
            .iter()
            .position(|step| {
                matches!(step.rule, Rule::PositiveSum { .. })
                    && original.nodes[step.node as usize].sort != RealSort::Boolean
            })
            .expect("a checked numeric signed-sum inference");
        let mut forged = proof.clone();
        forged[position].value = Domain::Number(Interval::point(Rational::from(42)));
        assert!(!source.check_interval_proof(&original, &forged, &control()));
        let stopped = control();
        assert!(!source.check_interval_proof(&original, &proof, &stopped.within_work(0)));
        assert!(stopped.poll().is_ok());
        let weak_body = numeric_positive_sum_body("(not (< t (+ v (* u y))))");
        let (weak_text, _) = script(integer, &weak_body);
        let weak_original = capture(&weak_text, logic);
        let mut weak_source =
            NonlinearSource::read(&weak_text, logic, &weak_original.symbols, &control()).unwrap();
        assert!(!weak_source.check_interval_proof(&weak_original, &proof, &control()));
    }
}

#[test]
fn nonlinear_interval_positive_sum_numeric_bounds_keep_weak_and_unproven_models() {
    for integer in [false, true] {
        for factor in [
            "(not (< t (+ v (* u y))))",
            "(or true (not (<= t (+ v (* u y)))))",
        ] {
            let (text, logic) = script(integer, &numeric_positive_sum_body(factor));
            let original = capture(&text, logic);
            assert!(
                interval_proposal::propose(&original, &control()).is_none(),
                "{text}"
            );
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_dual_comparisons_preserve_strictness_and_zero_models() {
    for integer in [false, true] {
        for (kind, negative, truth, strict) in [
            (">", false, true, true),
            (">=", false, true, false),
            ("<", true, true, true),
            ("<=", true, true, false),
            (">", true, false, false),
            (">=", true, false, true),
            ("<", false, false, false),
            ("<=", false, false, true),
        ] {
            let polynomial = if negative {
                "(- (* x x x))"
            } else {
                "(* x x x)"
            };
            let comparison = format!("({kind} {polynomial} 0)");
            let factor = if truth {
                comparison
            } else {
                format!("(not {comparison})")
            };
            let target = if strict { ">=" } else { ">" };
            let body =
                format!("(assert {factor})(assert ({target} (* (- (+ (* y y) 1)) (* x x x)) 0))");
            let (text, logic) = script(integer, &body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("checked dual factor: {text}"));
            let mut source =
                NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()));
            assert!(!source.check_interval_proof(&original, &proof, &control().within_work(0)));
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat,
                "{text}"
            );
            let mut changed = proof.clone();
            changed.last_mut().unwrap().value = Domain::Truth(None);
            assert!(!check(
                &original.nodes,
                &original.roots,
                &changed,
                &control()
            ));
            let body = format!("(assert {factor})(assert (>= (* (- (* y y)) (* x x x)) 0))");
            let (text, logic) = script(integer, &body);
            assert!(interval_proposal::propose(&capture(&text, logic), &control()).is_none());
            assert_original_sat(&text, logic);
            if !strict {
                let body = format!(
                    "(assert {factor})(assert (= (* x x) 0))(assert (= y 1))\
                     (assert (>= (* (- (+ (* y y) 1)) (* x x x)) 0))"
                );
                let (text, logic) = script(integer, &body);
                let original = capture(&text, logic);
                assert!(interval_proposal::propose(&original, &control()).is_none());
                let mut source =
                    NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
                assert!(!source.check_interval_proof(&original, &proof, &control()));
                assert_original_sat(&text, logic);
            }
        }
    }
}

#[test]
fn nonlinear_interval_dual_comparisons_reach_nonlinear_targets_before_the_attempt_limit() {
    for integer in [false, true] {
        let (text, logic) = script(
            integer,
            "(assert (not (<= z 0)))(assert (not (>= z 5)))\
             (assert (not (<= z 1)))(assert (not (>= z 4)))\
             (assert (not (<= z (- 1))))\
             (assert (not (<= (* (- (+ (* y y) 1)) (* x x x)) 0)))\
             (assert (not (<= (* x x x) 0)))",
        );
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control())
            .unwrap_or_else(|| panic!("nonlinear target after affine comparisons: {text}"));
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat,
            "{text}"
        );
    }
}

#[test]
fn nonlinear_interval_positive_sum_replays_checked_positive_identities() {
    for integer in [false, true] {
        for body in [
            positive_sum_body(),
            "(assert (> (* x y) 0))(assert (> (+ (* 2 z (* x y)) (* 2 (* x y)) (* (- 1) x)) 0))(assert (>= z 2))(assert (<= (+ (* 2 (* z z) x y) (* 5 (* z x y)) (* 3 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            let proof = interval_proposal::propose(&original, &control())
                .unwrap_or_else(|| panic!("{body}"));
            let step = proof
                .iter()
                .find(|step| matches!(step.rule, Rule::PositiveSum { .. }) && step.value == Domain::Empty)
                .unwrap_or_else(|| panic!("the refutation uses the positive-sum rule: {body}"));
            assert_eq!(step.value, Domain::Empty);
            assert!(check(&original.nodes, &original.roots, &proof, &control()), "{body}");
            let mut source =
                NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &control()), "{body}");
            assert_eq!(
                nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat,
                "{body}"
            );
            if integer {
                assert_eq!(
                    nonlinear_abstraction::check_integer_refinement(&text, logic, Rc::new(control())).0,
                    ScriptAnswer::Unsat,
                    "{body}"
                );
            }
        }
    }
}

#[test]
fn nonlinear_interval_positive_sum_keeps_inadmissible_orientations_sat() {
    for integer in [false, true] {
        for body in [
            // Both factors non-strict: the sum is only non-strict, which Q <= 0 admits.
            "(assert (>= (* x y) 0))(assert (>= (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))(assert (>= z 2))(assert (<= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))",
            // The multiplier z + 1 can be zero.
            "(assert (> (* x y) 0))(assert (> (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))(assert (>= z (- 1)))(assert (<= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))",
            // The target faces the other way: Q >= 0 holds strictly.
            "(assert (> (* x y) 0))(assert (> (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))(assert (>= z 2))(assert (>= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))",
        ] {
            let (text, logic) = script(integer, body);
            assert!(
                interval_proposal::propose(&capture(&text, logic), &control()).is_none(),
                "{text}"
            );
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_positive_sum_refuses_an_unproven_factor_and_keeps_the_model() {
    for integer in [false, true] {
        // The t > 0 factor sits behind a disjunction, so no checked truth exists for it.
        let body = "(assert (>= z 2))(assert (> (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))(assert (or (> (* x y) 0) (<= x 0)))(assert (<= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))";
        let (text, logic) = script(integer, body);
        let original = capture(&text, logic);
        assert!(
            interval_proposal::propose(&original, &control()).is_none(),
            "{text}"
        );
        let active = control();
        let mut state = State::new(&original.nodes, &original.roots, &active).unwrap();
        for (position, root) in original.roots.iter().enumerate() {
            let step = state.propose(root.node, Rule::Assertion(position)).unwrap();
            state.apply(&step).unwrap();
        }
        let target = original.roots.last().expect("the target assertion").node;
        let t_node = original
            .nodes
            .iter()
            .enumerate()
            .filter(|&(_, node)| node.sort == RealSort::Boolean && node.kind == K::GreaterThan)
            .map(|(id, _)| id as u32)
            .find(|&id| original.nodes[original.nodes[id as usize].args[0] as usize].kind == K::Mul)
            .unwrap();
        let p_node = original.roots[1].node;
        assert_eq!(state.truth(target as usize), Some(true));
        assert_eq!(state.truth(t_node as usize), None);
        assert!(
            state
                .propose(
                    target,
                    Rule::PositiveSum {
                        first: t_node,
                        second: p_node
                    }
                )
                .is_none(),
            "an unproven factor must be refused"
        );
        // The integer variant admits no model; only the real one is checked SAT.
        if !integer {
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_positive_sum_rejects_forged_references_and_identities() {
    let body = positive_sum_body();
    let (text, logic) = script(false, body);
    let original = capture(&text, logic);
    let proof =
        interval_proposal::propose(&original, &control()).unwrap_or_else(|| panic!("{body}"));
    let position = proof
        .iter()
        .position(|step| matches!(step.rule, Rule::PositiveSum { .. }))
        .expect("the refutation uses the positive-sum rule");
    let Rule::PositiveSum { first, second } = proof[position].rule else {
        unreachable!()
    };
    let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
    assert!(source.check_interval_proof(&original, &proof, &control()));

    // A forged factor reference: a different proven comparison whose sum with
    // the other factor does not divide the target, or a missing node.
    let mut corrupt = proof.clone();
    corrupt[position].rule = Rule::PositiveSum {
        first: original.roots[2].node,
        second,
    };
    assert!(!source.check_interval_proof(&original, &corrupt, &control()));
    let mut corrupt = proof.clone();
    corrupt[position].rule = Rule::PositiveSum {
        first,
        second: u32::MAX,
    };
    assert!(!source.check_interval_proof(&original, &corrupt, &control()));

    // A forged target: a comparison whose polynomial is not a multiple of the sum.
    let mut corrupt = proof.clone();
    corrupt[position].node = original.roots[1].node;
    assert!(!source.check_interval_proof(&original, &corrupt, &control()));

    // A forged identity: the target gains a term, so it no longer divides.
    let other = text.replace("(* 2 (* x y))", "(* 3 (* x y))");
    let other_original = capture(&other, logic);
    let other_proof = interval_proposal::propose(&other_original, &control());
    assert!(
        other_proof.is_none(),
        "the altered instance admits no interval proof"
    );
    let mut source = NonlinearSource::read(&other, logic, &original.symbols, &control()).unwrap();
    let forged = proof.clone();
    assert!(!source.check_interval_proof(&original, &forged, &control()));

    // A stopped control refuses the replay.
    let parent = control();
    let stopped = parent.within_work(0);
    assert!(!check(&original.nodes, &original.roots, &proof, &stopped));
    assert!(parent.poll().is_ok());
}

// Negative multiplier, strict factors: the sum is strictly positive, so the
// target is strictly negative, which contradicts a non-negative target.
#[test]
fn nonlinear_interval_positive_sum_refutes_a_negative_strict_multiplier_against_a_nonnegative_target(
) {
    for integer in [false, true] {
        let body = "(assert (> (* x y) 0))\
                   (assert (> (+ (* z (* x y)) (* x y) (* (- 1) x)) 0))\
                   (assert (< z (- 1)))\
                   (assert (>= (+ (* (* z z) x y) (* 3 (* z x y)) (* 2 (* x y)) (* z (* (- 1) x)) (* (- 1) x)) 0))";
        let (text, logic) = script(integer, body);
        let original = capture(&text, logic);
        let proof =
            interval_proposal::propose(&original, &control()).unwrap_or_else(|| panic!("{body}"));
        let step = proof
            .iter()
            .find(|step| {
                matches!(step.rule, Rule::PositiveSum { .. }) && step.value == Domain::Empty
            })
            .unwrap_or_else(|| panic!("the refutation uses the positive-sum rule: {body}"));
        assert_eq!(step.value, Domain::Empty, "{body}");
        assert!(
            check(&original.nodes, &original.roots, &proof, &control()),
            "{body}"
        );
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(
            source.check_interval_proof(&original, &proof, &control()),
            "{body}"
        );
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat,
            "{body}"
        );
        if integer {
            assert_eq!(
                nonlinear_abstraction::check_integer_refinement(&text, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat,
                "{body}"
            );
        }
    }
}

// Same receipt, different multiplier bound: the bound is weakened from z >= 2
// (strictly positive multiplier) to z >= -1 (multiplier may be zero), which
// must make the existing PositiveSum step refuse to replay.
#[test]
fn nonlinear_interval_positive_sum_receipt_does_not_replay_under_a_weaker_multiplier_bound() {
    let body = positive_sum_body();
    let (text, logic) = script(false, body);
    let original = capture(&text, logic);
    let proof =
        interval_proposal::propose(&original, &control()).unwrap_or_else(|| panic!("{body}"));
    let mut source = NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
    assert!(source.check_interval_proof(&original, &proof, &control()));

    let other_body = body.replace("(>= z 2)", "(>= z (- 1))");
    assert_ne!(other_body, body);
    let (other_text, other_logic) = script(false, &other_body);
    let other_original = capture(&other_text, other_logic);
    let mut other_source = NonlinearSource::read(
        &other_text,
        other_logic,
        &other_original.symbols,
        &control(),
    )
    .unwrap();
    assert!(
        !other_source.check_interval_proof(&other_original, &proof, &control()),
        "the receipt must not replay against a weakened multiplier bound"
    );
}

#[test]
fn nonlinear_interval_polynomial_inequality_checks_the_nonzero_remainder() {
    let body = "(assert (> x 0))(assert (> y 0))\
        (assert (>= (* x x x x) z))\
        (assert (> (* (+ (* y y y y y) (* x z) (* y z)) (+ x y))\
            (* (+ x y) (+ x y) (+ x y) (+ x y) (+ x y) (+ x y))))";
    for integer in [false, true] {
        let (text, logic) = script(integer, body);
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control()).expect("positive remainder");
        let position = proof
            .iter()
            .position(|step| matches!(step.rule, Rule::PolynomialInequality { .. }))
            .expect("symbolic inequality refutation");
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
        let Rule::PolynomialInequality {
            comparison,
            variable,
        } = proof[position].rule
        else {
            unreachable!()
        };
        for rule in [
            Rule::PolynomialInequality {
                comparison: u32::MAX,
                variable,
            },
            Rule::PolynomialInequality {
                comparison,
                variable: u32::MAX,
            },
        ] {
            let mut forged = proof.clone();
            forged[position].rule = rule;
            assert!(!source.check_interval_proof(&original, &forged, &control()));
        }
        let mut forged = proof.clone();
        forged[position].value = Domain::Truth(Some(true));
        assert!(!source.check_interval_proof(&original, &forged, &control()));
        let other = text.replace("(>= (* x x x x) z)", "(<= (* x x x x) z)");
        let changed = capture(&other, logic);
        assert!(!source.check_interval_proof(&changed, &proof, &control()));
        assert!(!check(
            &original.nodes,
            &original.roots,
            &proof,
            &control().within_work(0)
        ));
    }
}

#[test]
fn nonlinear_interval_polynomial_inequality_preserves_reversed_and_missing_bounds() {
    for integer in [false, true] {
        for bound in ["(assert (>= z (* x x x x)))", ""] {
            let body = format!(
                "(assert (= x 1))(assert (= y 1))(assert (= z 17)){bound}\
                (assert (> (* (+ (* y y y y y) (* x z) (* y z)) (+ x y))\
                    (* (+ x y) (+ x y) (+ x y) (+ x y) (+ x y) (+ x y))))"
            );
            let (text, logic) = script(integer, &body);
            let original = capture(&text, logic);
            assert!(interval_proposal::propose(&original, &control()).is_none());
            assert_original_sat(&text, logic);
        }
    }
}

#[test]
fn nonlinear_interval_polynomial_inequality_keeps_strict_and_zero_boundaries() {
    for integer in [false, true] {
        let (text, logic) = script(
            integer,
            "(assert (> (+ (* x x) (- z)) 0))(assert (>= (+ (* (- 2) x x) (* 2 z)) 0))",
        );
        let original = capture(&text, logic);
        let proof = interval_proposal::propose(&original, &control()).expect("negative multiplier");
        let mut source =
            NonlinearSource::read(&text, logic, &original.symbols, &control()).unwrap();
        assert!(source.check_interval_proof(&original, &proof, &control()));
        assert_eq!(
            nonlinear_abstraction::check(&text, logic, Rc::new(control())).0,
            ScriptAnswer::Unsat
        );
        for body in [
            "(assert (>= (+ (* x x) (- z)) 0))(assert (>= (+ (* (- 2) x x) (* 2 z)) 0))(assert (= x 1))(assert (= z 1))",
            "(assert (> (+ (* x x) (- z)) 0))(assert (>= (+ (* y x x) (* (- 1) y z)) 0))(assert (= x 1))(assert (= z 0))(assert (= y 0))",
        ] {
            let (text, logic) = script(integer, body);
            let original = capture(&text, logic);
            assert!(interval_proposal::propose(&original, &control()).is_none());
            assert_original_sat(&text, logic);
        }
    }
}
