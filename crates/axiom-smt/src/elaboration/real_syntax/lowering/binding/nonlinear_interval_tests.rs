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
            "substitute"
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
