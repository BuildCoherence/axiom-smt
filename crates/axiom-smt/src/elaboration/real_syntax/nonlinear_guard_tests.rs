use super::*;
use crate::certify::real_eval::RealRoots;

fn guarded(body: &str, accept: &dyn Fn(&[RealEvalValue]) -> bool) -> Option<Vec<RealEvalValue>> {
    let originals = originals(body);
    let sorts = sorts(&originals.symbols);
    let preferred = sorts
        .iter()
        .map(|sort| match sort {
            RealSort::Boolean => RealEvalValue::Boolean(false),
            _ => RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())),
        })
        .collect::<Vec<_>>();
    let control = CheckControl::new(&CheckLimits::default());
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let limits = super::super::super::Limits::corpus();
    super::super::guards::search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        256,
        &|assigned| {
            super::super::super::satisfies(
                &originals,
                &roots,
                &super::super::super::model_of(&originals, assigned.to_vec()),
                &limits,
                &control,
            ) && accept(assigned)
        },
        &control,
    )
}

#[test]
fn a_shared_linear_equation_exposes_a_quadratic_sample() {
    let body = "(declare-const g Bool)(declare-const x Real)(declare-const y Real)
        (declare-const z Real)(assert g)
        (assert (=> g (and (= z (* x x)) (= y (- (* 3.0 x) 2.0)))))
        (assert (or (< z 0.0) (and (>= y 0.0) (<= y 0.0))))";
    assert!(guarded(body, &|_| true).is_some());
    assert!(guarded(body, &|_| false).is_none());
}

#[test]
fn a_variable_coefficient_can_make_a_quadratic_root_rational() {
    let body = "(declare-const g Bool)(declare-const k Real)(declare-const x Real)
        (declare-const y Real)(assert g)(assert (>= k 2.0))(assert (<= k 3.0))
        (assert (or (not g) (and (= y 6.0) (= (* k x x) y) (> x 0.0))))";
    assert!(guarded(body, &|_| true).is_some());
    let impossible = format!("{body}(assert (< x 1.0))");
    assert!(guarded(&impossible, &|_| true).is_none());
}

#[test]
fn a_guarded_chain_can_require_the_second_rational_root() {
    let body = "(declare-const g Bool)(declare-const a Real)(declare-const b Real)
        (declare-const c Real)(declare-const d Real)(assert g)
        (assert (=> g (and (= a 4.0) (= (* b b 9.0) a)
            (= c (+ b 1.0)) (= (* d d) (* c 3.0)) (> d 0.0))))";
    let query = format!("{body}(assert (< b 0.0))");
    assert!(guarded(&query, &|_| true).is_some());
    assert!(guarded(&query, &|_| false).is_none());
    assert!(guarded(&format!("{query}(assert (> d 2.0))"), &|_| true).is_none());
}

#[test]
fn a_boolean_guard_exposes_nonlinear_completion_and_bounds() {
    let body = "(declare-const active Bool)(declare-const x Real)(declare-const y Real)\
        (assert active)(assert (or (not active) (> x 10.0)))\
        (assert (or (not active) (< x 11.0)))\
        (assert (or (not active) (= (* x y) 1.0)))";
    let found = guarded(body, &|_| true).expect("guarded inverse");
    let originals = originals(body);
    let named = |name: &str| {
        originals
            .symbols
            .iter()
            .position(|s| s.name == name)
            .unwrap()
    };
    assert_eq!(found[named("active")], RealEvalValue::Boolean(true));
    assert_eq!(
        number(&found[named("x")]).unwrap() * number(&found[named("y")]).unwrap(),
        1
    );
}

#[test]
fn an_inactive_impossible_branch_does_not_supply_bounds() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)\
        (assert (not g))(assert (or (not g) (< x 0.0)))\
        (assert (> x 4.0))(assert (< x 5.0))",
        &|_| true
    )
    .is_some());
}

#[test]
fn numeric_limits_apply_after_boolean_projection() {
    let mut body = String::from("(declare-const x Real)(assert (> x 5.0))(assert (< x 6.0))");
    for id in 0..64 {
        body.push_str(&format!("(declare-const g{id} Bool)(assert g{id})"));
    }
    assert!(guarded(&body, &|_| true).is_some());
}

#[test]
fn arithmetic_alternatives_remain_candidate_dependent() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)\
        (assert g)(assert (> x 4.0))(assert (< x 5.0))\
        (assert (or (< x 0.0) (> x 4.0)))",
        &|_| true
    )
    .is_some());
}

#[test]
fn numeric_guards_are_not_frozen_at_zero() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)(declare-const y Real)\
        (assert g)(assert (> x 4.0))(assert (< x 5.0))\
        (assert (> y 4.0))(assert (< y 5.0))\
        (assert (= (ite (> x 0.0) y (- y)) x))",
        &|_| true
    )
    .is_some());
}

#[test]
fn boolean_conditionals_expose_only_the_selected_real_branch() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)(declare-const y Real)\
        (assert g)(assert (> x 4.0))(assert (< x 5.0))\
        (assert (= y (ite g (* x x) (- 1.0))))(assert (> y 16.0))",
        &|_| true
    )
    .is_some());
}

#[test]
fn a_guarded_implication_exposes_its_consequence() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)\
        (assert g)(assert (=> g (> x 8.0)))(assert (< x 9.0))",
        &|_| true
    )
    .is_some());
}

#[test]
fn failed_numeric_contexts_advance_without_claiming_unsat() {
    let body = "(declare-const g Bool)(declare-const x Real)(assert (> x 2.0))\
        (assert (< x 3.0))(assert (or g (not g)))";
    let original = originals(body);
    let id = original.symbols.iter().position(|s| s.name == "g").unwrap();
    assert!(guarded(body, &|values| values[id] == RealEvalValue::Boolean(true)).is_some());
}

#[test]
fn guard_search_does_not_bypass_original_rejection() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(assert g)(assert (> x 2.0))(assert (< x 3.0))", &|_| false).is_none());
}

#[test]
fn a_boolean_contradiction_publishes_no_model() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)(assert g)(assert (not g))(assert (> x 2.0))",
        &|_| true
    )
    .is_none());
}

#[test]
fn distinct_boolean_values_fold_before_numeric_search() {
    assert!(guarded(
        "(declare-const p Bool)(declare-const q Bool)(declare-const x Real)\
        (assert (distinct p q))(assert (> x 4.0))(assert (< x 5.0))\
        (assert (=> (distinct p q) (> (* x x) 16.0)))",
        &|_| true
    )
    .is_some());
}

#[test]
fn excess_boolean_coordinates_refuse_without_a_model() {
    let mut body = String::from("(declare-const x Real)(assert (> x 5.0))");
    for id in 0..129 {
        body.push_str(&format!("(declare-const g{id} Bool)(assert g{id})"));
    }
    assert!(guarded(&body, &|_| true).is_none());
}

#[test]
fn affine_output_bounds_narrow_the_free_input_before_inverse_completion() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const y Real)(declare-const x Real)(declare-const z Real)\
        (assert g)(assert (= (+ y (- x) (- 10.0)) 0.0))\
        (assert (= (* x z) 1.0))(assert (> y 10.01))(assert (< y 10.02))",
        &|_| true
    )
    .is_some());
}

#[test]
fn chained_affine_substitutions_restore_original_coordinates() {
    assert!(guarded("(declare-const g Bool)(declare-const a Real)(declare-const b Real)(declare-const x Real)(declare-const z Real)\
        (assert g)(assert (= (+ a (- b) (- 3.0)) 0.0))\
        (assert (= (+ b (- x) (- 10.0)) 0.0))(assert (= (* x z) 1.0))\
        (assert (> a 13.01))(assert (< a 13.02))", &|_| true).is_some());
}

#[test]
fn affine_zero_definitions_restore_a_fully_fixed_point() {
    assert!(guarded(
        "(declare-const g Bool)(declare-const x Real)(declare-const y Real)\
        (assert g)(assert (= x 0.0))(assert (= y 0.0))(assert (= (* x y) 0.0))",
        &|_| true
    )
    .is_some());
}

#[test]
fn inactive_numeric_coordinates_do_not_enter_the_parameter_grid() {
    let body = "(declare-const g Bool)(declare-const x Real)\
        (assert (not g))(assert (or (not g) (= (* x x) (- 1.0))))";
    assert!(guarded(body, &|_| true).is_some());
    assert!(guarded(body, &|_| false).is_none());
}

#[test]
fn guarded_search_observes_cancellation_and_work_exhaustion() {
    let original =
        originals("(declare-const g Bool)(declare-const x Real)(assert g)(assert (> x 2.0))");
    let sorts = sorts(&original.symbols);
    let preferred = sorts
        .iter()
        .map(|sort| {
            if *sort == RealSort::Boolean {
                RealEvalValue::Boolean(false)
            } else {
                RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()))
            }
        })
        .collect::<Vec<_>>();
    let (control, token) = super::super::super::tests::cancel_after_polls(8);
    assert!(super::super::guards::search(
        &original.nodes,
        &original.roots,
        &sorts,
        &preferred,
        256,
        &|_| true,
        &control
    )
    .is_none());
    assert!(token.is_cancelled());
    let control = CheckControl::new(&CheckLimits::default()).within_work(0);
    assert!(super::super::guards::search(
        &original.nodes,
        &original.roots,
        &sorts,
        &preferred,
        256,
        &|_| true,
        &control
    )
    .is_none());
}

#[test]
fn asserted_arithmetic_literals_expose_conditional_equations() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(assert g)(assert (> x 10.0))(assert (< x 11.0))(assert (or (not (> x 10.0)) (= (* x y) 1.0)))", &|_|true).is_some());
}
#[test]
fn negative_arithmetic_literals_expose_the_remaining_disjunct() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(assert g)(assert (not (<= x 10.0)))(assert (< x 11.0))(assert (or (<= x 10.0) (= (* x y) 1.0)))", &|_|true).is_some());
}
#[test]
fn boolean_nary_equalities_and_xors_use_native_binary_operations() {
    assert!(guarded("(declare-const g Bool)(declare-const h Bool)(declare-const j Bool)(declare-const x Real)(assert (= g h j))(assert (xor g h j))(assert (> x 4.0))(assert (< x 5.0))", &|_|true).is_some());
}

#[test]
fn coupled_affine_rows_are_solved_before_nonlinear_completion() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert g)(assert (= (+ x y) 21.0))(assert (= (- x y) 1.0))(assert (= (* x z) 1.0))(assert (> z 0.09))(assert (< z 0.1))", &|_|true).is_some());
}
#[test]
fn dependent_affine_rows_keep_the_free_nonlinear_input() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(declare-const z Real)(assert g)(assert (= (- x y) 0.0))(assert (= (- (* 2.0 x) (* 2.0 y)) 0.0))(assert (= (* x z) 1.0))(assert (> y 10.0))(assert (< y 11.0))", &|_|true).is_some());
}
#[test]
fn inconsistent_affine_rows_propose_no_model() {
    assert!(guarded("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(assert g)(assert (= (+ x y) 1.0))(assert (= (+ x y) 2.0))", &|_|true).is_none());
}
#[test]
fn negated_conjunctions_and_disjunctions_preserve_numeric_constraints() {
    for condition in [
        "(not (and (> x 10.0) (<= y 0.0)))",
        "(not (or (<= x 10.0) (<= y 0.0)))",
    ] {
        assert!(guarded(&format!("(declare-const g Bool)(declare-const x Real)(declare-const y Real)(assert g)(assert (> x 10.0))(assert (< x 11.0))(assert {condition})(assert (= (* x y) 1.0))"), &|_|true).is_some());
    }
}
