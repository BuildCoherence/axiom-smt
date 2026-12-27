use super::*;
use crate::certify::real_eval::{RealEvalValue, RealSort};
use crate::query::CheckLimits;

thread_local! {
    static FORBID_BOUNDED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) fn before_bounded() {
    assert!(
        !FORBID_BOUNDED.get(),
        "secondary factor search preceded a successful width attempt"
    );
}

#[test]
fn factor_cases_leave_successful_width_searches_untouched() {
    FORBID_BOUNDED.set(true);
    let found = std::panic::catch_unwind(|| {
        published_attempt(
            "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 391))(assert (> x 1))(assert (> y 1))",
        )
    });
    FORBID_BOUNDED.set(false);
    assert!(found.unwrap().is_some());
}

fn bounded_attempt(body: &str) -> Option<RealModel> {
    let control = CheckControl::new(&CheckLimits::default());
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    let originals = super::super::tests::originals_of(
        &script,
        super::super::super::RealSyntaxLogic::QfNia,
        &control,
    );
    let found = bounded(&originals, &control)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &originals,
        &roots,
        &found,
        &Limits::corpus(),
        &control
    ));
    Some(found)
}

fn published_attempt(body: &str) -> Option<RealModel> {
    let control = CheckControl::new(&CheckLimits::default());
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    super::super::super::nonlinear_bounded::search(
        &script,
        super::super::super::RealSyntaxLogic::QfNia,
        &control,
    )
}

fn domain_batch(body: &str, alternatives: usize) -> Option<Vec<String>> {
    let control = CheckControl::new(&CheckLimits::default());
    let script = format!("(set-logic QF_NIA){body}(check-sat)");
    let originals = super::super::tests::originals_of(
        &script,
        super::super::super::RealSyntaxLogic::QfNia,
        &control,
    );
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let view = abstraction(&originals, true, &mut meter, None).unwrap();
    domain_constraints(&originals, &view, &mut meter, alternatives)
}

#[test]
fn factor_cases_find_wide_integer_models() {
    let found = bounded_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (and (>= x 0) (<= x 2) (>= y 65537) (> (* x y) 65536)))",
    )
    .unwrap();
    assert!(found
        .values
        .iter()
        .any(|value| matches!(value, RealEvalValue::Int(value) if value.significant_bits() > 16)));
}

#[test]
fn factor_cases_use_right_and_negative_factors() {
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (and (<= x (- 65537)) (>= y (- 2)) (<= y 0) (> (* x y) 65536)))",
    )
    .is_some());
}

#[test]
fn factor_cases_respect_strict_and_negated_bounds() {
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (and (not (<= x (- 2))) (not (>= x 1)) (>= y 65537) (< (* x y) (- 65536))))",
    )
    .is_some());
}

#[test]
fn factor_cases_choose_independent_values_and_preserve_guards() {
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const z Int)(declare-const u Int)(declare-const v Int)\
         (declare-const b Bool)\
         (assert (and (>= x (- 1)) (<= x 1) (>= z (- 1)) (<= z 1) (>= u 65537) (>= v 65537)\
         (> (* x u) 0) (< (* z v) 0)\
         (or (and b (> (* x u) 131073)) (and (not b) (< (* z v) (- 131073))))))",
    )
    .is_some());
}

#[test]
fn factor_cases_seed_completion_of_unbounded_products() {
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (and (>= x 0) (<= x 2) (>= y 65537) (>= z 0)\
         (> (* x y) 131073) (> (* y z) y)))",
    )
    .is_some());
}

#[test]
fn factor_cases_group_products_within_the_case_budget() {
    let body = "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
        (assert (and (>= x 0) (<= x 1) (>= y 65537) (>= z 65537)\
        (> (* x y) 0) (> (* x z) 0)))";
    assert!(domain_batch(body, 0).is_none());
    assert!(domain_batch(body, 1).is_none());
    assert_eq!(domain_batch(body, 2).unwrap().len(), 1);
    assert!(bounded_attempt(body).is_some());
}

#[test]
fn factor_cases_respect_bounds_after_product_expansion() {
    for bounds in ["(>= x 0)", "(and (>= x 0) (<= x 5))"] {
        let body = format!(
            "(declare-const x Int)(declare-const y Int)(assert {bounds})(assert (> (* x y) 0))"
        );
        assert!(bounded_attempt(&body).is_none());
    }
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (and (>= x 0) (<= x 2) (> (* x y z) 0)))",
    )
    .is_some());
}

#[test]
fn factor_cases_do_not_turn_a_refutation_into_a_model() {
    assert!(
        bounded_attempt("(declare-const x Int)(assert (and (>= x 0) (<= x 2) (< (* x x) 0)))",)
            .is_none()
    );
    assert!(bounded_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (and (>= x 2) (<= x 1) (> (* x y) 0)))",
    )
    .is_none());
}

#[test]
fn factor_cases_keep_large_integer_anchors_exact() {
    let low = rug::Integer::from(1) << 80_u32;
    let high = low.clone() + 2;
    let body = format!(
        "(declare-const x Int)(declare-const y Int)\
        (assert (and (>= x {low}) (<= x {high}) (>= y 1) (> (* x y) {low})))"
    );
    let found = published_attempt(&body).unwrap();
    assert!(found
        .values
        .iter()
        .any(|value| matches!(value, RealEvalValue::Int(value) if value.significant_bits() > 80)));
}

#[test]
fn factor_cases_publish_repaired_unbounded_products() {
    let low = rug::Integer::from(1) << 80_u32;
    let body = format!(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
        (assert (and (>= x 0) (<= x 2) (>= y {low}) (>= z 0)\
        (> (* x y) {low}) (= (* y z) (+ y y))))"
    );
    let found = published_attempt(&body).unwrap();
    let symbol = found
        .symbols
        .iter()
        .position(|symbol| symbol.name == "z")
        .unwrap();
    let value = found.symbol_values[symbol].unwrap();
    assert_eq!(found.values[value as usize], RealEvalValue::Int(2.into()));
}

#[test]
fn factor_cases_stop_without_consuming_the_parent_control() {
    let control = CheckControl::new(&CheckLimits::default());
    let script = "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
        (assert (and (>= x 0) (<= x 2) (> (* x y) 65536)))(check-sat)";
    let originals = super::super::tests::originals_of(
        script,
        super::super::super::RealSyntaxLogic::QfNia,
        &control,
    );
    assert!(bounded(&originals, &control.within_work(0)).is_none());
    assert!(control.poll().is_ok());
}

fn attempt(script: &str, integer: bool, preferred: &[(&str, i32)]) -> Option<RealModel> {
    let logic = if integer {
        super::super::super::RealSyntaxLogic::QfNia
    } else {
        super::super::super::RealSyntaxLogic::QfNra
    };
    let control = CheckControl::new(&CheckLimits::default());
    let originals = super::super::tests::originals_of(script, logic, &control);
    let values = originals
        .symbols
        .iter()
        .map(|symbol| {
            let value = preferred
                .iter()
                .find(|(name, _)| *name == symbol.name)
                .map_or(0, |(_, value)| *value);
            match symbol.result_sort {
                RealSort::Int => RealEvalValue::Int(value.into()),
                RealSort::Real => {
                    RealEvalValue::Real(RealRational::from_parts(value.into(), 1.into()))
                }
                RealSort::Boolean => RealEvalValue::Boolean(false),
                _ => unreachable!(),
            }
        })
        .collect();
    let preferred = super::super::model_of(&originals, values);
    let found = search(&originals, integer, &preferred, &control)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &originals,
        &roots,
        &found,
        &Limits::corpus(),
        &control
    ));
    Some(found)
}

#[test]
fn repair_chooses_factor_sides_jointly_and_escapes_zero() {
    // The first product must leave x free; the second must leave z free.
    let found = attempt(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (and (= (* x y) 6.0) (= (* y z) 10.0) (= x 3.0) (= z 5.0)))\
         (check-sat)",
        false,
        &[],
    );
    assert!(found.is_some());
}

#[test]
fn repair_keeps_exact_fractional_factors() {
    assert!(attempt(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
         (assert (and (= (* x y) 1.0) (= x 3.0)))(check-sat)",
        false,
        &[("x", 3)],
    )
    .is_some());
}

#[test]
fn repair_handles_nested_and_nary_products() {
    assert!(attempt(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)\
         (assert (and (= (* x y z) 30.0) (= (* (* x y) z) 30.0)\
         (= x 3.0) (= y 2.0) (= z 5.0)))(check-sat)",
        false,
        &[("x", 3), ("y", 2), ("z", 5)],
    )
    .is_some());
}

#[test]
fn repair_handles_a_nonzero_divisor_and_rejects_an_empty_region() {
    assert!(attempt(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
         (assert (and (= (/ x y) 3.0) (= x 6.0) (= y 2.0)))(check-sat)",
        false,
        &[],
    )
    .is_some());
    assert!(attempt(
        "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
         (assert (and (> (* x y) 0.0) (= x 0.0)))(check-sat)",
        false,
        &[],
    )
    .is_none());
}

#[test]
fn repair_handles_integer_products_without_publishing_a_relaxation() {
    assert!(attempt(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (and (= (* x y) 6) (= x 3) (= y 2)))(check-sat)",
        true,
        &[],
    )
    .is_some());
    assert!(attempt(
        "(set-logic QF_NIA)(declare-const x Int)(declare-const y Int)\
         (assert (and (= (* x y) 1) (= x 3)))(check-sat)",
        true,
        &[("x", 3)],
    )
    .is_none());
}

#[test]
fn repair_honors_cancellation_and_leaves_irrational_roots_to_algebraic_search() {
    assert!(attempt(
        "(set-logic QF_NRA)(declare-const x Real)(assert (= (* x x) 2.0))(check-sat)",
        false,
        &[],
    )
    .is_none());
    let control = CheckControl::new(&CheckLimits::default());
    let originals = super::super::tests::originals_of(
        "(set-logic QF_NRA)(declare-const x Real)(assert (> (* x x) 2.0))(check-sat)",
        super::super::super::RealSyntaxLogic::QfNra,
        &control,
    );
    let preferred = super::super::model_of(
        &originals,
        vec![RealEvalValue::Real(RealRational::from_parts(
            0.into(),
            1.into(),
        ))],
    );
    let (control, token) = super::super::tests::cancel_after_polls(2);
    assert!(search(&originals, false, &preferred, &control).is_none());
    assert!(token.is_cancelled());
}

#[test]
fn repair_bounds_product_arity_and_total_alternatives() {
    let factors = " x".repeat(REPAIR_ALTERNATIVES + 1);
    assert!(attempt(
        &format!(
            "(set-logic QF_NRA)(declare-const x Real)(assert (> (*{factors}) 1.0))(check-sat)"
        ),
        false,
        &[],
    )
    .is_none());
    let declarations: String = (0..REPAIR_ALTERNATIVES)
        .map(|i| format!("(declare-const x{i} Real)"))
        .collect();
    let assertions: String = (0..REPAIR_ALTERNATIVES)
        .map(|i| format!("(assert (> (* x{i} x{i}) 1.0))"))
        .collect();
    assert!(attempt(
        &format!("(set-logic QF_NRA){declarations}{assertions}(check-sat)"),
        false,
        &[],
    )
    .is_none());
}

#[test]
fn affine_model_search_publishes_an_exact_coupled_model() {
    let script = "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)\
        (assert (and (= y (+ x 1.0)) (> x 10.0) (< x 11.0)\
        (> (* x y) (/ 1208.0 10.0)) (< (* x y) (/ 1209.0 10.0))))(check-sat)";
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let (answer, model) = super::super::check(
        script,
        super::super::super::RealSyntaxLogic::QfNra,
        control.clone(),
    );
    assert_eq!(answer, super::super::ScriptAnswer::Sat);
    let model = model.expect("an exactly evaluated model");
    let originals = super::super::tests::originals_of(
        script,
        super::super::super::RealSyntaxLogic::QfNra,
        &control,
    );
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &originals,
        &roots,
        &model,
        &Limits::corpus(),
        &control
    ));
}

fn covered_attempt(body: &str) -> Option<RealModel> {
    covered_attempt_in(super::super::super::RealSyntaxLogic::QfNia, body)
}

fn covered_attempt_in(
    logic: super::super::super::RealSyntaxLogic,
    body: &str,
) -> Option<RealModel> {
    let control = CheckControl::new(&CheckLimits::default());
    let name = match logic {
        super::super::super::RealSyntaxLogic::QfNia => "QF_NIA",
        _ => "QF_NRA",
    };
    let script = format!("(set-logic {name}){body}(check-sat)");
    let originals = super::super::tests::originals_of(&script, logic, &control);
    let found = covered(&originals, &control)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    assert!(satisfies(
        &originals,
        &roots,
        &found,
        &Limits::corpus(),
        &control
    ));
    Some(found)
}

fn int_value(model: &RealModel, name: &str) -> rug::Integer {
    let index = model
        .symbols
        .iter()
        .position(|symbol| symbol.name == name)
        .expect("declared symbol");
    match &model.values[model.symbol_values[index].expect("assigned") as usize] {
        RealEvalValue::Int(value) => value.clone(),
        other => panic!("{name} is not an integer: {other:?}"),
    }
}

#[test]
fn unit_factor_recovers_fractional_coefficients_and_checks_the_original_bounds() {
    let control = CheckControl::new(&CheckLimits::default());
    for (extra, expected) in [("", true), ("(assert (> x 1))", false)] {
        let script = format!(
            "(set-logic QF_NRA)
            (declare-const x Real)(declare-const a Real)(declare-const b Real)
            (declare-const c Real)(declare-const d Real)
            (assert (= (* a x) 0.5))(assert (= (* x b) 3.25))
            (assert (= (* c x) 1))(assert (= (* x d) 0))
            {extra}(check-sat)"
        );
        let originals = super::super::tests::originals_of(
            &script,
            super::super::super::RealSyntaxLogic::QfNra,
            &control,
        );
        let roots = RealRoots {
            assertions: originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        let model = unit_cover(&originals, &roots, &control);
        assert_eq!(model.is_some(), expected);
        if let Some(model) = model {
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
fn factor_cover_finds_template_models_with_wide_linear_values() {
    // Template coefficients c and d are narrow; the multipliers and the linear slack are not, and
    // the slack needs more than sixteen bits.
    let found = covered_attempt(
        "(declare-const c Int)(declare-const d Int)(declare-const l Int)(declare-const m Int)\
         (declare-const s Int)\
         (assert (and (<= (- 2) c) (<= c 2) (<= (- 2) d) (<= d 2) (>= l 0) (>= m 0)))\
         (assert (= (+ (* c l) (* (+ d 0) m) s) 0))\
         (assert (> (* c l) 50001))(assert (< (* d m) (- 3)))(assert (< s (- 65536)))",
    )
    .expect("a model");
    assert!(int_value(&found, "s").significant_bits() > 16);
}

#[test]
fn factor_cover_widens_artificial_domains_within_declared_bounds() {
    // Neither factor is narrow; the first artificial domain holding a factor of 391 = 17 * 23
    // starts at the declared lower bound.
    let found = covered_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 391))(assert (> x 1))(assert (> y 1))",
    )
    .expect("a model");
    let (x, y) = (int_value(&found, "x"), int_value(&found, "y"));
    assert_eq!(rug::Integer::from(&x * &y), 391);
}

#[test]
fn factor_cover_linearizes_squares_and_nested_products() {
    assert!(covered_attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (* x x) 49))(assert (< x 0))\
         (assert (= (* (* 2 y) (- z 1)) 12))(assert (> z 3))",
    )
    .is_some());
}

#[test]
fn factor_cover_publishes_nothing_without_a_model_in_its_domains() {
    // 1009 is prime, so no domain holds a model; the cover never answers otherwise.
    assert!(covered_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x y) 1009))(assert (> x 1))(assert (> y 1))",
    )
    .is_none());
}

#[test]
fn factor_cover_refuses_terms_outside_degree_two_polynomials() {
    assert!(covered_attempt(
        "(declare-const x Int)(declare-const y Int)(declare-const z Int)\
         (assert (= (* x y z) 30))(assert (> x 1))(assert (> y 1))(assert (> z 1))",
    )
    .is_none());
    assert!(covered_attempt(
        "(declare-const x Int)(declare-const y Int)\
         (assert (= (* x (div y 2)) 30))(assert (> x 1))",
    )
    .is_none());
}

fn real_value(model: &RealModel, name: &str) -> rug::Rational {
    let index = model
        .symbols
        .iter()
        .position(|symbol| symbol.name == name)
        .expect("declared symbol");
    match &model.values[model.symbol_values[index].expect("assigned") as usize] {
        RealEvalValue::Real(value) => {
            rug::Rational::from((value.numerator().clone(), value.denominator().clone()))
        }
        other => panic!("{name} is not a real: {other:?}"),
    }
}

#[test]
fn factor_cover_finds_real_models_with_fractional_other_factors() {
    // The covering factor takes integer values above its strict bound; the other factor of each
    // product is then a real solved exactly by the linear relaxation.
    let found = covered_attempt_in(
        super::super::super::RealSyntaxLogic::QfNra,
        "(declare-const c Real)(declare-const l Real)(declare-const s Real)\
         (assert (> c 1))(assert (= (* c l) 1))(assert (= (+ (* c c) s) (/ 1 3)))",
    )
    .expect("a model");
    let c = real_value(&found, "c");
    let l = real_value(&found, "l");
    assert_eq!(*c.denom(), 1);
    assert!(c > 1);
    assert_ne!(*l.denom(), 1);
    assert_eq!(c * l, 1);
}

#[test]
fn factor_cover_publishes_no_real_model_outside_its_integer_domains() {
    // Only an irrational x squares to 2, and no domain value of the covering factor is one.
    assert!(covered_attempt_in(
        super::super::super::RealSyntaxLogic::QfNra,
        "(declare-const x Real)(assert (= (* x x) 2))",
    )
    .is_none());
}
