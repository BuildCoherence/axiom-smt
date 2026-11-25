use super::tests::prepare;
use super::*;
use crate::certify::real_eval::{RealBound, RealIncomplete};
use crate::query::{CancellationToken, CheckLimits};

fn model(prepared: &pipe::Prepared, value: i64) -> crate::certify::real_eval::RealModel {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    pipe::candidate(
        &prepared.originals,
        &prepared.lowered,
        &[q(value)],
        &[],
        &mut meter,
    )
    .unwrap()
}

#[test]
fn original_model_check_rejects_false_assertion_after_a_true_root() {
    let prepared = prepare("(assert (= x x))(assert (= x 1))");
    let model = model(&prepared, 0);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        pipe::validate_candidate(&prepared.originals, &model, Limits::corpus(), &control),
        Err(Outcome::Defect(reason)) if reason == "original assertion false on SAT model"
    ));
}

#[test]
fn original_model_check_accepts_all_source_roots() {
    let prepared = prepare("(assert (= x 1))(assert (= (+ x 1) 2))");
    let model = model(&prepared, 1);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(
        pipe::validate_candidate(&prepared.originals, &model, Limits::corpus(), &control).is_ok()
    );
}

#[test]
fn original_model_check_preserves_evaluator_budget_detail() {
    let prepared = prepare("(assert (= x 1))");
    let model = model(&prepared, 1);
    let control = CheckControl::new(&CheckLimits::default());
    let mut limits = Limits::corpus();
    limits.work = 0;
    assert!(matches!(
        pipe::validate_candidate(&prepared.originals, &model, limits, &control),
        Err(Outcome::EvaluationIncomplete(
            RealIncomplete::BoundExhausted {
                bound: RealBound::UniqueNodes(0),
                ..
            }
        ))
    ));
}

#[test]
fn original_model_check_preserves_cancellation_after_model_export() {
    let prepared = prepare("(assert (= x 1))");
    let model = model(&prepared, 1);
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert_eq!(
        pipe::validate_candidate(&prepared.originals, &model, Limits::corpus(), &control),
        Err(Outcome::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn boolean_model_bridge_rejects_fractional_or_out_of_domain_proxy() {
    let control = CheckControl::new(&CheckLimits::default());
    for value in [q(2), ExactRational::parse("1/2").unwrap()] {
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        assert!(matches!(
            pipe::boolean_values(0, 1, &[value], &mut meter),
            Err(Failure::Defect(_))
        ));
    }
}

#[test]
fn boolean_model_bridge_rejects_missing_proxy_binding() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(matches!(
        pipe::boolean_values(0, 1, &[], &mut meter),
        Err(Failure::Defect(_))
    ));
}

#[test]
fn boolean_model_bridge_keeps_original_variable_order() {
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert_eq!(
        pipe::boolean_values(1, 3, &[q(9), q(1), q(0)], &mut meter).unwrap(),
        vec![true, false]
    );
}

#[test]
fn equivalence_script_includes_actual_integer_boolean_proxy_bounds() {
    let prepared = prepare("(assert b)");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let output = equivalence_script(
        "(set-logic QF_LIA)(declare-const b Bool)",
        &["b".into()],
        &prepared,
        &mut meter,
    )
    .unwrap();
    assert!(output.contains("(declare-const aux_i0 Int)"));
    assert!(output.contains("(assert (= (= aux_i0 1) |b|))"));
    assert!(output.contains("(>= (+ (* 1 aux_i0) 0) 0)"));
    assert!(output.contains("(<= (+ (* 1 aux_i0) 0) 1)"));
    assert!(output.contains("(assert (xor b aux_n0))"));
}

#[test]
fn original_expansion_memoizes_repeated_nested_macro_arguments() {
    let mut body = String::from("(define-fun f0 ((p Int)) Int p)");
    for depth in 1..=40 {
        let previous = depth - 1;
        body.push_str(&format!(
            "(define-fun f{depth} ((p Int)) Int (+ (f{previous} p) (f{previous} p)))"
        ));
    }
    body.push_str("(assert (= (f40 x) (* 1099511627776 x)))");
    let prepared = prepare(&body);
    assert!(prepared.originals.nodes.len() < 200);
    assert_eq!(prepared.lowered.input.atoms.len(), 1);
    assert_eq!(
        prepared.lowered.input.atoms[0].0.terms[0].1,
        q(1099511627776)
    );
}

#[test]
fn original_expansion_preserves_literal_bit_budget() {
    let source = "(set-logic QF_LIA)(assert (= 32 32))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4,
    };
    assert!(matches!(
        pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            super::super::model::RealSyntaxLogic::QfLia,
            &mut meter
        ),
        Err((
            Outcome::Incomplete {
                stage: "original-bits",
                bound: 4
            },
            _,
            _
        ))
    ));
}

#[test]
fn arithmetic_coefficient_sum_preserves_bit_budget() {
    let source =
        "(set-logic QF_LIA)(declare-const x Int)(assert (= (+ (* 8 x) (* 8 x)) 0))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4,
    };
    assert!(matches!(
        pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            super::super::model::RealSyntaxLogic::QfLia,
            &mut meter
        ),
        Err((
            Outcome::Incomplete {
                stage: "value-bits",
                bound: 4
            },
            _,
            _
        ))
    ));
}

#[test]
fn arithmetic_constant_product_preserves_bit_budget() {
    let source = "(set-logic QF_LIA)(declare-const x Int)(assert (= (* 8 8 x) 0))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 4,
    };
    assert!(matches!(
        pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            super::super::model::RealSyntaxLogic::QfLia,
            &mut meter
        ),
        Err((
            Outcome::Incomplete {
                stage: "value-bits",
                bound: 4
            },
            _,
            _
        ))
    ));
}

#[test]
fn lowering_constant_abs_is_an_affine_coefficient() {
    let prepared = prepare("(assert (= (* (abs (- 3)) x) 0))");
    assert_eq!(prepared.lowered.input.integer_variables, 1);
    assert_eq!(prepared.lowered.input.atoms[0].0.terms[0].1, q(3));
}

#[test]
fn lowering_constant_division_and_modulus_are_affine_coefficients() {
    let prepared = prepare("(assert (= (* (div (- 7) 3) x) (* (mod (- 7) 3) y)))");
    assert_eq!(prepared.lowered.input.integer_variables, 2);
    assert_eq!(prepared.lowered.input.atoms[0].0.terms[0].1, q(-3));
    assert_eq!(prepared.lowered.input.atoms[0].2.terms[0].1, q(2));
}

#[test]
fn lowering_constant_abs_division_and_modulus_can_be_divisors() {
    let prepared = prepare("(assert (= (div x (abs (- 3))) (mod y (div 8 (mod 5 3)))))");
    assert_eq!(prepared.lowered.input.integer_variables, 6);
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, _, right)| right
            .terms
            .iter()
            .any(|(_, coefficient)| *coefficient == q(3))));
    assert!(prepared
        .lowered
        .input
        .atoms
        .iter()
        .any(|(_, _, right)| right
            .terms
            .iter()
            .any(|(_, coefficient)| *coefficient == q(4))));
}

#[test]
fn reader_originals_lowering_and_backend_share_every_control_poll() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let source = "(set-logic QF_LIA)(declare-const x Int)(declare-const b Bool)(define-fun f ((p Int)) Int (+ p 1))(assert (and (< (f x) (abs x)) (= (mod x 3) (ite b (div x (- 3)) (+ x 1)))))(check-sat)";
    let execute = |deadline| {
        let calls = Rc::new(Cell::new(0_u64));
        let clock_calls = calls.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(deadline),
                ..CheckLimits::default()
            },
            move || {
                let elapsed = clock_calls.get();
                clock_calls.set(elapsed + 1);
                Duration::from_secs(elapsed)
            },
        );
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        let result = match pipe::prepare(
            &mut source.as_bytes(),
            "input.smt2",
            super::super::model::RealSyntaxLogic::QfLia,
            &mut meter,
        ) {
            Ok(prepared) => backend::problem(&prepared.lowered, &mut meter)
                .map(|_| ())
                .map_err(Outcome::from),
            Err((outcome, _, _)) => Err(outcome),
        };
        (result, calls.get())
    };
    let (baseline, polls) = execute(Duration::MAX);
    assert_eq!(baseline, Ok(()));
    for deadline in 0..polls {
        let (result, _) = execute(Duration::from_secs(deadline));
        assert_eq!(
            result,
            Err(Outcome::Stopped(StopReason::TimedOut)),
            "poll {deadline}"
        );
    }
}
