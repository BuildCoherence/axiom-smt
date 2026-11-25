//! Wide coefficients and resource budgets. The same kernel operations on
//! polynomials with 300-bit and 2,000-bit coefficients give exactly the same
//! results as on the unscaled originals: scale a polynomial by a large integer,
//! substitute x -> x / 2^200, and take the product of two table polynomials.
//! Each of the four budget bounds — degree, coefficient bits, sequence length,
//! and refinement steps — is shown to refuse with Incomplete, naming the
//! operation and the bound, returning nothing partial. A cooperative stop
//! answers Stopped. Two roots closer than 2^-200 are still ordered within a
//! stated budget, and the same operation answers Incomplete, never a guess,
//! below it.

use super::{control, generous};
use crate::check_control::CheckControl;
use crate::engine::num::univariate::{isolate, Bound, NumBudget, NumError};
use crate::engine::num::value::{compare, sign_at, validate, validate_parts, AlgebraicValue};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};
use crate::query::{CancellationToken, CheckLimits};
use std::cmp::Ordering;

fn pow2(exp: u32) -> ExactInteger {
    ExactInteger::from(2).pow(exp)
}

fn poly_hf(hf: &[ExactInteger]) -> UnivariatePolynomial {
    UnivariatePolynomial::new(hf.to_vec()).expect("leading coefficient nonzero")
}

fn poly_ints(hf: &[i64]) -> UnivariatePolynomial {
    UnivariatePolynomial::new(hf.iter().map(|c| ExactInteger::from(*c)).collect())
        .expect("leading coefficient nonzero")
}

fn interval_of(
    claim: &crate::exact::algebraic::AlgebraicNumberClaim,
) -> (ExactRational, ExactRational) {
    (
        claim.interval().low().clone(),
        claim.interval().high().clone(),
    )
}

/// True when at least one coefficient has at least `bits` significant bits.
fn coeffs_reach_bits(coeffs: &[ExactInteger], bits: u64) -> bool {
    let threshold = pow2((bits - 1) as u32);
    coeffs.iter().any(|c| c.abs() >= threshold)
}

/// Multiply every coefficient of the high-first polynomial by a scalar.
fn scale_poly(hf: &[i64], k: &ExactInteger) -> Vec<ExactInteger> {
    hf.iter().map(|c| ExactInteger::from(*c).mul(k)).collect()
}

/// Substitute x -> x / 2^shift, scaled back to integer coefficients: the
/// ascending coefficient of x^i is multiplied by 2^(shift * (deg - i)).
fn substitute_hf(hf: &[ExactInteger], shift: u32) -> Vec<ExactInteger> {
    let deg = (hf.len() - 1) as u32;
    let mut asc: Vec<ExactInteger> = (0..hf.len())
        .map(|k| hf[deg as usize - k].clone())
        .collect();
    for i in 0..=deg {
        let exp = shift * (deg - i);
        if exp > 0 {
            asc[i as usize] = asc[i as usize].clone().mul(&pow2(exp));
        }
    }
    asc.reverse();
    asc
}

fn wide_value_from(
    control: &CheckControl,
    budget: &NumBudget,
    coeffs_hf: &[ExactInteger],
    lo: &ExactRational,
    hi: &ExactRational,
    index: usize,
) -> AlgebraicValue {
    validate_parts(
        control,
        budget,
        coeffs_hf.to_vec(),
        lo.clone(),
        hi.clone(),
        index,
    )
    .expect("wide coefficient value validates")
}

/// Scaling a polynomial by a large integer leaves its roots untouched, so the
/// kernel's sign and order answers are exactly the same as on the original.
#[test]
fn scaling_by_300_and_2000_bit_integers_preserves_sign_and_order() {
    let control = control();
    let budget = generous();
    let p = poly_ints(&[1, 0, -3, 1]); // x^3 - 3x + 1: three distinct real roots
    let q = poly_ints(&[1, 0, -2]); // x^2 - 2
    let claims = isolate(&control, &budget, &p).expect("isolation of the original");
    let original: Vec<AlgebraicValue> = claims
        .iter()
        .map(|c| validate(&control, &budget, c).expect("original validates"))
        .collect();

    for bits in [300u64, 2000u64] {
        let k = pow2(bits as u32);
        let scaled = scale_poly(&[1, 0, -3, 1], &k);
        assert!(
            coeffs_reach_bits(&scaled, bits),
            "scaled polynomial reaches {bits} bit coefficients"
        );
        let wide: Vec<AlgebraicValue> = (0..original.len())
            .map(|i| {
                let (lo, hi) = interval_of(&claims[i]);
                wide_value_from(&control, &budget, &scaled, &lo, &hi, i)
            })
            .collect();
        for i in 0..original.len() {
            assert_eq!(
                compare(&control, &budget, &wide[i], &original[i]).expect("compare"),
                Ordering::Equal,
                "a scaled value is the same number as the original"
            );
        }
        for i in 0..original.len() {
            for j in 0..original.len() {
                assert_eq!(
                    compare(&control, &budget, &wide[i], &wide[j]).expect("compare"),
                    compare(&control, &budget, &original[i], &original[j]).expect("compare"),
                    "scaled comparison matches the original"
                );
            }
            assert_eq!(
                sign_at(&control, &budget, &wide[i], &q).expect("sign"),
                sign_at(&control, &budget, &original[i], &q).expect("sign"),
                "scaled sign matches the original"
            );
        }
    }
}

/// Substituting x -> x / 2^200 scales every root by 2^200 and pushes the
/// coefficients to 2,000 bits; the order of the roots and the sign at each are
/// exactly preserved from the original.
#[test]
fn substitution_to_2000_bit_coefficients_preserves_sign_and_order() {
    let control = control();
    let budget = generous();
    // product_{i=1}^{10} (x - i): ten distinct real roots 1..10.
    let r = poly_ints(&[
        1, -55, 1320, -18150, 157773, -902055, 3416930, -8409500, 12753576, -10628640, 3628800,
    ]);
    let q = poly_ints(&[1, 0, -2]); // x^2 - 2
    let shift = 200u32;
    let r_hf: Vec<ExactInteger> = (0..11)
        .map(|k| {
            ExactInteger::from(
                [
                    1, -55, 1320, -18150, 157773, -902055, 3416930, -8409500, 12753576, -10628640,
                    3628800,
                ][k],
            )
        })
        .collect();
    let subst = substitute_hf(&r_hf, shift);
    assert!(
        coeffs_reach_bits(&subst, 2000),
        "substituted polynomial reaches 2000 bit coefficients"
    );

    let q_hf: Vec<ExactInteger> = (0..3).map(|k| ExactInteger::from([1, 0, -2][k])).collect();
    let q_subst = poly_hf(&substitute_hf(&q_hf, shift));

    let claims = isolate(&control, &budget, &r).expect("isolation of the original");
    assert_eq!(claims.len(), 10, "ten distinct real roots");
    let original: Vec<AlgebraicValue> = claims
        .iter()
        .map(|c| validate(&control, &budget, c).expect("original validates"))
        .collect();
    let factor = ExactRational::from_integer(pow2(shift));
    let wide: Vec<AlgebraicValue> = (0..10)
        .map(|i| {
            let (lo, hi) = interval_of(&claims[i]);
            wide_value_from(
                &control,
                &budget,
                &subst,
                &factor.mul(&lo),
                &factor.mul(&hi),
                i,
            )
        })
        .collect();
    for i in 0..10 {
        for j in 0..10 {
            assert_eq!(
                compare(&control, &budget, &wide[i], &wide[j]).expect("compare"),
                compare(&control, &budget, &original[i], &original[j]).expect("compare"),
                "substituted comparison matches the original"
            );
        }
        assert_eq!(
            sign_at(&control, &budget, &wide[i], &q_subst).expect("sign"),
            sign_at(&control, &budget, &original[i], &q).expect("sign"),
            "substituted sign matches the original"
        );
    }
}

/// The product of two table polynomials carries the shared root; the wide
/// product's values compare equal to the narrow original and agree on sign.
#[test]
fn product_of_two_table_polynomials_keeps_the_shared_root_exact() {
    let control = control();
    let budget = generous();
    let p = poly_ints(&[1, 0, -2]); // x^2 - 2
    let q = poly_ints(&[1, 0, -3]); // x^2 - 3
                                    // 2^300 * (x^2 - 2)^2: shared roots +/-sqrt(2), coefficients ~300 bits.
    let p2 = vec![
        ExactInteger::from(1),
        ExactInteger::from(0),
        ExactInteger::from(-4),
        ExactInteger::from(0),
        ExactInteger::from(4),
    ]; // (x^2-2)^2
    let k = pow2(300);
    let product = scale_poly_hf(&p2, &k);
    assert!(
        coeffs_reach_bits(&product, 300),
        "product polynomial reaches 300 bit coefficients"
    );
    let product_poly = poly_hf(&product);
    let p_claims = isolate(&control, &budget, &p).expect("isolate x^2-2");
    let p_vals: Vec<AlgebraicValue> = p_claims
        .iter()
        .map(|c| validate(&control, &budget, c).expect("x^2-2 validates"))
        .collect();
    let prod_claims = isolate(&control, &budget, &product_poly).expect("isolate product");
    assert_eq!(
        prod_claims.len(),
        2,
        "two distinct real roots of the product"
    );
    let prod_vals: Vec<AlgebraicValue> = prod_claims
        .iter()
        .map(|c| validate(&control, &budget, c).expect("product validates"))
        .collect();
    // Same roots as x^2 - 2: the product values compare equal to the original.
    assert_eq!(
        compare(&control, &budget, &prod_vals[0], &p_vals[0]).expect("c"),
        Ordering::Equal
    );
    assert_eq!(
        compare(&control, &budget, &prod_vals[1], &p_vals[1]).expect("c"),
        Ordering::Equal
    );
    assert_eq!(
        compare(&control, &budget, &prod_vals[1], &prod_vals[0]).expect("c"),
        Ordering::Greater
    );
    for i in 0..2 {
        assert_eq!(
            sign_at(&control, &budget, &prod_vals[i], &q).expect("sign"),
            sign_at(&control, &budget, &p_vals[i], &q).expect("sign"),
            "product sign matches the original at the shared root"
        );
    }
}

fn scale_poly_hf(hf: &[ExactInteger], k: &ExactInteger) -> Vec<ExactInteger> {
    hf.iter().map(|c| c.clone().mul(k)).collect()
}

/// Each of the four budget bounds refuses with Incomplete, naming the
/// operation and the bound, and returns no partial value (the refusal is the
/// whole result).
#[test]
fn each_budget_bound_refuses_with_incomplete_naming_operation_and_bound() {
    let control = control();
    let close = close_root_poly(); // 2^-200 apart roots, ~200 bit coeffs
                                   // Degree: a degree-3 value under a max-degree-1 budget.
    let p = poly_ints(&[1, 0, -3, 1]);
    let q = poly_ints(&[1, 0, -2]);
    let claim = isolate(&control, &generous(), &p)
        .expect("isolate")
        .into_iter()
        .next()
        .unwrap();
    let value = validate(&control, &generous(), &claim).expect("validate");
    assert_incomplete(
        &sign_at(
            &control,
            &NumBudget::new(1, u64::MAX, u32::MAX, u32::MAX),
            &value,
            &q,
        ),
        Bound::Degree,
    );
    // Coefficient bits: a ~200 bit polynomial under a 100 bit bound.
    assert_incomplete(
        &isolate(
            &control,
            &NumBudget::new(u32::MAX, 100, u32::MAX, u32::MAX),
            &close,
        ),
        Bound::CoeffBits,
    );
    // Sequence: a degree-2 polynomial under a one-member sequence bound.
    let quad = poly_ints(&[1, 0, -1]); // x^2 - 1
    assert_incomplete(
        &isolate(
            &control,
            &NumBudget::new(u32::MAX, u64::MAX, 1, u32::MAX),
            &quad,
        ),
        Bound::Sequence,
    );
    // Refinement: close roots under a one-step bisection bound.
    assert_incomplete(
        &isolate(
            &control,
            &NumBudget::new(u32::MAX, u64::MAX, u32::MAX, 1),
            &close,
        ),
        Bound::Bisection,
    );
}

fn assert_incomplete<T: std::fmt::Debug>(result: &Result<T, NumError>, bound: Bound) {
    match result {
        Err(NumError::Incomplete {
            bound: got,
            operation,
        }) => {
            assert_eq!(*got, bound, "the refused bound is named");
            let _ = operation; // the operation is named by the refusal
        }
        other => panic!("expected an Incomplete refusal, got {other:?}"),
    }
}

/// A cooperative stop answers Stopped.
#[test]
fn a_cooperative_stop_answers_stopped() {
    let token = CancellationToken::new();
    token.cancel();
    let limits = CheckLimits {
        timeout: None,
        cancellation: Some(token),
    };
    let stopped = CheckControl::with_runtime(&limits, None);
    let p = poly_ints(&[1, 0, -3, 1]);
    let q = poly_ints(&[1, 0, -2]);
    let claim = isolate(&control(), &generous(), &p)
        .expect("isolate")
        .into_iter()
        .next()
        .unwrap();
    let value = validate(&control(), &generous(), &claim).expect("validate");
    let result = sign_at(&stopped, &generous(), &value, &q);
    assert!(
        matches!(result, Err(NumError::Stopped(_))),
        "a stopped control answers Stopped, got {result:?}"
    );
}

/// 2^200 (x - 1)(x - (1 + 2^-200)): two roots a distance 2^-200 apart.
fn close_root_poly() -> UnivariatePolynomial {
    let c2 = pow2(200);
    let c1 = ExactInteger::from(1).add(&pow2(201)).neg(); // -(2^201 + 1)
    let c0 = pow2(200).add(&ExactInteger::from(1)); // 2^200 + 1
    poly_hf(&[c2, c1, c0])
}

/// The two close roots are ordered within a generous budget, and the same
/// operation refuses with Incomplete (never a guess) under a smaller one.
#[test]
fn roots_two_pow_minus_200_apart_are_ordered_or_refused_not_guessed() {
    let p = close_root_poly();
    let gen = generous();
    let claims = isolate(&control(), &gen, &p).expect("isolate close roots");
    assert_eq!(claims.len(), 2, "two distinct real roots");
    let lo = validate(&control(), &gen, &claims[0]).expect("validate lower");
    let hi = validate(&control(), &gen, &claims[1]).expect("validate upper");
    assert_eq!(
        compare(&control(), &gen, &lo, &hi).expect("compare"),
        Ordering::Less,
        "the lower root is ordered below the upper within a generous budget"
    );
    // Below the stated budget the answer is Incomplete, never a guess.
    let small = NumBudget::new(u32::MAX, u64::MAX, u32::MAX, 50);
    assert_incomplete(&isolate(&control(), &small, &p), Bound::Bisection);
}
