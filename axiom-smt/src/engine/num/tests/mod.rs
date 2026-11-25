//! Shared test helpers for the real-root kernel.

use crate::check_control::CheckControl;
use crate::engine::num::univariate::{real_roots_in, NumBudget, RPoly};
use crate::engine::num::value::{validate, AlgebraicValue};
use crate::exact::algebraic::{
    AlgebraicNumberClaim, RationalInterval, RootSelector, UnivariatePolynomial,
};
use crate::exact::{ExactInteger, ExactRational};

mod budgets;
mod handcrafted;
mod properties;
mod table;
mod val_alter;
mod val_laws;
mod val_table;
mod val_wide;

/// A check control without timeout or cancellation: polls return immediately.
fn control() -> CheckControl {
    CheckControl::with_runtime(&crate::query::CheckLimits::default(), None)
}

fn generous() -> NumBudget {
    NumBudget::generous()
}

/// A polynomial from an ascending (constant-first) integer coefficient list.
fn uv(ascending: &[&str]) -> UnivariatePolynomial {
    let coeffs: Vec<ExactInteger> = ascending
        .iter()
        .map(|c| ExactInteger::parse(c).expect("valid integer coefficient"))
        .collect();
    UnivariatePolynomial::new(coeffs.into_iter().rev().collect())
        .expect("nonzero leading coefficient")
}

fn uv_ints(ascending: &[i64]) -> UnivariatePolynomial {
    UnivariatePolynomial::new(
        ascending
            .iter()
            .rev()
            .map(|c| ExactInteger::from(*c))
            .collect(),
    )
    .expect("nonzero leading coefficient")
}

fn rat(value: &str) -> ExactRational {
    ExactRational::parse(value).expect("valid rational")
}

fn is_zero(value: &ExactRational) -> bool {
    value.numerator().is_zero()
}

/// The exact value of an integer polynomial at a rational point.
fn evaluate(p: &UnivariatePolynomial, at: &ExactRational) -> ExactRational {
    RPoly::from_univariate(p).eval(at)
}

/// Every structural guarantee the isolator owes: the right claim count,
/// ascending disjoint non-touching intervals, no root at any endpoint, and
/// exactly one root per interval by an independent count.
fn assert_isolation(p: &UnivariatePolynomial, claims: &[AlgebraicNumberClaim], expected: usize) {
    assert_eq!(claims.len(), expected);
    for (index, claim) in claims.iter().enumerate() {
        assert_eq!(claim.selector().polynomial(), p);
        assert_eq!(claim.selector().root_index(), index);
        let lo = claim.interval().low();
        let hi = claim.interval().high();
        assert!(lo < hi, "interval endpoints strictly ascending");
        assert!(!is_zero(&evaluate(p, lo)), "left endpoint is not a root");
        assert!(!is_zero(&evaluate(p, hi)), "right endpoint is not a root");
    }
    for pair in claims.windows(2) {
        assert!(
            pair[0].interval().high() < pair[1].interval().low(),
            "intervals disjoint and not touching"
        );
    }
    for claim in claims {
        let count = real_roots_in(
            &control(),
            &generous(),
            p,
            claim.interval().low(),
            claim.interval().high(),
        )
        .expect("count succeeds");
        assert_eq!(count, 1, "interval holds exactly one root");
    }
}

/// The multiplicities of the distinct real roots in ascending root order.
fn multiplicities(p: &UnivariatePolynomial) -> Vec<u32> {
    let control = control();
    let budget = generous();
    let decomposed =
        crate::engine::num::univariate::square_free_decomposition(&control, &budget, p)
            .expect("decomposition succeeds");
    let claims =
        crate::engine::num::univariate::isolate(&control, &budget, p).expect("isolation succeeds");
    let mut out = Vec::with_capacity(claims.len());
    for claim in &claims {
        let mut mult = 0u32;
        for (factor, m) in &decomposed {
            let inside = real_roots_in(
                &control,
                &budget,
                factor,
                claim.interval().low(),
                claim.interval().high(),
            )
            .expect("factor count");
            assert!(
                inside <= 1,
                "the claim interval holds at most one root of the factor"
            );
            mult += m * inside as u32;
        }
        out.push(mult);
    }
    out
}
/// A claim from a defining polynomial, a root index, and an open interval.
fn claim(poly: &UnivariatePolynomial, index: usize, lo: &str, hi: &str) -> AlgebraicNumberClaim {
    let selector = RootSelector::new(poly.clone(), index).expect("index below degree");
    let interval = RationalInterval::new(rat(lo), rat(hi)).expect("open interval");
    AlgebraicNumberClaim::new(selector, interval)
}

/// Validate a well-formed claim into a value, panicking if it refuses.
fn value_of(poly: &UnivariatePolynomial, index: usize, lo: &str, hi: &str) -> AlgebraicValue {
    validate(&control(), &generous(), &claim(poly, index, lo, hi)).expect("claim validates")
}
