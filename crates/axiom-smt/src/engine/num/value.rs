//! The validated real algebraic number. A producer's claim is turned into a
//! value here and nowhere else: the polynomial is nonzero with exact
//! coefficients, the interval is open, neither endpoint is a root, the
//! interval holds exactly one distinct real root, and the selector's index is
//! that root's position among the defining polynomial's ascending distinct
//! real roots. Each violation is a typed refusal, never a silent default.
//!
//! The sign of a polynomial at a value is exact. Zero is decided algebraically:
//! the value's root is a root of the polynomial iff it is a root of their
//! greatest common divisor, and the test is confined to the value's own
//! interval so a shared root elsewhere never counts. A nonzero sign is decided
//! by refining toward the root until the polynomial has no root inside the
//! interval, then reading the sign at an interior point. Two values that name
//! the same real number compare equal whatever polynomial and interval
//! produced them; equality is likewise algebraic, and order is decided by
//! refining until the intervals are disjoint. An interval's shrinking is never
//! itself an answer: the kernel gives no canonical minimal polynomial, so a
//! consumer keys on the comparison, not the representation.

use crate::check_control::{CheckControl, StopReason};
use crate::engine::num::univariate::{
    as_entry, cauchy_bound, check_coeff_bits, check_input, count_open, gcd, midpoint,
    rational_sign, square_free_internal, sturm_sequence, Bound, NumBudget, NumError, Operation,
    RPoly, Walk,
};
use crate::exact::algebraic::{AlgebraicNumberClaim, RationalInterval, UnivariatePolynomial};
use crate::exact::{ExactInteger, ExactRational};
use std::cmp::Ordering;

/// A producer's claim, once proven: an open rational interval holding exactly
/// one distinct real root of the defining polynomial, no root at an endpoint,
/// and a root index matching that root. Constructed only by
/// [`validate`](Self::validate) and [`validate_parts`](Self::validate_parts).
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) struct AlgebraicValue {
    polynomial: UnivariatePolynomial,
    interval: RationalInterval,
    root_index: usize,
}

impl AlgebraicValue {
    /// The only way to build one; the fields are private so a value always
    /// carries a proven isolation.
    fn proven(
        polynomial: UnivariatePolynomial,
        interval: RationalInterval,
        root_index: usize,
    ) -> Self {
        Self {
            polynomial,
            interval,
            root_index,
        }
    }

    /// The defining polynomial; its distinct real roots are ordered and the
    /// interval isolates the one at `root_index`.
    pub(crate) fn polynomial(&self) -> &UnivariatePolynomial {
        &self.polynomial
    }

    pub(crate) fn interval(&self) -> &RationalInterval {
        &self.interval
    }

    /// The root's index among the ascending distinct real roots.
    pub(crate) fn root_index(&self) -> usize {
        self.root_index
    }
}

/// What validation found wrong with a claim. Each arm is a distinct, checkable
/// fact: the zero polynomial, a non-open interval, a root at an endpoint, no
/// root inside, more than one root inside, or a selector index that does not
/// match the interval's root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ValidationRefusal {
    /// The defining polynomial is the zero polynomial.
    ZeroPolynomial,
    /// The interval endpoints are not strictly ascending.
    ReversedInterval,
    /// An endpoint of the interval is a root of the polynomial.
    EndpointIsRoot,
    /// The interval holds no distinct real root.
    NoRootInInterval,
    /// The interval holds more than one distinct real root.
    MultipleRootsInInterval { count: usize },
    /// The selector's index does not match the interval's root.
    IndexMismatch { claimed: usize, actual: usize },
}

/// The outcome of a validation: a budget bound the count would exceed, a
/// cooperative stop, or a typed refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ValueError {
    Incomplete { bound: Bound, operation: Operation },
    Stopped(StopReason),
    Refused(ValidationRefusal),
}

/// Map a kernel error from a validation sub-step to the validation's own
/// operation; a stop passes through, and the integer-input paths cannot yield
/// the square-free quotient or width refusals.
fn validation_error(err: NumError, operation: Operation) -> ValueError {
    match err {
        NumError::Incomplete { bound, .. } => ValueError::Incomplete { bound, operation },
        NumError::Stopped(r) => ValueError::Stopped(r),
        other => unreachable!("integer inputs give no {other:?} on this path"),
    }
}

/// Validate a claim into a value. The polynomial's coefficients (highest
/// degree first), the open interval, and the selector's index are checked in
/// turn; the first failure is a typed refusal.
pub(crate) fn validate(
    control: &CheckControl,
    budget: &NumBudget,
    claim: &AlgebraicNumberClaim,
) -> Result<AlgebraicValue, ValueError> {
    let selector = claim.selector();
    let defining = selector.polynomial();
    let coeffs: Vec<ExactInteger> = (0..=defining.degree())
        .rev()
        .map(|position| defining.coefficient(position).clone())
        .collect();
    validate_parts(
        control,
        budget,
        coeffs,
        claim.interval().low().clone(),
        claim.interval().high().clone(),
        selector.root_index(),
    )
}

/// Validate raw pieces into a value: the defining polynomial's coefficients
/// (highest degree first, possibly untrimmed), the open interval, and the
/// root index. This is the trust boundary the claim-level
/// [`validate`](Self::validate) calls.
pub(crate) fn validate_parts(
    control: &CheckControl,
    budget: &NumBudget,
    coeffs_highfirst: Vec<ExactInteger>,
    lo: ExactRational,
    hi: ExactRational,
    index: usize,
) -> Result<AlgebraicValue, ValueError> {
    control.poll().map_err(ValueError::Stopped)?;
    let poly: RPoly = RPoly::from_coeffs(
        coeffs_highfirst
            .iter()
            .map(|c| ExactRational::from_integer(c.clone()))
            .collect(),
    );
    if poly.is_zero() {
        return Err(ValueError::Refused(ValidationRefusal::ZeroPolynomial));
    }
    if lo.cmp(&hi) != Ordering::Less {
        return Err(ValueError::Refused(ValidationRefusal::ReversedInterval));
    }
    let defining = poly
        .to_univariate()
        .expect("integer coefficients with a nonzero leading term");
    check_input(budget, &defining, Operation::Validation)
        .map_err(|e| validation_error(e, Operation::Validation))?;
    let sqf = square_free_internal(control, budget, &poly)
        .map_err(|e| validation_error(e, Operation::Validation))?;
    let seq = sturm_sequence(control, budget, &sqf)
        .map_err(|e| validation_error(e, Operation::Validation))?;
    if rational_sign(&sqf.eval(&lo)) == 0 {
        return Err(ValueError::Refused(ValidationRefusal::EndpointIsRoot));
    }
    if rational_sign(&sqf.eval(&hi)) == 0 {
        return Err(ValueError::Refused(ValidationRefusal::EndpointIsRoot));
    }
    let inside = count_open(&seq, &sqf, &lo, &hi);
    if inside == 0 {
        return Err(ValueError::Refused(ValidationRefusal::NoRootInInterval));
    }
    if inside > 1 {
        return Err(ValueError::Refused(
            ValidationRefusal::MultipleRootsInInterval { count: inside },
        ));
    }
    // The root's index: the number of distinct real roots strictly below it.
    // Every root lies above the negative Cauchy bound; nothing lies in [lo, r),
    // so the roots below lo are exactly the roots below the isolated root r.
    let lo_bound = cauchy_bound(&sqf).neg();
    let below = count_open(&seq, &sqf, &lo_bound, &lo);
    if below != index {
        return Err(ValueError::Refused(ValidationRefusal::IndexMismatch {
            claimed: index,
            actual: below,
        }));
    }
    let interval = RationalInterval::new(lo, hi).expect("lo < hi was just checked");
    Ok(AlgebraicValue::proven(defining, interval, index))
}

/// One bisection toward the unique root of `sqf` in `(lo, hi)`, which keeps
/// the root strictly inside and never places an endpoint on a root. The
/// interval's endpoints are not roots of `sqf` on entry and stay so.
fn narrow(
    walk: &mut Walk,
    budget: &NumBudget,
    sqf: &RPoly,
    lo: &ExactRational,
    hi: &ExactRational,
    operation: Operation,
) -> Result<(ExactRational, ExactRational), NumError> {
    walk.bisect(operation)?;
    let m = midpoint(lo, hi);
    check_coeff_bits(budget, std::slice::from_ref(&m), operation)?;
    let at_m = rational_sign(&sqf.eval(&m));
    if at_m == 0 {
        // m is the isolated root, a rational; step off it, keeping it inside.
        let nlo = midpoint(lo, &m);
        let nhi = midpoint(&m, hi);
        check_coeff_bits(budget, &[nlo.clone(), nhi.clone()], operation)?;
        return Ok((nlo, nhi));
    }
    // sqf is square-free, so its real roots are simple and its sign changes at
    // each; `lo` and `m` are not roots, so the sign at the two points tells
    // which half holds the root.
    let at_lo = rational_sign(&sqf.eval(lo));
    if at_lo == at_m {
        Ok((m.clone(), hi.clone()))
    } else {
        Ok((lo.clone(), m))
    }
}

/// The exact sign of `q` at the value: -1, 0, or 1.
pub(crate) fn sign_at(
    control: &CheckControl,
    budget: &NumBudget,
    value: &AlgebraicValue,
    q: &UnivariatePolynomial,
) -> Result<i8, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    let p = value.polynomial();
    check_input(budget, p, Operation::Sign).map_err(|e| as_entry(e, Operation::Sign))?;
    check_input(budget, q, Operation::Sign).map_err(|e| as_entry(e, Operation::Sign))?;
    let poly = RPoly::from_univariate(p);
    let qpoly = RPoly::from_univariate(q);
    if qpoly.is_zero() {
        return Ok(0);
    }
    let lo = value.interval().low().clone();
    let hi = value.interval().high().clone();
    // Zero: the value's root r is a root of q iff it is a root of gcd(p, q).
    // The gcd's real roots are a subset of p's; (lo, hi) isolates exactly r
    // among p's roots, so a gcd root in (lo, hi) is r, not another shared root.
    let g = gcd(control, budget, &poly, &qpoly)?;
    if !g.is_nonzero_constant() {
        let g_sqf = square_free_internal(control, budget, &g)?;
        let g_seq = sturm_sequence(control, budget, &g_sqf)?;
        if count_open(&g_seq, &g_sqf, &lo, &hi) == 1 {
            return Ok(0);
        }
    }
    // Nonzero: refine (lo, hi) toward r until q has no root inside, then read
    // the sign at an interior point. r is not a root of q, so the loop stops.
    let p_sqf = square_free_internal(control, budget, &poly)?;
    let q_sqf = square_free_internal(control, budget, &qpoly)?;
    let q_seq = sturm_sequence(control, budget, &q_sqf)?;
    let mut walk = Walk::new(control, budget);
    let (mut lo, mut hi) = (lo, hi);
    loop {
        walk.poll()?;
        if count_open(&q_seq, &q_sqf, &lo, &hi) == 0 {
            let m = midpoint(&lo, &hi);
            check_coeff_bits(budget, std::slice::from_ref(&m), Operation::Sign)?;
            return Ok(rational_sign(&qpoly.eval(&m)));
        }
        let (nlo, nhi) = narrow(&mut walk, budget, &p_sqf, &lo, &hi, Operation::Sign)?;
        lo = nlo;
        hi = nhi;
    }
}

/// The exact order of two values: Less, Equal, or Greater.
pub(crate) fn compare(
    control: &CheckControl,
    budget: &NumBudget,
    a: &AlgebraicValue,
    b: &AlgebraicValue,
) -> Result<Ordering, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    let pa = a.polynomial();
    let pb = b.polynomial();
    check_input(budget, pa, Operation::Comparison)
        .map_err(|e| as_entry(e, Operation::Comparison))?;
    check_input(budget, pb, Operation::Comparison)
        .map_err(|e| as_entry(e, Operation::Comparison))?;
    let poly_a = RPoly::from_univariate(pa);
    let poly_b = RPoly::from_univariate(pb);
    let (mut ilo, mut ihi) = (a.interval().low().clone(), a.interval().high().clone());
    let (mut jlo, mut jhi) = (b.interval().low().clone(), b.interval().high().clone());
    // Equal iff a's root equals b's root, iff gcd(pa, pb) has a root in the
    // overlap of the two intervals: any such root lies in both intervals, so it
    // is a's root (the only pa-root there) and b's root (the only pb-root
    // there). Distinct roots cannot share the overlap.
    let g = gcd(control, budget, &poly_a, &poly_b)?;
    if !g.is_nonzero_constant() {
        let inter_lo = ilo.clone().max(jlo.clone());
        let inter_hi = ihi.clone().min(jhi.clone());
        if inter_lo.cmp(&inter_hi) == Ordering::Less {
            let g_sqf = square_free_internal(control, budget, &g)?;
            let g_seq = sturm_sequence(control, budget, &g_sqf)?;
            if count_open(&g_seq, &g_sqf, &inter_lo, &inter_hi) >= 1 {
                return Ok(Ordering::Equal);
            }
        }
    }
    // Distinct: refine both intervals toward their roots until they are
    // disjoint; the position then decides, and the loop stops because the two
    // roots are separated.
    let a_sqf = square_free_internal(control, budget, &poly_a)?;
    let b_sqf = square_free_internal(control, budget, &poly_b)?;
    let mut walk = Walk::new(control, budget);
    loop {
        walk.poll()?;
        if ihi <= jlo {
            return Ok(Ordering::Less);
        }
        if ilo >= jhi {
            return Ok(Ordering::Greater);
        }
        let (nlo, nhi) = narrow(&mut walk, budget, &a_sqf, &ilo, &ihi, Operation::Comparison)?;
        ilo = nlo;
        ihi = nhi;
        let (nlo, nhi) = narrow(&mut walk, budget, &b_sqf, &jlo, &jhi, Operation::Comparison)?;
        jlo = nlo;
        jhi = nhi;
    }
}
