//! The exact real-root kernel over integer univariate polynomials.
//!
//! Working form: dense rational coefficients, highest degree first; the zero
//! polynomial is the empty list. Integer inputs keep integer coefficients
//! through every operation this module exposes, so conversion back is exact.
//!
//! Counting convention: [`real_roots_in`](self::real_roots_in) counts distinct
//! real roots `r` with `a < r <= b` — the zero-dropped Sturm difference
//! itself. A root exactly at `a` is not counted; a root exactly at `b` is.
//! All other counts derive from that one convention, never from a second
//! endpoint rule.

use crate::check_control::{CheckControl, StopReason};
use crate::exact::algebraic::{
    AlgebraicNumberClaim, RationalInterval, RootSelector, UnivariatePolynomial,
};
use crate::exact::{ExactInteger, ExactRational};
use std::cmp::Ordering;

/// The caller's growth bounds for one real-root operation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct NumBudget {
    max_degree: u32,
    max_coeff_bits: u64,
    max_sequence: u32,
    max_bisect: u32,
}

impl NumBudget {
    pub(crate) const fn new(degree: u32, coeff_bits: u64, sequence: u32, bisect: u32) -> Self {
        Self {
            max_degree: degree,
            max_coeff_bits: coeff_bits,
            max_sequence: sequence,
            max_bisect: bisect,
        }
    }

    /// A budget ample for the test corpus and law checks.
    pub(crate) fn generous() -> Self {
        Self::new(u32::MAX, u64::MAX, u32::MAX, u32::MAX)
    }
}

/// The bound that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Bound {
    Degree,
    CoeffBits,
    Sequence,
    Bisection,
}

/// The operation that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operation {
    SquareFree,
    Decomposition,
    RootCount,
    IntervalCount,
    Isolation,
    Refinement,
    SturmSequence,
    Gcd,
    Validation,
    Sign,
    Comparison,
}

/// A typed refusal: a budget bound the result would exceed, a cooperative
/// stop, a non-positive refinement width, or a non-integer square-free
/// quotient, which Gauss's lemma rules out for integer input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NumError {
    Incomplete { bound: Bound, operation: Operation },
    Stopped(StopReason),
    NonPositiveWidth,
    NonIntegral,
}
/// A propagated budget refusal reported under the entry's own operation;
/// every other error passes through unchanged.
pub(crate) fn as_entry(err: NumError, operation: Operation) -> NumError {
    match err {
        NumError::Incomplete { bound, .. } => NumError::Incomplete { bound, operation },
        other => other,
    }
}

/// The kernel's working form: dense rational coefficients, highest degree
/// first, with no zero leading coefficient; the zero polynomial is the empty
/// list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RPoly {
    coeffs: Vec<ExactRational>,
}

impl RPoly {
    pub(crate) fn from_univariate(p: &UnivariatePolynomial) -> Self {
        let mut coeffs = Vec::with_capacity(p.degree() + 1);
        for position in (0..=p.degree()).rev() {
            coeffs.push(ExactRational::from_integer(p.coefficient(position).clone()));
        }
        Self { coeffs }
    }

    /// Dense coefficients, highest degree first, trimmed to the working form.
    pub(crate) fn from_coeffs(coeffs: Vec<ExactRational>) -> Self {
        let mut coeffs = coeffs;
        trim_zeros(&mut coeffs);
        Self { coeffs }
    }

    /// Integer coefficients only, highest degree first; `None` when any
    /// coefficient is not an integer or the leading coefficient is zero.
    pub(crate) fn to_univariate(&self) -> Option<UnivariatePolynomial> {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            if c.denominator().as_small() != Some(1) {
                return None;
            }
            out.push(c.numerator());
        }
        if out.first().is_some_and(ExactInteger::is_zero) {
            return None;
        }
        UnivariatePolynomial::new(out).ok()
    }

    pub(crate) fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub(crate) fn degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    pub(crate) fn is_nonzero_constant(&self) -> bool {
        self.coeffs.len() == 1
    }

    pub(crate) fn leading_coefficient(&self) -> &ExactRational {
        &self.coeffs[0]
    }

    pub(crate) fn coefficient(&self, position: usize) -> &ExactRational {
        &self.coeffs[self.coeffs.len() - 1 - position]
    }

    /// The derivative; the derivative of a constant is the zero polynomial.
    pub(crate) fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self::zero();
        }
        let degree = self.degree();
        let mut coeffs = Vec::with_capacity(degree);
        for (index, c) in self.coeffs[..degree].iter().enumerate() {
            let power = ExactInteger::from((degree - index) as i64);
            coeffs.push(c.mul(&ExactRational::from_integer(power)));
        }
        Self { coeffs }
    }

    /// The exact value at a rational point, by Horner's rule.
    pub(crate) fn eval(&self, at: &ExactRational) -> ExactRational {
        self.coeffs.iter().fold(
            ExactRational::from_integer(ExactInteger::from(0)),
            |acc, c| acc.mul(at).add(c),
        )
    }

    /// The product; dense convolution, zero when either factor is zero.
    pub(crate) fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![
            ExactRational::from_integer(ExactInteger::from(0));
            self.coeffs.len() + other.coeffs.len() - 1
        ];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in other.coeffs.iter().enumerate() {
                out[i + j] = out[i + j].add(&a.mul(b));
            }
        }
        trim_zeros(&mut out);
        Self { coeffs: out }
    }

    /// Exact division with remainder: `dividend = quotient * divisor +
    /// remainder`, with the remainder's degree below the divisor's. The
    /// divisor must be nonzero.
    pub(crate) fn div_rem(dividend: &Self, divisor: &Self) -> (Self, Self) {
        if divisor.is_zero() || dividend.is_zero() {
            return (Self::zero(), dividend.clone());
        }
        let mut rem = dividend.coeffs.clone();
        let mut terms: Vec<(u32, ExactRational)> = Vec::new();
        let d = divisor.degree();
        loop {
            trim_zeros(&mut rem);
            if rem.is_empty() || rem.len() - 1 < d {
                break;
            }
            let scale = rem[0]
                .div(&divisor.coeffs[0])
                .expect("divisor leading coefficient nonzero");
            let shift = rem.len() - 1 - d;
            terms.push((shift as u32, scale.clone()));
            for (j, cell) in rem.iter_mut().take(d + 1).enumerate() {
                *cell = cell.sub(&scale.mul(&divisor.coeffs[j]));
            }
        }
        trim_zeros(&mut rem);
        let max_shift = terms.iter().map(|(shift, _)| *shift).max().unwrap_or(0) as usize;
        let zero = ExactRational::from_integer(ExactInteger::from(0));
        let mut q = vec![zero; max_shift + 1];
        for (shift, scale) in terms {
            q[max_shift - shift as usize] = scale;
        }
        trim_zeros(&mut q);
        (Self { coeffs: q }, Self { coeffs: rem })
    }
}

fn trim_zeros(coeffs: &mut Vec<ExactRational>) {
    while coeffs.first().is_some_and(|c| c.numerator().is_zero()) {
        coeffs.remove(0);
    }
}

/// The exact sign of a rational: -1, 0, or 1.
pub(crate) fn rational_sign(value: &ExactRational) -> i8 {
    let n = value.numerator();
    if n.is_zero() {
        0
    } else if n.is_negative() {
        -1
    } else {
        1
    }
}

/// The bit length of the absolute value of an integer; zero reports 0.
fn integer_bits(value: &ExactInteger) -> u64 {
    value.significant_bits()
}

/// The larger bit length of the numerator and denominator of a rational.
fn rational_bits(value: &ExactRational) -> u64 {
    integer_bits(&value.numerator()).max(integer_bits(&value.denominator()))
}

/// The first budget violation among the coefficient bit lengths.
pub(crate) fn check_coeff_bits(
    budget: &NumBudget,
    coeffs: &[ExactRational],
    operation: Operation,
) -> Result<(), NumError> {
    for c in coeffs {
        if rational_bits(c) > budget.max_coeff_bits {
            return Err(NumError::Incomplete {
                bound: Bound::CoeffBits,
                operation,
            });
        }
    }
    Ok(())
}

/// The input's degree and coefficient bit lengths against the bounds.
pub(crate) fn check_input(
    budget: &NumBudget,
    p: &UnivariatePolynomial,
    operation: Operation,
) -> Result<(), NumError> {
    if p.degree() > budget.max_degree as usize {
        return Err(NumError::Incomplete {
            bound: Bound::Degree,
            operation,
        });
    }
    let mut coeffs = Vec::with_capacity(p.degree() + 1);
    for position in (0..=p.degree()).rev() {
        coeffs.push(ExactRational::from_integer(p.coefficient(position).clone()));
    }
    check_coeff_bits(budget, &coeffs, operation)
}

/// Loop context: the check control, the budget, and the bisection step count
/// shared by one isolation or refinement.
pub(crate) struct Walk<'a> {
    control: &'a CheckControl,
    budget: &'a NumBudget,
    steps: usize,
}

impl<'a> Walk<'a> {
    pub(crate) fn new(control: &'a CheckControl, budget: &'a NumBudget) -> Self {
        Self {
            control,
            budget,
            steps: 0,
        }
    }

    pub(crate) fn poll(&self) -> Result<(), NumError> {
        self.control.poll().map_err(NumError::Stopped)
    }

    /// One bisection step: the stop reason first, then the bound.
    pub(crate) fn bisect(&mut self, operation: Operation) -> Result<(), NumError> {
        self.poll()?;
        if self.steps + 1 > self.budget.max_bisect as usize {
            return Err(NumError::Incomplete {
                bound: Bound::Bisection,
                operation,
            });
        }
        self.steps += 1;
        Ok(())
    }
}

/// The midpoint of two rationals.
pub(crate) fn midpoint(lo: &ExactRational, hi: &ExactRational) -> ExactRational {
    lo.add(hi)
        .div(&ExactRational::from_integer(ExactInteger::from(2)))
        .expect("divisor two is nonzero")
}

/// Cauchy's root bound: `1 + max_{i < n} |c_i / c_n|`. Every real root `r`
/// satisfies `|r| < bound` strictly: for `|r| >= 1`, evaluating the equation
/// at `r` and dividing by `|r|^n` leaves a geometric series strictly below
/// `1 / (|r| - 1)`; for `|r| < 1` the bound is at least 1.
pub(crate) fn cauchy_bound(p: &RPoly) -> ExactRational {
    let lc = p.leading_coefficient().abs();
    let mut largest = ExactRational::from_integer(ExactInteger::from(0));
    for c in p.coeffs.iter().skip(1) {
        if c.numerator().is_zero() {
            continue;
        }
        let ratio = c.abs().div(&lc).expect("leading coefficient nonzero");
        if ratio.cmp(&largest) == Ordering::Greater {
            largest = ratio;
        }
    }
    largest.add(&ExactRational::from_integer(ExactInteger::from(1)))
}

/// The greatest common divisor of two working-form polynomials, normalized to
/// a positive leading coefficient of 1 (primitive over the rationals); zero
/// when both inputs are zero.
pub(crate) fn gcd(
    control: &CheckControl,
    budget: &NumBudget,
    a: &RPoly,
    b: &RPoly,
) -> Result<RPoly, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    let mut x = a.clone();
    let mut y = b.clone();
    while !y.is_zero() {
        control.poll().map_err(NumError::Stopped)?;
        let (_, remainder) = RPoly::div_rem(&x, &y);
        check_coeff_bits(budget, &remainder.coeffs, Operation::Gcd)?;
        x = y;
        y = remainder;
    }
    if x.is_zero() {
        return Ok(RPoly::zero());
    }
    let leading = x.leading_coefficient().clone();
    let coeffs = x
        .coeffs
        .iter()
        .map(|c| c.div(&leading).expect("leading coefficient nonzero"))
        .collect();
    let out = RPoly { coeffs };
    check_coeff_bits(budget, &out.coeffs, Operation::Gcd)?;
    Ok(out)
}

/// The square-free part of a nonzero working-form polynomial: `p /
/// gcd(p, p')`, square-free by the gcd's construction. The quotient keeps
/// integer coefficients for integer input (Gauss's lemma); a non-integer
/// quotient is reported, never silently coerced.
pub(crate) fn square_free_internal(
    control: &CheckControl,
    budget: &NumBudget,
    p: &RPoly,
) -> Result<RPoly, NumError> {
    let derivative = p.derivative();
    check_coeff_bits(budget, &derivative.coeffs, Operation::SquareFree)?;
    let common = gcd(control, budget, p, &derivative)?;
    let (quotient, remainder) = RPoly::div_rem(p, &common);
    if !remainder.is_zero() {
        return Err(NumError::NonIntegral);
    }
    check_coeff_bits(budget, &quotient.coeffs, Operation::SquareFree)?;
    Ok(quotient)
}

/// The signed Sturm sequence of a square-free polynomial: `p`, `p'`, then
/// each next remainder NEGATED, exactly as the definition gives it. No
/// rescaling of any member is applied, so no member's sign is ever flipped;
/// a positive rescaling would be harmless but is unnecessary here. A
/// nonzero constant polynomial is its own sequence.
pub(crate) fn sturm_sequence(
    control: &CheckControl,
    budget: &NumBudget,
    p: &RPoly,
) -> Result<Vec<RPoly>, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    if p.is_nonzero_constant() {
        return Ok(vec![p.clone()]);
    }
    let derivative = p.derivative();
    check_coeff_bits(budget, &derivative.coeffs, Operation::SturmSequence)?;
    let mut seq = vec![p.clone(), derivative.clone()];
    if seq.len() > budget.max_sequence as usize {
        return Err(NumError::Incomplete {
            bound: Bound::Sequence,
            operation: Operation::SturmSequence,
        });
    }
    let mut a = p.clone();
    let mut b = derivative;
    while !b.is_zero() {
        control.poll().map_err(NumError::Stopped)?;
        let (_, remainder) = RPoly::div_rem(&a, &b);
        let mut negated = RPoly::zero();
        if !remainder.is_zero() {
            negated = RPoly {
                coeffs: remainder.coeffs.iter().map(|c| c.neg()).collect(),
            };
        }
        if !negated.is_zero() {
            check_coeff_bits(budget, &negated.coeffs, Operation::SturmSequence)?;
            if seq.len() + 1 > budget.max_sequence as usize {
                return Err(NumError::Incomplete {
                    bound: Bound::Sequence,
                    operation: Operation::SturmSequence,
                });
            }
            seq.push(negated.clone());
        }
        a = b.clone();
        b = negated;
    }
    Ok(seq)
}

/// Sign variations of the sequence at a rational point, zeros dropped.
pub(crate) fn sign_variations_at(seq: &[RPoly], at: &ExactRational) -> usize {
    let mut signs: Vec<i8> = Vec::new();
    for term in seq {
        let sign = rational_sign(&term.eval(at));
        if sign != 0 {
            signs.push(sign);
        }
    }
    signs
        .windows(2)
        .filter(|window| window[0] != window[1])
        .count()
}

/// Sign variations at plus infinity: the leading coefficients' signs.
pub(crate) fn sign_variations_at_plus_infinity(seq: &[RPoly]) -> usize {
    let signs: Vec<i8> = seq
        .iter()
        .map(|term| rational_sign(term.leading_coefficient()))
        .collect();
    signs
        .windows(2)
        .filter(|window| window[0] != window[1])
        .count()
}

/// Sign variations at minus infinity: the leading coefficients' signs,
/// flipped on the odd-degree terms.
pub(crate) fn sign_variations_at_minus_infinity(seq: &[RPoly]) -> usize {
    let signs: Vec<i8> = seq
        .iter()
        .map(|term| {
            let sign = rational_sign(term.leading_coefficient());
            if term.degree() % 2 == 1 && sign != 0 {
                -sign
            } else {
                sign
            }
        })
        .collect();
    signs
        .windows(2)
        .filter(|window| window[0] != window[1])
        .count()
}

/// The number of distinct real roots of the square-free `sqf` strictly
/// between `lo` and `hi`: the zero-dropped difference minus one when `hi`
/// itself is a root.
pub(crate) fn count_open(
    seq: &[RPoly],
    sqf: &RPoly,
    lo: &ExactRational,
    hi: &ExactRational,
) -> usize {
    let mut count = sign_variations_at(seq, lo) - sign_variations_at(seq, hi);
    if rational_sign(&sqf.eval(hi)) == 0 {
        count -= 1;
    }
    count
}

/// One clean isolator around the root exactly at `m`, with other roots of the
/// square-free part possibly on either side inside `(lo, hi)`: shrinks toward
/// `m` until neither endpoint is a root and exactly one root — `m` — lies
/// strictly inside.
fn clean_around_root(
    walk: &mut Walk,
    sqf: &RPoly,
    seq: &[RPoly],
    lo: &ExactRational,
    hi: &ExactRational,
    m: &ExactRational,
) -> Result<(ExactRational, ExactRational), NumError> {
    walk.bisect(Operation::Isolation)?;
    let mut lo = midpoint(lo, m);
    let mut hi = midpoint(m, hi);
    check_coeff_bits(walk.budget, &[lo.clone(), hi.clone()], Operation::Isolation)?;
    loop {
        walk.poll()?;
        if count_open(seq, sqf, &lo, &hi) == 1
            && rational_sign(&sqf.eval(&lo)) != 0
            && rational_sign(&sqf.eval(&hi)) != 0
        {
            return Ok((lo, hi));
        }
        walk.bisect(Operation::Isolation)?;
        if count_open(seq, sqf, &lo, m) >= 1 || rational_sign(&sqf.eval(&lo)) == 0 {
            let next = midpoint(&lo, m);
            check_coeff_bits(
                walk.budget,
                std::slice::from_ref(&next),
                Operation::Isolation,
            )?;
            lo = next;
        }
        if count_open(seq, sqf, m, &hi) >= 1 || rational_sign(&sqf.eval(&hi)) == 0 {
            let next = midpoint(m, &hi);
            check_coeff_bits(
                walk.budget,
                std::slice::from_ref(&next),
                Operation::Isolation,
            )?;
            hi = next;
        }
    }
}

/// One clean isolator from `(lo, hi)` holding exactly one root strictly
/// inside, either endpoint possibly a root: moves an endpoint past its root
/// without ever losing the interior root, until neither endpoint is a root.
fn clean_one(
    walk: &mut Walk,
    sqf: &RPoly,
    seq: &[RPoly],
    lo: &ExactRational,
    hi: &ExactRational,
) -> Result<(ExactRational, ExactRational), NumError> {
    let mut lo = lo.clone();
    let mut hi = hi.clone();
    loop {
        walk.poll()?;
        if rational_sign(&sqf.eval(&lo)) != 0 && rational_sign(&sqf.eval(&hi)) != 0 {
            return Ok((lo, hi));
        }
        walk.bisect(Operation::Isolation)?;
        let m = midpoint(&lo, &hi);
        check_coeff_bits(walk.budget, std::slice::from_ref(&m), Operation::Isolation)?;
        if rational_sign(&sqf.eval(&m)) == 0 {
            let (new_lo, new_hi) = (midpoint(&lo, &m), midpoint(&m, &hi));
            check_coeff_bits(
                walk.budget,
                &[new_lo.clone(), new_hi.clone()],
                Operation::Isolation,
            )?;
            return Ok((new_lo, new_hi));
        }
        if count_open(seq, sqf, &lo, &m) >= 1 {
            hi = m;
        } else {
            lo = m;
        }
    }
}

/// The new left endpoint of a claim touching the previous claim at
/// `shared`: a point strictly between `shared` and the root, never a root,
/// keeping the root strictly inside.
fn separate_left(
    walk: &mut Walk,
    sqf: &RPoly,
    seq: &[RPoly],
    shared: &ExactRational,
    hi: &ExactRational,
) -> Result<ExactRational, NumError> {
    let base = shared.clone();
    let mut top = hi.clone();
    loop {
        walk.bisect(Operation::Isolation)?;
        let cand = midpoint(&base, &top);
        check_coeff_bits(
            walk.budget,
            std::slice::from_ref(&cand),
            Operation::Isolation,
        )?;
        if rational_sign(&sqf.eval(&cand)) == 0 {
            let new_lo = midpoint(&base, &cand);
            check_coeff_bits(
                walk.budget,
                std::slice::from_ref(&new_lo),
                Operation::Isolation,
            )?;
            return Ok(new_lo);
        }
        if count_open(seq, sqf, &cand, hi) == 1 {
            return Ok(cand);
        }
        top = cand;
    }
}

/// The distinct real roots of a nonzero integer polynomial as ascending
/// `AlgebraicNumberClaim`s: root `i` carries index `i` and an open rational
/// interval holding that root and no other root. No interval endpoint is a
/// root, and no two intervals share an endpoint. A nonzero constant
/// polynomial has the empty list.
pub(crate) fn isolate(
    control: &CheckControl,
    budget: &NumBudget,
    p: &UnivariatePolynomial,
) -> Result<Vec<AlgebraicNumberClaim>, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    let mut walk = Walk::new(control, budget);
    check_input(budget, p, Operation::Isolation)?;
    let poly = RPoly::from_univariate(p);
    if poly.is_nonzero_constant() {
        return Ok(Vec::new());
    }
    let sqf = square_free_internal(control, budget, &poly)
        .map_err(|e| as_entry(e, Operation::Isolation))?;
    let seq =
        sturm_sequence(control, budget, &sqf).map_err(|e| as_entry(e, Operation::Isolation))?;
    let total = sign_variations_at_minus_infinity(&seq) - sign_variations_at_plus_infinity(&seq);
    if total == 0 {
        return Ok(Vec::new());
    }
    let bound = cauchy_bound(&sqf);
    let lo_bound = bound.neg();
    let mut intervals: Vec<(ExactRational, ExactRational)> = Vec::new();
    let mut stack: Vec<(ExactRational, ExactRational)> = vec![(lo_bound.clone(), bound)];
    while let Some((lo, hi)) = stack.pop() {
        walk.poll()?;
        walk.bisect(Operation::Isolation)?;
        let m = midpoint(&lo, &hi);
        check_coeff_bits(budget, std::slice::from_ref(&m), Operation::Isolation)?;
        if rational_sign(&sqf.eval(&m)) == 0 {
            let (new_lo, new_hi) = clean_around_root(&mut walk, &sqf, &seq, &lo, &hi, &m)?;
            intervals.push((new_lo.clone(), new_hi.clone()));
            stack.push((lo, new_lo));
            stack.push((new_hi, hi));
            continue;
        }
        let count = count_open(&seq, &sqf, &lo, &hi);
        if count == 0 {
            continue;
        }
        if count == 1 {
            let (new_lo, new_hi) = clean_one(&mut walk, &sqf, &seq, &lo, &hi)?;
            intervals.push((new_lo, new_hi));
            continue;
        }
        stack.push((lo, m.clone()));
        stack.push((m, hi));
    }
    intervals.sort_by(|left, right| left.0.cmp(&right.0));
    let mut clean: Vec<(ExactRational, ExactRational)> = Vec::with_capacity(intervals.len());
    for (lo, hi) in intervals {
        if let Some((_, previous_hi)) = clean.last() {
            if lo.cmp(previous_hi) == Ordering::Equal {
                let new_lo = separate_left(&mut walk, &sqf, &seq, previous_hi, &hi)?;
                clean.push((new_lo, hi));
                continue;
            }
        }
        clean.push((lo, hi));
    }
    let mut claims = Vec::with_capacity(clean.len());
    for (index, (lo, hi)) in clean.iter().enumerate() {
        let selector = RootSelector::new(p.clone(), index)
            .expect("root index below degree: distinct roots do not exceed the degree");
        let interval = RationalInterval::new(lo.clone(), hi.clone())
            .expect("isolator endpoints strictly ascending by construction");
        claims.push(AlgebraicNumberClaim::new(selector, interval));
    }
    Ok(claims)
}

/// A refined claim for the same root: the interval no wider than `width`,
/// still open, endpoints still not roots, the same index.
pub(crate) fn refine(
    control: &CheckControl,
    budget: &NumBudget,
    claim: &AlgebraicNumberClaim,
    width: &ExactRational,
) -> Result<AlgebraicNumberClaim, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    if rational_sign(width) <= 0 {
        return Err(NumError::NonPositiveWidth);
    }
    let p = claim.selector().polynomial();
    check_input(budget, p, Operation::Refinement)?;
    let poly = RPoly::from_univariate(p);
    let sqf = square_free_internal(control, budget, &poly)
        .map_err(|e| as_entry(e, Operation::Refinement))?;
    let mut lo = claim.interval().low().clone();
    let mut hi = claim.interval().high().clone();
    let mut walk = Walk::new(control, budget);
    loop {
        walk.poll()?;
        let current = hi.sub(&lo);
        if current.cmp(width) != Ordering::Greater {
            break;
        }
        walk.bisect(Operation::Refinement)?;
        let m = midpoint(&lo, &hi);
        check_coeff_bits(budget, std::slice::from_ref(&m), Operation::Refinement)?;
        let value_at_mid = sqf.eval(&m);
        if rational_sign(&value_at_mid) == 0 {
            lo = midpoint(&lo, &m);
            hi = midpoint(&m, &hi);
        } else if rational_sign(&sqf.eval(&lo)) != rational_sign(&value_at_mid) {
            hi = m;
        } else {
            lo = m;
        }
    }
    let interval =
        RationalInterval::new(lo, hi).expect("refined interval endpoints strictly ascending");
    let selector = RootSelector::new(p.clone(), claim.selector().root_index())
        .expect("the refined claim keeps its root, hence its index");
    Ok(AlgebraicNumberClaim::new(selector, interval))
}

/// The square-free part of `p`: primitive, positive leading coefficient, and
/// no repeated factor. The zero polynomial is refused by the input type.
pub(crate) fn square_free_part(
    control: &CheckControl,
    budget: &NumBudget,
    p: &UnivariatePolynomial,
) -> Result<UnivariatePolynomial, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    check_input(budget, p, Operation::SquareFree)?;
    let poly = RPoly::from_univariate(p);
    let square_free = square_free_internal(control, budget, &poly)
        .map_err(|e| as_entry(e, Operation::SquareFree))?
        .to_univariate()
        .ok_or(NumError::NonIntegral)?;
    Ok(make_primitive_positive_lc(&square_free))
}

/// The same integer polynomial made primitive with a positive leading
/// coefficient; the input's leading coefficient is nonzero, so the result
/// is well defined.
fn make_primitive_positive_lc(p: &UnivariatePolynomial) -> UnivariatePolynomial {
    let mut coeffs: Vec<ExactInteger> = (0..=p.degree())
        .map(|position| p.coefficient(position).clone())
        .collect();
    let mut content = ExactInteger::from(0);
    for c in &coeffs {
        content = content.gcd(c);
    }
    if !content.is_zero() {
        coeffs = coeffs
            .iter()
            .map(|c| {
                c.div_exact(&content)
                    .expect("the content divides every coefficient")
            })
            .collect();
    }
    if coeffs[p.degree()].is_negative() {
        coeffs = coeffs.iter().map(|c| c.neg()).collect();
    }
    UnivariatePolynomial::new(coeffs.into_iter().rev().collect())
        .expect("canonical form keeps a nonzero leading coefficient")
}
/// The same rational polynomial scaled to primitive integer coefficients
/// with a positive leading coefficient: multiply by the least common
/// multiple of the coefficient denominators, then canonicalize.
fn rational_to_primitive_int(f: &RPoly) -> Option<UnivariatePolynomial> {
    let mut lcm = ExactInteger::from(1);
    for c in &f.coeffs {
        let d = c.denominator();
        let g = lcm.gcd(&d);
        if g.is_zero() {
            continue;
        }
        lcm = lcm.mul(&d).div_exact(&g).ok()?;
    }
    let mut coeffs = Vec::with_capacity(f.coeffs.len());
    for c in &f.coeffs {
        let scaled = c.mul(&ExactRational::from_integer(lcm.clone()));
        if scaled.denominator().as_small() != Some(1) {
            return None;
        }
        coeffs.push(scaled.numerator());
    }
    while coeffs.first().is_some_and(ExactInteger::is_zero) {
        coeffs.remove(0);
    }
    if coeffs.is_empty() {
        return None;
    }
    let as_univariate = UnivariatePolynomial::new(coeffs).ok()?;
    Some(make_primitive_positive_lc(&as_univariate))
}

/// The square-free decomposition of `p` by the gcd chain: `g_1 = p`,
/// `g_{k+1} = gcd(g_k, g_k')` (each monic with a positive leading
/// coefficient), until the chain reaches a nonzero constant. The root of
/// multiplicity exactly `m` divides `g_m / g_{m+1}` but not
/// `g_{m+1} / g_{m+2}`, so the factor of multiplicity exactly `m` is
/// `(g_m / g_{m+1}) / (g_{m+1} / g_{m+2})`; the last chain quotient stands
/// alone. Factors come back ascending by their smallest real root; factors
/// with no real root last, in (degree, coefficient) order.
pub(crate) fn square_free_decomposition(
    control: &CheckControl,
    budget: &NumBudget,
    p: &UnivariatePolynomial,
) -> Result<Vec<(UnivariatePolynomial, u32)>, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    check_input(budget, p, Operation::Decomposition)?;
    let poly = RPoly::from_univariate(p);
    if poly.is_nonzero_constant() {
        return Ok(Vec::new());
    }
    let mut chain = vec![poly.clone()];
    loop {
        control.poll().map_err(NumError::Stopped)?;
        let last = chain.last().expect("the chain starts with p");
        let next = gcd(control, budget, last, &last.derivative())?;
        if next.is_nonzero_constant() {
            chain.push(next);
            break;
        }
        chain.push(next);
    }
    // `quot[m] = g_{m+1} / g_{m+2}`: the square-free part holding exactly
    // the roots whose multiplicity is at least `m + 1`.
    let mut quot: Vec<RPoly> = Vec::with_capacity(chain.len() - 1);
    for pair in chain.windows(2) {
        let (q, r) = RPoly::div_rem(&pair[0], &pair[1]);
        if !r.is_zero() {
            return Err(NumError::NonIntegral);
        }
        quot.push(q);
    }
    let mut factors: Vec<(RPoly, u32)> = Vec::new();
    for (index, q) in quot.iter().enumerate() {
        let factor = match quot.get(index + 1) {
            Some(next) => {
                let (f, r) = RPoly::div_rem(q, next);
                if !r.is_zero() {
                    return Err(NumError::NonIntegral);
                }
                f
            }
            None => q.clone(),
        };
        if !factor.is_nonzero_constant() {
            factors.push((factor, index as u32 + 1));
        }
    }
    let width = ExactRational::new(ExactInteger::from(1), ExactInteger::from(2).pow(64))
        .expect("positive width");
    let two = ExactRational::from_integer(ExactInteger::from(2));
    let mut positions: Vec<Option<(AlgebraicNumberClaim, ExactRational, ExactRational)>> =
        Vec::with_capacity(factors.len());
    for (factor, _) in &factors {
        let as_univariate = rational_to_primitive_int(factor).ok_or(NumError::NonIntegral)?;
        let isolators = isolate(control, budget, &as_univariate)
            .map_err(|e| as_entry(e, Operation::Decomposition))?;
        let first = match isolators.first() {
            Some(claim) => {
                let refined = refine(control, budget, claim, &width)
                    .map_err(|e| as_entry(e, Operation::Decomposition))?;
                Some((
                    refined.clone(),
                    refined.interval().low().clone(),
                    refined.interval().high().clone(),
                ))
            }
            None => None,
        };
        positions.push(first);
    }
    // Overlapping position intervals hold distinct roots (the factors are
    // coprime): halve the wider one until they are disjoint, so the left
    // endpoints order the roots exactly.
    for j in 1..positions.len() {
        let (left_of, right_of) = positions.split_at_mut(j);
        for i in 0..j {
            let (Some(Some(left)), Some(Some(right))) = (left_of.get_mut(i), right_of.get_mut(0))
            else {
                continue;
            };
            loop {
                if left.2.cmp(&right.1) != Ordering::Greater
                    || right.2.cmp(&left.1) != Ordering::Greater
                {
                    break;
                }
                if left.2.sub(&left.1).cmp(&right.2.sub(&right.1)) != Ordering::Less {
                    let target = left
                        .2
                        .sub(&left.1)
                        .div(&two)
                        .expect("divisor two is nonzero");
                    let refined = refine(control, budget, &left.0, &target)
                        .map_err(|e| as_entry(e, Operation::Decomposition))?;
                    left.0 = refined.clone();
                    left.1 = refined.interval().low().clone();
                    left.2 = refined.interval().high().clone();
                } else {
                    let target = right
                        .2
                        .sub(&right.1)
                        .div(&two)
                        .expect("divisor two is nonzero");
                    let refined = refine(control, budget, &right.0, &target)
                        .map_err(|e| as_entry(e, Operation::Decomposition))?;
                    right.0 = refined.clone();
                    right.1 = refined.interval().low().clone();
                    right.2 = refined.interval().high().clone();
                }
            }
        }
    }
    let mut keyed: Vec<(
        Ordering,
        usize,
        Vec<ExactRational>,
        ExactRational,
        UnivariatePolynomial,
        u32,
    )> = Vec::new();
    for ((factor, multiplicity), position) in factors.into_iter().zip(positions) {
        let (as_univariate, key) = match position {
            Some((claim, low, _)) => (
                claim.selector().polynomial().clone(),
                (Ordering::Less, 0usize, Vec::new(), low),
            ),
            None => {
                let as_univariate =
                    rational_to_primitive_int(&factor).ok_or(NumError::NonIntegral)?;
                let coeffs: Vec<ExactRational> = (0..=as_univariate.degree())
                    .map(|i| ExactRational::from_integer(as_univariate.coefficient(i).clone()))
                    .collect();
                (
                    as_univariate.clone(),
                    (
                        Ordering::Greater,
                        as_univariate.degree(),
                        coeffs,
                        ExactRational::from_integer(ExactInteger::from(0)),
                    ),
                )
            }
        };
        keyed.push((key.0, key.1, key.2, key.3, as_univariate, multiplicity));
    }
    keyed.sort_by(|left, right| {
        left.0
            .cmp(&right.0)
            .then_with(|| left.1.cmp(&right.1))
            .then_with(|| left.2.cmp(&right.2))
            .then_with(|| left.3.cmp(&right.3))
    });
    Ok(keyed
        .into_iter()
        .map(|(_, _, _, _, factor, multiplicity)| (factor, multiplicity))
        .collect())
}

/// The number of distinct real roots of `p`.
pub(crate) fn real_root_count(
    control: &CheckControl,
    budget: &NumBudget,
    p: &UnivariatePolynomial,
) -> Result<usize, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    check_input(budget, p, Operation::RootCount)?;
    let poly = RPoly::from_univariate(p);
    if poly.is_nonzero_constant() {
        return Ok(0);
    }
    let sqf = square_free_internal(control, budget, &poly)
        .map_err(|e| as_entry(e, Operation::RootCount))?;
    let seq =
        sturm_sequence(control, budget, &sqf).map_err(|e| as_entry(e, Operation::RootCount))?;
    Ok(sign_variations_at_minus_infinity(&seq) - sign_variations_at_plus_infinity(&seq))
}

/// The number of distinct real roots `r` of `p` with `a < r <= b`: the
/// zero-dropped Sturm difference on the square-free part. A root exactly at
/// `a` is not counted; a root exactly at `b` is. `a >= b` has no such roots.
pub(crate) fn real_roots_in(
    control: &CheckControl,
    budget: &NumBudget,
    p: &UnivariatePolynomial,
    a: &ExactRational,
    b: &ExactRational,
) -> Result<usize, NumError> {
    control.poll().map_err(NumError::Stopped)?;
    check_input(budget, p, Operation::IntervalCount)?;
    if a.cmp(b) != Ordering::Less {
        return Ok(0);
    }
    let poly = RPoly::from_univariate(p);
    if poly.is_nonzero_constant() {
        return Ok(0);
    }
    let sqf = square_free_internal(control, budget, &poly)
        .map_err(|e| as_entry(e, Operation::IntervalCount))?;
    let seq =
        sturm_sequence(control, budget, &sqf).map_err(|e| as_entry(e, Operation::IntervalCount))?;
    Ok(sign_variations_at(&seq, a) - sign_variations_at(&seq, b))
}
