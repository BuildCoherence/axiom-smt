//! Sparse multivariate polynomials over exact rationals, in a single normal
//! form: sorted unique monomials with canonical nonzero coefficients, zero as
//! the empty list, and a fixed deterministic monomial order owned by the
//! kernel. Every operation is total (no panic on any input), reads the caller's
//! budget before it grows, and polls the check control in every monomial loop.

use super::algebraic::UnivariatePolynomial;
use super::{ExactInteger, ExactRational};
use crate::check_control::{CheckControl, StopReason};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::Hash;

/// A monomial: a sorted list of (variable, positive exponent) with no duplicate
/// variable and no zero exponent. The empty list is the constant monomial 1.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Monomial<V>(Vec<(V, u32)>);

/// The monomial order owned by the kernel: graded by total degree, then
/// lexicographic by the sorted (variable, exponent) list, highest variable
/// first. It never consults a hash, so two runs print identical forms.
fn monomial_cmp<V: Copy + Ord>(a: &Monomial<V>, b: &Monomial<V>) -> Ordering {
    match a.total_degree().cmp(&b.total_degree()) {
        Ordering::Greater => Ordering::Less,
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => degree_equal_cmp::<V>(a, b),
    }
}

fn degree_equal_cmp<V: Copy + Ord>(a: &Monomial<V>, b: &Monomial<V>) -> Ordering {
    let (a, b) = (&a.0, &b.0);
    let (mut i, mut j) = (a.len(), b.len());
    loop {
        if i == 0 && j == 0 {
            return Ordering::Equal;
        }
        let va = if i > 0 { Some(&a[i - 1].0) } else { None };
        let vb = if j > 0 { Some(&b[j - 1].0) } else { None };
        match (va, vb) {
            (Some(x), Some(y)) => {
                let var_cmp = x.cmp(y);
                if var_cmp != Ordering::Equal {
                    return var_cmp.reverse();
                }
                let (ea, eb) = (a[i - 1].1, b[j - 1].1);
                let exp_cmp = ea.cmp(&eb);
                if exp_cmp != Ordering::Equal {
                    return exp_cmp.reverse();
                }
                i -= 1;
                j -= 1;
            }
            (Some(_), None) => return Ordering::Less,
            (None, Some(_)) => return Ordering::Greater,
            (None, None) => unreachable!("at least one list is non-empty"),
        }
    }
}

impl<V: Copy + Ord> PartialOrd for Monomial<V> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<V: Copy + Ord> Ord for Monomial<V> {
    fn cmp(&self, other: &Self) -> Ordering {
        monomial_cmp(self, other)
    }
}

impl<V: Copy + Ord> Monomial<V> {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The total degree: the sum of the exponents.
    fn total_degree(&self) -> u64 {
        self.0.iter().map(|(_, e)| *e as u64).sum()
    }

    /// The exponent of `v`, or 0 when the variable is absent.
    fn exponent_of(&self, v: &V) -> u32 {
        self.0.iter().find(|(x, _)| *x == *v).map_or(0, |(_, e)| *e)
    }

    /// The monomial with `v` removed; its exponent vanishes.
    fn drop_variable(&self, v: V) -> Monomial<V> {
        Monomial(self.0.iter().filter(|(x, _)| *x != v).copied().collect())
    }

    /// The monomial with `v`'s exponent lowered by one; the variable is dropped
    /// when it reaches zero.
    fn lower_exponent(&self, v: V) -> Monomial<V> {
        let mut out = Vec::with_capacity(self.0.len());
        for (x, e) in &self.0 {
            if *x == v {
                let ne = e - 1;
                if ne > 0 {
                    out.push((*x, ne));
                }
            } else {
                out.push((*x, *e));
            }
        }
        Monomial(out)
    }
}

/// The caller's growth bounds for one polynomial operation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PolyBudget {
    pub(crate) max_monomials: u32,
    pub(crate) max_degree: u32,
    pub(crate) max_coeff_bits: u64,
    pub(crate) max_work: u64,
}

impl PolyBudget {
    pub(crate) const fn new(monomials: u32, degree: u32, coeff_bits: u64, work: u64) -> Self {
        Self {
            max_monomials: monomials,
            max_degree: degree,
            max_coeff_bits: coeff_bits,
            max_work: work,
        }
    }

    /// A budget ample for the test corpus and law checks.
    pub(crate) fn generous() -> Self {
        Self::new(u32::MAX, u32::MAX, u64::MAX, u64::MAX)
    }
}

/// The bound that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Bound {
    Monomials,
    Degree,
    CoeffBits,
    Work,
}

/// The operation that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operation {
    Constructor,
    Add,
    Subtract,
    Multiply,
    Power,
    Scale,
    Derivative,
    Substitute,
    Evaluate,
    Projection,
    Primitive,
    View,
    Division,
    PseudoDivision,
    Resultant,
    Discriminant,
}

/// A typed refusal: a budget bound the result would exceed, a cooperative stop,
/// a variable the one-variable view cannot resolve, an unassigned variable, or
/// the zero polynomial, which has no primitive form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum PolyError<V> {
    Incomplete { bound: Bound, operation: Operation },
    Stopped(StopReason),
    UnresolvedVariables(Vec<V>),
    MissingVariable(V),
    ZeroPolynomial,
    DoesNotDivide,
    ZeroDivisor,
}

/// A sparse polynomial in its normal form: terms sorted highest monomial first,
/// each monomial unique, each coefficient canonical and nonzero. Zero is the
/// empty term list, the one representation of zero.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Polynomial<V> {
    terms: Vec<(ExactRational, Monomial<V>)>,
}

fn zero<V>() -> Polynomial<V> {
    Polynomial { terms: Vec::new() }
}

fn one<V>() -> Polynomial<V> {
    Polynomial {
        terms: vec![(
            ExactRational::from_integer(ExactInteger::from(1)),
            Monomial(Vec::new()),
        )],
    }
}

fn check_stop<V>(control: &CheckControl) -> Result<(), PolyError<V>> {
    control.poll().map_err(PolyError::Stopped)
}

/// Normalize one raw monomial: merge repeated variables by adding exponents
/// with checked arithmetic, drop zero exponents, and sort by variable.
fn normalize_monomial<V: Copy + Ord>(raw: &[(V, u32)]) -> Result<Monomial<V>, PolyError<V>> {
    let mut merged: BTreeMap<V, u32> = BTreeMap::new();
    for (v, e) in raw {
        if *e == 0 {
            continue;
        }
        let entry = merged.entry(*v).or_insert(0);
        *entry = entry.checked_add(*e).ok_or(PolyError::Incomplete {
            bound: Bound::Degree,
            operation: Operation::Constructor,
        })?;
    }
    Ok(Monomial(merged.into_iter().collect()))
}

impl<V: Copy + Eq + Ord + Hash> Polynomial<V> {
    /// Build the normal form from an arbitrary list of (coefficient, monomial)
    /// pairs, combining equal monomials, dropping zero coefficients, and
    /// sorting. Repeated variables inside a term are merged by adding
    /// exponents; a term that normalizes to the empty monomial is its constant.
    pub(crate) fn from_terms(
        terms: &[(ExactRational, Vec<(V, u32)>)],
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if terms.len() as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Constructor,
            });
        }
        let mut max_degree: u64 = 0;
        let mut max_bits: u64 = 0;
        let mut acc: BTreeMap<Monomial<V>, ExactRational> = BTreeMap::new();
        for (coeff, raw) in terms {
            check_stop(control)?;
            let mono = normalize_monomial::<V>(raw)?;
            max_degree = max_degree.max(mono.total_degree());
            max_bits = max_bits.max(coeff.significant_bits());
            match acc.get_mut(&mono) {
                Some(existing) => {
                    *existing = existing.add(coeff);
                    if existing.numerator().is_zero() {
                        acc.remove(&mono);
                    }
                }
                None => {
                    acc.insert(mono, coeff.clone());
                }
            }
        }
        if max_degree > budget.max_degree as u64 {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Constructor,
            });
        }
        if max_bits > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Constructor,
            });
        }
        if acc.len() as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Constructor,
            });
        }
        Ok(Polynomial {
            terms: nonzero_terms(acc),
        })
    }

    /// The one representation of zero is the empty term list.
    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The value when the polynomial is a constant, or the zero value when it is
    /// zero; `None` for any non-constant polynomial.
    pub(crate) fn constant_value(&self) -> Option<ExactRational> {
        match self.terms.first() {
            None => Some(ExactRational::from_integer(ExactInteger::from(0))),
            Some((coeff, mono)) if mono.is_empty() => Some(coeff.clone()),
            _ => None,
        }
    }

    /// The variables that occur, sorted ascending by the variable order.
    pub(crate) fn variables(&self) -> Vec<V> {
        let mut set: BTreeSet<V> = BTreeSet::new();
        for (_, mono) in &self.terms {
            for (v, _) in &mono.0 {
                set.insert(*v);
            }
        }
        set.into_iter().collect()
    }

    /// The largest total degree; zero when the polynomial is zero.
    pub(crate) fn total_degree(&self) -> u32 {
        match self.terms.first() {
            Some((_, mono)) => mono.total_degree() as u32,
            None => 0,
        }
    }

    /// The largest exponent of `v` across the terms; zero when absent.
    pub(crate) fn degree_in(&self, v: V) -> u32 {
        self.terms
            .iter()
            .map(|(_, mono)| mono.exponent_of(&v))
            .max()
            .unwrap_or(0)
    }

    /// The number of terms; zero for the zero polynomial.
    pub(crate) fn term_count(&self) -> u32 {
        self.terms.len() as u32
    }

    pub(crate) fn terms(&self) -> impl Iterator<Item = (&ExactRational, &[(V, u32)])> {
        self.terms
            .iter()
            .map(|(coefficient, monomial)| (coefficient, monomial.0.as_slice()))
    }

    pub(crate) fn max_coeff_bits(&self) -> u64 {
        self.terms
            .iter()
            .map(|(coeff, _)| coeff.significant_bits())
            .max()
            .unwrap_or(0)
    }
}

/// Multiply two monomials, adding exponents with checked arithmetic; `None`
/// when a combined exponent would overflow, which the caller refuses.
fn product_monomial<V: Copy + Ord>(a: &Monomial<V>, b: &Monomial<V>) -> Option<Monomial<V>> {
    let (a, b) = (&a.0, &b.0);
    let mut out: Vec<(V, u32)> = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    while i < a.len() || j < b.len() {
        let take_a = if j >= b.len() {
            true
        } else if i < a.len() {
            a[i].0 <= b[j].0
        } else {
            false
        };
        let next = if take_a { a[i].0 } else { b[j].0 };
        let ea = if i < a.len() && a[i].0 == next {
            a[i].1
        } else {
            0
        };
        let eb = if j < b.len() && b[j].0 == next {
            b[j].1
        } else {
            0
        };
        let exponent = ea.checked_add(eb)?;
        if exponent != 0 {
            out.push((next, exponent));
        }
        if i < a.len() && a[i].0 == next {
            i += 1;
        }
        if j < b.len() && b[j].0 == next {
            j += 1;
        }
    }
    Some(Monomial(out))
}

/// Whether `base.pow(exp)` exceeds `limit`, decided in `O(log exp)` without
/// forming the power, so a huge exponent is refused at once.
fn pow_exceeds(base: u64, exp: u32, limit: u64) -> bool {
    if limit == 0 {
        return base >= 1;
    }
    if base <= 1 {
        return false;
    }
    let mut result = 1u64;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result = match result.checked_mul(b) {
                Some(x) => x,
                None => return true,
            };
            if result > limit {
                return true;
            }
        }
        e >>= 1;
        if e == 0 {
            break;
        }
        b = match b.checked_mul(b) {
            Some(x) => x,
            None => return true,
        };
    }
    result > limit
}

/// The non-zero combined terms, as the normal-form term list.
fn nonzero_terms<V>(
    acc: BTreeMap<Monomial<V>, ExactRational>,
) -> Vec<(ExactRational, Monomial<V>)> {
    acc.into_iter()
        .filter(|(_, coeff)| !coeff.numerator().is_zero())
        .map(|(monomial, coeff)| (coeff, monomial))
        .collect()
}

/// The one-variable primitive form together with the removed rational content
/// and the sign taken out, so that content times sign times primitive equals
/// the original exactly.
#[derive(Clone, Debug)]
pub(crate) struct PrimitiveForm {
    primitive: UnivariatePolynomial,
    content: ExactRational,
    sign: ExactRational,
}

impl PrimitiveForm {
    pub(crate) fn primitive(&self) -> &UnivariatePolynomial {
        &self.primitive
    }

    pub(crate) fn sign(&self) -> &ExactRational {
        &self.sign
    }
}

/// The coefficients of a polynomial as a polynomial in one chosen variable, the
/// highest exponent first; each coefficient is a polynomial in the other
/// variables. The zero polynomial is the empty view with degree zero.
#[derive(Clone, Debug)]
pub(crate) struct View<V> {
    variable: V,
    degree: u32,
    terms: Vec<(u32, Polynomial<V>)>,
}

impl<V: Copy + Eq + Ord + Hash> View<V> {
    /// The degree in the chosen variable; zero for the zero polynomial and for a
    /// polynomial constant in that variable.
    pub(crate) fn degree(&self) -> u32 {
        self.degree
    }

    /// The coefficient of the highest power of the chosen variable; `None` for the
    /// zero polynomial.
    pub(crate) fn leading_coefficient(&self) -> Option<&Polynomial<V>> {
        self.terms.first().map(|(_, coefficient)| coefficient)
    }

    /// The (exponent, coefficient) pairs, highest exponent first.
    pub(crate) fn coefficients(&self) -> &[(u32, Polynomial<V>)] {
        &self.terms
    }

    /// Reconstruct the original polynomial from the view; exact, because the view
    /// only regroups the terms.
    pub(crate) fn to_polynomial(
        &self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Polynomial<V>, PolyError<V>> {
        let mut raw: Vec<(ExactRational, Vec<(V, u32)>)> = Vec::new();
        for (exponent, coefficient) in &self.terms {
            for (coeff, monomial) in &coefficient.terms {
                let mut vars = monomial.0.clone();
                if *exponent > 0 {
                    vars.push((self.variable, *exponent));
                }
                raw.push((coeff.clone(), vars));
            }
        }
        Polynomial::from_terms(&raw, budget, control)
    }
}

impl<V: Copy + Eq + Ord + Hash> Polynomial<V> {
    /// p plus q when `positive`, else p minus q, checked against the budget
    /// before computing.
    fn linear(
        &self,
        other: &Self,
        operation: Operation,
        budget: &PolyBudget,
        control: &CheckControl,
        positive: bool,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.total_degree().max(other.total_degree()) > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation,
            });
        }
        let combined = self.terms.len().saturating_add(other.terms.len());
        if combined as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation,
            });
        }
        if combined as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation,
            });
        }
        if self
            .max_coeff_bits()
            .max(other.max_coeff_bits())
            .saturating_add(1)
            > budget.max_coeff_bits
        {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation,
            });
        }
        let mut acc: BTreeMap<Monomial<V>, ExactRational> = BTreeMap::new();
        for (coeff, mono) in self.terms.iter() {
            check_stop(control)?;
            match acc.get_mut(mono) {
                Some(existing) => *existing = existing.add(coeff),
                None => {
                    acc.insert(mono.clone(), coeff.clone());
                }
            }
        }
        for (coeff, mono) in other.terms.iter() {
            check_stop(control)?;
            match acc.get_mut(mono) {
                Some(existing) => {
                    *existing = if positive {
                        existing.add(coeff)
                    } else {
                        existing.sub(coeff)
                    };
                }
                None => {
                    acc.insert(
                        mono.clone(),
                        if positive { coeff.clone() } else { coeff.neg() },
                    );
                }
            }
        }
        Ok(Polynomial {
            terms: nonzero_terms(acc),
        })
    }

    /// p + q, checked against the budget before computing.
    pub(crate) fn add(
        &self,
        other: &Self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        self.linear(other, Operation::Add, budget, control, true)
    }

    /// p - q, checked against the budget before computing.
    pub(crate) fn subtract(
        &self,
        other: &Self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        self.linear(other, Operation::Subtract, budget, control, false)
    }

    /// -p; negation cannot grow the normal form, so no budget is consulted.
    pub(crate) fn negate(&self) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(coeff, mono)| (coeff.neg(), mono.clone()))
                .collect(),
        }
    }

    /// p times q, checked against the budget before computing.
    pub(crate) fn multiply(
        &self,
        other: &Self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.is_zero() || other.is_zero() {
            return Ok(zero());
        }
        match self.total_degree().checked_add(other.total_degree()) {
            Some(d) if d <= budget.max_degree => {}
            _ => {
                return Err(PolyError::Incomplete {
                    bound: Bound::Degree,
                    operation: Operation::Multiply,
                })
            }
        }
        let (la, lb) = (self.terms.len(), other.terms.len());
        if la > budget.max_work as usize / lb {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Multiply,
            });
        }
        if la > budget.max_monomials as usize / lb {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Multiply,
            });
        }
        match self
            .max_coeff_bits()
            .checked_add(other.max_coeff_bits())
            .and_then(|x| x.checked_add(1))
        {
            Some(x) if x <= budget.max_coeff_bits => {}
            _ => {
                return Err(PolyError::Incomplete {
                    bound: Bound::CoeffBits,
                    operation: Operation::Multiply,
                })
            }
        }
        let mut acc: BTreeMap<Monomial<V>, ExactRational> = BTreeMap::new();
        for (coeff_a, mono_a) in self.terms.iter() {
            check_stop(control)?;
            for (coeff_b, mono_b) in other.terms.iter() {
                let mono = product_monomial(mono_a, mono_b).ok_or(PolyError::Incomplete {
                    bound: Bound::Degree,
                    operation: Operation::Multiply,
                })?;
                let product = coeff_a.mul(coeff_b);
                match acc.get_mut(&mono) {
                    Some(existing) => *existing = existing.add(&product),
                    None => {
                        acc.insert(mono, product);
                    }
                }
            }
        }
        Ok(Polynomial {
            terms: nonzero_terms(acc),
        })
    }

    /// p raised to a non-negative power; power 0 is the one polynomial and the
    /// zero polynomial powers to zero for any positive exponent.
    pub(crate) fn power(
        &self,
        exponent: u32,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if exponent == 0 {
            return Ok(one());
        }
        if self.is_zero() {
            return Ok(zero());
        }
        if exponent == 1 {
            return Ok(self.clone());
        }
        match (self.total_degree() as u64).checked_mul(exponent as u64) {
            Some(d) if d <= budget.max_degree as u64 => {}
            _ => {
                return Err(PolyError::Incomplete {
                    bound: Bound::Degree,
                    operation: Operation::Power,
                })
            }
        }
        match self
            .max_coeff_bits()
            .checked_mul(exponent as u64)
            .and_then(|x| x.checked_add(1))
        {
            Some(x) if x <= budget.max_coeff_bits => {}
            _ => {
                return Err(PolyError::Incomplete {
                    bound: Bound::CoeffBits,
                    operation: Operation::Power,
                })
            }
        }
        let count = self.terms.len() as u64;
        if pow_exceeds(count, exponent, budget.max_work) {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Power,
            });
        }
        if pow_exceeds(count, exponent, budget.max_monomials as u64) {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Power,
            });
        }
        let mut result = one();
        let mut base = self.clone();
        let mut e = exponent;
        while e > 0 {
            check_stop(control)?;
            if e & 1 == 1 {
                result = result.multiply(&base, budget, control)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.multiply(&base, budget, control)?;
            }
        }
        Ok(result)
    }

    /// p scaled by a rational, checked against the budget before computing.
    pub(crate) fn scale(
        &self,
        factor: &ExactRational,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.is_zero() || factor.numerator().is_zero() {
            return Ok(zero());
        }
        if self.total_degree() > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Scale,
            });
        }
        let count = self.terms.len();
        if count as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Scale,
            });
        }
        if count as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Scale,
            });
        }
        match self
            .max_coeff_bits()
            .checked_add(factor.significant_bits())
            .and_then(|x| x.checked_add(1))
        {
            Some(x) if x <= budget.max_coeff_bits => {}
            _ => {
                return Err(PolyError::Incomplete {
                    bound: Bound::CoeffBits,
                    operation: Operation::Scale,
                })
            }
        }
        let terms = self
            .terms
            .iter()
            .map(|(coeff, mono)| (coeff.mul(factor), mono.clone()))
            .collect();
        Ok(Polynomial { terms })
    }

    /// The partial derivative with respect to one variable, checked against the
    /// budget before computing.
    pub(crate) fn partial_derivative(
        &self,
        variable: V,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.is_zero() {
            return Ok(zero());
        }
        if self.total_degree() > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Derivative,
            });
        }
        let count = self.terms.len();
        if count as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Derivative,
            });
        }
        if count as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Derivative,
            });
        }
        if self.max_coeff_bits().saturating_add(1) > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Derivative,
            });
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for (coeff, mono) in self.terms.iter() {
            check_stop(control)?;
            let exponent = mono.exponent_of(&variable);
            if exponent == 0 {
                continue;
            }
            let new_coeff = coeff.mul(&ExactRational::from_integer(ExactInteger::from(
                exponent as i64,
            )));
            let new_mono = mono.lower_exponent(variable);
            terms.push((new_coeff, new_mono));
        }
        terms.sort_by(|a, b| monomial_cmp(&a.1, &b.1));
        Ok(Polynomial { terms })
    }

    /// The polynomial with one variable replaced by a rational; the other
    /// variables remain.
    pub(crate) fn substitute(
        &self,
        variable: V,
        value: &ExactRational,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.total_degree() > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Substitute,
            });
        }
        let count = self.terms.len();
        if count as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Substitute,
            });
        }
        if count as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Substitute,
            });
        }
        let value_bits = value.significant_bits();
        let mut estimate = 0u64;
        for (coeff, mono) in self.terms.iter() {
            let exponent = mono.exponent_of(&variable) as u64;
            let term_bits = coeff
                .significant_bits()
                .checked_add(
                    exponent
                        .checked_mul(value_bits)
                        .ok_or(PolyError::Incomplete {
                            bound: Bound::CoeffBits,
                            operation: Operation::Substitute,
                        })?,
                )
                .and_then(|x| x.checked_add(1))
                .ok_or(PolyError::Incomplete {
                    bound: Bound::CoeffBits,
                    operation: Operation::Substitute,
                })?;
            estimate = estimate.max(term_bits);
        }
        estimate = estimate
            .checked_add(count as u64)
            .ok_or(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Substitute,
            })?;
        if estimate > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Substitute,
            });
        }
        let mut acc: BTreeMap<Monomial<V>, ExactRational> = BTreeMap::new();
        for (coeff, mono) in self.terms.iter() {
            check_stop(control)?;
            let exponent = mono.exponent_of(&variable);
            let new_coeff = if exponent == 0 {
                coeff.clone()
            } else {
                coeff.mul(&value.pow(exponent))
            };
            let new_mono = mono.drop_variable(variable);
            match acc.get_mut(&new_mono) {
                Some(existing) => *existing = existing.add(&new_coeff),
                None => {
                    acc.insert(new_mono, new_coeff);
                }
            }
        }
        Ok(Polynomial {
            terms: nonzero_terms(acc),
        })
    }

    /// Substitution of rationals for several variables, in sequence; the other
    /// variables remain.
    pub(crate) fn substitute_many(
        &self,
        values: &[(V, ExactRational)],
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        let mut result = self.clone();
        for (variable, value) in values {
            result = result.substitute(*variable, value, budget, control)?;
        }
        Ok(result)
    }

    /// The value at a complete rational assignment; a missing variable is a
    /// typed refusal, never treated as zero.
    pub(crate) fn evaluate(
        &self,
        assignment: &BTreeMap<V, ExactRational>,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<ExactRational, PolyError<V>> {
        check_stop(control)?;
        for (_, mono) in self.terms.iter() {
            for (variable, _) in &mono.0 {
                if !assignment.contains_key(variable) {
                    return Err(PolyError::MissingVariable(*variable));
                }
            }
        }
        if self.terms.len() as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Evaluate,
            });
        }
        let mut estimate = 0u64;
        for (coeff, mono) in self.terms.iter() {
            let mut term_bits = coeff.significant_bits();
            for (variable, exponent) in &mono.0 {
                let value_bits = assignment
                    .get(variable)
                    .ok_or(PolyError::MissingVariable(*variable))?
                    .significant_bits();
                term_bits =
                    match term_bits.checked_add((*exponent as u64).saturating_mul(value_bits)) {
                        Some(x) => x,
                        None => {
                            return Err(PolyError::Incomplete {
                                bound: Bound::CoeffBits,
                                operation: Operation::Evaluate,
                            })
                        }
                    };
            }
            estimate = match estimate.checked_add(term_bits) {
                Some(x) => x,
                None => {
                    return Err(PolyError::Incomplete {
                        bound: Bound::CoeffBits,
                        operation: Operation::Evaluate,
                    })
                }
            };
        }
        if estimate.saturating_add(self.terms.len() as u64) > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Evaluate,
            });
        }
        let mut total = ExactRational::from_integer(ExactInteger::from(0));
        for (coeff, mono) in self.terms.iter() {
            check_stop(control)?;
            let mut term_value = coeff.clone();
            for (variable, exponent) in &mono.0 {
                if *exponent > 0 {
                    let value = assignment
                        .get(variable)
                        .ok_or(PolyError::MissingVariable(*variable))?;
                    term_value = term_value.mul(&value.pow(*exponent));
                }
            }
            total = total.add(&term_value);
        }
        Ok(total)
    }

    /// The sign of the value at a complete rational assignment.
    pub(crate) fn sign_of_value(
        &self,
        assignment: &BTreeMap<V, ExactRational>,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<i8, PolyError<V>> {
        let value = self.evaluate(assignment, budget, control)?;
        Ok(value.numerator().sign())
    }

    /// The dense coefficient list, highest degree first, for a polynomial with
    /// at most one variable; a polynomial with two or more variables is a typed
    /// refusal naming the unresolved variables. Zero projects to the empty list
    /// (the scalar layer's one-variable defining polynomial refuses zero).
    pub(crate) fn univariate_projection(
        &self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Vec<ExactRational>, PolyError<V>> {
        check_stop(control)?;
        if self.terms.is_empty() {
            return Ok(Vec::new());
        }
        let vars = self.variables();
        if vars.len() > 1 {
            return Err(PolyError::UnresolvedVariables(vars));
        }
        let degree = self.total_degree();
        if degree > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Projection,
            });
        }
        if self.terms.len() as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Projection,
            });
        }
        if self.max_coeff_bits() > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Projection,
            });
        }
        let zero_coeff = ExactRational::from_integer(ExactInteger::from(0));
        let mut dense = vec![zero_coeff; degree as usize + 1];
        for (coeff, mono) in self.terms.iter() {
            let exponent = if mono.is_empty() { 0 } else { mono.0[0].1 };
            dense[(degree - exponent) as usize] = coeff.clone();
        }
        Ok(dense)
    }

    /// The one-variable primitive form with its removed content and sign; the
    /// normal form of the polynomial is never changed by this.
    pub(crate) fn primitive_form(
        &self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<PrimitiveForm, PolyError<V>> {
        check_stop(control)?;
        let vars = self.variables();
        if vars.len() > 1 {
            return Err(PolyError::UnresolvedVariables(vars));
        }
        if self.terms.is_empty() {
            return Err(PolyError::ZeroPolynomial);
        }
        let dense = self.univariate_projection(budget, control)?;
        let leading = dense[0].clone();
        let nonzeros: Vec<&ExactRational> = dense
            .iter()
            .filter(|coeff| !coeff.numerator().is_zero())
            .collect();
        let mut content_gcd = ExactInteger::from(0);
        for coeff in &nonzeros {
            content_gcd = content_gcd.gcd(&coeff.numerator());
        }
        let mut denom_lcm = ExactInteger::from(1);
        for coeff in &nonzeros {
            let g = denom_lcm.gcd(&coeff.denominator());
            denom_lcm = denom_lcm
                .mul(&coeff.denominator())
                .div_exact(&g)
                .expect("the lcm divisor divides the product");
        }
        let content = ExactRational::new(content_gcd.clone(), denom_lcm.clone())
            .expect("the content has a nonzero denominator");
        let sign = leading.numerator().sign();
        let sign_factor = if sign < 0 {
            ExactRational::from_integer(ExactInteger::from(-1))
        } else {
            ExactRational::from_integer(ExactInteger::from(1))
        };
        let mut primitive_coeffs = Vec::with_capacity(dense.len());
        for coeff in &dense {
            let number = coeff
                .numerator()
                .div_exact(&content_gcd)
                .expect("the content's gcd divides every numerator");
            let den = denom_lcm
                .div_exact(&coeff.denominator())
                .expect("the lcm of denominators divides each denominator's multiple");
            let integer = number.mul(&den);
            let signed = if sign < 0 { integer.neg() } else { integer };
            primitive_coeffs.push(signed);
        }
        let primitive = UnivariatePolynomial::new(primitive_coeffs)
            .expect("the signed leading coefficient is a positive integer");
        Ok(PrimitiveForm {
            primitive,
            content,
            sign: sign_factor,
        })
    }

    /// The coefficients of the polynomial as a polynomial in `variable`, the highest
    /// exponent first; each coefficient is a polynomial in the other variables. The
    /// normal form is never changed.
    pub(crate) fn view(
        &self,
        variable: V,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<View<V>, PolyError<V>> {
        check_stop(control)?;
        let count = self.terms.len();
        if count as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::View,
            });
        }
        if count as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::View,
            });
        }
        if self.total_degree() > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::View,
            });
        }
        if self.max_coeff_bits() > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::View,
            });
        }
        let mut groups: BTreeMap<u32, Vec<(ExactRational, Monomial<V>)>> = BTreeMap::new();
        for (coeff, monomial) in &self.terms {
            check_stop(control)?;
            let exponent = monomial.exponent_of(&variable);
            groups
                .entry(exponent)
                .or_default()
                .push((coeff.clone(), monomial.drop_variable(variable)));
        }
        let degree = self.degree_in(variable);
        let mut terms: Vec<(u32, Polynomial<V>)> = Vec::new();
        for (exponent, group) in groups.into_iter().rev() {
            check_stop(control)?;
            let mut acc: BTreeMap<Monomial<V>, ExactRational> = BTreeMap::new();
            for (coeff, monomial) in group {
                check_stop(control)?;
                match acc.get_mut(&monomial) {
                    Some(existing) => *existing = existing.add(&coeff),
                    None => {
                        acc.insert(monomial, coeff);
                    }
                }
            }
            terms.push((
                exponent,
                Polynomial {
                    terms: nonzero_terms(acc),
                },
            ));
        }
        Ok(View {
            variable,
            degree,
            terms,
        })
    }

    /// The quotient of the polynomial divided by `divisor` in `variable`, when the
    /// divisor divides it exactly; a typed refusal when it does not (the remainder is
    /// never silently dropped) and when the divisor is the zero polynomial. The leading
    /// coefficients are divided exactly in the ring of the other variables, so a
    /// non-exact coefficient division also refuses.
    pub(crate) fn exact_division(
        &self,
        divisor: &Self,
        variable: V,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if self.total_degree().max(divisor.total_degree()) > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::Division,
            });
        }
        if (self.terms.len() + divisor.terms.len()) as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::Division,
            });
        }
        if (self.terms.len() + divisor.terms.len()) as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::Division,
            });
        }
        if self.max_coeff_bits().max(divisor.max_coeff_bits()) > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::Division,
            });
        }
        if divisor.is_zero() {
            return Err(PolyError::ZeroDivisor);
        }
        if self.is_zero() {
            return Ok(zero());
        }
        Self::division_recursion(self, divisor, variable, budget, control)
    }

    fn division_recursion(
        dividend: &Self,
        divisor: &Self,
        variable: V,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        let divisor_view = divisor.view(variable, budget, control)?;
        let m = divisor_view.degree();
        let leading = divisor_view
            .leading_coefficient()
            .expect("a nonzero divisor has a leading coefficient");
        let mut remainder = dividend.clone();
        let mut quotient = zero();
        loop {
            check_stop(control)?;
            if remainder.is_zero() {
                break;
            }
            let remainder_view = remainder.view(variable, budget, control)?;
            let r_degree = remainder_view.degree();
            if r_degree < m {
                return Err(PolyError::DoesNotDivide);
            }
            let r_leading = remainder_view
                .leading_coefficient()
                .expect("a nonzero remainder has a leading coefficient");
            let factor = Self::exact_coefficient_division(r_leading, leading, budget, control)?;
            let term = Self::shift_by_variable(&factor, variable, r_degree - m, budget, control)?;
            quotient = quotient.add(&term, budget, control)?;
            let product = term.multiply(divisor, budget, control)?;
            remainder = remainder.subtract(&product, budget, control)?;
        }
        Ok(quotient)
    }

    /// The smallest variable occurring in either operand, or `None` when both are
    /// constants; the leading coefficients share no variable with the caller's.
    fn smallest_variable(dividend: &Self, divisor: &Self) -> Option<V> {
        let (a, b) = (dividend.variables(), divisor.variables());
        match (a.first(), b.first()) {
            (Some(x), Some(y)) => Some(if x <= y { *x } else { *y }),
            (Some(x), None) => Some(*x),
            (None, Some(y)) => Some(*y),
            (None, None) => None,
        }
    }

    /// Exact division of two coefficient polynomials: it recurses on the smallest
    /// variable that occurs in either, and on constants it is the rational division.
    fn exact_coefficient_division(
        dividend: &Self,
        divisor: &Self,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        check_stop(control)?;
        if divisor.is_zero() {
            return Err(PolyError::ZeroDivisor);
        }
        if dividend.is_zero() {
            return Ok(zero());
        }
        match Self::smallest_variable(dividend, divisor) {
            None => {
                let a = dividend
                    .constant_value()
                    .expect("both operands are constant");
                let b = divisor
                    .constant_value()
                    .expect("both operands are constant");
                let value = a.div(&b).expect("the divisor is a nonzero constant");
                Ok(Self {
                    terms: vec![(value, Monomial(Vec::new()))],
                })
            }
            Some(variable) => {
                Self::division_recursion(dividend, divisor, variable, budget, control)
            }
        }
    }

    /// The polynomial multiplied by `variable ^ shift`, exact and budget-checked.
    fn shift_by_variable(
        factor: &Self,
        variable: V,
        shift: u32,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<Self, PolyError<V>> {
        if shift == 0 {
            return Ok(factor.clone());
        }
        let variable_poly = Self {
            terms: vec![(
                ExactRational::from_integer(ExactInteger::from(1)),
                Monomial(vec![(variable, 1)]),
            )],
        };
        let power = variable_poly.power(shift, budget, control)?;
        factor.multiply(&power, budget, control)
    }

    /// The pseudo-division of the polynomial by `divisor` in `variable`: the
    /// pseudo-quotient, the pseudo-remainder, and the power `i` of the divisor's
    /// leading coefficient satisfying
    /// `leading(divisor) ^ i * self == pseudo-quotient * divisor + pseudo-remainder`
    /// with the pseudo-remainder of degree strictly below the divisor's. Division by the
    /// zero polynomial is a typed refusal.
    pub(crate) fn pseudo_division(
        &self,
        divisor: &Self,
        variable: V,
        budget: &PolyBudget,
        control: &CheckControl,
    ) -> Result<(Self, Self, u32), PolyError<V>> {
        check_stop(control)?;
        if self.total_degree().max(divisor.total_degree()) > budget.max_degree {
            return Err(PolyError::Incomplete {
                bound: Bound::Degree,
                operation: Operation::PseudoDivision,
            });
        }
        if (self.terms.len() + divisor.terms.len()) as u64 > budget.max_work {
            return Err(PolyError::Incomplete {
                bound: Bound::Work,
                operation: Operation::PseudoDivision,
            });
        }
        if (self.terms.len() + divisor.terms.len()) as u32 > budget.max_monomials {
            return Err(PolyError::Incomplete {
                bound: Bound::Monomials,
                operation: Operation::PseudoDivision,
            });
        }
        if self.max_coeff_bits().max(divisor.max_coeff_bits()) > budget.max_coeff_bits {
            return Err(PolyError::Incomplete {
                bound: Bound::CoeffBits,
                operation: Operation::PseudoDivision,
            });
        }
        if divisor.is_zero() {
            return Err(PolyError::ZeroDivisor);
        }
        let divisor_view = divisor.view(variable, budget, control)?;
        let m = divisor_view.degree();
        let b = divisor_view
            .leading_coefficient()
            .expect("a nonzero divisor has a leading coefficient")
            .clone();
        let mut quotient = zero();
        let mut remainder = self.clone();
        let mut power = 0u32;
        loop {
            check_stop(control)?;
            if remainder.is_zero() {
                break;
            }
            let remainder_view = remainder.view(variable, budget, control)?;
            let k = remainder_view.degree();
            if k < m {
                break;
            }
            let c = remainder_view
                .leading_coefficient()
                .expect("a nonzero remainder has a leading coefficient")
                .clone();
            let cx_shift = Self::shift_by_variable(&c, variable, k - m, budget, control)?;
            let b_times_quotient = b.multiply(&quotient, budget, control)?;
            quotient = cx_shift.add(&b_times_quotient, budget, control)?;
            let b_times_remainder = b.multiply(&remainder, budget, control)?;
            let c_times_divisor = cx_shift.multiply(divisor, budget, control)?;
            remainder = b_times_remainder.subtract(&c_times_divisor, budget, control)?;
            power = power.saturating_add(1);
        }
        Ok((quotient, remainder, power))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod division_tests;
