//! The elimination step over the sparse polynomial normal form: the resultant and
//! discriminant of polynomials in one variable, fraction-free.
//!
//! The resultant is computed by the subresultant pseudo-remainder sequence. Each
//! step pseudo-divides the higher-degree polynomial by the lower one, keeping the
//! identity `leading(g) ^ power * f == quotient * g + remainder` and strictly
//! reducing the degree, so the sequence terminates. The sign under exchange of the
//! operands is `(-1) ^ (deg f * deg g)`, the conventions for a constant or a zero
//! operand are fixed in [`resultant`], and the discriminant divides by the leading
//! coefficient exactly.

use crate::check_control::CheckControl;
use crate::exact::polynomial::{Bound, Operation, PolyBudget, PolyError, Polynomial};
use crate::exact::{ExactInteger, ExactRational};
use std::hash::Hash;

fn zero_poly<V>(budget: &PolyBudget, control: &CheckControl) -> Result<Polynomial<V>, PolyError<V>>
where
    V: Copy + Eq + Ord + Hash,
{
    Polynomial::from_terms(&[], budget, control)
}

fn one_poly<V>(budget: &PolyBudget, control: &CheckControl) -> Result<Polynomial<V>, PolyError<V>>
where
    V: Copy + Eq + Ord + Hash,
{
    Polynomial::from_terms(
        &[(
            ExactRational::from_integer(ExactInteger::from(1)),
            Vec::<(V, u32)>::new(),
        )],
        budget,
        control,
    )
}

/// The resultant of `f` and `g` with respect to `variable`, a polynomial in the
/// remaining variables. Conventions, fixed and tested: `res(c, g) = c ^ deg(g)` for
/// a nonzero constant `c`; `res(0, c) = res(c, 0) = 1` for a nonzero constant `c`;
/// `res(0, 0) = 0`; and `res(0, g) = res(f, 0) = 0` whenever the other operand is not
/// a nonzero constant. The value under exchange of the operands is
/// `(-1) ^ (deg f * deg g)` times the original.
pub(crate) fn resultant<V>(
    f: &Polynomial<V>,
    g: &Polynomial<V>,
    variable: V,
    budget: &PolyBudget,
    control: &CheckControl,
) -> Result<Polynomial<V>, PolyError<V>>
where
    V: Copy + Eq + Ord + Hash,
{
    control.poll().map_err(PolyError::Stopped)?;
    if f.total_degree().max(g.total_degree()) > budget.max_degree {
        return Err(PolyError::Incomplete {
            bound: Bound::Degree,
            operation: Operation::Resultant,
        });
    }
    if (f.term_count() + g.term_count()) as u64 > budget.max_work {
        return Err(PolyError::Incomplete {
            bound: Bound::Work,
            operation: Operation::Resultant,
        });
    }
    if f.term_count() + g.term_count() > budget.max_monomials {
        return Err(PolyError::Incomplete {
            bound: Bound::Monomials,
            operation: Operation::Resultant,
        });
    }
    if f.max_coeff_bits().max(g.max_coeff_bits()) > budget.max_coeff_bits {
        return Err(PolyError::Incomplete {
            bound: Bound::CoeffBits,
            operation: Operation::Resultant,
        });
    }
    resultant_recursion(f, g, variable, budget, control)
}

fn resultant_recursion<V>(
    f: &Polynomial<V>,
    g: &Polynomial<V>,
    variable: V,
    budget: &PolyBudget,
    control: &CheckControl,
) -> Result<Polynomial<V>, PolyError<V>>
where
    V: Copy + Eq + Ord + Hash,
{
    let m = f.degree_in(variable);
    let n = g.degree_in(variable);
    if f.is_zero() && g.is_zero() {
        return zero_poly(budget, control);
    }
    if f.is_zero() {
        return if n == 0 {
            one_poly(budget, control)
        } else {
            zero_poly(budget, control)
        };
    }
    if g.is_zero() {
        return if m == 0 {
            one_poly(budget, control)
        } else {
            zero_poly(budget, control)
        };
    }
    if m == 0 {
        return f.power(n, budget, control);
    }
    if n == 0 {
        return g.power(m, budget, control);
    }
    if m < n {
        let swapped = resultant_recursion(g, f, variable, budget, control)?;
        return if (m & 1) == 1 && (n & 1) == 1 {
            Ok(swapped.negate())
        } else {
            Ok(swapped)
        };
    }
    let g_view = g.view(variable, budget, control)?;
    let b = g_view
        .leading_coefficient()
        .expect("a nonzero g has a leading coefficient in the variable")
        .clone();
    let (_, r, power) = f.pseudo_division(g, variable, budget, control)?;
    if r.is_zero() {
        return zero_poly(budget, control);
    }
    let sub = resultant_recursion(g, &r, variable, budget, control)?;
    let d = r.degree_in(variable);
    let exponent = (m as i128) - (power as i128) * (n as i128) - (d as i128);
    let scaled = if exponent >= 0 {
        let b_pow = b.power(exponent as u32, budget, control)?;
        sub.multiply(&b_pow, budget, control)?
    } else {
        let b_pow = b.power((-exponent) as u32, budget, control)?;
        sub.exact_division(&b_pow, variable, budget, control)?
    };
    if (m & 1) == 1 && (n & 1) == 1 {
        return Ok(scaled.negate());
    }
    Ok(scaled)
}

/// The discriminant of `f` in `variable`:
/// `(-1) ^ (m (m - 1) / 2) * res(f, f') / leading(f)` with `m = deg(f)`, divided by
/// the leading coefficient exactly. For `m < 2` the constant one is returned, the
/// convention for a polynomial with no multiple root.
pub(crate) fn discriminant<V>(
    f: &Polynomial<V>,
    variable: V,
    budget: &PolyBudget,
    control: &CheckControl,
) -> Result<Polynomial<V>, PolyError<V>>
where
    V: Copy + Eq + Ord + Hash,
{
    control.poll().map_err(PolyError::Stopped)?;
    if f.total_degree() > budget.max_degree {
        return Err(PolyError::Incomplete {
            bound: Bound::Degree,
            operation: Operation::Discriminant,
        });
    }
    if f.term_count() as u64 > budget.max_work {
        return Err(PolyError::Incomplete {
            bound: Bound::Work,
            operation: Operation::Discriminant,
        });
    }
    if f.term_count() > budget.max_monomials {
        return Err(PolyError::Incomplete {
            bound: Bound::Monomials,
            operation: Operation::Discriminant,
        });
    }
    if f.max_coeff_bits() > budget.max_coeff_bits {
        return Err(PolyError::Incomplete {
            bound: Bound::CoeffBits,
            operation: Operation::Discriminant,
        });
    }
    let m = f.degree_in(variable);
    if m < 2 {
        return one_poly(budget, control);
    }
    let f_prime = f.partial_derivative(variable, budget, control)?;
    let res = resultant(f, &f_prime, variable, budget, control)?;
    let f_view = f.view(variable, budget, control)?;
    let lc = f_view
        .leading_coefficient()
        .expect("a degree-at-least-two f has a leading coefficient in the variable")
        .clone();
    let disc = res.exact_division(&lc, variable, budget, control)?;
    if m % 4 == 2 || m % 4 == 3 {
        return Ok(disc.negate());
    }
    Ok(disc)
}

#[cfg(test)]
mod tests;
