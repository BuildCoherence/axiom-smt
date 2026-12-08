//! Gomory fractional cuts read off a simplex tableau row.
//!
//! A basic variable's row `x_B = sum a_j x_j` is an identity over the problem variables. Scaling each row
//! variable to its primitive integer form `y_j = s_j x_j` gives `y_B = sum α_j y_j` with `α_j = s_B a_j / s_j`.
//! Each non-basic `y_j` whose coefficient is fractional sits at a bound: `y_j = s_j l_j + z_j` at a lower bound,
//! `y_j = s_j u_j - z_j` at an upper one, with `z_j >= 0`. With `g_j` the fractional part of `-α_j` at a lower
//! bound and of `α_j` at an upper one, the combination of the bounds with multipliers `g_j s_j` differs from
//! `y_B` by an integer combination of the `y_j`, so its coefficients are integers, and its rounding is the cut
//! `sum g_j z_j >= frac(s_B x_B)`, which the current point violates whenever `s_B x_B` is fractional. A checker
//! rebuilds the cut as it does any other: the rounding of a nonnegative combination of asserted bounds.

use std::collections::BTreeMap;

use rug::{Integer, Rational};

use super::cuts::{Constraint, Cut};
use super::work_poll::WorkPoll;
use crate::check_control::StopReason;
use crate::engine::lra::atoms::AtomTable;
use crate::engine::lra::tableau::Side;
use crate::exact::ExactInteger;

/// Coefficients wider than this abandon the cut.
const MAX_BITS: u32 = 512;
/// The rows read for cuts in one round.
const TABLEAU_CUTS: usize = 8;
/// The rounds of cuts one search reads, each over the tableau the previous round's cuts leave.
pub(in crate::engine::theory) const ROUNDS: usize = 16;
/// The pivots past which a search reads no further round: rounds pay off on small tableaux.
pub(in crate::engine::theory) const ROUND_PIVOTS: usize = 200;
/// The tableau variables, summed over rounds, past which a search reads no further round.
pub(in crate::engine::theory) const ROUND_VARIABLES: usize = 4096;

/// The asserted bound a non-basic row variable sits at.
#[derive(Clone, Copy, Debug)]
pub(in crate::engine::theory) enum RowBound {
    /// An inequality, as listed, at the variable's lower bound (`upper` false) or upper bound.
    Inequality { index: usize, upper: bool },
    /// An equality, as listed, read as the variable's lower bound (`upper` false) or upper bound.
    Equality { index: usize, upper: bool },
}

impl RowBound {
    fn upper(self) -> bool {
        match self {
            Self::Inequality { upper, .. } | Self::Equality { upper, .. } => upper,
        }
    }
}

/// A non-basic variable of a row: its coefficient, the factor taking it to its primitive integer form, and the
/// bound it sits at, if any.
pub(in crate::engine::theory) struct RowEntry {
    pub(in crate::engine::theory) coefficient: Rational,
    pub(in crate::engine::theory) scale: Rational,
    pub(in crate::engine::theory) bound: Option<RowBound>,
}

/// The factor taking `terms` to its primitive integer form: coprime integer coefficients.
pub(in crate::engine::theory) fn primitive_scale(terms: &[Rational]) -> Option<Rational> {
    let mut denominators = Integer::from(1);
    for coefficient in terms {
        denominators.lcm_mut(coefficient.denom());
    }
    let mut divisor = Integer::new();
    for coefficient in terms {
        let scaled = Rational::from(coefficient * &denominators);
        divisor.gcd_mut(scaled.numer());
    }
    (divisor != 0).then(|| Rational::from((denominators, divisor)))
}

fn fractional(value: &Rational) -> Rational {
    value - value.clone().floor()
}

/// The Gomory cut of the row of a basic variable with value `value` and primitive scale `scale`, or `None` when
/// its scaled value is an integer, a fractional entry sits at no listed bound, or the cut's coefficients
/// are too wide.
pub(in crate::engine::theory) fn gomory(
    value: &Rational,
    scale: &Rational,
    entries: &[RowEntry],
    inequalities: &[Constraint],
    equalities: &[Constraint],
) -> Option<Cut> {
    if Rational::from(value * scale).denom() == &1 {
        return None;
    }
    let mut cut_inequalities = Vec::new();
    let mut cut_equalities = Vec::new();
    let mut coefficients: BTreeMap<u32, Rational> = BTreeMap::new();
    let mut constant = Rational::new();
    for entry in entries {
        let alpha = Rational::from(scale * &entry.coefficient) / &entry.scale;
        if alpha.denom() == &1 {
            continue;
        }
        let bound = entry.bound?;
        let fraction = if bound.upper() {
            fractional(&alpha)
        } else {
            fractional(&-alpha)
        };
        let multiplier = fraction * &entry.scale;
        let (constraint, signed) = match bound {
            RowBound::Inequality { index, .. } => {
                cut_inequalities.push((index, multiplier.clone()));
                (inequalities.get(index)?, multiplier)
            }
            RowBound::Equality { index, upper } => {
                let signed = if upper { multiplier } else { -multiplier };
                cut_equalities.push((index, signed.clone()));
                (equalities.get(index)?, signed)
            }
        };
        for (variable, coefficient) in &constraint.terms {
            *coefficients.entry(*variable).or_default() += Rational::from(coefficient * &signed);
        }
        constant += Rational::from(&constraint.value * &signed);
    }
    coefficients.retain(|_, coefficient| *coefficient != 0);
    let mut divisor = Integer::new();
    for coefficient in coefficients.values() {
        if coefficient.denom() != &1 || coefficient.numer().significant_bits() > MAX_BITS {
            return None;
        }
        divisor.gcd_mut(coefficient.numer());
    }
    if divisor == 0 {
        return None;
    }
    let terms = coefficients
        .into_iter()
        .map(|(variable, coefficient)| {
            (
                variable,
                coefficient.into_numer_denom().0.div_exact(&divisor),
            )
        })
        .collect();
    let bound = (constant / Rational::from(divisor))
        .floor()
        .into_numer_denom()
        .0;
    Some(Cut {
        terms,
        bound,
        inequalities: cut_inequalities,
        equalities: cut_equalities,
    })
}

/// The Gomory cuts of the rows of fractional basic variables, the shortest rows first. `inequalities` and
/// `equalities` are the asserted non-strict constraints, listed with their bound tags; an equality's tags are
/// its lower and upper bounds.
pub(in crate::engine::theory) fn tableau_cuts(
    table: &AtomTable,
    inequalities: &[Constraint],
    inequality_tags: &[u32],
    equalities: &[Constraint],
    equality_tags: &[(u32, u32)],
    work: &mut WorkPoll<'_>,
) -> Result<Vec<Cut>, StopReason> {
    let tableau = table.tableau();
    let mut by_tag = BTreeMap::new();
    for (index, &tag) in inequality_tags.iter().enumerate() {
        work.tick()?;
        let upper = table
            .bound(tag)
            .is_some_and(|bound| bound.side == Side::Upper);
        by_tag.insert(tag, RowBound::Inequality { index, upper });
    }
    for (index, &(lower, upper)) in equality_tags.iter().enumerate() {
        work.tick()?;
        by_tag.insert(
            lower,
            RowBound::Equality {
                index,
                upper: false,
            },
        );
        by_tag.insert(upper, RowBound::Equality { index, upper: true });
    }
    let scale = |variable: u32| match tableau.definition(variable) {
        None => Some(Rational::from(1)),
        Some(terms) => {
            let coefficients: Vec<Rational> =
                terms.map(|(_, coefficient)| coefficient.to_rug()).collect();
            primitive_scale(&coefficients)
        }
    };
    let mut rows = Vec::new();
    for (basic, value) in tableau.real_basic_values() {
        work.tick()?;
        // A primitive scale is an integer (a normalized row leads with coefficient one), so an integer value
        // stays an integer when scaled.
        if value.denominator() == ExactInteger::from(1) {
            continue;
        }
        let value = value.to_rug();
        let Some(basic_scale) = scale(basic) else {
            continue;
        };
        if Rational::from(&value * &basic_scale).denom() == &1 {
            continue;
        }
        let length = tableau.row_entries(basic).map_or(0, Iterator::count);
        rows.push((length, basic, value, basic_scale));
    }
    rows.sort_by(|left, right| (left.0, left.1).cmp(&(right.0, right.1)));
    let mut found = Vec::new();
    for (_, basic, value, basic_scale) in rows {
        if found.len() >= TABLEAU_CUTS {
            break;
        }
        let Some(row) = tableau.row_entries(basic) else {
            continue;
        };
        let mut entries = Vec::new();
        for (variable, coefficient) in row {
            work.tick()?;
            let Some(entry_scale) = scale(variable) else {
                entries.clear();
                break;
            };
            let bound = tableau
                .tight_bound(variable)
                .and_then(|(_, tag)| by_tag.get(&tag).copied());
            entries.push((
                variable,
                RowEntry {
                    coefficient: coefficient.to_rug(),
                    scale: entry_scale,
                    bound,
                },
            ));
        }
        if entries.is_empty() {
            continue;
        }
        entries.sort_by_key(|(variable, _)| *variable);
        let entries: Vec<RowEntry> = entries.into_iter().map(|(_, entry)| entry).collect();
        if let Some(cut) = gomory(&value, &basic_scale, &entries, inequalities, equalities) {
            found.push(cut);
        }
    }
    Ok(found)
}

#[cfg(test)]
#[path = "gomory_tests.rs"]
mod tests;
