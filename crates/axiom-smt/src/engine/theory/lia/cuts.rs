//! Integer cuts from equality elimination over integer variables.
//!
//! The asserted equalities are solved by unimodular steps: an equation with a unit coefficient defines its
//! variable, and otherwise a fresh integer symbol replaces the variable with the smallest coefficient, which
//! reduces the other coefficients modulo it. Every asserted inequality is then rewritten over the remaining
//! symbols. Each rewritten row is, over the original variables, the inequality plus a rational combination of
//! equalities; when its integer coefficients share a factor that does not divide its bound, dividing and
//! rounding the bound gives a cut. An equation whose coefficients share a factor that does not divide its
//! constant gives the two opposite cuts of a divisibility contradiction.
//!
//! When that rounding finds nothing, the variables whose coefficients the largest coefficients do not
//! divide are replaced by their single-variable bounds first, as the mixed-integer rounding of a bounded
//! remainder does: `x - 2^32 q >= 0` with `x <= 2^32 - 1` gives `2^32 q <= 2^32 - 1`, so `q <= 0`.
//!
//! Every cut records the combination of asserted constraints it rounds, so a checker can rebuild it.

use std::collections::BTreeMap;

use rug::ops::DivRounding as _;
use rug::{Integer, Rational};

use super::work_poll::WorkPoll;
use crate::check_control::StopReason;

/// Coefficients wider than this abandon the elimination.
const MAX_BITS: u32 = 512;
/// Elimination steps per equality before the elimination is abandoned.
const STEPS_PER_EQUALITY: usize = 64;
/// The largest coefficient magnitudes of a combination tried as the divisor of a bound substitution.
const SUBSTITUTION_DIVISORS: usize = 4;

/// `terms . x <= value` (an inequality) or `terms . x = value` (an equality) over problem variables.
pub(in crate::engine::theory) struct Constraint {
    pub(in crate::engine::theory) terms: Vec<(u32, Rational)>,
    pub(in crate::engine::theory) value: Rational,
}

/// `terms . x <= bound`: the rounding of `multiplier * inequality + sum(m_j * equality_j)`.
#[derive(Debug)]
pub(in crate::engine::theory) struct Cut {
    pub(in crate::engine::theory) terms: Vec<(u32, Integer)>,
    pub(in crate::engine::theory) bound: Integer,
    /// The inequalities and their positive multipliers: the one the cut rounds, then the single-variable
    /// bounds substituted into it.
    pub(in crate::engine::theory) inequalities: Vec<(usize, Rational)>,
    /// Signed multipliers of equalities.
    pub(in crate::engine::theory) equalities: Vec<(usize, Rational)>,
}

/// A symbol: an original variable, or a fresh integer above every original.
type Symbol = u64;

#[derive(Clone)]
struct Equation {
    coefficients: BTreeMap<Symbol, Integer>,
    constant: Integer,
    /// The equation, as an affine function over the originals, is `sum(p_j * (e_j - c_j))`.
    provenance: BTreeMap<usize, Rational>,
}

/// `symbol = expression + constant`, which over the originals differs from `sum(p_j * (e_j - c_j))` by zero.
struct Substitution {
    expression: BTreeMap<Symbol, Integer>,
    constant: Integer,
    provenance: BTreeMap<usize, Rational>,
}

fn add_scaled(
    target: &mut BTreeMap<usize, Rational>,
    source: &BTreeMap<usize, Rational>,
    factor: &Rational,
) {
    for (index, multiplier) in source {
        let entry = target.entry(*index).or_default();
        *entry += Rational::from(multiplier * factor);
        if *entry == 0 {
            target.remove(index);
        }
    }
}

fn too_wide(value: &Integer) -> bool {
    value.significant_bits() > MAX_BITS
}

/// Integer coefficients for `terms . x (rel) value` scaled by a positive factor; returns the factor too.
fn scaled(
    terms: &[(u32, Rational)],
    value: &Rational,
) -> (BTreeMap<Symbol, Integer>, Rational, Rational) {
    let mut denominators = Integer::from(1);
    for (_, coefficient) in terms {
        denominators.lcm_mut(coefficient.denom());
    }
    let mut coefficients = BTreeMap::new();
    for (variable, coefficient) in terms {
        if *coefficient == 0 {
            continue;
        }
        let product = Rational::from(coefficient * &denominators);
        *coefficients.entry(Symbol::from(*variable)).or_default() += product.numer();
    }
    coefficients.retain(|_, coefficient: &mut Integer| *coefficient != 0);
    let factor = Rational::from(denominators);
    (coefficients, Rational::from(value * &factor), factor)
}

struct Elimination {
    substitutions: BTreeMap<Symbol, Substitution>,
    next: Symbol,
}

impl Elimination {
    /// Rewrites `coefficients . s - constant` over free symbols, adjusting its provenance.
    fn apply(
        &self,
        coefficients: &mut BTreeMap<Symbol, Integer>,
        constant: &mut Integer,
        provenance: &mut BTreeMap<usize, Rational>,
    ) {
        let eliminated: Vec<_> = coefficients
            .keys()
            .filter(|symbol| self.substitutions.contains_key(symbol))
            .copied()
            .collect();
        for symbol in eliminated {
            let coefficient = coefficients.remove(&symbol).expect("an eliminated symbol");
            let substitution = &self.substitutions[&symbol];
            for (other, value) in &substitution.expression {
                let entry = coefficients.entry(*other).or_default();
                *entry += Integer::from(&coefficient * value);
                if *entry == 0 {
                    coefficients.remove(other);
                }
            }
            *constant -= Integer::from(&coefficient * &substitution.constant);
            add_scaled(
                provenance,
                &substitution.provenance,
                &-Rational::from(&coefficient),
            );
        }
    }

    fn define(&mut self, symbol: Symbol, substitution: Substitution) {
        for held in self.substitutions.values_mut() {
            let Some(coefficient) = held.expression.remove(&symbol) else {
                continue;
            };
            for (other, value) in &substitution.expression {
                let entry = held.expression.entry(*other).or_default();
                *entry += Integer::from(&coefficient * value);
                if *entry == 0 {
                    held.expression.remove(other);
                }
            }
            held.constant += Integer::from(&coefficient * &substitution.constant);
            add_scaled(
                &mut held.provenance,
                &substitution.provenance,
                &Rational::from(&coefficient),
            );
        }
        self.substitutions.insert(symbol, substitution);
    }
}

enum Eliminated {
    Solved(Elimination),
    /// An equation whose coefficients share a factor that does not divide its constant.
    Indivisible(BTreeMap<usize, Rational>),
    Abandoned,
}

fn eliminate(equalities: &[Constraint], work: &mut WorkPoll<'_>) -> Result<Eliminated, StopReason> {
    let mut elimination = Elimination {
        substitutions: BTreeMap::new(),
        next: Symbol::from(u32::MAX) + 1,
    };
    let mut pending = Vec::with_capacity(equalities.len());
    for (index, equality) in equalities.iter().enumerate().rev() {
        let (coefficients, constant, factor) = scaled(&equality.terms, &equality.value);
        let provenance = BTreeMap::from([(index, factor)]);
        if *constant.denom() != 1 {
            return Ok(Eliminated::Indivisible(provenance));
        }
        pending.push(Equation {
            coefficients,
            constant: constant.numer().clone(),
            provenance,
        });
    }
    let mut steps = equalities.len().saturating_mul(STEPS_PER_EQUALITY);
    while let Some(mut equation) = pending.pop() {
        work.tick()?;
        if steps == 0 {
            return Ok(Eliminated::Abandoned);
        }
        steps -= 1;
        elimination.apply(
            &mut equation.coefficients,
            &mut equation.constant,
            &mut equation.provenance,
        );
        if equation.coefficients.is_empty() {
            // A trivial or rationally false equation: the relaxation already decides it.
            continue;
        }
        let mut divisor = Integer::new();
        for coefficient in equation.coefficients.values() {
            divisor.gcd_mut(coefficient);
        }
        if !equation.constant.is_divisible(&divisor) {
            return Ok(Eliminated::Indivisible(equation.provenance));
        }
        for coefficient in equation.coefficients.values_mut() {
            coefficient.div_exact_mut(&divisor);
        }
        equation.constant.div_exact_mut(&divisor);
        let inverse = Rational::from((Integer::from(1), divisor));
        for multiplier in equation.provenance.values_mut() {
            *multiplier *= &inverse;
        }
        let (&symbol, pivot) = equation
            .coefficients
            .iter()
            .min_by(|left, right| left.1.cmp_abs(right.1).then(left.0.cmp(right.0)))
            .expect("a nonconstant equation");
        if pivot.is_negative() {
            for coefficient in equation.coefficients.values_mut() {
                *coefficient = -std::mem::take(coefficient);
            }
            equation.constant = -std::mem::take(&mut equation.constant);
            for multiplier in equation.provenance.values_mut() {
                *multiplier = -std::mem::take(multiplier);
            }
        }
        let pivot = equation.coefficients[&symbol].clone();
        if equation
            .coefficients
            .values()
            .chain(std::iter::once(&equation.constant))
            .any(too_wide)
        {
            return Ok(Eliminated::Abandoned);
        }
        if pivot == 1 {
            let expression = equation
                .coefficients
                .iter()
                .filter(|(other, _)| **other != symbol)
                .map(|(other, coefficient)| (*other, Integer::from(-coefficient)))
                .collect();
            elimination.define(
                symbol,
                Substitution {
                    expression,
                    constant: equation.constant,
                    provenance: equation.provenance,
                },
            );
        } else {
            // symbol = fresh - sum(floor(a_i / pivot) * s_i): an identity that defines `fresh`.
            let fresh = elimination.next;
            elimination.next += 1;
            let mut expression = BTreeMap::from([(fresh, Integer::from(1))]);
            for (other, coefficient) in &equation.coefficients {
                if *other == symbol {
                    continue;
                }
                let quotient = coefficient.clone().div_floor(&pivot);
                if quotient != 0 {
                    expression.insert(*other, -quotient);
                }
            }
            elimination.define(
                symbol,
                Substitution {
                    expression,
                    constant: Integer::new(),
                    provenance: BTreeMap::new(),
                },
            );
            pending.push(equation);
        }
    }
    Ok(Eliminated::Solved(elimination))
}

/// The rounding of `multiplier * inequality + sum(m_j * equality_j)` over the originals, when its integer
/// coefficients' gcd does not divide its bound.
fn rounded(
    inequality: Option<(usize, &Rational)>,
    equalities: &BTreeMap<usize, Rational>,
    inequalities: &[Constraint],
    equality_rows: &[Constraint],
) -> Option<Cut> {
    let mut coefficients: BTreeMap<u32, Rational> = BTreeMap::new();
    let mut bound = Rational::new();
    let rows = inequality
        .map(|(index, multiplier)| (&inequalities[index], multiplier))
        .into_iter()
        .chain(
            equalities
                .iter()
                .map(|(index, multiplier)| (&equality_rows[*index], multiplier)),
        );
    for (row, multiplier) in rows {
        for (variable, coefficient) in &row.terms {
            *coefficients.entry(*variable).or_default() += Rational::from(coefficient * multiplier);
        }
        bound += Rational::from(&row.value * multiplier);
    }
    coefficients.retain(|_, coefficient| *coefficient != 0);
    let mut divisor = Integer::new();
    for coefficient in coefficients.values() {
        if *coefficient.denom() != 1 {
            return None;
        }
        divisor.gcd_mut(coefficient.numer());
    }
    if divisor == 0 {
        return None;
    }
    let scaled = bound / &divisor;
    if *scaled.denom() == 1 {
        return None;
    }
    Some(Cut {
        terms: coefficients
            .into_iter()
            .map(|(variable, coefficient)| {
                (variable, Integer::from(coefficient.numer() / &divisor))
            })
            .collect(),
        bound: scaled.floor().numer().clone(),
        inequalities: inequality
            .map(|(index, multiplier)| (index, multiplier.clone()))
            .into_iter()
            .collect(),
        equalities: equalities
            .iter()
            .map(|(index, multiplier)| (*index, multiplier.clone()))
            .collect(),
    })
}

/// The cuts of `inequalities` and `equalities`, every variable of which is an integer.
pub(in crate::engine::theory) fn cuts(
    inequalities: &[Constraint],
    equalities: &[Constraint],
    work: &mut WorkPoll<'_>,
) -> Result<Vec<Cut>, StopReason> {
    if equalities.is_empty() {
        return Ok(Vec::new());
    }
    let elimination = match eliminate(equalities, work)? {
        Eliminated::Solved(elimination) => elimination,
        Eliminated::Indivisible(provenance) => {
            let negated: BTreeMap<_, _> = provenance
                .iter()
                .map(|(index, multiplier)| (*index, Rational::from(-multiplier)))
                .collect();
            return Ok([&provenance, &negated]
                .into_iter()
                .filter_map(|combination| rounded(None, combination, inequalities, equalities))
                .collect());
        }
        Eliminated::Abandoned => return Ok(Vec::new()),
    };
    let simple = simple_bounds(inequalities);
    let mut cuts = Vec::new();
    for (index, inequality) in inequalities.iter().enumerate() {
        work.tick()?;
        let (mut coefficients, constant, factor) = scaled(&inequality.terms, &inequality.value);
        let mut constant = constant.floor().numer().clone();
        let mut provenance = BTreeMap::new();
        elimination.apply(&mut coefficients, &mut constant, &mut provenance);
        if coefficients.values().any(too_wide) {
            continue;
        }
        if let Some(cut) = rounded(
            Some((index, &factor)),
            &provenance,
            inequalities,
            equalities,
        ) {
            cuts.push(cut);
        } else if let Some(cut) = substituted(
            index,
            &factor,
            &provenance,
            inequalities,
            equalities,
            &simple,
        ) {
            cuts.push(cut);
        }
    }
    Ok(cuts)
}

/// A single-variable inequality `coefficient * v <= value`, the tightest of its side.
struct SimpleBound {
    index: usize,
    coefficient: Rational,
    value: Rational,
}

impl SimpleBound {
    fn limit(&self) -> Rational {
        Rational::from(&self.value / &self.coefficient)
    }
}

/// The tightest single-variable upper and lower bound of every variable among `inequalities`.
fn simple_bounds(inequalities: &[Constraint]) -> BTreeMap<u32, [Option<SimpleBound>; 2]> {
    let mut simple: BTreeMap<u32, [Option<SimpleBound>; 2]> = BTreeMap::new();
    for (index, inequality) in inequalities.iter().enumerate() {
        let [(variable, coefficient)] = inequality.terms.as_slice() else {
            continue;
        };
        if *coefficient == 0 {
            continue;
        }
        let bound = SimpleBound {
            index,
            coefficient: coefficient.clone(),
            value: inequality.value.clone(),
        };
        let upper = *coefficient > 0;
        let slot = &mut simple.entry(*variable).or_default()[usize::from(!upper)];
        let tighter = slot.as_ref().is_none_or(|held| {
            if upper {
                bound.limit() < held.limit()
            } else {
                bound.limit() > held.limit()
            }
        });
        if tighter {
            *slot = Some(bound);
        }
    }
    simple
}

/// The rounding of `multiplier * inequality + sum(m_j * equality_j)` after the variables whose coefficients a
/// divisor does not divide are replaced by their bounds, for the largest coefficients as divisors.
fn substituted(
    index: usize,
    multiplier: &Rational,
    equalities: &BTreeMap<usize, Rational>,
    inequality_rows: &[Constraint],
    equality_rows: &[Constraint],
    simple: &BTreeMap<u32, [Option<SimpleBound>; 2]>,
) -> Option<Cut> {
    let mut coefficients: BTreeMap<u32, Rational> = BTreeMap::new();
    let mut bound = Rational::new();
    let rows = std::iter::once((&inequality_rows[index], multiplier)).chain(
        equalities
            .iter()
            .map(|(index, multiplier)| (&equality_rows[*index], multiplier)),
    );
    for (row, multiplier) in rows {
        for (variable, coefficient) in &row.terms {
            *coefficients.entry(*variable).or_default() += Rational::from(coefficient * multiplier);
        }
        bound += Rational::from(&row.value * multiplier);
    }
    coefficients.retain(|_, coefficient| *coefficient != 0);
    if coefficients
        .values()
        .any(|coefficient| *coefficient.denom() != 1 || too_wide(coefficient.numer()))
    {
        return None;
    }
    let mut divisors: Vec<Integer> = coefficients
        .values()
        .map(|coefficient| Integer::from(coefficient.numer().abs_ref()))
        .filter(|magnitude| *magnitude > 1)
        .collect();
    divisors.sort_unstable_by(|a, b| b.cmp(a));
    divisors.dedup();
    for candidate in divisors.into_iter().take(SUBSTITUTION_DIVISORS) {
        let mut kept = BTreeMap::new();
        let mut divisor = Integer::new();
        let mut substituted_bound = bound.clone();
        let mut premises = vec![(index, multiplier.clone())];
        let mut complete = true;
        for (variable, coefficient) in &coefficients {
            if coefficient.numer().is_divisible(&candidate) {
                divisor.gcd_mut(coefficient.numer());
                kept.insert(*variable, coefficient.numer().clone());
                continue;
            }
            // A positive coefficient is bounded below by the variable's lower bound, a negative one by its
            // upper bound; the bound row enters with the multiplier that cancels the variable.
            let side = usize::from(*coefficient > 0);
            let Some(row) = simple.get(variable).and_then(|sides| sides[side].as_ref()) else {
                complete = false;
                break;
            };
            let factor = Rational::from(coefficient / &row.coefficient).abs();
            substituted_bound += Rational::from(&row.value * &factor);
            premises.push((row.index, factor));
        }
        if !complete || kept.is_empty() || divisor <= 1 {
            continue;
        }
        let scaled = Rational::from(&substituted_bound / &divisor);
        if *scaled.denom() == 1 {
            continue;
        }
        return Some(Cut {
            terms: kept
                .into_iter()
                .map(|(variable, coefficient)| (variable, coefficient / &divisor))
                .collect(),
            bound: scaled.floor().numer().clone(),
            inequalities: premises,
            equalities: equalities
                .iter()
                .map(|(index, multiplier)| (*index, multiplier.clone()))
                .collect(),
        });
    }
    None
}

#[cfg(test)]
#[path = "cuts_tests.rs"]
mod tests;
