//! A model search for Real-lane originals whose abstraction keeps proposing spurious models.
//!
//! Symbols are assigned in table order, as in cylindrical sampling: a Boolean symbol takes each
//! truth value, a Real symbol a sample point of each cell that the real roots of the atom
//! polynomials cut, once the symbols before it make those polynomials univariate in it. A partial
//! assignment under which an assertion is already false is abandoned. When these passes cannot run
//! or find nothing, a local search starts from the preferred values and jumps one symbol of a false
//! comparison at a time to a sample point of a cell of that comparison. The search only proposes: a
//! model is published after the exact evaluation of every assertion, and a failed search publishes
//! nothing.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use rug::ops::Pow;
use rug::Rational;

use super::refinement::{value_at, values, Value};
use crate::certify::real_eval::{
    RealEvalValue, RealNode, RealNodeKind as K, RealRational, RealRoot, RealSort,
};
use crate::check_control::CheckControl;

/// Symbols the search assigns at most; beyond it the cells multiply past use.
pub(super) const SEARCH_SYMBOLS: usize = 8;
/// Largest source table inspected by the bounded early substitution pass.
pub(super) const SUBSTITUTION_SOURCE_SYMBOLS: usize =
    SEARCH_SYMBOLS + substitution::SUBSTITUTION_DEFINITIONS;
/// Partial assignments one cylindrical search pass evaluates at most, and full ones the jump
/// pass evaluates.
const SEARCH_STEPS: usize = 4_096;
const EARLY_SUBSTITUTION_WORK: usize = 100_000;
/// Total degree of an atom polynomial at most.
const SEARCH_DEGREE: u32 = 64;
/// Terms of an atom polynomial at most.
const SEARCH_TERMS: usize = 4_096;
/// Halvings of one root-isolating interval at most.
const SEARCH_HALVINGS: usize = 256;
/// Moves after which a jumped symbol may jump again.
const JUMP_TABU: usize = 3;
/// Failing clauses one jump draws its moves from at most.
const JUMP_CLAUSES: usize = 4;

/// A sparse polynomial: each monomial is its (symbol, exponent) pairs in symbol order.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Polynomial(pub(super) BTreeMap<Vec<(u32, u32)>, Rational>);

impl Polynomial {
    fn constant(value: Rational) -> Self {
        let mut terms = BTreeMap::new();
        if value != 0 {
            terms.insert(Vec::new(), value);
        }
        Self(terms)
    }

    fn symbol(symbol: u32) -> Self {
        Self(BTreeMap::from([(vec![(symbol, 1)], Rational::from(1))]))
    }

    pub(super) fn add(&self, other: &Self, sign: i32) -> Self {
        let mut result = self.clone();
        result.accumulate(other, sign);
        result
    }

    fn accumulate(&mut self, other: &Self, sign: i32) {
        for (monomial, coefficient) in &other.0 {
            let entry = self.0.entry(monomial.clone()).or_default();
            *entry += Rational::from(coefficient * sign);
            if *entry == 0 {
                self.0.remove(monomial);
            }
        }
    }

    fn mul(&self, other: &Self) -> Option<Self> {
        let mut terms: BTreeMap<Vec<(u32, u32)>, Rational> = BTreeMap::new();
        for (left, a) in &self.0 {
            for (right, b) in &other.0 {
                let mut monomial: BTreeMap<u32, u32> = left.iter().copied().collect();
                for &(symbol, exponent) in right {
                    *monomial.entry(symbol).or_insert(0) += exponent;
                }
                if monomial.values().sum::<u32>() > SEARCH_DEGREE {
                    return None;
                }
                let entry = terms.entry(monomial.into_iter().collect()).or_default();
                *entry += Rational::from(a * b);
            }
            if terms.len() > SEARCH_TERMS {
                return None;
            }
        }
        terms.retain(|_, coefficient| *coefficient != 0);
        Some(Self(terms))
    }

    fn scale(&self, factor: &Rational) -> Self {
        Self(
            self.0
                .iter()
                .map(|(monomial, coefficient)| {
                    (monomial.clone(), Rational::from(coefficient * factor))
                })
                .collect(),
        )
    }

    fn contains(&self, symbol: u32) -> bool {
        self.0
            .keys()
            .any(|monomial| monomial.iter().any(|&(other, _)| other == symbol))
    }

    fn value(
        &self,
        assigned: &[Rational],
        bits: usize,
        control: &CheckControl,
    ) -> Option<Rational> {
        let fits = |value: &Rational| {
            value.numer().significant_bits() as usize <= bits
                && value.denom().significant_bits() as usize <= bits
        };
        let mut total = Rational::new();
        for (monomial, coefficient) in &self.0 {
            control.poll().ok()?;
            let mut value = coefficient.clone();
            if !fits(&value) {
                return None;
            }
            for &(symbol, exponent) in monomial {
                let base = assigned.get(symbol as usize)?;
                for _ in 0..exponent {
                    control.poll().ok()?;
                    value *= base;
                    if !fits(&value) {
                        return None;
                    }
                }
            }
            total += value;
            if !fits(&total) {
                return None;
            }
        }
        Some(total)
    }

    /// Each symbol with its highest exponent, in symbol order.
    pub(super) fn degrees(&self) -> BTreeMap<u32, u32> {
        let mut degrees = BTreeMap::new();
        for &(symbol, exponent) in self.0.keys().flatten() {
            let degree = degrees.entry(symbol).or_insert(0);
            *degree = exponent.max(*degree);
        }
        degrees
    }

    fn last_symbol(&self) -> Option<u32> {
        self.0
            .keys()
            .filter_map(|monomial| monomial.last().map(|&(symbol, _)| symbol))
            .max()
    }

    /// The univariate polynomial in `symbol` (coefficients by ascending degree) once every other
    /// symbol takes its value in `assigned`; `None` when one has none.
    pub(super) fn univariate(&self, symbol: u32, assigned: &[Rational]) -> Option<Vec<Rational>> {
        let mut coefficients: Vec<Rational> = Vec::new();
        for (monomial, coefficient) in &self.0 {
            let mut value = coefficient.clone();
            let mut degree = 0usize;
            for &(other, exponent) in monomial {
                if other == symbol {
                    degree = usize::try_from(exponent).ok()?;
                } else {
                    let base = assigned.get(usize::try_from(other).ok()?)?;
                    value *= Rational::from(base.pow(i32::try_from(exponent).ok()?));
                }
            }
            if coefficients.len() <= degree {
                coefficients.resize(degree + 1, Rational::new());
            }
            coefficients[degree] += value;
        }
        Some(trimmed(coefficients))
    }
}

/// The polynomial of every Real arithmetic node built from symbols, numerals, sums, differences,
/// products and quotients by a nonzero constant; `None` for any other node or past the caps.
pub(super) fn polynomials(
    nodes: &[RealNode],
    control: &CheckControl,
) -> Option<Vec<Option<Polynomial>>> {
    polynomials_with_integers(nodes, false, control)
}

pub(super) fn integer_polynomials(
    nodes: &[RealNode],
    control: &CheckControl,
) -> Option<Vec<Option<Polynomial>>> {
    polynomials_with_integers(nodes, true, control)
}

fn polynomials_with_integers(
    nodes: &[RealNode],
    integers: bool,
    control: &CheckControl,
) -> Option<Vec<Option<Polynomial>>> {
    control.poll().ok()?;
    let mut polynomials: Vec<Option<Polynomial>> = Vec::with_capacity(nodes.len());
    for node in nodes {
        control.poll().ok()?;
        let operands: Option<Vec<&Polynomial>> = node
            .args
            .iter()
            .map(|&child| {
                control.poll().ok()?;
                polynomials.get(usize::try_from(child).ok()?)?.as_ref()
            })
            .collect();
        let kind = if integers && node.kind == K::IntNumeral {
            K::RealNumeral
        } else {
            node.kind
        };
        let polynomial = match (kind, operands) {
            _ if node.sort != RealSort::Real && !(integers && node.sort == RealSort::Int) => None,
            (K::Variable(symbol), _) => Some(Polynomial::symbol(symbol)),
            (K::RealNumeral, _) => node.constant.as_ref().map(|value| {
                Polynomial::constant(Rational::from((
                    value.numerator().clone(),
                    value.denominator().clone(),
                )))
            }),
            (K::UnaryMinus, Some(operands)) if operands.len() == 1 => {
                Some(Polynomial::default().add(operands[0], -1))
            }
            (K::Add, Some(operands)) => Some(operands.iter().try_fold(
                Polynomial::default(),
                |mut sum, operand| {
                    control.poll().ok()?;
                    sum.accumulate(operand, 1);
                    Some(sum)
                },
            )?),
            (K::Sub, Some(operands)) => operands.split_first().and_then(|(first, rest)| {
                rest.iter()
                    .try_fold(Polynomial::clone(first), |mut difference, operand| {
                        control.poll().ok()?;
                        difference.accumulate(operand, -1);
                        Some(difference)
                    })
            }),
            (K::Mul, Some(operands)) => operands.iter().try_fold(
                Polynomial::constant(Rational::from(1)),
                |product, operand| {
                    control.poll().ok()?;
                    product.mul(operand)
                },
            ),
            (K::Div, Some(operands)) if operands.len() == 2 => match operands[1].0.get(&Vec::new())
            {
                Some(divisor) if operands[1].0.len() == 1 => {
                    Some(operands[0].scale(&Rational::from(divisor.recip_ref())))
                }
                _ => None,
            },
            _ => None,
        };
        polynomials.push(polynomial);
    }
    control.poll().ok()?;
    Some(polynomials)
}

/// Each arithmetic comparison's node with the difference of each pair it compares.
fn comparisons(
    nodes: &[RealNode],
    polynomials: &[Option<Polynomial>],
) -> Vec<(usize, Vec<Polynomial>)> {
    let mut comparisons = Vec::new();
    for (id, node) in nodes.iter().enumerate() {
        if !matches!(
            node.kind,
            K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual | K::Equal | K::Distinct
        ) {
            continue;
        }
        let operands: Vec<&Polynomial> = node
            .args
            .iter()
            .filter_map(|&child| polynomials.get(usize::try_from(child).ok()?)?.as_ref())
            .collect();
        if operands.len() != node.args.len() {
            continue;
        }
        let mut differences = Vec::new();
        for (index, left) in operands.iter().enumerate() {
            for right in &operands[index + 1..] {
                let difference = left.add(right, -1);
                if difference.last_symbol().is_some() {
                    differences.push(difference);
                }
            }
        }
        comparisons.push((id, differences));
    }
    comparisons
}

/// The distinct differences of every comparison.
fn atoms(comparisons: &[(usize, Vec<Polynomial>)]) -> Vec<Polynomial> {
    let mut atoms: Vec<Polynomial> = Vec::new();
    for difference in comparisons.iter().flat_map(|(_, differences)| differences) {
        if !atoms.contains(difference) {
            atoms.push(difference.clone());
        }
    }
    atoms
}

fn trimmed(mut coefficients: Vec<Rational>) -> Vec<Rational> {
    while coefficients.last().is_some_and(|c| *c == 0) {
        coefficients.pop();
    }
    coefficients
}

fn evaluate(coefficients: &[Rational], point: &Rational) -> Rational {
    coefficients
        .iter()
        .rev()
        .fold(Rational::new(), |value, coefficient| {
            value * point + coefficient
        })
}

fn derivative(coefficients: &[Rational]) -> Vec<Rational> {
    coefficients
        .iter()
        .enumerate()
        .skip(1)
        .map(|(degree, coefficient)| Rational::from(degree) * coefficient)
        .collect()
}

fn product(left: &[Rational], right: &[Rational]) -> Vec<Rational> {
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Rational::new(); left.len() + right.len() - 1];
    for (i, a) in left.iter().enumerate() {
        for (j, b) in right.iter().enumerate() {
            out[i + j] += Rational::from(a * b);
        }
    }
    out
}

fn cell_polynomial(
    restrictions: impl IntoIterator<Item = Vec<Rational>>,
    max_degree: usize,
    control: &CheckControl,
) -> Option<Vec<Rational>> {
    let mut together = vec![Rational::from(1)];
    let mut seen = BTreeSet::new();
    for restricted in restrictions {
        control.poll().ok()?;
        let mut restricted = trimmed(restricted);
        if restricted.len() <= 1 {
            continue;
        }
        let lead = restricted.last().expect("nonconstant restriction").clone();
        for coefficient in &mut restricted {
            control.poll().ok()?;
            *coefficient /= &lead;
        }
        if seen.contains(&restricted) {
            continue;
        }
        if together.len().saturating_add(restricted.len()) - 2 > max_degree {
            break;
        }
        together = product(&together, &restricted);
        seen.insert(restricted);
    }
    Some(together)
}

fn cell_poll(control: Option<&CheckControl>) -> Option<()> {
    if let Some(control) = control {
        control.poll().ok()?;
    }
    Some(())
}

/// The pseudo-remainder of the integer polynomial `dividend` by the nonzero integer polynomial
/// `divisor`: lead(divisor)^k times their remainder, with whether that multiplier is negative.
fn pseudo_remainder(
    dividend: &[Rational],
    divisor: &[Rational],
    control: Option<&CheckControl>,
) -> Option<(Vec<Rational>, bool)> {
    let mut rest: Vec<rug::Integer> = trimmed(dividend.to_vec())
        .iter()
        .map(|c| c.numer().clone())
        .collect();
    let divisor: Vec<&rug::Integer> = divisor.iter().map(Rational::numer).collect();
    let lead = *divisor.last().expect("nonzero divisor");
    let mut negative = false;
    while rest.len() >= divisor.len() && !rest.is_empty() {
        cell_poll(control)?;
        let factor = rest.last().expect("nonempty").clone();
        let shift = rest.len() - divisor.len();
        for coefficient in &mut rest {
            *coefficient *= lead;
        }
        for (degree, coefficient) in divisor.iter().enumerate() {
            cell_poll(control)?;
            rest[shift + degree] -= rug::Integer::from(*coefficient * &factor);
        }
        negative ^= *lead < 0;
        while rest.last().is_some_and(|c| *c == 0) {
            rest.pop();
        }
    }
    Some((rest.into_iter().map(Rational::from).collect(), negative))
}

fn quotient(
    dividend: &[Rational],
    divisor: &[Rational],
    control: Option<&CheckControl>,
) -> Option<Vec<Rational>> {
    let mut rest = trimmed(dividend.to_vec());
    let lead = divisor.last().expect("nonzero divisor");
    let mut out = vec![Rational::new(); rest.len().saturating_sub(divisor.len()) + 1];
    while rest.len() >= divisor.len() && !rest.is_empty() {
        cell_poll(control)?;
        let factor = Rational::from(rest.last().expect("nonempty") / lead);
        let shift = rest.len() - divisor.len();
        for (degree, coefficient) in divisor.iter().enumerate() {
            cell_poll(control)?;
            rest[shift + degree] -= Rational::from(coefficient * &factor);
        }
        out[shift] = factor;
        rest = trimmed(rest);
    }
    Some(trimmed(out))
}

fn gcd(
    left: &[Rational],
    right: &[Rational],
    control: Option<&CheckControl>,
) -> Option<Vec<Rational>> {
    // A greatest common divisor up to a constant factor, through primitive pseudo-remainders.
    let (mut a, mut b) = (
        primitive(trimmed(left.to_vec())),
        primitive(trimmed(right.to_vec())),
    );
    while !b.is_empty() {
        cell_poll(control)?;
        let (r, _) = pseudo_remainder(&a, &b, control)?;
        a = b;
        b = primitive(r);
    }
    Some(a)
}

/// `coefficients` times the positive rational that makes them coprime integers.
fn primitive(coefficients: Vec<Rational>) -> Vec<Rational> {
    let mut denominators = rug::Integer::from(1);
    for coefficient in &coefficients {
        denominators.lcm_mut(coefficient.denom());
    }
    let integers: Vec<rug::Integer> = coefficients
        .iter()
        .map(|coefficient| {
            rug::Integer::from(coefficient.numer() * &denominators) / coefficient.denom()
        })
        .collect();
    let mut divisor = rug::Integer::new();
    for integer in &integers {
        divisor.gcd_mut(integer);
    }
    if divisor == 0 {
        return coefficients;
    }
    integers
        .into_iter()
        .map(|integer| Rational::from(integer / &divisor))
        .collect()
}

/// The sign of the integer polynomial `coefficients` at `point`: with `point` = n/d and degree k,
/// the sign of d^k p(n/d) = Σ cᵢ nⁱ d^(k-i), which integer arithmetic evaluates without the
/// reductions of rational sums.
fn sign_at(coefficients: &[Rational], point: &Rational) -> std::cmp::Ordering {
    debug_assert!(coefficients.iter().all(|c| *c.denom() == 1));
    let Some((lead, rest)) = coefficients.split_last() else {
        return std::cmp::Ordering::Equal;
    };
    let (numerator, denominator) = (point.numer(), point.denom());
    let mut value = lead.numer().clone();
    let mut power = rug::Integer::from(1);
    for coefficient in rest.iter().rev() {
        power *= denominator;
        value *= numerator;
        value += rug::Integer::from(coefficient.numer() * &power);
    }
    value.cmp0()
}

/// The sign changes of the Sturm sequence, of integer polynomials, at `point`.
fn changes(
    sequence: &[Vec<Rational>],
    point: &Rational,
    control: Option<&CheckControl>,
) -> Option<usize> {
    let mut signs = Vec::new();
    for p in sequence {
        cell_poll(control)?;
        let sign = match sign_at(p, point) {
            std::cmp::Ordering::Less => -1,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        };
        if sign != 0 {
            signs.push(sign);
        }
    }
    Some(signs.windows(2).filter(|pair| pair[0] != pair[1]).count())
}

/// Dyadic sample points of the cells that the real roots of `coefficients` cut, and every dyadic
/// root met; `None` past the halving or size caps.
fn cell_samples(coefficients: &[Rational], bits: usize) -> Option<Vec<Rational>> {
    cell_samples_refined(coefficients, bits, 0)
}

fn cell_samples_controlled(
    coefficients: &[Rational],
    bits: usize,
    control: &CheckControl,
) -> Option<Vec<Rational>> {
    cell_samples_inner(coefficients, bits, 0, Some(control))
}

fn cell_samples_refined(
    coefficients: &[Rational],
    bits: usize,
    refinements: usize,
) -> Option<Vec<Rational>> {
    cell_samples_inner(coefficients, bits, refinements, None)
}

fn cell_samples_inner(
    coefficients: &[Rational],
    bits: usize,
    refinements: usize,
    control: Option<&CheckControl>,
) -> Option<Vec<Rational>> {
    sample_roots(coefficients, bits, Refinement::Shared(refinements), control)
}

enum Refinement {
    /// Count these bisections against the isolation budget.
    Shared(usize),
    /// Give each isolated root its own bounded sign-based refinement.
    Separate(usize),
}

fn sample_roots(
    coefficients: &[Rational],
    bits: usize,
    refinement: Refinement,
    control: Option<&CheckControl>,
) -> Option<Vec<Rational>> {
    cell_poll(control)?;
    let p = trimmed(coefficients.to_vec());
    if p.len() <= 1 {
        return Some(vec![Rational::new()]);
    }
    if p.len() == 2 {
        // Halving lands on a linear root only when it is dyadic; the root itself is exact.
        let root = -Rational::from(&p[0] / &p[1]);
        return Some(vec![
            Rational::from(&root - 1u32),
            root.clone(),
            Rational::from(&root + 1u32),
        ]);
    }
    // Positive multiples keep every sign of a Sturm sequence, so its members are kept primitive
    // integer polynomials: their coefficients stay small and evaluate without rational sums.
    let p = primitive(quotient(&p, &gcd(&p, &derivative(&p), control)?, control)?);
    let mut sequence = vec![p.clone(), primitive(derivative(&p))];
    while let Some(last) = sequence.last().filter(|last| !last.is_empty()) {
        cell_poll(control)?;
        // The negated remainder, scaled by the positive |lead(last)|^k.
        let (rest, negative) = pseudo_remainder(&sequence[sequence.len() - 2], last, control)?;
        let next: Vec<Rational> = primitive(
            rest.into_iter()
                .map(|c| if negative { c } else { -c })
                .collect(),
        );
        if next.is_empty() {
            break;
        }
        let size = |c: &Rational| {
            usize::try_from(c.numer().significant_bits() + c.denom().significant_bits())
                .unwrap_or(usize::MAX)
        };
        if next.iter().any(|c| size(c) > bits) {
            return None;
        }
        sequence.push(next);
    }
    let lead = p.last().expect("nonconstant").clone().abs();
    let bound = p[..p.len() - 1]
        .iter()
        .map(|c| c.clone().abs() / &lead)
        .max()
        .unwrap_or_default()
        + 1u32;
    let mut limit = Rational::from(1);
    while limit < bound {
        cell_poll(control)?;
        limit *= 2u32;
    }
    let roots_in = |low: &Rational, high: &Rational| {
        Some(changes(&sequence, low, control)?.saturating_sub(changes(&sequence, high, control)?))
    };
    // Isolate: every interval (low, high] holds exactly one root.
    let mut pending = vec![(Rational::from(-&limit), limit.clone())];
    let mut isolated: Vec<(Rational, Rational)> = Vec::new();
    let mut halvings = 0;
    while let Some((low, high)) = pending.pop() {
        cell_poll(control)?;
        match roots_in(&low, &high)? {
            0 => {}
            1 => isolated.push((low, high)),
            _ => {
                halvings += 1;
                if halvings > SEARCH_HALVINGS {
                    return None;
                }
                let middle = Rational::from(&low + &high) / 2u32;
                pending.push((middle.clone(), high));
                pending.push((low, middle));
            }
        }
    }
    isolated.sort_by(|a, b| a.0.cmp(&b.0));
    // Narrow touching neighbours until a gap separates every pair.
    for index in 1..isolated.len() {
        while isolated[index - 1].1 >= isolated[index].0 {
            cell_poll(control)?;
            halvings += 1;
            if halvings > SEARCH_HALVINGS {
                return None;
            }
            for side in [index - 1, index] {
                let (low, high) = isolated[side].clone();
                let middle = Rational::from(&low + &high) / 2u32;
                isolated[side] = if roots_in(&low, &middle)? == 1 {
                    (low, middle)
                } else {
                    (middle, high)
                };
            }
        }
    }
    let mut samples = Vec::new();
    let refinements = match refinement {
        Refinement::Shared(n) | Refinement::Separate(n) => n,
    };
    if refinements > 0 {
        for (low, high) in &mut isolated {
            for _ in 0..refinements {
                cell_poll(control)?;
                let middle = Rational::from(&*low + &*high) / 2u32;
                let left = match refinement {
                    Refinement::Shared(_) => {
                        halvings += 1;
                        if halvings > SEARCH_HALVINGS {
                            return None;
                        }
                        roots_in(low, &middle)? == 1
                    }
                    Refinement::Separate(_) => {
                        // The square-free p has one simple root in (low, high].
                        // If high is that root, keep shrinking towards it.
                        let at = sign_at(&p, &middle);
                        at.is_eq() || at == sign_at(&p, high)
                    }
                };
                if left {
                    *high = middle;
                } else {
                    *low = middle;
                }
            }
            samples.push(low.clone());
            samples.push(high.clone());
            samples.push(high.clone() + Rational::from(&*high - &*low));
        }
    }
    if let Some((low, _)) = isolated.first() {
        samples.push(Rational::from(low - 1u32));
    }
    for pair in isolated.windows(2) {
        samples.push(Rational::from(&pair[0].1 + &pair[1].0) / 2u32);
    }
    if let Some((_, high)) = isolated.last() {
        samples.push(Rational::from(high + 1u32));
    }
    for (_, high) in &isolated {
        cell_poll(control)?;
        if evaluate(&p, high) == 0 {
            samples.push(high.clone());
        }
    }
    if isolated.is_empty() {
        samples.push(Rational::new());
    }
    cell_poll(control)?;
    Some(samples)
}

/// What one search pass reads: the originals, the symbol sorts, the preferred values, the
/// comparisons and their distinct atoms.
struct Space<'a> {
    nodes: &'a [RealNode],
    roots: &'a [RealRoot],
    sorts: &'a [RealSort],
    preferred: &'a [RealEvalValue],
    comparisons: Vec<(usize, Vec<Polynomial>)>,
    atoms: Vec<Polynomial>,
    clauses: Vec<usize>,
    bits: usize,
    completion: Option<&'a [Option<Polynomial>]>,
    bounds: Option<Vec<(K, Polynomial)>>,
}

/// The conjuncts of the assertions, with every conjunction among them opened.
pub(super) fn clauses(
    nodes: &[RealNode],
    roots: &[RealRoot],
    control: &CheckControl,
) -> Option<Vec<usize>> {
    control.poll().ok()?;
    let mut clauses = Vec::new();
    let mut pending = Vec::new();
    for root in roots.iter().rev() {
        control.poll().ok()?;
        pending.extend(usize::try_from(root.node));
    }
    while let Some(id) = pending.pop() {
        control.poll().ok()?;
        match nodes.get(id) {
            Some(node) if node.kind == K::And => {
                for &child in node.args.iter().rev() {
                    control.poll().ok()?;
                    pending.extend(usize::try_from(child));
                }
            }
            Some(_) => clauses.push(id),
            None => {}
        }
    }
    Some(clauses)
}

/// Whether the comparison `kind` holds of two operands whose difference has `sign`.
fn holds(kind: K, sign: std::cmp::Ordering) -> Option<bool> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    Some(match kind {
        K::LessThan => sign == Less,
        K::LessEqual => sign != Greater,
        K::GreaterThan => sign == Greater,
        K::GreaterEqual => sign != Less,
        K::Equal => sign == Equal,
        K::Distinct => sign != Equal,
        _ => return None,
    })
}

/// A value for every symbol that `accept` takes, found within the step cap of one of three passes.
/// With at most `SEARCH_SYMBOLS` symbols, the first cuts each symbol's cells by the atoms the
/// symbols before it decide, and the second by every atom over it with later symbols at their
/// preferred values; `preferred` values are tried first. The third jumps from the preferred values.
pub(super) fn search(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    substitution::search(nodes, roots, sorts, preferred, bits, accept, control)
        .or_else(|| search_raw(nodes, roots, sorts, preferred, bits, accept, control))
}

pub(super) fn search_substitution(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    if sorts.len() > SUBSTITUTION_SOURCE_SYMBOLS {
        return None;
    }
    let active = control.within_work(EARLY_SUBSTITUTION_WORK);
    substitution::search(nodes, roots, sorts, preferred, bits, accept, &active)
}

fn search_raw(
    nodes: &[RealNode],
    roots: &[RealRoot],
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    if preferred.len() != sorts.len()
        || sorts
            .iter()
            .any(|sort| !matches!(sort, RealSort::Real | RealSort::Boolean))
    {
        return None;
    }
    let comparisons = comparisons(nodes, &polynomials(nodes, control)?);
    let space = Space {
        nodes,
        roots,
        sorts,
        preferred,
        atoms: atoms(&comparisons),
        comparisons,
        clauses: clauses(nodes, roots, control)?,
        bits,
        completion: None,
        bounds: None,
    };
    let cylindrical = if sorts.len() <= SEARCH_SYMBOLS {
        [false, true]
            .into_iter()
            .find_map(|widened| descend(&space, widened, accept, control))
    } else {
        None
    };
    cylindrical.or_else(|| jump(&space, accept, control))
}

/// The rational value of a Real symbol's value, zero for a Boolean one.
fn number(value: &RealEvalValue) -> Option<Rational> {
    match value {
        RealEvalValue::Real(value) => Some(Rational::from((
            value.numerator().clone(),
            value.denominator().clone(),
        ))),
        RealEvalValue::Boolean(_) => Some(Rational::new()),
        _ => None,
    }
}

/// The clauses false or without a value under a full assignment, and every node beneath the
/// `JUMP_CLAUSES` of them that follow the `turn`th.
fn failing(space: &Space<'_>, truths: &[Option<Value>], turn: usize) -> (usize, Vec<bool>) {
    let open: Vec<usize> = space
        .clauses
        .iter()
        .copied()
        .filter(|&id| !matches!(truths.get(id), Some(Some(Value::Truth(true)))))
        .collect();
    let mut beneath = vec![false; space.nodes.len()];
    if !open.is_empty() {
        for id in open
            .iter()
            .cycle()
            .skip(turn % open.len())
            .take(JUMP_CLAUSES)
        {
            beneath[*id] = true;
        }
    }
    let count = open.len();
    // Children precede their parents, so one descending sweep marks every node beneath.
    for id in (0..space.nodes.len()).rev() {
        if beneath[id] {
            for &child in space.nodes[id].args.iter() {
                if let Some(mark) = usize::try_from(child).ok().and_then(|c| beneath.get_mut(c)) {
                    *mark = true;
                }
            }
        }
    }
    (count, beneath)
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum JumpValue {
    Real(Rational),
    Boolean(bool),
}

struct TrialValues<'a> {
    nodes: &'a [RealNode],
    parents: Vec<Vec<usize>>,
    variables: Vec<Vec<usize>>,
    seen: Vec<u32>,
    generation: u32,
    pending: BinaryHeap<Reverse<usize>>,
    affected: Vec<usize>,
    symbol: Option<usize>,
    working: Vec<Option<Value>>,
    saved: Vec<(usize, Option<Value>)>,
}

impl<'a> TrialValues<'a> {
    fn poll(control: &CheckControl, work: &mut usize) -> Option<()> {
        if work.is_multiple_of(256) {
            control.poll().ok()?;
        }
        *work += 1;
        Some(())
    }

    fn new(
        nodes: &'a [RealNode],
        symbols: usize,
        base: &[Option<Value>],
        control: &CheckControl,
    ) -> Option<Self> {
        if base.len() != nodes.len() {
            return None;
        }
        let mut parents = vec![Vec::new(); nodes.len()];
        let mut variables = vec![Vec::new(); symbols];
        let mut working = Vec::with_capacity(base.len());
        let mut work = 0;
        for (id, node) in nodes.iter().enumerate() {
            Self::poll(control, &mut work)?;
            for &child in &node.args {
                Self::poll(control, &mut work)?;
                if child as usize >= id {
                    return None;
                }
                parents[child as usize].push(id);
            }
            if let K::Variable(symbol) = node.kind {
                variables.get_mut(symbol as usize)?.push(id);
            }
            working.push(base[id].clone());
        }
        Some(Self {
            nodes,
            parents,
            variables,
            seen: vec![0; nodes.len()],
            generation: 0,
            pending: BinaryHeap::new(),
            affected: Vec::new(),
            symbol: None,
            working,
            saved: Vec::new(),
        })
    }

    fn affected(&mut self, symbol: usize, control: &CheckControl) -> Option<()> {
        if self.symbol == Some(symbol) {
            return Some(());
        }
        self.symbol = None;
        self.generation = self.generation.checked_add(1)?;
        self.pending.clear();
        self.affected.clear();
        let mut work = 0;
        for &id in self.variables.get(symbol)? {
            Self::poll(control, &mut work)?;
            self.seen[id] = self.generation;
            self.pending.push(Reverse(id));
        }
        while let Some(Reverse(id)) = self.pending.pop() {
            Self::poll(control, &mut work)?;
            self.affected.push(id);
            for &parent in &self.parents[id] {
                Self::poll(control, &mut work)?;
                if self.seen[parent] != self.generation {
                    self.seen[parent] = self.generation;
                    self.pending.push(Reverse(parent));
                }
            }
        }
        self.symbol = Some(symbol);
        Some(())
    }

    fn restore(&mut self) {
        for (id, value) in self.saved.drain(..) {
            self.working[id] = value;
        }
    }

    fn trial<T>(
        &mut self,
        symbol: usize,
        assignment: &[RealEvalValue],
        bits: usize,
        control: &CheckControl,
        inspect: impl FnOnce(&[Option<Value>]) -> T,
    ) -> Option<T> {
        self.affected(symbol, control)?;
        let mut work = 0;
        for position in 0..self.affected.len() {
            if Self::poll(control, &mut work).is_none() {
                self.restore();
                return None;
            }
            let id = self.affected[position];
            let value = value_at(id, &self.nodes[id], &self.working, assignment, bits);
            self.saved
                .push((id, std::mem::replace(&mut self.working[id], value)));
        }
        let result = inspect(&self.working);
        self.restore();
        Some(result)
    }

    fn commit(
        &mut self,
        symbol: usize,
        base: &[Option<Value>],
        control: &CheckControl,
    ) -> Option<()> {
        if base.len() != self.nodes.len() {
            return None;
        }
        self.affected(symbol, control)?;
        let mut work = 0;
        for position in 0..self.affected.len() {
            if Self::poll(control, &mut work).is_none() {
                self.restore();
                return None;
            }
            let id = self.affected[position];
            self.saved.push((
                id,
                std::mem::replace(&mut self.working[id], base[id].clone()),
            ));
        }
        self.saved.clear();
        Some(())
    }
}

/// A local search from the preferred values, as in cell-jump local search: each move sets one
/// symbol of a false comparison beneath a few failing clauses to a sample point of a cell of that
/// comparison's restriction to the symbol where it holds, or flips a Boolean symbol beneath one;
/// the move leaving the fewest clauses failing wins, and a symbol that moved sits out `JUMP_TABU`
/// moves. At most `SEARCH_STEPS` full assignments are evaluated.
fn jump(
    space: &Space<'_>,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let fresh = vec![false; space.nodes.len()];
    let mut evaluations = 0usize;
    let mut charge = || {
        if space.bounds.is_some() {
            control.poll().ok()?;
        }
        evaluations += 1;
        (evaluations <= SEARCH_STEPS).then_some(())
    };
    let assess = |assignment: &[RealEvalValue]| {
        values(
            space.nodes,
            &[],
            &fresh,
            &Default::default(),
            assignment,
            space.bits,
        )
    };
    let mut current = space.preferred.to_vec();
    charge()?;
    let mut truths = assess(&current);
    let mut trials = TrialValues::new(space.nodes, space.sorts.len(), &truths, control);
    let mut rested: Vec<usize> = vec![0; space.sorts.len()];
    let mut step = 0usize;
    loop {
        step += 1;
        control.poll().ok()?;
        let (count, beneath) = failing(space, &truths, step);
        if count == 0 && accept(&current) {
            return Some(current);
        }
        let numbers: Vec<Rational> = current.iter().map(number).collect::<Option<_>>()?;
        let mut moves: Vec<(usize, RealEvalValue)> = Vec::new();
        for (id, node) in space.nodes.iter().enumerate() {
            if !beneath[id] {
                continue;
            }
            if let K::Variable(symbol) = node.kind {
                let symbol = usize::try_from(symbol).ok()?;
                if let RealEvalValue::Boolean(truth) = current[symbol] {
                    moves.push((symbol, RealEvalValue::Boolean(!truth)));
                }
            }
        }
        for (id, differences) in &space.comparisons {
            if !beneath[*id] {
                continue;
            }
            let kind = space.nodes[*id].kind;
            let binary = differences.len() == 1 && space.nodes[*id].args.len() == 2;
            let desired = match truths[*id] {
                Some(Value::Truth(truth)) => Some(!truth),
                _ => None,
            };
            for difference in differences {
                for symbol in 0..space.sorts.len() {
                    let Ok(name) = u32::try_from(symbol) else {
                        break;
                    };
                    if space.sorts[symbol] != RealSort::Real || !difference.contains(name) {
                        continue;
                    }
                    let Some(restricted) =
                        parameter::restriction(space, difference, name, &numbers, control)
                    else {
                        continue;
                    };
                    let samples = parameter::samples(space, &restricted, None);
                    // A negated comparison may need to become false.
                    let kept = samples.into_iter().filter(|sample| {
                        !binary
                            || desired.is_none()
                            || holds(kind, evaluate(&restricted, sample).cmp0()) == desired
                    });
                    for sample in kept {
                        let (numerator, denominator) = sample.into_numer_denom();
                        moves.push((
                            symbol,
                            RealEvalValue::Real(RealRational::from_parts(numerator, denominator)),
                        ));
                    }
                }
            }
        }
        let symbols: std::collections::BTreeSet<usize> =
            moves.iter().map(|(symbol, _)| *symbol).collect();
        for symbol in symbols {
            control.poll().ok()?;
            let restrictions = space.atoms.iter().filter_map(|atom| {
                parameter::restriction(space, atom, symbol as u32, &numbers, control)
            });
            let together = cell_polynomial(restrictions, parameter::cell_degree(space), control)?;
            for sample in parameter::samples(space, &together, None) {
                let (numerator, denominator) = sample.into_numer_denom();
                moves.push((
                    symbol,
                    RealEvalValue::Real(RealRational::from_parts(numerator, denominator)),
                ));
            }
        }
        let mut best: Option<(usize, usize, RealEvalValue, Vec<Option<Value>>)> = None;
        let mut next_available: Option<usize> = None;
        let mut assessed = BTreeSet::new();
        for (symbol, value) in moves {
            if current[symbol] == value {
                continue;
            }
            if rested[symbol] > step {
                next_available =
                    Some(next_available.map_or(rested[symbol], |next| next.min(rested[symbol])));
                continue;
            }
            charge()?;
            let key = match &value {
                RealEvalValue::Real(_) => number(&value).map(JumpValue::Real),
                RealEvalValue::Boolean(value) => Some(JumpValue::Boolean(*value)),
                _ => None,
            };
            // The first identical move already left best at least as good as this move's score.
            if key.is_some_and(|key| !assessed.insert((symbol, key))) {
                continue;
            }
            let previous = std::mem::replace(&mut current[symbol], value);
            let scored = match &mut trials {
                Some(trials) => trials.trial(symbol, &current, space.bits, control, |moved| {
                    let (left, _) = failing(space, moved, 0);
                    best.as_ref()
                        .is_none_or(|(fewest, ..)| left < *fewest)
                        .then(|| (left, moved.to_vec()))
                }),
                None => {
                    let moved = assess(&current);
                    let (left, _) = failing(space, &moved, 0);
                    Some(
                        best.as_ref()
                            .is_none_or(|(fewest, ..)| left < *fewest)
                            .then_some((left, moved)),
                    )
                }
            };
            let value = std::mem::replace(&mut current[symbol], previous);
            if let Some((left, moved)) = scored? {
                best = Some((left, symbol, value, moved));
            }
        }
        let Some((_, symbol, value, moved)) = best else {
            step = next_available?.saturating_sub(1);
            continue;
        };
        current[symbol] = value;
        truths = moved;
        if let Some(trials) = &mut trials {
            trials.commit(symbol, &truths, control)?;
        }
        rested[symbol] = step + JUMP_TABU;
    }
}

/// Sample univariate atoms separately when multiplying them would
/// produce a high-degree polynomial. Refined endpoints can expose narrow
/// gaps between roots of different atoms. We need only proposals here.
pub(super) fn independent_cells(
    nodes: &[RealNode],
    roots: &[RealRoot],
    symbols: usize,
    bits: usize,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    const JOINT_DEGREE: usize = 32;
    const REFINEMENTS: usize = 64;
    if !(1..=SEARCH_SYMBOLS).contains(&symbols)
        || nodes.len() > SEARCH_STEPS
        || nodes.iter().any(|node| {
            matches!(
                node.kind,
                K::Equal
                    | K::Distinct
                    | K::LessThan
                    | K::LessEqual
                    | K::GreaterThan
                    | K::GreaterEqual
            ) && node.args.len() > 2
        })
    {
        return None;
    }
    let mut groups = vec![Vec::new(); symbols];
    let constraints = parameter::bounds::comparisons(
        nodes,
        &clauses(nodes, roots, control)?,
        &comparisons(nodes, &polynomials(nodes, control)?),
        control,
    )?;
    for (kind, atom) in constraints {
        control.poll().ok()?;
        let symbol = atom.last_symbol()?;
        if let Some(p) = atom.univariate(symbol, &[]) {
            groups
                .get_mut(usize::try_from(symbol).ok()?)?
                .push((kind, primitive(p)));
        }
    }
    if groups.iter().any(Vec::is_empty)
        || !groups.iter().any(|group| {
            group
                .iter()
                .map(|(_, p)| p.len().saturating_sub(1))
                .sum::<usize>()
                > JOINT_DEGREE
        })
    {
        return None;
    }
    let mut grid = Vec::new();
    for group in groups {
        let mut points = BTreeSet::from([Rational::new(), Rational::from(1), Rational::from(-1)]);
        for (_, p) in &group {
            control.poll().ok()?;
            if let Some(samples) =
                sample_roots(p, bits, Refinement::Separate(REFINEMENTS), Some(control))
            {
                points.extend(samples);
            }
        }
        let edges: Vec<_> = points.into_iter().collect();
        let mut samples = Vec::new();
        for pair in edges.windows(2) {
            let width = Rational::from(&pair[1] - &pair[0]) / 4u32;
            for i in 0..4u32 {
                samples.push(&pair[0] + Rational::from(&width * i));
            }
        }
        samples.push(edges.last()?.clone());
        samples.retain(|point| {
            control.poll().is_ok()
                && group
                    .iter()
                    .all(|(kind, p)| holds(*kind, sign_at(p, point)) == Some(true))
        });
        if samples.is_empty() {
            return None;
        }
        samples.sort_by(|a, b| a.as_abs().cmp(&b.as_abs()));
        grid.push(
            samples
                .into_iter()
                .map(|point| {
                    let (n, d) = point.into_numer_denom();
                    RealEvalValue::Real(RealRational::from_parts(n, d))
                })
                .collect::<Vec<_>>(),
        );
    }
    walk(
        nodes,
        roots,
        symbols,
        bits,
        |level, _| grid[level].clone(),
        accept,
        control,
    )
}

fn descend(
    space: &Space<'_>,
    widened: bool,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    walk(
        space.nodes,
        space.roots,
        space.sorts.len(),
        space.bits,
        |level, assigned| {
            space.completion.map_or_else(
                || candidates(space, level, assigned, widened, control),
                |completion| {
                    parameter::candidates(space, completion, level, assigned, widened, control)
                },
            )
        },
        accept,
        control,
    )
}

/// One depth-first pass over the symbols in table order.
fn walk(
    nodes: &[RealNode],
    roots: &[RealRoot],
    symbols: usize,
    bits: usize,
    choices: impl Fn(usize, &[RealEvalValue]) -> Vec<RealEvalValue>,
    accept: &dyn Fn(&[RealEvalValue]) -> bool,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    let fresh = vec![false; nodes.len()];
    let mut assigned: Vec<RealEvalValue> = Vec::with_capacity(symbols);
    let mut steps = 0usize;
    let mut stack: Vec<Vec<RealEvalValue>> = Vec::new();
    loop {
        control.poll().ok()?;
        let level = assigned.len();
        if stack.len() == level {
            stack.push(choices(level, &assigned).into_iter().rev().collect());
        }
        let Some(value) = stack[level].pop() else {
            stack.pop();
            assigned.pop()?;
            continue;
        };
        steps += 1;
        if steps > SEARCH_STEPS {
            return None;
        }
        assigned.push(value);
        let truths = values(nodes, &[], &fresh, &Default::default(), &assigned, bits);
        let falsified = roots.iter().any(|root| {
            usize::try_from(root.node)
                .ok()
                .and_then(|node| truths.get(node))
                .is_some_and(|truth| matches!(truth, Some(Value::Truth(false))))
        });
        if falsified {
            assigned.pop();
        } else if assigned.len() == symbols {
            if accept(&assigned) {
                return Some(assigned);
            }
            assigned.pop();
        }
    }
}

/// The values to try for symbol `level`, the preferred one first.
fn candidates(
    space: &Space<'_>,
    level: usize,
    assigned: &[RealEvalValue],
    widened: bool,
    control: &CheckControl,
) -> Vec<RealEvalValue> {
    let (sorts, preferred, atoms, bits) = (space.sorts, space.preferred, &space.atoms, space.bits);
    let first = preferred.get(level).cloned();
    if sorts[level] == RealSort::Boolean {
        let truth = matches!(first, Some(RealEvalValue::Boolean(true)));
        return vec![
            RealEvalValue::Boolean(truth),
            RealEvalValue::Boolean(!truth),
        ];
    }
    // Widened, symbols after this one stand at their preferred values, so that every atom over this
    // symbol cuts its cells, not only those the symbols before it decide.
    let numbers: Option<Vec<Rational>> = (0..sorts.len())
        .map(|index| match index.cmp(&level) {
            std::cmp::Ordering::Less => number(&assigned[index]),
            std::cmp::Ordering::Equal => Some(Rational::new()),
            std::cmp::Ordering::Greater => {
                preferred.get(index).map_or(Some(Rational::new()), number)
            }
        })
        .collect();
    let mut points: Vec<Rational> = Vec::new();
    if let Some(RealEvalValue::Real(value)) = &first {
        points.push(Rational::from((
            value.numerator().clone(),
            value.denominator().clone(),
        )));
    }
    if let Some(numbers) = numbers {
        let symbol = u32::try_from(level).unwrap_or(u32::MAX);
        let restricted = atoms
            .iter()
            .filter(|atom| {
                if widened {
                    atom.contains(symbol)
                } else {
                    atom.last_symbol() == Some(symbol)
                }
            })
            .filter_map(|atom| atom.univariate(symbol, &numbers));
        let Some(together) = cell_polynomial(restricted, usize::MAX, control) else {
            return Vec::new();
        };
        if let Some(samples) = cell_samples_controlled(&together, bits, control) {
            let anchor = points.first().cloned().unwrap_or_default();
            let mut samples = samples;
            samples.sort_by(|a, b| {
                Rational::from(a - &anchor)
                    .abs()
                    .cmp(&Rational::from(b - &anchor).abs())
            });
            points.extend(samples);
        }
    }
    let mut seen: Vec<Rational> = Vec::new();
    points
        .into_iter()
        .filter(|point| {
            let fresh = !seen.contains(point);
            seen.push(point.clone());
            fresh
        })
        .map(|point| {
            let (numerator, denominator) = point.into_numer_denom();
            RealEvalValue::Real(RealRational::from_parts(numerator, denominator))
        })
        .collect()
}

#[cfg(test)]
#[path = "nonlinear_model_search_tests.rs"]
mod tests;

#[path = "nonlinear_substitution.rs"]
pub(super) mod substitution;

#[path = "nonlinear_parameter_search.rs"]
pub(super) mod parameter;

#[path = "nonlinear_guard_search.rs"]
pub(super) mod guards;
