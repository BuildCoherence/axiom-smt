use std::collections::HashMap;

use rug::{Integer, Rational};

use super::super::refinement::{self, Value};
use super::super::search::{parameter, polynomials, Polynomial};
use super::{
    ascending, budget, integral, stand_in, Equality, Root, UnivariatePolynomial, ALGEBRAIC_DEGREE,
};
use crate::certify::real_eval::{RealEvalValue, RealNode, RealNodeKind as K, RealRoot, RealSort};
use crate::check_control::CheckControl;
use crate::engine::num::resultant;
use crate::engine::num::univariate::{isolate, square_free_part};
use crate::engine::num::value::{sign_at, validate};
use crate::exact::polynomial::{PolyBudget, Polynomial as ExactPolynomial};
use crate::exact::{ExactInteger, ExactRational};

/// Refinements of a coordinate box before refusing an undecided sign.
const SIGN_REFINEMENTS: usize = 256;
/// Coordinates whose root combinations are searched at most.
pub(in super::super) const COORDINATES: usize = 8;
/// Full root combinations evaluated for one rational proposal at most.
const COMBINATIONS: usize = 128;

/// Unassigned algebraic dependencies come first; cycles retain the proposal order.
pub(in super::super) fn ordered<'a>(
    mut pending: Vec<&'a Equality>,
    control: &CheckControl,
) -> Option<Vec<&'a Equality>> {
    control.poll().ok()?;
    let mut ordered = Vec::new();
    while !pending.is_empty() {
        control.poll().ok()?;
        let mut next = 0;
        for (position, equality) in pending.iter().enumerate() {
            control.poll().ok()?;
            let variables = equality.difference.degrees();
            let mut dependent = false;
            for other in &pending {
                control.poll().ok()?;
                if other.symbol != equality.symbol && variables.contains_key(&other.symbol) {
                    dependent = true;
                    break;
                }
            }
            if !dependent {
                next = position;
                break;
            }
        }
        ordered.push(pending.remove(next));
    }
    Some(ordered)
}

fn polynomial_budget() -> PolyBudget {
    PolyBudget::new(1 << 12, ALGEBRAIC_DEGREE as u32, 1 << 16, 1 << 20)
}

type PolynomialTerms = Vec<(ExactRational, Vec<(u32, u32)>)>;

fn terms(p: &Polynomial, control: &CheckControl) -> Option<PolynomialTerms> {
    control.poll().ok()?;
    let mut terms = Vec::with_capacity(p.0.len());
    for (monomial, coefficient) in &p.0 {
        control.poll().ok()?;
        let mut powers = Vec::with_capacity(monomial.len());
        for &power in monomial {
            control.poll().ok()?;
            powers.push(power);
        }
        terms.push((ExactRational::from_rug(coefficient.clone()), powers));
    }
    Some(terms)
}

fn exact(p: &Polynomial, control: &CheckControl) -> Option<ExactPolynomial<u32>> {
    ExactPolynomial::from_terms(&terms(p, control)?, &polynomial_budget(), control).ok()
}

fn defining(root: &Root, control: &CheckControl) -> Option<ExactPolynomial<u32>> {
    let terms = ascending(root.value.polynomial())
        .into_iter()
        .enumerate()
        .map(|(i, c)| {
            let m = if i == 0 {
                Vec::new()
            } else {
                vec![(root.symbol, i as u32)]
            };
            (ExactRational::from_integer(ExactInteger::from_rug(c)), m)
        })
        .collect::<Vec<_>>();
    ExactPolynomial::from_terms(&terms, &polynomial_budget(), control).ok()
}

/// Equal validated polynomial/index pairs name the same real root despite different intervals.
fn coalesce_equal_roots(
    p: ExactPolynomial<u32>,
    roots: &[Root],
    control: &CheckControl,
) -> Option<ExactPolynomial<u32>> {
    let mut aliases = HashMap::new();
    for (index, root) in roots.iter().enumerate() {
        control.poll().ok()?;
        if p.degree_in(root.symbol) == 0 {
            continue;
        }
        for previous in &roots[..index] {
            control.poll().ok()?;
            if root.value.polynomial() == previous.value.polynomial()
                && root.value.root_index() == previous.value.root_index()
            {
                aliases.insert(root.symbol, previous.symbol);
                break;
            }
        }
    }
    if aliases.is_empty() {
        return Some(p);
    }
    let mut terms = Vec::with_capacity(p.term_count() as usize);
    for (coefficient, powers) in p.terms() {
        control.poll().ok()?;
        let mut renamed = Vec::with_capacity(powers.len());
        for &(symbol, exponent) in powers {
            control.poll().ok()?;
            renamed.push((aliases.get(&symbol).copied().unwrap_or(symbol), exponent));
        }
        terms.push((coefficient.clone(), renamed));
    }
    ExactPolynomial::from_terms(&terms, &polynomial_budget(), control).ok()
}

/// The signed rational ratio of two validated roots of pure quadratics, when exact.
fn quadratic_root_scale(root: &Root, previous: &Root) -> Option<Rational> {
    let radicand = |root: &Root| {
        let p = root.value.polynomial();
        if p.degree() != 2
            || p.coefficient(1).to_rug() != 0
            || p.coefficient(2).to_rug() <= 0
            || p.coefficient(0).to_rug() >= 0
            || root.value.root_index() > 1
        {
            return None;
        }
        Some(Rational::from((
            -p.coefficient(0).to_rug(),
            p.coefficient(2).to_rug(),
        )))
    };
    let ratio = radicand(root)? / radicand(previous)?;
    let scale = parameter::rational_roots(&[-ratio, Rational::new(), Rational::from(1)])
        .into_iter()
        .find(|scale| *scale > 0)?;
    Some(if root.value.root_index() == previous.value.root_index() {
        scale
    } else {
        -scale
    })
}

fn eliminate(
    mut p: ExactPolynomial<u32>,
    roots: &[Root],
    control: &CheckControl,
) -> Option<ExactPolynomial<u32>> {
    p = coalesce_equal_roots(p, roots, control)?;
    for (index, root) in roots.iter().enumerate() {
        control.poll().ok()?;
        if p.degree_in(root.symbol) == 0 {
            continue;
        }
        for previous in &roots[..index] {
            control.poll().ok()?;
            let Some(scale) = quadratic_root_scale(root, previous) else {
                continue;
            };
            let relation = ExactPolynomial::from_terms(
                &[
                    (
                        ExactRational::from_rug(Rational::from(1)),
                        vec![(root.symbol, 1)],
                    ),
                    (ExactRational::from_rug(-scale), vec![(previous.symbol, 1)]),
                ],
                &polynomial_budget(),
                control,
            );
            if let Ok(relation) = relation {
                if let Ok(shared) =
                    resultant(&p, &relation, root.symbol, &polynomial_budget(), control)
                {
                    p = shared;
                }
            }
            break;
        }
    }
    for root in roots {
        if p.degree_in(root.symbol) != 0 {
            p = resultant(
                &p,
                &defining(root, control)?,
                root.symbol,
                &polynomial_budget(),
                control,
            )
            .ok()?;
        }
    }
    Some(p)
}

fn rational(value: &RealEvalValue) -> Option<Rational> {
    match value {
        RealEvalValue::Real(value) => Some(Rational::from((
            value.numerator().clone(),
            value.denominator().clone(),
        ))),
        _ => None,
    }
}

/// Rational coordinates are substituted; existing roots remain indeterminates until elimination.
fn restricted(
    p: &Polynomial,
    values: &[RealEvalValue],
    roots: &[Root],
    keep: &[u32],
    control: &CheckControl,
) -> Option<ExactPolynomial<u32>> {
    let mut p = exact(p, control)?;
    for symbol in p.variables() {
        if !keep.contains(&symbol) && !roots.iter().any(|root| root.symbol == symbol) {
            let value = rational(values.get(symbol as usize)?)?;
            p = p
                .substitute(
                    symbol,
                    &ExactRational::from_rug(value),
                    &polynomial_budget(),
                    control,
                )
                .ok()?;
        }
    }
    Some(p)
}

/// Rational quadratic roots use linear selectors so later resultants need no conjugate factor.
fn rational_quadratic_roots(
    symbol: u32,
    p: &UnivariatePolynomial,
    control: &CheckControl,
) -> Option<Vec<Root>> {
    control.poll().ok()?;
    if p.degree() != 2 {
        return None;
    }
    let coefficients = ascending(p)
        .into_iter()
        .map(Rational::from)
        .collect::<Vec<_>>();
    let mut rationals = parameter::rational_roots(&coefficients);
    if rationals.len() != 2 || rationals[0] == rationals[1] {
        return None;
    }
    rationals.sort();
    let mut roots = Vec::with_capacity(2);
    for rational in rationals {
        control.poll().ok()?;
        let linear = integral(&[-rational.clone(), Rational::from(1)])?;
        let claims = isolate(control, &budget(), &linear).ok()?;
        if claims.len() != 1 {
            return None;
        }
        roots.push(Root {
            symbol,
            value: validate(control, &budget(), &claims[0]).ok()?,
            stand_in: rational,
        });
    }
    Some(roots)
}

/// A later coordinate's integer polynomial includes exact substitution of every earlier root.
pub(in super::super) fn roots_after(
    equality: &Equality,
    values: &[RealEvalValue],
    roots: &[Root],
    control: &CheckControl,
) -> Vec<Root> {
    roots_after_with_partner(equality, values, roots, None, control)
}

fn roots_after_with_partner(
    equality: &Equality,
    values: &[RealEvalValue],
    roots: &[Root],
    partner: Option<&Equality>,
    control: &CheckControl,
) -> Vec<Root> {
    let candidates = || -> Option<Vec<Root>> {
        let keep = [
            equality.symbol,
            partner.map_or(equality.symbol, |p| p.symbol),
        ];
        let mut p = restricted(&equality.difference, values, roots, &keep, control)?;
        if let Some(partner) = partner {
            let other = restricted(&partner.difference, values, roots, &keep, control)?;
            p = resultant(&p, &other, partner.symbol, &polynomial_budget(), control).ok()?;
        }
        let p = eliminate(p, roots, control)?;
        if p.variables() != vec![equality.symbol] {
            return None;
        }
        let mut coefficients = p
            .univariate_projection(&polynomial_budget(), control)
            .ok()?
            .into_iter()
            .map(|c| c.to_rug())
            .collect::<Vec<_>>();
        coefficients.reverse();
        let p = integral(&coefficients)?;
        let p = square_free_part(control, &budget(), &p).ok()?;
        if let Some(roots) = rational_quadratic_roots(equality.symbol, &p, control) {
            return Some(roots);
        }
        let claims = isolate(control, &budget(), &p).ok()?;
        Some(
            claims
                .iter()
                .filter_map(|claim| validate(control, &budget(), claim).ok())
                .map(|value| Root {
                    symbol: equality.symbol,
                    stand_in: stand_in(&value),
                    value,
                })
                .collect(),
        )
    };
    candidates().unwrap_or_default()
}

pub(in super::super) fn combinations(
    equalities: &[&Equality],
    values: &[RealEvalValue],
    control: &CheckControl,
) -> Option<Vec<Vec<Root>>> {
    let mut pending = vec![Vec::<Root>::new()];
    for (index, equality) in equalities.iter().enumerate() {
        control.poll().ok()?;
        let degrees = equality.difference.degrees();
        let forward = equalities[index + 1..]
            .iter()
            .copied()
            .filter(|later| degrees.contains_key(&later.symbol))
            .collect::<Vec<_>>();
        let partner = match forward.as_slice() {
            [partner]
                if degrees.get(&equality.symbol) == Some(&1)
                    && degrees.get(&partner.symbol) == Some(&1)
                    && partner.difference.degrees().get(&partner.symbol) == Some(&1)
                    && partner.difference.degrees().get(&equality.symbol) == Some(&1) =>
            {
                Some(*partner)
            }
            _ => None,
        };
        let mut next = Vec::new();
        for roots in pending {
            let mut candidates =
                roots_after_with_partner(equality, values, &roots, partner, control);
            if partner.is_some() && candidates.is_empty() {
                candidates = roots_after(equality, values, &roots, control);
            }
            for root in candidates {
                let mut extended = roots.clone();
                extended.push(root);
                let deferred = equality.difference.degrees().keys().any(|symbol| {
                    equalities[index + 1..]
                        .iter()
                        .any(|later| later.symbol == *symbol)
                });
                if !deferred {
                    let p = restricted(&equality.difference, values, &extended, &[], control)?;
                    if sign_with_refinements(&p, &extended, SIGN_REFINEMENTS, control)
                        != Some(std::cmp::Ordering::Equal)
                    {
                        continue;
                    }
                }
                if next.len() == COMBINATIONS {
                    return None;
                }
                next.push(extended);
            }
        }
        pending = next;
    }
    Some(pending)
}

#[derive(Clone)]
struct Interval {
    low: Rational,
    high: Rational,
}

impl Interval {
    fn constant(value: Rational) -> Self {
        Self {
            low: value.clone(),
            high: value,
        }
    }

    fn add(&self, other: &Self) -> Self {
        Self {
            low: Rational::from(&self.low + &other.low),
            high: Rational::from(&self.high + &other.high),
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let products = [
            Rational::from(&self.low * &other.low),
            Rational::from(&self.low * &other.high),
            Rational::from(&self.high * &other.low),
            Rational::from(&self.high * &other.high),
        ];
        Self {
            low: products.iter().min().unwrap().clone(),
            high: products.iter().max().unwrap().clone(),
        }
    }

    fn power(&self, mut exponent: u32, control: &CheckControl) -> Option<Self> {
        control.poll().ok()?;
        let mut value = Self::constant(Rational::from(1));
        let mut base = self.clone();
        while exponent != 0 {
            control.poll().ok()?;
            if exponent & 1 != 0 {
                value = value.mul(&base);
            }
            exponent >>= 1;
            if exponent != 0 {
                base = base.mul(&base);
            }
        }
        Some(value)
    }
}

fn enclosure(
    p: &ExactPolynomial<u32>,
    boxes: &HashMap<u32, Interval>,
    control: &CheckControl,
) -> Option<Interval> {
    control.poll().ok()?;
    let Some(symbol) = p.variables().first().copied() else {
        return Some(Interval::constant(p.constant_value()?.to_rug()));
    };
    let view = p.view(symbol, &polynomial_budget(), control).ok()?;
    let base = boxes.get(&symbol)?;
    let mut total = Interval::constant(Rational::new());
    for (exponent, coefficient) in view.coefficients() {
        let coefficient = enclosure(coefficient, boxes, control)?;
        total = total.add(&coefficient.mul(&base.power(*exponent, control)?));
    }
    Some(total)
}

fn refine_box(coefficients: &[Integer], interval: &mut Interval) {
    if interval.low == interval.high {
        return;
    }
    let middle = Rational::from(&interval.low + &interval.high) / 2u32;
    let at = super::evaluate(coefficients, &middle).cmp0();
    if at.is_eq() {
        interval.low = middle.clone();
        interval.high = middle;
    } else if at == super::evaluate(coefficients, &interval.low).cmp0() {
        interval.low = middle;
    } else {
        interval.high = middle;
    }
}

/// A strict lower bound on the absolute value of every nonzero root of the value resultant.
fn nonzero_bound(
    p: &ExactPolynomial<u32>,
    roots: &[Root],
    control: &CheckControl,
) -> Option<Rational> {
    let variable = roots.iter().map(|root| root.symbol).max()?.checked_add(1)?;
    let t = ExactPolynomial::from_terms(
        &[(
            ExactRational::from_integer(ExactInteger::from(1)),
            vec![(variable, 1)],
        )],
        &polynomial_budget(),
        control,
    )
    .ok()?;
    let difference = t.subtract(p, &polynomial_budget(), control).ok()?;
    let result = eliminate(difference, roots, control)?;
    if result.is_zero() || result.variables() != vec![variable] {
        return None;
    }
    let coefficients = result
        .univariate_projection(&polynomial_budget(), control)
        .ok()?;
    let (constant, higher) = coefficients
        .iter()
        .rev()
        .skip_while(|c| c.numerator().is_zero())
        .collect::<Vec<_>>()
        .split_first()
        .map(|(c, rest)| {
            (
                c.to_rug().abs(),
                rest.iter().map(|c| c.to_rug().abs()).sum::<Rational>(),
            )
        })?;
    Some(&constant / (&constant + higher))
}

fn sign_with_refinements(
    p: &ExactPolynomial<u32>,
    roots: &[Root],
    refinements: usize,
    control: &CheckControl,
) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let variables = p.variables();
    if variables.is_empty() {
        return Some(p.constant_value()?.to_rug().cmp0());
    }
    if variables.len() == 1 {
        let root = roots.iter().find(|root| root.symbol == variables[0])?;
        let mut coefficients = p
            .univariate_projection(&polynomial_budget(), control)
            .ok()?
            .into_iter()
            .map(|c| c.to_rug())
            .collect::<Vec<_>>();
        coefficients.reverse();
        return Some(
            sign_at(control, &budget(), &root.value, &integral(&coefficients)?)
                .ok()?
                .cmp(&0),
        );
    }
    let mut boxes = roots
        .iter()
        .map(|root| {
            (
                root.symbol,
                Interval {
                    low: root.value.interval().low().to_rug(),
                    high: root.value.interval().high().to_rug(),
                },
            )
        })
        .collect::<HashMap<_, _>>();
    let square_free = roots
        .iter()
        .map(|root| {
            Some((
                root.symbol,
                ascending(&square_free_part(control, &budget(), root.value.polynomial()).ok()?),
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    let mut bound = None;
    for step in 0..=refinements {
        let value = enclosure(p, &boxes, control)?;
        if value.low > 0 {
            return Some(Greater);
        }
        if value.high < 0 {
            return Some(Less);
        }
        if bound.is_none() {
            bound = Some(nonzero_bound(p, roots, control)?);
        }
        let bound = bound.as_ref()?;
        if value.low > -bound.clone() && value.high < *bound {
            return Some(Equal);
        }
        if step == refinements {
            return None;
        }
        for (symbol, coefficients) in &square_free {
            control.poll().ok()?;
            refine_box(coefficients, boxes.get_mut(symbol)?);
        }
    }
    None
}

fn comparison(
    node: &RealNode,
    polynomials: &[Option<Polynomial>],
    values: &[RealEvalValue],
    roots: &[Root],
    control: &CheckControl,
) -> Option<bool> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let operands = node
        .args
        .iter()
        .map(|&child| polynomials.get(child as usize)?.as_ref())
        .collect::<Option<Vec<_>>>()?;
    let mut pairs = Vec::new();
    if node.kind == K::Distinct {
        for (index, left) in operands.iter().enumerate() {
            pairs.extend(operands[index + 1..].iter().map(|right| (*left, *right)));
        }
    } else {
        pairs.extend(operands.windows(2).map(|pair| (pair[0], pair[1])));
    }
    for (left, right) in pairs {
        let p = restricted(&left.add(right, -1), values, roots, &[], control)?;
        let sign = sign_with_refinements(&p, roots, SIGN_REFINEMENTS, control)?;
        let holds = match node.kind {
            K::Equal => sign == Equal,
            K::Distinct => sign != Equal,
            K::LessThan => sign == Less,
            K::LessEqual => sign != Greater,
            K::GreaterThan => sign == Greater,
            K::GreaterEqual => sign != Less,
            _ => return None,
        };
        if !holds {
            return Some(false);
        }
    }
    Some(true)
}

/// Each arithmetic comparison is decided exactly before the existing Boolean evaluator runs.
pub(in super::super) fn holds(
    nodes: &[RealNode],
    assertions: &[RealRoot],
    values: &[RealEvalValue],
    roots: &[Root],
    bits: usize,
    control: &CheckControl,
) -> bool {
    let Some(polynomials) = polynomials(nodes, control) else {
        return false;
    };
    let mut decided = nodes.to_vec();
    for (id, node) in nodes.iter().enumerate() {
        if control.poll().is_err() {
            return false;
        }
        if !matches!(
            node.kind,
            K::Equal | K::Distinct | K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual
        ) {
            continue;
        }
        if node.kind == K::Equal
            && node
                .args
                .iter()
                .all(|&child| nodes[child as usize].sort == RealSort::Boolean)
        {
            continue;
        }
        let Some(truth) = comparison(node, &polynomials, values, roots, control) else {
            return false;
        };
        decided[id] = RealNode {
            kind: K::BoolLiteral(truth),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        };
    }
    let truths = refinement::values(
        &decided,
        &vec![String::new(); nodes.len()],
        &vec![false; nodes.len()],
        &HashMap::new(),
        values,
        bits,
    );
    control.poll().is_ok()
        && assertions.iter().all(|assertion| {
            matches!(
                truths.get(assertion.node as usize),
                Some(Some(Value::Truth(true)))
            )
        })
}

#[cfg(test)]
#[path = "nonlinear_algebraic_point_tests.rs"]
mod tests;
