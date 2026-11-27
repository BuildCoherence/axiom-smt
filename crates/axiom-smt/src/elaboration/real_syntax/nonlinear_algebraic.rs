//! Points with one irrational algebraic coordinate for Real-lane originals that conjoin an
//! equality of degree two or more in some symbol, such as `x * x = 3` or `x * x = y + 1`.
//!
//! The model search runs with that equality relaxed; each point it proposes fixes every other
//! symbol at a rational, and the equality restricted to the one symbol is then a univariate
//! polynomial whose real roots the exact kernel isolates and validates. A root is kept only when
//! [`holds`] decides every original assertion true there: with the other values substituted, every
//! Real term is a polynomial in the one symbol, and every comparison is the kernel's sign of a
//! difference at the root. No approximation decides a comparison. The value prints in the form the
//! Model Validation track's checker reads.

use rug::ops::Pow;
use rug::{Integer, Rational};

use super::search::{clauses, polynomials, Polynomial};
use crate::certify::real_eval::{RealEvalValue, RealNode, RealNodeKind as K, RealRoot, RealSort};
use crate::check_control::CheckControl;
use crate::engine::num::univariate::{isolate, square_free_part, NumBudget};
use crate::engine::num::value::{sign_at, validate, validate_parts, AlgebraicValue};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};

/// Degree of a polynomial the kernel or the guard takes at most.
const ALGEBRAIC_DEGREE: usize = 64;
/// Halvings that narrow a root's rational stand-in.
const STAND_IN_HALVINGS: usize = 64;
/// Doublings of the printed interval's scale tried at most.
const PRINT_SCALINGS: u32 = 128;
/// Equality and symbol pairs tried at most.
const ALGEBRAIC_CANDIDATES: usize = 16;

fn budget() -> NumBudget {
    NumBudget::new(64, 1 << 16, 1 << 10, 1 << 14)
}

/// A symbol at one real root of an equality among the assertions' conjuncts, restricted to it.
#[derive(Clone)]
pub(super) struct Root {
    pub(super) symbol: u32,
    pub(super) value: AlgebraicValue,
    /// A rational the halvings narrowed onto the root, for proposing only.
    pub(super) stand_in: Rational,
}

/// The integer polynomial, highest degree first, of rational coefficients by ascending degree;
/// `None` for the zero polynomial.
fn integral(coefficients: &[Rational]) -> Option<UnivariatePolynomial> {
    let degree = coefficients.iter().rposition(|c| *c != 0)?;
    let scale = coefficients[..=degree]
        .iter()
        .fold(Integer::from(1), |scale, c| scale.lcm(c.denom()));
    let integers = coefficients[..=degree]
        .iter()
        .rev()
        .map(|c| ExactInteger::from_rug(Rational::from(c * &scale).into_numer_denom().0))
        .collect();
    UnivariatePolynomial::new(integers).ok()
}

/// The coefficients of `p` by ascending degree.
fn ascending(p: &UnivariatePolynomial) -> Vec<Integer> {
    (0..=p.degree())
        .map(|i| p.coefficient(i).to_rug())
        .collect()
}

fn evaluate(coefficients: &[Integer], point: &Rational) -> Rational {
    coefficients
        .iter()
        .rev()
        .fold(Rational::new(), |sum, c| sum * point + c)
}

/// A rational inside `value`'s isolating interval, narrowed by halving on the sign of its
/// square-free polynomial.
fn stand_in(value: &AlgebraicValue) -> Rational {
    let p = ascending(value.polynomial());
    let mut low = value.interval().low().to_rug();
    let mut high = value.interval().high().to_rug();
    let below = evaluate(&p, &low).cmp0();
    for _ in 0..STAND_IN_HALVINGS {
        let middle = Rational::from(&low + &high) / 2u32;
        match evaluate(&p, &middle).cmp0() {
            std::cmp::Ordering::Equal => return middle,
            sign if sign == below => low = middle,
            _ => high = middle,
        }
    }
    Rational::from(&low + &high) / 2u32
}

/// An equality among the conjuncts with a symbol of degree two or more in it: its node, the
/// symbol and the difference of its sides.
pub(super) struct Equality {
    pub(super) clause: usize,
    pub(super) symbol: u32,
    pub(super) difference: Polynomial,
}

/// Conjunct equalities paired with each symbol of at least `minimum` degree in them.
fn candidate_equalities(
    nodes: &[RealNode],
    roots: &[RealRoot],
    minimum: u32,
    control: &CheckControl,
) -> Vec<Equality> {
    let Some(polynomials) = polynomials(nodes, control) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for clause in clauses(nodes, roots, control).unwrap_or_default() {
        if control.poll().is_err() {
            return Vec::new();
        }
        let node = &nodes[clause];
        if node.kind != K::Equal || node.args.len() != 2 {
            continue;
        }
        let operand = |index: usize| {
            usize::try_from(node.args[index])
                .ok()
                .and_then(|child| polynomials.get(child)?.as_ref())
        };
        let (Some(left), Some(right)) = (operand(0), operand(1)) else {
            continue;
        };
        let difference = left.add(right, -1);
        for (symbol, degree) in difference.degrees() {
            if degree >= minimum && usize::try_from(degree).is_ok_and(|d| d <= ALGEBRAIC_DEGREE) {
                found.push(Equality {
                    clause,
                    symbol,
                    difference: difference.clone(),
                });
            }
        }
    }
    found.truncate(ALGEBRAIC_CANDIDATES);
    found
}

pub(super) fn equalities(
    nodes: &[RealNode],
    roots: &[RealRoot],
    control: &CheckControl,
) -> Vec<Equality> {
    candidate_equalities(nodes, roots, 2, control)
}

pub(super) fn linear_equalities(
    nodes: &[RealNode],
    roots: &[RealRoot],
    control: &CheckControl,
) -> Vec<Equality> {
    candidate_equalities(nodes, roots, 1, control)
        .into_iter()
        .filter(|equality| equality.difference.degrees().get(&equality.symbol) == Some(&1))
        .collect()
}

impl Equality {
    /// Whether the equality is over its symbol alone, so that its roots are known before any
    /// other symbol has a value.
    pub(super) fn univariate(&self) -> bool {
        self.difference.degrees().len() == 1
    }
}

fn dependencies(
    nodes: &[RealNode],
    pinned: u32,
    control: &CheckControl,
) -> Option<Vec<(bool, bool)>> {
    let mut dependencies: Vec<(bool, bool)> = Vec::with_capacity(nodes.len());
    for node in nodes {
        control.poll().ok()?;
        let dependency = match node.kind {
            K::Variable(symbol) => (symbol == pinned, symbol == pinned),
            _ => {
                let mut dependency = (true, false);
                for &child in &node.args {
                    control.poll().ok()?;
                    dependency.0 &= dependencies[child as usize].0;
                    dependency.1 |= dependencies[child as usize].1;
                    if !dependency.0 && dependency.1 {
                        break;
                    }
                }
                dependency
            }
        };
        dependencies.push(dependency);
    }
    Some(dependencies)
}

fn pin_coordinate(nodes: &mut [RealNode], root: &Root, control: &CheckControl) -> Option<()> {
    let (numerator, denominator) = root.stand_in.clone().into_numer_denom();
    let stand_in = crate::certify::real_eval::RealRational::from_parts(numerator, denominator);
    for node in nodes {
        control.poll().ok()?;
        if node.kind == K::Variable(root.symbol) {
            *node = RealNode {
                kind: K::RealNumeral,
                sort: RealSort::Real,
                args: Box::new([]),
                constant: Some(stand_in.clone()),
            };
        }
    }
    Some(())
}

/// The originals with `equality` true and, when pinned, its symbol at a rational stand-in and
/// conjuncts over that symbol alone true; the exact guard re-decides every original conjunct.
pub(super) fn relaxed(
    nodes: &[RealNode],
    assertions: &[RealRoot],
    equality: &Equality,
    pin: Option<&Root>,
    control: &CheckControl,
) -> Option<Vec<RealNode>> {
    control.poll().ok()?;
    let mut pinned = Vec::new();
    if let Some(root) = pin {
        let dependencies = dependencies(nodes, root.symbol, control)?;
        for clause in clauses(nodes, assertions, control)? {
            control.poll().ok()?;
            if dependencies[clause] == (true, true) {
                pinned.push(clause);
            }
        }
    }
    let mut relaxed = Vec::with_capacity(nodes.len());
    for node in nodes {
        control.poll().ok()?;
        relaxed.push(node.clone());
    }
    for clause in std::iter::once(equality.clause).chain(pinned) {
        control.poll().ok()?;
        relaxed[clause] = RealNode {
            kind: K::BoolLiteral(true),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        };
    }
    if let Some(root) = pin {
        pin_coordinate(&mut relaxed, root, control)?;
    }
    Some(relaxed)
}

/// The real roots of `equality` restricted to its symbol, every other symbol at its value in
/// `values` (a Boolean at zero, never read by the difference).
pub(super) fn roots_at(
    equality: &Equality,
    values: &[RealEvalValue],
    control: &CheckControl,
) -> Vec<Root> {
    let numbers: Option<Vec<Rational>> = values
        .iter()
        .map(|value| match value {
            RealEvalValue::Real(value) => Some(Rational::from((
                value.numerator().clone(),
                value.denominator().clone(),
            ))),
            RealEvalValue::Boolean(_) => Some(Rational::new()),
            _ => None,
        })
        .collect();
    let Some(coefficients) =
        numbers.and_then(|numbers| equality.difference.univariate(equality.symbol, &numbers))
    else {
        return Vec::new();
    };
    if coefficients.len() < 3 || coefficients.len() > ALGEBRAIC_DEGREE + 1 {
        return Vec::new();
    }
    let Some(p) = integral(&coefficients) else {
        return Vec::new();
    };
    let Ok(p) = square_free_part(control, &budget(), &p) else {
        return Vec::new();
    };
    let Ok(claims) = isolate(control, &budget(), &p) else {
        return Vec::new();
    };
    claims
        .iter()
        .filter_map(|claim| validate(control, &budget(), claim).ok())
        .map(|value| Root {
            symbol: equality.symbol,
            stand_in: stand_in(&value),
            value,
        })
        .collect()
}

/// A node's exact value at the point: a Real term as its polynomial in the root's symbol
/// (coefficients by ascending degree), or a truth.
#[derive(Clone, Debug)]
enum Term {
    Polynomial(Vec<Rational>),
    Truth(bool),
}

fn trimmed(mut p: Vec<Rational>) -> Vec<Rational> {
    while p.last().is_some_and(|c| *c == 0) {
        p.pop();
    }
    p
}

fn sum(left: &[Rational], right: &[Rational], sign: i32) -> Vec<Rational> {
    let mut out = vec![Rational::new(); left.len().max(right.len())];
    for (i, c) in left.iter().enumerate() {
        out[i] += c;
    }
    for (i, c) in right.iter().enumerate() {
        out[i] += Rational::from(c * sign);
    }
    trimmed(out)
}

fn product(left: &[Rational], right: &[Rational]) -> Option<Vec<Rational>> {
    if left.is_empty() || right.is_empty() {
        return Some(Vec::new());
    }
    if left.len() + right.len() - 2 > ALGEBRAIC_DEGREE {
        return None;
    }
    let mut out = vec![Rational::new(); left.len() + right.len() - 1];
    for (i, a) in left.iter().enumerate() {
        for (j, b) in right.iter().enumerate() {
            out[i + j] += Rational::from(a * b);
        }
    }
    Some(trimmed(out))
}

/// The sign of `p` at the root, exactly: a constant's own sign, else the kernel's.
fn sign(p: &[Rational], root: &Root, control: &CheckControl) -> Option<std::cmp::Ordering> {
    match p {
        [] => Some(std::cmp::Ordering::Equal),
        [constant] => Some(constant.cmp0()),
        _ => {
            let q = integral(p)?;
            let sign = sign_at(control, &budget(), &root.value, &q).ok()?;
            Some(sign.cmp(&0))
        }
    }
}

/// One node's value from its operands' values; `None` outside the fragment or when an operand has
/// none.
fn term(
    node: &RealNode,
    operands: &[Option<Term>],
    values: &[RealEvalValue],
    root: &Root,
    control: &CheckControl,
) -> Option<Term> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    let polynomials = || -> Option<Vec<&Vec<Rational>>> {
        operands
            .iter()
            .map(|operand| match operand {
                Some(Term::Polynomial(p)) => Some(p),
                _ => None,
            })
            .collect()
    };
    let truths = || -> Option<Vec<bool>> {
        operands
            .iter()
            .map(|operand| match operand {
                Some(Term::Truth(truth)) => Some(*truth),
                _ => None,
            })
            .collect()
    };
    let signs = |pairs: &mut dyn Iterator<Item = (&Vec<Rational>, &Vec<Rational>)>| {
        pairs
            .map(|(left, right)| sign(&sum(left, right, -1), root, control))
            .collect::<Option<Vec<_>>>()
    };
    Some(match node.kind {
        K::Variable(symbol) if symbol == root.symbol && node.sort == RealSort::Real => {
            Term::Polynomial(vec![Rational::new(), Rational::from(1)])
        }
        K::Variable(symbol) => match values.get(usize::try_from(symbol).ok()?)? {
            RealEvalValue::Real(value) if node.sort == RealSort::Real => {
                Term::Polynomial(trimmed(vec![Rational::from((
                    value.numerator().clone(),
                    value.denominator().clone(),
                ))]))
            }
            RealEvalValue::Boolean(truth) if node.sort == RealSort::Boolean => Term::Truth(*truth),
            _ => return None,
        },
        K::RealNumeral => {
            let value = node.constant.as_ref()?;
            Term::Polynomial(trimmed(vec![Rational::from((
                value.numerator().clone(),
                value.denominator().clone(),
            ))]))
        }
        K::BoolLiteral(truth) => Term::Truth(truth),
        K::UnaryMinus => match polynomials()?.as_slice() {
            [p] => Term::Polynomial(sum(&[], p, -1)),
            _ => return None,
        },
        K::Add => Term::Polynomial(
            polynomials()?
                .iter()
                .fold(Vec::new(), |total, p| sum(&total, p, 1)),
        ),
        K::Sub => match polynomials()?.split_first() {
            Some((first, [])) => Term::Polynomial(sum(&[], first, -1)),
            Some((first, rest)) => Term::Polynomial(
                rest.iter()
                    .fold((*first).clone(), |total, p| sum(&total, p, -1)),
            ),
            None => return None,
        },
        K::Mul => Term::Polynomial(
            polynomials()?
                .iter()
                .try_fold(vec![Rational::from(1)], |total, p| product(&total, p))?,
        ),
        // Division only by a nonzero constant.
        K::Div => match polynomials()?.split_first() {
            Some((first, rest)) if !rest.is_empty() => {
                let mut total = (*first).clone();
                for divisor in rest {
                    let [constant] = divisor.as_slice() else {
                        return None;
                    };
                    if *constant == 0 {
                        return None;
                    }
                    total = total.iter().map(|c| Rational::from(c / constant)).collect();
                }
                Term::Polynomial(trimmed(total))
            }
            _ => return None,
        },
        K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual => {
            let operands = polynomials()?;
            let signs = signs(&mut operands.windows(2).map(|pair| (pair[0], pair[1])))?;
            Term::Truth(signs.iter().all(|sign| match node.kind {
                K::LessThan => *sign == Less,
                K::LessEqual => *sign != Greater,
                K::GreaterThan => *sign == Greater,
                _ => *sign != Less,
            }))
        }
        K::Equal => match (polynomials(), truths()) {
            (Some(operands), _) => {
                let signs = signs(&mut operands.windows(2).map(|pair| (pair[0], pair[1])))?;
                Term::Truth(signs.iter().all(|sign| *sign == Equal))
            }
            (None, Some(truths)) => Term::Truth(truths.windows(2).all(|pair| pair[0] == pair[1])),
            (None, None) => return None,
        },
        K::Distinct => {
            let operands = polynomials()?;
            let mut pairs = operands
                .iter()
                .enumerate()
                .flat_map(|(i, left)| operands[i + 1..].iter().map(move |right| (*left, *right)));
            Term::Truth(signs(&mut pairs)?.iter().all(|sign| *sign != Equal))
        }
        K::Itte => match operands {
            [Some(Term::Truth(condition)), then, otherwise] => {
                return if *condition {
                    then.clone()
                } else {
                    otherwise.clone()
                };
            }
            _ => return None,
        },
        K::Not => match truths()?.as_slice() {
            [truth] => Term::Truth(!truth),
            _ => return None,
        },
        K::And => Term::Truth(truths()?.iter().all(|truth| *truth)),
        K::Or => Term::Truth(truths()?.iter().any(|truth| *truth)),
        K::Xor => Term::Truth(truths()?.iter().fold(false, |acc, truth| acc ^ truth)),
        K::Implies => {
            let truths = truths()?;
            let (last, rest) = truths.split_last()?;
            Term::Truth(
                rest.iter()
                    .rev()
                    .fold(*last, |acc, premise| !premise || acc),
            )
        }
        _ => return None,
    })
}

/// Whether every assertion is true, exactly, with `root`'s symbol at its root and every other
/// symbol at its value in `values`; false when a node the assertions read has no exact value here.
pub(super) fn holds(
    nodes: &[RealNode],
    roots: &[RealRoot],
    values: &[RealEvalValue],
    root: &Root,
    control: &CheckControl,
) -> bool {
    let mut terms: Vec<Option<Term>> = Vec::with_capacity(nodes.len());
    for node in nodes {
        if control.poll().is_err() {
            return false;
        }
        let operands: Vec<Option<Term>> = node
            .args
            .iter()
            .map(|&child| {
                usize::try_from(child)
                    .ok()
                    .and_then(|child| terms.get(child).cloned().flatten())
            })
            .collect();
        terms.push(term(node, &operands, values, root, control));
    }
    roots.iter().all(|assertion| {
        usize::try_from(assertion.node)
            .ok()
            .and_then(|node| terms.get(node))
            .is_some_and(|term| matches!(term, Some(Term::Truth(true))))
    })
}

/// An integer numeral, negative ones as `(- n)`.
fn numeral(value: &Integer) -> String {
    if *value < 0 {
        format!("(- {})", Integer::from(-value))
    } else {
        value.to_string()
    }
}

/// `value` as the Model Validation track's checker reads an irrational root: `(root-of-with-interval
/// (coeffs c0 ... cn) a b)` takes integer coefficients by ascending degree and integer bounds, so
/// the root is scaled by the least power of two `d` whose integer bounds around it isolate it again
/// (checked by the kernel), the polynomial's variable is scaled to match, and the root is divided
/// back by `d`.
pub(super) fn printed(value: &AlgebraicValue, control: &CheckControl) -> Option<String> {
    let p = value.polynomial();
    let n = p.degree();
    let highest_first: Vec<ExactInteger> =
        (0..=n).rev().map(|i| p.coefficient(i).clone()).collect();
    let low = value.interval().low().to_rug();
    let high = value.interval().high().to_rug();
    for k in 0..PRINT_SCALINGS {
        let d = Integer::from(1) << k;
        let a = Rational::from(&low * &d).floor().into_numer_denom().0;
        let b = Rational::from(&high * &d).ceil().into_numer_denom().0;
        let isolates = validate_parts(
            control,
            &budget(),
            highest_first.clone(),
            ExactRational::from_rug(Rational::from((a.clone(), d.clone()))),
            ExactRational::from_rug(Rational::from((b.clone(), d.clone()))),
            value.root_index(),
        )
        .is_ok();
        if !isolates {
            continue;
        }
        // q(y) = d^n p(y / d): the coefficient of y^i is c_i d^(n - i).
        let coefficients: Vec<String> = (0..=n)
            .map(|i| {
                let power = u32::try_from(n - i).ok()?;
                Some(numeral(&(p.coefficient(i).to_rug() * d.clone().pow(power))))
            })
            .collect::<Option<_>>()?;
        let root = format!(
            "(root-of-with-interval (coeffs {}) {} {})",
            coefficients.join(" "),
            numeral(&a),
            numeral(&b)
        );
        return Some(if k == 0 {
            root
        } else {
            format!("(/ {root} {d})")
        });
    }
    None
}

#[cfg(test)]
#[path = "nonlinear_algebraic_tests.rs"]
mod tests;

#[path = "nonlinear_algebraic_point.rs"]
pub(super) mod point;
