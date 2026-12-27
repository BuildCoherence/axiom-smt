//! Positive-coordinate proposals for large sparse polynomial equalities.
//! Following subtropical real root finding (Sturm, arXiv:1501.04836), seek
//! an exponent whose term can dominate all terms of the opposite sign.
//! The separating direction and the sign change only guide the search.
//! The exact algebraic evaluator checks the entire input at a proposed root.

use super::{
    algebraic, search, CheckControl, Originals, Printed, RealEvalValue, RealRational, RealSort, K,
};
use rug::Rational;
use std::cmp::Ordering;

type Vector = [i32; search::SEARCH_SYMBOLS];

struct Term {
    powers: Vector,
    coefficient: Rational,
}

fn dot(a: &Vector, b: &Vector) -> i32 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

// Perceptron updates for (target - other) . direction > 0. Cap the
// coordinates to bound both the dot products and the dyadic exponents.
fn separate(target: &Vector, others: &[Vector], control: &CheckControl) -> Option<Vector> {
    let mut w = Vector::default();
    for _ in 0..16 {
        let mut changed = false;
        for other in others {
            control.poll().ok()?;
            if dot(&w, target) <= dot(&w, other) {
                for j in 0..w.len() {
                    w[j] += target[j] - other[j];
                    if w[j].abs() > 64 {
                        return None;
                    }
                }
                changed = true;
            }
        }
        if !changed {
            return Some(w);
        }
    }
    None
}

fn sign(terms: &[Term], powers: &Vector, control: &CheckControl) -> Option<Ordering> {
    let mut sum = Rational::new();
    for term in terms {
        control.poll().ok()?;
        sum += term.coefficient.clone() << dot(&term.powers, powers);
    }
    Some(sum.cmp0())
}

fn crossing(
    p: &search::Polynomial,
    n: usize,
    control: &CheckControl,
) -> Option<(u32, Vec<RealEvalValue>)> {
    if !(64..=16384).contains(&p.0.len()) {
        return None;
    }
    let mut terms = Vec::new();
    for (monomial, c) in &p.0 {
        control.poll().ok()?;
        if c.denom() != &1 || c.numer().significant_bits() > 256 {
            return None;
        }
        let mut powers = Vector::default();
        for &(v, k) in monomial {
            if k > 64 {
                return None;
            }
            *powers.get_mut(v as usize)? = k as i32;
        }
        terms.push(Term {
            powers,
            coefficient: c.clone(),
        });
    }
    terms.sort_unstable_by_key(|term| term.powers);
    let start = sign(&terms, &Vector::default(), control)?;
    if start == Ordering::Equal {
        return None;
    }
    let mut targets = Vec::new();
    let mut others = Vec::new();
    for term in &terms {
        if term.coefficient.cmp0() == start {
            others.push(term.powers);
        } else {
            targets.push(term);
        }
    }
    targets.sort_by_key(|t| std::cmp::Reverse(t.coefficient.clone().abs()));
    for target in targets.into_iter().take(12) {
        let Some(direction) = separate(&target.powers, &others, control) else {
            continue;
        };
        for scale in [1, 2, 4, 8] {
            let end = direction.map(|v| v * scale);
            if sign(&terms, &end, control)? == start {
                continue;
            }
            // Move from (1,...,1) to 2^end one coordinate at a time.
            let mut powers = Vector::default();
            for j in 0..n {
                if end[j] == 0 {
                    continue;
                }
                powers[j] = end[j];
                if sign(&terms, &powers, control)? != start {
                    let values = powers[..n]
                        .iter()
                        .map(|&k| {
                            let (a, b) = (Rational::from(1) << k).into_numer_denom();
                            RealEvalValue::Real(RealRational::from_parts(a, b))
                        })
                        .collect();
                    return Some((j as u32, values));
                }
            }
        }
    }
    None
}

pub(super) fn point(
    originals: &Originals,
    control: &CheckControl,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    let n = originals.symbols.len();
    if !(2..=search::SEARCH_SYMBOLS).contains(&n)
        || originals
            .symbols
            .iter()
            .any(|s| s.result_sort != RealSort::Real || !s.argument_sorts.is_empty())
        || !originals
            .nodes
            .iter()
            .any(|node| node.kind == K::Add && node.args.len() >= 64)
    {
        return None;
    }
    let active = control.within_work(5_000_000);
    let nodes = &originals.nodes;
    let clauses = search::clauses(nodes, &originals.roots, &active)?;
    let clause = clauses.into_iter().find(|&i| nodes[i].kind == K::Equal)?;
    let [a, b] = *nodes[clause].args else {
        return None;
    };
    let polynomials = search::polynomials(nodes, &active)?;
    let difference = polynomials[a as usize]
        .as_ref()?
        .add(polynomials[b as usize].as_ref()?, -1);
    let (symbol, values) = crossing(&difference, n, &active)?;
    let equality = algebraic::Equality {
        clause,
        symbol,
        difference,
    };
    let root = algebraic::roots_at(&equality, &values, &active)
        .into_iter()
        .find(|root| algebraic::holds(nodes, &originals.roots, &values, root, &active))?;
    let found = super::with_root(originals, values, root, &active)?;
    control.poll().ok()?;
    Some(found)
}
