//! Combine two inequalities with positive weights to cancel a common
//! term. A strictly negative sum is impossible if it expands to a
//! polynomial with nonnegative coefficients in nonnegative quantities.
use super::*;
use std::collections::BTreeSet;

struct Shift<'a> {
    variable: &'a str,
    rest: Poly,
    scale: Rational,
}

fn shifts(rows: &[Bound]) -> Vec<Shift<'_>> {
    let mut result = Vec::new();
    for row in rows {
        let p = &row.value;
        if p.constant != 0 || p.terms.len() > 2 {
            continue;
        }
        for (variable, c) in &p.terms {
            if variable.contains('*') || (p.terms.len() == 1 && c < &0) {
                continue;
            }
            let mut rest = p.clone();
            rest.terms.remove(variable);
            if independent(&rest, variable) {
                result.push(Shift {
                    variable,
                    rest,
                    scale: -c.clone().recip(),
                });
            }
        }
    }
    result
}

fn expand(e: &mut Elimination, p: &Poly, shift: &Shift, depth: usize) -> Option<Poly> {
    // c*x + rest <= 0 gives x = -(rest + slack)/c, slack >= 0.
    // No input variable can contain '@'. Use a distinct slack per step.
    let mut replacement = shift.rest.clone();
    replacement.terms.insert(format!("@slack{depth}"), 1.into());
    let value = replacement.scaled(&shift.scale);
    substitute(e, p, shift.variable, &value)
}

fn proves(
    e: &mut Elimination,
    p: &Poly,
    known: &BTreeSet<&str>,
    options: &[Shift],
    depth: usize,
    budget: &mut usize,
) -> bool {
    if p.constant < 0 || p.terms.len() > 32 || *budget == 0 || e.charge(0).is_err() {
        return false;
    }
    *budget -= 1;
    if p.terms.iter().all(|(name, c)| {
        c > &0
            && name
                .split('*')
                .all(|x| x.starts_with("@slack") || known.contains(x))
    }) {
        return true;
    }
    if depth == 3 {
        return false;
    }
    for shift in options {
        if *budget == 0 {
            break;
        }
        if independent(p, shift.variable)
            || shift
                .rest
                .terms
                .keys()
                .flat_map(|key| key.split('*'))
                .any(|x| independent(p, x))
        {
            continue;
        }
        if let Some(next) = expand(e, p, shift, depth) {
            if proves(e, &next, known, options, depth + 1, budget) {
                return true;
            }
        }
    }
    false
}

pub(super) fn refute(
    e: &mut Elimination,
    rows: &[Bound],
    positive: &BTreeSet<String>,
) -> Option<()> {
    let known = rows.iter().filter_map(|r| nonnegative(&r.value)).collect();
    let options = shifts(rows);
    let mut budget = 256;
    let mut pairs = Vec::new();
    let mut augmented = rows.to_vec();
    // A comparison without a quotient may need the same scale as
    // its neighbour. Strict inequalities stay strict because d > 0.
    for d in positive.iter().take(2) {
        let factor = Poly {
            terms: BTreeMap::from([(d.clone(), 1.into())]),
            ..Poly::default()
        };
        for row in rows {
            if row.value.terms.len() >= 2 {
                let Some(value) = multiply(e, &row.value, &factor) else {
                    continue;
                };
                augmented.push(Bound {
                    value,
                    strict: row.strict,
                });
            }
        }
    }
    for (i, row) in augmented.iter().enumerate() {
        let p = &row.value;
        if p.terms.len() < 2 {
            continue;
        }
        for other in &augmented[..i.min(rows.len())] {
            if !(row.strict || other.strict) || other.value.terms.len() < 2 {
                continue;
            }
            let mut scales = BTreeSet::new();
            for (name, c) in &p.terms {
                e.charge(0).ok()?;
                if let Some(d) = other.value.terms.get(name) {
                    if (c > &0) != (d > &0) {
                        scales.insert(-Rational::from(c / d));
                    }
                }
            }
            for scale in scales {
                let mut sum = p.clone();
                sum.add(&other.value, &scale);
                let removed = p.terms.len() + other.value.terms.len() - sum.terms.len();
                pairs.push((std::cmp::Reverse(removed), sum));
                if pairs.len() > 128 {
                    return None;
                }
            }
        }
    }
    pairs.sort_by_key(|(score, _)| *score);
    pairs
        .into_iter()
        .any(|(_, p)| proves(e, &p, &known, &options, 0, &mut budget))
        .then_some(())
}
