use std::collections::HashMap;

use super::search::{clauses, integer_polynomials, Polynomial};
use super::{model_of, satisfies, Limits, Originals};
use crate::certify::real_eval::{RealEvalValue, RealModel, RealNodeKind as K, RealRoots, RealSort};
use crate::check_control::CheckControl;

/// Three independent value tables make the residual lookup a quadratic search.
const COORDINATES: usize = 3;
/// At most 1,024 samples per coordinate bound a pass to 2^20 pair lookups.
const DOMAIN_BITS: [u32; 2] = [8, 10];

fn separated(p: &Polynomial, control: &CheckControl) -> Option<(i128, [Vec<i128>; COORDINATES])> {
    let mut constant = 0i128;
    let mut coefficients: [Vec<i128>; COORDINATES] = std::array::from_fn(|_| Vec::new());
    for (monomial, coefficient) in &p.0 {
        control.poll().ok()?;
        if *coefficient.denom() != 1 {
            return None;
        }
        let coefficient = coefficient.numer().to_i128()?;
        match monomial.as_slice() {
            [] => constant = constant.checked_add(coefficient)?,
            &[(symbol, exponent)] if exponent != 0 => {
                let row = coefficients.get_mut(symbol as usize)?;
                row.resize(row.len().max(exponent as usize + 1), 0);
                row[exponent as usize] = row[exponent as usize].checked_add(coefficient)?;
            }
            _ => return None,
        }
    }
    if coefficients.iter().any(|row| row.len() < 2) || coefficients.iter().all(|row| row.len() == 2)
    {
        return None;
    }
    Some((constant.checked_neg()?, coefficients))
}

fn value(coefficients: &[i128], point: i64, control: &CheckControl) -> Option<i128> {
    let mut value = 0i128;
    for &coefficient in coefficients.iter().rev() {
        control.poll().ok()?;
        value = value
            .checked_mul(i128::from(point))?
            .checked_add(coefficient)?;
    }
    Some(value)
}

fn samples(coefficients: &[i128], bits: u32, control: &CheckControl) -> Option<Vec<(i128, i64)>> {
    let radius = 1i64 << (bits - 1);
    let mut samples = Vec::new();
    for point in -radius..radius {
        control.poll().ok()?;
        if let Some(value) = value(coefficients, point, control) {
            samples.push((value, point));
        }
    }
    Some(samples)
}

/// A bounded integer proposal; only the complete original-assertion guard accepts a model.
pub(in super::super) fn search(originals: &Originals, parent: &CheckControl) -> Option<RealModel> {
    if originals.symbols.len() != COORDINATES
        || originals
            .symbols
            .iter()
            .any(|s| s.result_sort != RealSort::Int || !s.argument_sorts.is_empty())
    {
        return None;
    }
    let limits = Limits::corpus();
    let control = parent.within_work(limits.work / 8);
    let polynomials = integer_polynomials(&originals.nodes, &control)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    for clause in clauses(&originals.nodes, &originals.roots, &control)? {
        control.poll().ok()?;
        let node = &originals.nodes[clause];
        if node.kind != K::Equal {
            continue;
        }
        for pair in node.args.windows(2) {
            let (Some(left), Some(right)) = (
                &polynomials[pair[0] as usize],
                &polynomials[pair[1] as usize],
            ) else {
                continue;
            };
            let Some((target, coefficients)) = separated(&left.add(right, -1), &control) else {
                continue;
            };
            for bits in DOMAIN_BITS {
                let first = samples(&coefficients[0], bits, &control)?;
                let second = samples(&coefficients[1], bits, &control)?;
                let mut third: HashMap<i128, Vec<i64>> = HashMap::new();
                for (value, point) in samples(&coefficients[2], bits, &control)? {
                    third.entry(value).or_default().push(point);
                }
                for &(a, x) in &first {
                    for &(b, y) in &second {
                        control.poll().ok()?;
                        let Some(wanted) =
                            target.checked_sub(a).and_then(|rest| rest.checked_sub(b))
                        else {
                            continue;
                        };
                        let Some(points) = third.get(&wanted) else {
                            continue;
                        };
                        for &z in points {
                            control.poll().ok()?;
                            let model = model_of(
                                originals,
                                vec![
                                    RealEvalValue::Int(x.into()),
                                    RealEvalValue::Int(y.into()),
                                    RealEvalValue::Int(z.into()),
                                ],
                            );
                            if satisfies(originals, &roots, &model, &limits, &control) {
                                control.poll().ok()?;
                                parent.poll().ok()?;
                                return Some(model);
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
#[path = "nonlinear_separable_search_tests.rs"]
mod tests;
