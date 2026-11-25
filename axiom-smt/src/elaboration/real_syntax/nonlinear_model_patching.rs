use std::collections::HashMap;

use rug::Rational;

use super::refinement::{self, Value};
use super::*;

const WORK: usize = 262_144;
const ATTEMPTS: usize = 32;
const ROUNDS: usize = 4;

struct Product {
    node: usize,
    target: Rational,
}

fn number(values: &[Option<Value>], id: usize) -> Option<&Rational> {
    match values.get(id)?.as_ref()? {
        Value::Number(value) => Some(value),
        _ => None,
    }
}

fn folded(
    originals: &Originals,
    point: &RealModel,
    meter: &mut Meter<'_>,
) -> Option<Vec<Option<Value>>> {
    meter.take(originals.nodes.len()).ok()?;
    Some(refinement::values(
        &originals.nodes,
        &[],
        &vec![false; originals.nodes.len()],
        &HashMap::new(),
        &point.values,
        meter.bits,
    ))
}

fn exact(products: &[Product], values: &[Option<Value>]) -> Vec<bool> {
    products
        .iter()
        .map(|product| number(values, product.node) == Some(&product.target))
        .collect()
}

fn replacement(
    originals: &Originals,
    product: &Product,
    free: usize,
    values: &[Option<Value>],
    meter: &mut Meter<'_>,
) -> Option<(usize, Rational)> {
    let args = &originals.nodes[product.node].args;
    let K::Variable(symbol) = originals.nodes[args[free] as usize].kind else {
        return None;
    };
    let mut coefficient = Rational::from(1);
    for (index, &id) in args.iter().enumerate() {
        meter.take(1).ok()?;
        if index == free {
            continue;
        }
        // A repeated factor would require a root rather than exact linear isolation.
        if originals.nodes[id as usize].kind == K::Variable(symbol) {
            return None;
        }
        coefficient *= number(values, id as usize)?;
        if coefficient.numer().significant_bits() as usize > meter.bits {
            return None;
        }
    }
    if coefficient == 0 {
        return None;
    }
    let value = product.target.clone() / coefficient;
    (*value.denom() == 1 && value.numer().significant_bits() as usize <= meter.bits)
        .then_some((symbol as usize, value))
}

/// Repairs exact product targets from a linear model. This produces values only; the original
/// assertions, including every guard and linear dependency, judge each completed candidate.
pub(super) fn search(
    originals: &Originals,
    view: &Abstraction,
    preferred: &RealModel,
    control: &CheckControl,
) -> Option<RealModel> {
    let active = control.within_work(WORK);
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound: WORK,
        bits: limits.bits,
    };
    let assigned: HashMap<_, _> = preferred
        .symbols
        .iter()
        .zip(&preferred.symbol_values)
        .filter_map(|(symbol, value)| {
            Some((
                symbol.name.as_str(),
                preferred.values.get((*value)? as usize)?,
            ))
        })
        .collect();
    let mut point = candidate(originals, preferred);
    for value in point.values.iter_mut() {
        if let RealEvalValue::Real(real) = value {
            *value = RealEvalValue::Int(real.numerator().clone() / real.denominator());
        }
    }
    let mut products = Vec::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !view.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let target = match *assigned.get(view.names[id].as_str())? {
            RealEvalValue::Int(value) => Rational::from(value.clone()),
            RealEvalValue::Real(value) if value.denominator() == &1 => {
                Rational::from(value.numerator().clone())
            }
            _ => continue,
        };
        products.push(Product { node: id, target });
    }
    if products.is_empty() {
        return None;
    }
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let mut values = folded(originals, &point, &mut meter)?;
    let mut correct = exact(&products, &values);
    let mut attempts = 0;
    for _ in 0..ROUNDS {
        let mut changed = false;
        for (index, product) in products.iter().enumerate() {
            meter.take(1).ok()?;
            if correct[index] {
                continue;
            }
            for free in 0..originals.nodes[product.node].args.len() {
                let Some((symbol, value)) =
                    replacement(originals, product, free, &values, &mut meter)
                else {
                    continue;
                };
                attempts += 1;
                if attempts > ATTEMPTS {
                    return None;
                }
                let mut patched = point.clone();
                patched.values[symbol] = RealEvalValue::Int(value.numer().clone());
                let next = folded(originals, &patched, &mut meter)?;
                let repaired = exact(&products, &next);
                // Preserve already correct products while repairing another one.
                if !repaired[index]
                    || correct
                        .iter()
                        .zip(&repaired)
                        .any(|(&old, &new)| old && !new)
                {
                    continue;
                }
                if satisfies(originals, &roots, &patched, &limits, &active) {
                    control.poll().ok()?;
                    return Some(patched);
                }
                point = patched;
                values = next;
                correct = repaired;
                changed = true;
                break;
            }
        }
        if !changed {
            break;
        }
    }
    // Re-solve linear dependencies after choosing factors near the repaired point.
    super::partial_model(originals, true, Some(&point), &active)
}

#[cfg(test)]
#[path = "nonlinear_model_patching_tests.rs"]
mod tests;
