use std::collections::BTreeMap;
use std::fmt::Write;
use std::rc::Rc;

use rug::Rational;

use super::refinement::{self, Value};
use super::{
    abstraction, candidate, satisfies, CheckControl, Decision, Limits, Meter, Originals, RealModel,
    RealRational, RealRoots, RealSort, K,
};

// Each product chooses one free factor; the others take an exact value near the proposal.
const REPAIR_ALTERNATIVES: usize = 256;
const REPAIR_PIVOTS: usize = 512;
const REPAIR_SEEDS: &[i32] = &[0, 1, -1, 2, -2];

struct Domain {
    node: u32,
    low: Rational,
    high: Rational,
    products: Vec<(usize, u32)>,
}

fn domain_constraints(
    originals: &Originals,
    view: &super::Abstraction,
    meter: &mut Meter<'_>,
    mut remaining: usize,
) -> Option<Vec<String>> {
    let intervals = super::integer_refinement::bounds::intervals(originals, meter).ok()?;
    let mut domains = BTreeMap::<u32, Domain>::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !view.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        let mut choices = Vec::new();
        for (factor, other) in [(left, right), (right, left)] {
            let K::Variable(symbol) = originals.nodes[factor as usize].kind else {
                continue;
            };
            if originals.symbols[symbol as usize].result_sort != RealSort::Int {
                continue;
            }
            let (Some(low), Some(high)) = &intervals[symbol as usize] else {
                continue;
            };
            if low > high
                || *low.denom() != 1
                || *high.denom() != 1
                || low.numer().significant_bits() as usize > meter.bits
                || high.numer().significant_bits() as usize > meter.bits
            {
                continue;
            }
            let width = high.clone() - low;
            if width > super::integer_refinement::bounds::NARROW_WIDTH {
                continue;
            }
            let count = width.numer().to_u32()? as usize + 1;
            choices.push((count, symbol, factor, other, low.clone(), high.clone()));
        }
        choices.sort_by_key(|&(count, symbol, ..)| (count, symbol));
        let Some((count, symbol, factor, other, low, high)) = choices.into_iter().next() else {
            continue;
        };
        if let Some(domain) = domains.get_mut(&symbol) {
            domain.products.push((id, other));
        } else if count <= remaining {
            remaining -= count;
            domains.insert(
                symbol,
                Domain {
                    node: factor,
                    low,
                    high,
                    products: vec![(id, other)],
                },
            );
        }
    }
    let mut constraints = Vec::new();
    for domain in domains.into_values() {
        let mut choices = Vec::new();
        let mut value = domain.low;
        while value <= domain.high {
            meter.take(1).ok()?;
            let value_text = numeral(&value, true)?;
            let mut choice = format!(
                "(and (= {} {})",
                view.names[domain.node as usize], value_text
            );
            for &(product, other) in &domain.products {
                meter.take(1).ok()?;
                write!(
                    choice,
                    " (= {} (* {} {}))",
                    view.names[product], value_text, view.names[other as usize]
                )
                .ok()?;
            }
            choice.push(')');
            choices.push(choice);
            value += 1;
        }
        constraints.push(format!("(or {})", choices.join(" ")));
    }
    (!constraints.is_empty()).then_some(constraints)
}

fn numeral(value: &Rational, integer: bool) -> Option<String> {
    if integer {
        (*value.denom() == 1).then(|| super::super::script::integer(value.numer()))
    } else {
        Some(super::super::script::real(&RealRational::from_parts(
            value.numer().clone(),
            value.denom().clone(),
        )))
    }
}

fn constraints(
    originals: &Originals,
    view: &super::Abstraction,
    values: &[Option<Value>],
    integer: bool,
    meter: &mut Meter<'_>,
) -> Option<Vec<String>> {
    let mut constraints = Vec::new();
    let mut alternatives = 0;
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !view.fresh[id] {
            continue;
        }
        let number = |child: u32| match values.get(child as usize)?.as_ref()? {
            Value::Number(value) => Some(value.clone()),
            _ => None,
        };
        let mut choices = Vec::new();
        match node.kind {
            K::Mul => {
                if node.args.len() > REPAIR_ALTERNATIVES {
                    return None;
                }
                for free in 0..node.args.len() {
                    for &shift in REPAIR_SEEDS {
                        meter.take(node.args.len()).ok()?;
                        let mut choice = String::from("(and");
                        let mut coefficient = Rational::from(1);
                        for (index, &child) in node.args.iter().enumerate() {
                            if index == free {
                                continue;
                            }
                            let value = number(child)? + shift;
                            coefficient *= &value;
                            if coefficient.numer().significant_bits() as usize > meter.bits
                                || coefficient.denom().significant_bits() as usize > meter.bits
                            {
                                return None;
                            }
                            write!(
                                choice,
                                " (= {} {})",
                                view.names[child as usize],
                                numeral(&value, integer)?
                            )
                            .ok()?;
                        }
                        write!(
                            choice,
                            " (= {} (* {} {})))",
                            view.names[id],
                            numeral(&coefficient, integer)?,
                            view.names[node.args[free] as usize]
                        )
                        .ok()?;
                        if !choices.contains(&choice) {
                            choices.push(choice);
                            alternatives += 1;
                            if alternatives > REPAIR_ALTERNATIVES {
                                return None;
                            }
                        }
                    }
                }
            }
            K::Div if node.args.len() == 2 => {
                let divisor = node.args[1] as usize;
                for &shift in REPAIR_SEEDS {
                    meter.take(1).ok()?;
                    let value = number(node.args[1])? + shift;
                    if value == 0 {
                        continue;
                    }
                    choices.push(format!(
                        "(and (= {} {}) (= {} (* {} {})))",
                        view.names[divisor],
                        numeral(&value, integer)?,
                        view.names[id],
                        numeral(&Rational::from(value.recip_ref()), integer)?,
                        view.names[node.args[0] as usize]
                    ));
                    alternatives += 1;
                    if alternatives > REPAIR_ALTERNATIVES {
                        return None;
                    }
                }
            }
            _ => return None,
        }
        if choices.is_empty() {
            return None;
        }
        constraints.push(format!("(or {})", choices.join(" ")));
    }
    (!constraints.is_empty()).then_some(constraints)
}

pub(super) fn search(
    originals: &Originals,
    integer: bool,
    preferred: &RealModel,
    control: &CheckControl,
) -> Option<RealModel> {
    let limits = Limits::corpus();
    let bound = limits.work / 4;
    let active = Rc::new(control.within_work(bound));
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound,
        bits: limits.bits,
    };
    meter.take(originals.nodes.len()).ok()?;
    let folded = refinement::values(
        &originals.nodes,
        &[],
        &vec![false; originals.nodes.len()],
        &Default::default(),
        &preferred.values,
        limits.bits,
    );
    let view = abstraction(originals, integer, &mut meter, None).ok()?;
    let constraints = constraints(originals, &view, &folded, integer, &mut meter)?;
    let repaired = proposal(
        originals,
        integer,
        &view,
        &constraints,
        &active,
        limits,
        bound,
    )?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    if !satisfies(originals, &roots, &repaired, &limits, &active) {
        return None;
    }
    control.poll().ok()?;
    Some(repaired)
}

fn proposal(
    originals: &Originals,
    integer: bool,
    view: &super::Abstraction,
    constraints: &[String],
    active: &Rc<CheckControl>,
    limits: Limits,
    bound: usize,
) -> Option<RealModel> {
    let script = view.with_lemmas(constraints);
    let hint = if integer {
        let row = super::int_lowering::run_relaxation(
            &mut script.as_bytes(),
            "model repair",
            super::super::RealSyntaxLogic::QfLia,
            Rc::clone(active),
            Limits {
                work: bound,
                branches: 64,
                pivots: REPAIR_PIVOTS,
                ..limits
            },
            None,
        );
        matches!(row.outcome, super::Outcome::CheckedSat)
            .then_some(row.model)
            .flatten()
    } else {
        let (decision, model) = super::super::lowering::decide_model(
            &mut script.as_bytes(),
            Rc::clone(active),
            REPAIR_PIVOTS,
        );
        matches!(decision, Decision::CheckedSat)
            .then_some(model)
            .flatten()
    }?;
    Some(candidate(originals, &hint))
}

pub(in super::super) fn bounded(
    originals: &Originals,
    control: &CheckControl,
) -> Option<RealModel> {
    #[cfg(test)]
    tests::before_bounded();
    let limits = Limits::corpus();
    let bound = limits.work / 4;
    let active = Rc::new(control.within_work(bound));
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound,
        bits: limits.bits,
    };
    let view = abstraction(originals, true, &mut meter, None).ok()?;
    let constraints = domain_constraints(originals, &view, &mut meter, REPAIR_ALTERNATIVES)?;
    let proposed = proposal(originals, true, &view, &constraints, &active, limits, bound)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let model = if satisfies(originals, &roots, &proposed, &limits, &active) {
        proposed
    } else {
        super::partial_model(originals, true, Some(&proposed), &active)?
    };
    control.poll().ok()?;
    Some(model)
}

#[cfg(test)]
#[path = "nonlinear_model_repair_tests.rs"]
mod tests;
