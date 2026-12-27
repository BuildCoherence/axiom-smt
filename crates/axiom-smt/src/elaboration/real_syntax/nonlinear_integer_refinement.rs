use std::collections::{BTreeMap, HashSet};

use super::*;
use crate::certify::real_relaxation::refinement::Schema;
use rug::Rational;

// Polling work is shared across preparation, proposals and checked refutations, so an
// inconclusive integer round leaves the caller's model search available.
const WORK: usize = 4_194_304;
const PAIRS: usize = 4096;
/// The escalated general strategy's work: its caller's time bounds it instead.
const ESCALATED_WORK: usize = WORK * 4096;
const DOMAIN_PLANES: usize = 32;

enum Strategy {
    General,
    Combinations,
    /// The general strategy's rounds without a round or branch limit; its time bounds them.
    Escalated,
    NarrowPlanes,
    NarrowPlanesAndOrder,
    MagnitudePlanes,
    MonotonicPlanes,
    CornerPlanes,
    Models,
}

struct Guidance<'a> {
    factors: &'a [bool],
    order: bool,
    magnitude: Option<magnitude::Mode>,
}

pub(super) fn check(
    script: &str,
    logic: RealSyntaxLogic,
    parent: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>) {
    if !logic.is_integer() {
        return unknown("integer refinement requires an integer logic");
    }
    if let Some(original) = super::super::nonlinear_bounded::read_originals(script, logic, &parent)
    {
        if let Ok(mut source) =
            super::super::lowering::NonlinearSource::read(script, logic, &original.symbols, &parent)
        {
            if interval_proposal::refutes(&mut source, &original, &parent) {
                return (ScriptAnswer::Unsat, None);
            }
        }
    }
    let result = check_with_limits(script, logic, Rc::clone(&parent), WORK, PAIRS);
    if !matches!(result.0, ScriptAnswer::Unknown(_)) {
        return result;
    }
    for strategy in [
        Strategy::NarrowPlanes,
        Strategy::NarrowPlanesAndOrder,
        Strategy::MonotonicPlanes,
        Strategy::MagnitudePlanes,
        Strategy::CornerPlanes,
        Strategy::Combinations,
        Strategy::Models,
    ] {
        let work = if matches!(strategy, Strategy::Models) {
            Limits::corpus().work
        } else if matches!(strategy, Strategy::Combinations) {
            WORK * 4
        } else {
            WORK
        };
        let next = check_with_strategy(script, logic, Rc::clone(&parent), work, PAIRS, strategy);
        if !matches!(next.0, ScriptAnswer::Unknown(_)) {
            return next;
        }
    }
    result
}

/// The general strategy with [`ESCALATED_WORK`] and no round limit, within `control`. Termination
/// lassos often stop [`check`]'s strategies on their work or round limit; given far more, many
/// refute within seconds.
pub(super) fn check_escalated(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>) {
    check_with_strategy(
        script,
        logic,
        control,
        ESCALATED_WORK,
        PAIRS,
        Strategy::Escalated,
    )
}

fn check_with_limits(
    script: &str,
    logic: RealSyntaxLogic,
    parent: Rc<CheckControl>,
    work: usize,
    pairs: usize,
) -> (ScriptAnswer, Option<RealModel>) {
    check_with_strategy(script, logic, parent, work, pairs, Strategy::General)
}

fn check_with_strategy(
    script: &str,
    logic: RealSyntaxLogic,
    parent: Rc<CheckControl>,
    work: usize,
    pairs: usize,
    strategy: Strategy,
) -> (ScriptAnswer, Option<RealModel>) {
    if !logic.is_integer() {
        return unknown("integer refinement requires an integer logic");
    }
    let models = matches!(strategy, Strategy::Models);
    let control = Rc::new(parent.within_work(work));
    let limits = Limits {
        work,
        // Lassos whose integer searches need more than the abstraction's splits stop on them; the
        // escalated strategy's caller bounds its searches by time instead.
        branches: match strategy {
            Strategy::Models | Strategy::Escalated => Limits::corpus().branches,
            _ => ABSTRACTION_BRANCHES,
        },
        ..Limits::corpus()
    };
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: work,
        bits: limits.bits,
    };
    let Some(originals) = super::super::nonlinear_bounded::read_originals(script, logic, &control)
    else {
        return unknown("integer refinement preparation refused");
    };
    let mut source = match super::super::lowering::NonlinearSource::read(
        script,
        logic,
        &originals.symbols,
        &control,
    ) {
        Ok(source) => source,
        Err(reason) => return unknown(format!("source binding: {reason:?}")),
    };
    if let Err(reason) = source.matches(&originals, &control) {
        return unknown(format!("source binding: {reason:?}"));
    }
    let reachable = match polynomial(&originals, &mut meter) {
        Ok(reachable) => reachable,
        Err(reason) => return unknown(reason),
    };
    let abstraction = match abstraction(&originals, true, &mut meter, None) {
        Ok(abstraction) => abstraction,
        Err(reason) => return unknown(reason),
    };
    let mut remaining_pairs = pairs;
    let mut initial = match basics(&originals, &abstraction, &reachable, &mut meter) {
        Ok(initial) => initial,
        Err(reason) => return unknown(reason),
    };
    if initial.is_empty() && !models {
        return unknown("no binary integer products");
    }
    if matches!(strategy, Strategy::Combinations) {
        let Some(extra) = combinations::generate(&originals, &abstraction, &reachable, &mut meter)
        else {
            return unknown("no product combinations");
        };
        initial.extend(extra);
    }
    let narrow = if matches!(
        strategy,
        Strategy::NarrowPlanes | Strategy::NarrowPlanesAndOrder
    ) {
        match bounds::narrow(&originals, &mut meter) {
            Ok(narrow) if narrow.iter().any(|bounded| *bounded) => narrow,
            Ok(_) => return unknown("no narrow integer factors"),
            Err(reason) => return unknown(reason),
        }
    } else {
        Vec::new()
    };
    if matches!(strategy, Strategy::NarrowPlanes) {
        match domain_planes(
            &originals,
            &abstraction,
            &reachable,
            &mut remaining_pairs,
            &mut meter,
        ) {
            Ok(planes) => initial.extend(planes),
            Err(reason) => return unknown(reason),
        }
    }
    let mut lemmas = Vec::new();
    let mut claims = Vec::new();
    let mut seen = HashSet::new();
    if !models {
        append(
            std::mem::take(&mut initial),
            &mut lemmas,
            &mut claims,
            &mut seen,
        );
    }
    let mut preparation = int_lowering::IncrementalPreparation::new();
    let rounds = if models || matches!(strategy, Strategy::Escalated) {
        usize::MAX
    } else if matches!(strategy, Strategy::Combinations) {
        1
    } else {
        CHECKED_REFINEMENT_ROUNDS
    };
    for _ in 0..rounds {
        if let Err(reason) = control.poll() {
            return unknown(format!("integer refinement: {reason:?}"));
        }
        let script = abstraction.with_lemmas(&lemmas);
        let proposed = models.then(|| {
            int_lowering::run_relaxation_with_preparation(
                &mut script.as_bytes(),
                "integer linearization model",
                RealSyntaxLogic::QfLia,
                Rc::clone(&control),
                limits,
                None,
                Some(&mut preparation),
            )
        });
        let checked = match proposed {
            Some(row) if row.outcome != Outcome::Unsat => row,
            _ => int_lowering::run_nonlinear_refinement(
                &mut script.as_bytes(),
                &mut source,
                &originals,
                &claims,
                if models || matches!(strategy, Strategy::Combinations) {
                    Rc::clone(&control)
                } else {
                    Rc::new(control.within_work(work / 8))
                },
                limits,
            ),
        };
        if checked.outcome == Outcome::Unsat {
            if let Err(reason) = control.poll() {
                return unknown(format!("integer refinement: {reason:?}"));
            }
            return (ScriptAnswer::Unsat, None);
        }
        if matches!(strategy, Strategy::Combinations) {
            return unknown("no product combination conflict");
        }
        // Integral abstraction points can need cuts even when the Real relaxation
        // already has a model. Use the checked integer point before a rational proposal.
        let proposed = checked.model.or_else(|| {
            if models {
                return None;
            }
            let proposal = script
                .replacen("(set-logic QF_LIA)", "(set-logic QF_LRA)", 1)
                .replace(" Int", " Real");
            super::super::lowering::decide_model(
                &mut proposal.as_bytes(),
                Rc::new(control.within_work(work / 8)),
                limits.pivots,
            )
            .1
        });
        let mut added = false;
        if let Some(model) = proposed.as_ref() {
            if let Some(candidate) = integer_candidate(&source.originals, model) {
                let roots = RealRoots {
                    assertions: source.originals.roots.clone().into(),
                    assumptions: Box::new([]),
                };
                if satisfies(&source.originals, &roots, &candidate, &limits, &control) {
                    if let Err(reason) = control.poll() {
                        return unknown(format!("integer refinement: {reason:?}"));
                    }
                    return (ScriptAnswer::Sat, Some(candidate));
                }
            }
            if models {
                if let Some(candidate) = patching::search(&originals, &abstraction, model, &control)
                {
                    if let Err(reason) = control.poll() {
                        return unknown(format!("integer refinement: {reason:?}"));
                    }
                    return (ScriptAnswer::Sat, Some(candidate));
                }
                added = append(
                    std::mem::take(&mut initial),
                    &mut lemmas,
                    &mut claims,
                    &mut seen,
                );
            }
            let next = match guided(
                &originals,
                &abstraction,
                &reachable,
                Guidance {
                    factors: &narrow,
                    order: !matches!(strategy, Strategy::NarrowPlanes),
                    magnitude: match strategy {
                        Strategy::MagnitudePlanes => Some(magnitude::Mode::Magnitude),
                        Strategy::MonotonicPlanes | Strategy::Models => {
                            Some(magnitude::Mode::Monotonicity)
                        }
                        Strategy::CornerPlanes => Some(magnitude::Mode::Corners),
                        _ => None,
                    },
                },
                model,
                &mut remaining_pairs,
                &mut meter,
            ) {
                Ok(next) => next,
                Err(reason) => return unknown(reason),
            };
            added |= append(next, &mut lemmas, &mut claims, &mut seen);
        }
        if !added {
            return unknown(format!(
                "integer refinement: {:?}; {}",
                checked.outcome, checked.model_verdict
            ));
        }
    }
    unknown("integer refinement rounds spent")
}

fn append(
    next: Vec<(String, Claim)>,
    lemmas: &mut Vec<String>,
    claims: &mut Vec<Claim>,
    seen: &mut HashSet<String>,
) -> bool {
    let before = lemmas.len();
    for (text, claim) in next {
        if seen.insert(text.clone()) {
            lemmas.push(text);
            claims.push(claim);
        }
    }
    lemmas.len() != before
}

fn polynomial(original: &Originals, meter: &mut Meter<'_>) -> Result<Vec<bool>, String> {
    let mut reachable = vec![false; original.nodes.len()];
    let mut pending: Vec<_> = original.roots.iter().map(|root| root.node).collect();
    while let Some(id) = pending.pop() {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        let Some(visited) = reachable.get_mut(id as usize) else {
            return Err("invalid integer original node".into());
        };
        if *visited {
            continue;
        }
        *visited = true;
        let node = &original.nodes[id as usize];
        if !matches!(node.sort, RealSort::Int | RealSort::Boolean)
            || !matches!(
                node.kind,
                K::Variable(_)
                    | K::IntNumeral
                    | K::BoolLiteral(_)
                    | K::Add
                    | K::Sub
                    | K::UnaryMinus
                    | K::Mul
                    | K::LessThan
                    | K::LessEqual
                    | K::GreaterThan
                    | K::GreaterEqual
                    | K::Equal
                    | K::Distinct
                    | K::Not
                    | K::And
                    | K::Or
                    | K::Xor
                    | K::Implies
                    | K::Itte
            )
        {
            return Err("integer refinement requires a polynomial formula".into());
        }
        pending.extend_from_slice(&node.args);
    }
    Ok(reachable)
}

fn basics(
    originals: &Originals,
    abstraction: &Abstraction,
    reachable: &[bool],
    meter: &mut Meter<'_>,
) -> Result<Vec<(String, Claim)>, String> {
    let mut lemmas = Vec::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        if !reachable[id] || !abstraction.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        for (text, schema) in refinement::product_basics(
            &abstraction.names[left as usize],
            &abstraction.names[right as usize],
            &abstraction.names[id],
            true,
        ) {
            lemmas.push((
                text,
                Claim {
                    node: id as u32,
                    schema,
                },
            ));
        }
    }
    Ok(lemmas)
}

fn domain_planes(
    originals: &Originals,
    abstraction: &Abstraction,
    reachable: &[bool],
    remaining: &mut usize,
    meter: &mut Meter<'_>,
) -> Result<Vec<(String, Claim)>, String> {
    let available = *remaining;
    let intervals = bounds::node_intervals(originals, meter)?;
    let mut lemmas = Vec::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        if !reachable[id] || !abstraction.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        let domain = [left, right]
            .into_iter()
            .enumerate()
            .filter_map(|(side, factor)| {
                let Some((low, high)) = &intervals[factor as usize] else {
                    return None;
                };
                let width = high.clone() - low;
                (low <= high && width <= bounds::NARROW_WIDTH).then_some((width, side, low, high))
            })
            .min_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let Some((_, side, low, high)) = domain else {
            continue;
        };
        let zero = Rational::new();
        let mut value = low.clone();
        while value <= *high {
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            if value != 0 {
                if *remaining == 0 {
                    return Ok(lemmas);
                }
                *remaining -= 1;
                let anchors = if side == 0 {
                    [&value, &zero]
                } else {
                    [&zero, &value]
                };
                let planes = refinement::integer_planes(
                    &abstraction.names,
                    id as u32,
                    [left, right],
                    anchors,
                    meter.bits,
                );
                if lemmas.len() + planes.len() > DOMAIN_PLANES {
                    *remaining = available;
                    return Ok(Vec::new());
                }
                lemmas.extend(planes);
            }
            value += 1;
        }
    }
    Ok(lemmas)
}

fn integer_candidate(originals: &Originals, proposed: &RealModel) -> Option<RealModel> {
    let mut candidate = candidate(originals, proposed);
    for value in candidate.values.iter_mut() {
        if let RealEvalValue::Real(real) = value {
            if real.denominator() != &1 {
                return None;
            }
            *value = RealEvalValue::Int(real.numerator().clone());
        }
    }
    Some(candidate)
}

fn guided(
    originals: &Originals,
    abstraction: &Abstraction,
    reachable: &[bool],
    guidance: Guidance<'_>,
    model: &RealModel,
    remaining_pairs: &mut usize,
    meter: &mut Meter<'_>,
) -> Result<Vec<(String, Claim)>, String> {
    meter
        .take(originals.nodes.len())
        .map_err(|reason| format!("{reason:?}"))?;
    let assigned: HashMap<_, _> = model
        .symbols
        .iter()
        .zip(&model.symbol_values)
        .filter_map(|(symbol, value)| {
            Some((symbol.name.as_str(), model.values.get((*value)? as usize)?))
        })
        .collect();
    let candidate = candidate(originals, model);
    let values = refinement::values(
        &originals.nodes,
        &abstraction.names,
        &abstraction.fresh,
        &assigned,
        &candidate.values,
        meter.bits,
    );
    if guidance.magnitude == Some(magnitude::Mode::Magnitude) {
        let planes = magnitude::planes(
            originals,
            abstraction,
            reachable,
            &values,
            remaining_pairs,
            meter,
            magnitude::Mode::Magnitude,
        )?;
        if !planes.is_empty() {
            return Ok(planes);
        }
    }
    let number = |id: u32| match values.get(id as usize)?.as_ref()? {
        refinement::Value::Number(value) => Some(value),
        _ => None,
    };
    let narrow = guidance.factors;
    let mut focused = Vec::new();
    if !narrow.is_empty() {
        for (id, node) in originals.nodes.iter().enumerate() {
            meter.take(1).map_err(|reason| format!("{reason:?}"))?;
            if !reachable[id] || !abstraction.fresh[id] || node.kind != K::Mul {
                continue;
            }
            let &[left, right] = node.args.as_ref() else {
                continue;
            };
            let (Some(a), Some(b), Some(t)) = (number(left), number(right), number(id as u32))
            else {
                continue;
            };
            if !((narrow[left as usize] && *a.denom() == 1)
                || (narrow[right as usize] && *b.denom() == 1))
                || *t == Rational::from(a * b)
            {
                continue;
            }
            focused.extend(refinement::integer_planes(
                &abstraction.names,
                id as u32,
                [left, right],
                [a, b],
                meter.bits,
            ));
        }
    }
    let has_focus = !focused.is_empty();
    let mut lemmas =
        if let Some(mode @ (magnitude::Mode::Monotonicity | magnitude::Mode::Corners)) =
            guidance.magnitude
        {
            magnitude::planes(
                originals,
                abstraction,
                reachable,
                &values,
                remaining_pairs,
                meter,
                mode,
            )?
        } else {
            Vec::new()
        };
    lemmas.extend(focused);
    if has_focus && !guidance.order {
        return Ok(lemmas);
    }
    let mut shared: BTreeMap<u32, Vec<(u32, u8, Rational)>> = BTreeMap::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).map_err(|reason| format!("{reason:?}"))?;
        if !reachable[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        let (Some(a), Some(b), Some(t)) = (number(left), number(right), number(id as u32)) else {
            continue;
        };
        if !has_focus && abstraction.fresh[id] && *t != Rational::from(a * b) {
            lemmas.extend(refinement::integer_planes(
                &abstraction.names,
                id as u32,
                [left, right],
                [a, b],
                meter.bits,
            ));
        }
        for (side, factor, other) in [(0, left, b), (1, right, a)] {
            if let K::Variable(symbol) = originals.nodes[factor as usize].kind {
                shared
                    .entry(symbol)
                    .or_default()
                    .push((id as u32, side, other.clone()));
            }
        }
    }
    for products in shared.values_mut() {
        meter
            .take(products.len())
            .map_err(|reason| format!("{reason:?}"))?;
        products.sort_by(|a, b| a.2.cmp(&b.2).then((a.0, a.1).cmp(&(b.0, b.1))));
        for adjacent in products.windows(2) {
            for (left, right) in [(&adjacent[0], &adjacent[1]), (&adjacent[1], &adjacent[0])] {
                if *remaining_pairs == 0 {
                    return Ok(lemmas);
                }
                *remaining_pairs -= 1;
                meter.take(1).map_err(|reason| format!("{reason:?}"))?;
                if left.0 == right.0 {
                    continue;
                }
                let factor = originals.nodes[left.0 as usize].args[left.1 as usize];
                let Some(value) = number(factor) else {
                    continue;
                };
                if value == &0 {
                    continue;
                }
                let positive = value > &0;
                let (Some(p), Some(q)) = (number(left.0), number(right.0)) else {
                    continue;
                };
                let expected = left.2 <= right.2;
                let actual = if positive { p <= q } else { p >= q };
                if expected == actual {
                    continue;
                }
                let other_left = originals.nodes[left.0 as usize].args[1 - left.1 as usize];
                let other_right = originals.nodes[right.0 as usize].args[1 - right.1 as usize];
                let (guard, relation) = if positive { (">", "<=") } else { ("<", ">=") };
                let names = &abstraction.names;
                lemmas.push((
                    format!(
                        "(=> ({guard} {} 0) (= (<= {} {}) ({relation} {} {})))",
                        names[factor as usize],
                        names[other_left as usize],
                        names[other_right as usize],
                        names[left.0 as usize],
                        names[right.0 as usize]
                    ),
                    Claim {
                        node: left.0,
                        schema: Schema::ProductOrder {
                            other: right.0,
                            shared_left: left.1,
                            shared_right: right.1,
                            positive,
                        },
                    },
                ));
            }
        }
    }
    Ok(lemmas)
}

#[path = "nonlinear_integer_combinations.rs"]
mod combinations;

#[path = "nonlinear_integer_refinement_bounds.rs"]
pub(super) mod bounds;

#[path = "nonlinear_integer_refinement_magnitude.rs"]
mod magnitude;

#[cfg(test)]
#[path = "nonlinear_integer_refinement_tests.rs"]
mod tests;
