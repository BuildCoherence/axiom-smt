//! Partial numeric assignments become a folded linear candidate problem. Its answer is only a
//! model proposal: every numeric value is restored before the original assertions judge SAT.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rug::Rational;

use super::super::lowering::decide_model;
use super::super::RealSyntaxLogic;
use super::refinement::{self, Value};
use super::{
    int_lowering, CheckControl, Decision, ExactInteger, ExactRational, Limits, Meter, Originals,
    Outcome, RealEvalValue, RealModel, RealRational, RealRoots, RealSort, K,
};

const FACTORS: usize = 32;
const PIVOTS: usize = 512;

fn literal(
    originals: &Originals,
    id: u32,
    integer: bool,
    depth: usize,
    meter: &mut Meter<'_>,
) -> Option<ExactRational> {
    meter.take(1).ok()?;
    let node = &originals.nodes[id as usize];
    if let Some(value) = &node.constant {
        return ExactRational::new(
            ExactInteger::from_rug(value.numerator().clone()),
            ExactInteger::from_rug(value.denominator().clone()),
        )
        .ok();
    }
    if depth == 0 {
        return None;
    }
    use super::super::RealSyntaxOperator as P;
    let operator = match node.kind {
        K::Add => P::Add,
        K::Mul => P::Mul,
        K::Sub | K::UnaryMinus => P::Sub,
        K::Div => P::Div,
        K::IntDiv => P::IntegerDiv,
        K::IntMod => P::Mod,
        K::IntAbs => P::Abs,
        _ => return None,
    };
    let operands: Vec<_> = node
        .args
        .iter()
        .map(|&child| literal(originals, child, integer, depth - 1, meter))
        .collect();
    super::super::applications::bounded_fold(operator, &operands, integer)
        .ok()
        .flatten()
}

fn assign(
    originals: &Originals,
    fixed: &mut [Option<Rational>],
    symbol: u32,
    value: Rational,
) -> Option<bool> {
    let sort = originals.symbols[symbol as usize].result_sort;
    if !matches!(sort, RealSort::Int | RealSort::Real) {
        return Some(false);
    }
    if sort == RealSort::Int && *value.denom() != 1 {
        return None;
    }
    let slot = &mut fixed[symbol as usize];
    match slot {
        Some(previous) => (previous == &value).then_some(false),
        None => {
            *slot = Some(value);
            Some(true)
        }
    }
}

fn model(originals: &Originals, fixed: &[Option<Rational>]) -> Option<RealModel> {
    let mut values = Vec::with_capacity(fixed.len());
    for (symbol, value) in originals.symbols.iter().zip(fixed) {
        let value = value.clone().unwrap_or_default();
        values.push(match symbol.result_sort {
            RealSort::Int if *value.denom() == 1 => RealEvalValue::Int(value.numer().clone()),
            RealSort::Real => RealEvalValue::Real(RealRational::from_parts(
                value.numer().clone(),
                value.denom().clone(),
            )),
            RealSort::Boolean => RealEvalValue::Boolean(false),
            _ => return None,
        });
    }
    Some(super::model_of(originals, values))
}

fn values(
    originals: &Originals,
    fixed: &[Option<Rational>],
    meter: &mut Meter<'_>,
) -> Option<Vec<Option<Value>>> {
    meter.take(originals.nodes.len()).ok()?;
    let point = model(originals, fixed)?;
    let names = vec![String::new(); originals.nodes.len()];
    let fresh: Vec<_> = originals
        .nodes
        .iter()
        .map(|node| matches!(node.kind, K::Variable(symbol) if fixed[symbol as usize].is_none()))
        .collect();
    Some(refinement::values(
        &originals.nodes,
        &names,
        &fresh,
        &HashMap::new(),
        &point.values,
        meter.bits,
    ))
}

fn factors(
    originals: &Originals,
    fixed: &[Option<Rational>],
    folded: &[Option<Value>],
    meter: &mut Meter<'_>,
    flatten: bool,
) -> Option<Vec<usize>> {
    let mut selected = Vec::new();
    let mut multiplied = Vec::new();
    if flatten {
        multiplied.resize(originals.nodes.len(), false);
        for node in &originals.nodes {
            meter.take(1).ok()?;
            if node.kind == K::Mul {
                for &child in &node.args {
                    if originals.nodes[child as usize].kind == K::Mul {
                        multiplied[child as usize] = true;
                    }
                }
            }
        }
    }
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        match node.kind {
            K::Mul if !flatten || !multiplied[id] => {
                let mut unknown = Vec::new();
                let mut pending: Vec<_> = node.args.iter().rev().copied().collect();
                let mut expanded = HashSet::new();
                while let Some(child) = pending.pop() {
                    if flatten {
                        meter.take(1).ok()?;
                    }
                    if matches!(folded[child as usize], Some(Value::Number(_))) {
                        continue;
                    }
                    let factor = &originals.nodes[child as usize];
                    if flatten && factor.kind == K::Mul {
                        if expanded.insert(child) {
                            pending.extend(factor.args.iter().rev().copied());
                        } else {
                            // A repeated product must be fixed; do not expand its DAG again.
                            selected.push(child);
                        }
                    } else {
                        unknown.push(child);
                    }
                }
                if unknown.len() > 1 {
                    let leave = unknown
                        .iter()
                        .position(|&id| {
                            !matches!(originals.nodes[id as usize].kind, K::Variable(_))
                        })
                        .unwrap_or(unknown.len() - 1);
                    selected.extend(
                        unknown
                            .into_iter()
                            .enumerate()
                            .filter_map(|(index, id)| (index != leave).then_some(id)),
                    );
                }
            }
            K::Div | K::IntDiv | K::IntMod => selected.extend(node.args.iter().skip(1).copied()),
            _ => {}
        }
    }
    let mut visited = vec![false; originals.nodes.len()];
    let mut chosen = vec![false; fixed.len()];
    let mut count = 0;
    while let Some(id) = selected.pop() {
        meter.take(1).ok()?;
        if std::mem::replace(&mut visited[id as usize], true) {
            continue;
        }
        let node = &originals.nodes[id as usize];
        if let K::Variable(symbol) = node.kind {
            let symbol = symbol as usize;
            if fixed[symbol].is_none()
                && !chosen[symbol]
                && matches!(
                    originals.symbols[symbol].result_sort,
                    RealSort::Int | RealSort::Real
                )
            {
                chosen[symbol] = true;
                count += 1;
                if count > FACTORS {
                    return Some(Vec::new());
                }
            }
        }
        selected.extend(node.args.iter().copied());
    }
    Some(
        chosen
            .iter()
            .enumerate()
            .filter_map(|(id, &chosen)| chosen.then_some(id))
            .collect(),
    )
}

/// Completes a forced assignment, or fixes factors near a spurious model before linear completion.
pub(in crate::elaboration::real_syntax) fn search(
    originals: &Originals,
    integer: bool,
    preferred: Option<&RealModel>,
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
    let mut pending: Vec<_> = originals.roots.iter().map(|root| root.node).collect();
    let mut seen = vec![false; originals.nodes.len()];
    let mut clauses = Vec::new();
    while let Some(id) = pending.pop() {
        meter.take(1).ok()?;
        if std::mem::replace(&mut seen[id as usize], true) {
            continue;
        }
        let node = &originals.nodes[id as usize];
        if node.kind == K::And {
            pending.extend(node.args.iter().copied());
        } else if node.kind == K::Equal && node.args.len() == 2 {
            clauses.push((node.args[0], node.args[1]));
        }
    }
    let mut fixed = vec![None; originals.symbols.len()];
    for &(left, right) in &clauses {
        for (variable, value) in [(left, right), (right, left)] {
            if let K::Variable(symbol) = originals.nodes[variable as usize].kind {
                if let Some(value) = literal(originals, value, integer, 32, &mut meter) {
                    assign(originals, &mut fixed, symbol, value.to_rug())?;
                }
            }
        }
    }
    if preferred.is_none() && fixed.iter().all(Option::is_none) {
        return None;
    }
    for _ in 0..2 {
        let folded = values(originals, &fixed, &mut meter)?;
        let mut changed = false;
        for &(left, right) in &clauses {
            for (variable, value) in [(left, right), (right, left)] {
                if let (K::Variable(symbol), Some(Value::Number(value))) = (
                    originals.nodes[variable as usize].kind,
                    &folded[value as usize],
                ) {
                    changed |= assign(originals, &mut fixed, symbol, value.clone())?;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let folded = values(originals, &fixed, &mut meter)?;
    let mut previous = None;
    for flatten in [false, true] {
        if flatten && (!integer || preferred.is_none()) {
            break;
        }
        let chosen = if preferred.is_some() {
            factors(originals, &fixed, &folded, &mut meter, flatten)?
        } else {
            Vec::new()
        };
        if previous.as_ref() == Some(&chosen) {
            continue;
        }
        previous = Some(chosen.clone());
        if chosen.is_empty() && fixed.iter().all(Option::is_none) {
            continue;
        }
        let roots = RealRoots {
            assertions: originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        let shifts: &[i32] = if chosen.is_empty() {
            &[0]
        } else {
            &[0, 1, -1, 2, -2]
        };
        for &shift in shifts {
            let mut held = fixed.clone();
            for &id in &chosen {
                let preferred = preferred?;
                let value = preferred.symbol_values[id]?;
                let value = match &preferred.values[value as usize] {
                    RealEvalValue::Int(value) => Rational::from(value.clone()),
                    RealEvalValue::Real(value) => {
                        Rational::from((value.numerator().clone(), value.denominator().clone()))
                    }
                    _ => return None,
                };
                held[id] = Some(value + shift);
            }
            let point = model(originals, &held)?;
            if super::satisfies(originals, &roots, &point, &limits, &active) {
                control.poll().ok()?;
                return Some(point);
            }
            let folded = values(originals, &held, &mut meter)?;
            let view = super::abstraction(originals, integer, &mut meter, Some(&folded)).ok()?;
            let hint = if integer {
                let row = int_lowering::run_relaxation(
                    &mut view.script.as_bytes(),
                    "partial assignment",
                    RealSyntaxLogic::QfLia,
                    active.clone(),
                    Limits {
                        work: bound,
                        branches: 64,
                        pivots: PIVOTS,
                        ..limits
                    },
                    None,
                );
                matches!(row.outcome, Outcome::CheckedSat)
                    .then_some(row.model)
                    .flatten()
            } else {
                let (decision, model) =
                    decide_model(&mut view.script.as_bytes(), active.clone(), PIVOTS);
                matches!(decision, Decision::CheckedSat)
                    .then_some(model)
                    .flatten()
            };
            let Some(hint) = hint else { continue };
            let mut repaired = super::candidate(originals, &hint);
            for (id, value) in held.iter().enumerate() {
                if value.is_some() {
                    repaired.values[id] = point.values[id].clone();
                }
            }
            if super::satisfies(originals, &roots, &repaired, &limits, &active) {
                control.poll().ok()?;
                return Some(repaired);
            }
        }
    }
    None
}
