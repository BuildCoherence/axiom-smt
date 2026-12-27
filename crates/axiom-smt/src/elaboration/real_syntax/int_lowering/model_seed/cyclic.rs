//! A path or cycle of forbidden unit differences suggests a cyclic
//! labelling. Try constant strides along that order. Exclusions serve
//! only to filter guesses before try_model checks every constraint.
use super::super::{pipe, q, Boolean, Expression, Lowered, Relation};
use super::{Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;

pub(super) fn difference(left: &Expression, right: &Expression) -> Option<(usize, usize, i64)> {
    let [(x, a), (y, b)] = left.terms.as_slice() else {
        return None;
    };
    if !right.terms.is_empty() || !left.constant.is_zero() {
        return None;
    }
    let (delta, 1) = right.constant.as_small()? else {
        return None;
    };
    if a.is_integer(1) && b.is_integer(-1) {
        Some((*x as usize, *y as usize, delta))
    } else if a.is_integer(-1) && b.is_integer(1) {
        Some((*y as usize, *x as usize, delta))
    } else {
        None
    }
}

pub(in super::super) fn propose(
    originals: &Originals,
    lowered: &Lowered,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let input = &lowered.input;
    let n = input.integer_variables as usize;
    if !(3..=1024).contains(&n)
        || input.boolean_variables != 0
        || n != lowered.integer_symbols.len()
        || input.atoms.len() < n - 1
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work.min(1 << 20),
        bits: limits.bits,
    };
    let mut edges = vec![Vec::new(); n];
    let mut forbidden = Vec::new();
    for node in &input.nodes {
        meter.take(1).ok()?;
        let (atom, relation) = match *node {
            Boolean::Not(i) => {
                let Boolean::Atom(a) = input.nodes[i] else {
                    continue;
                };
                (a, Relation::Equal)
            }
            Boolean::Atom(a) => (a, Relation::Distinct),
            _ => continue,
        };
        let (lhs, op, rhs) = &input.atoms[atom];
        if *op != relation {
            continue;
        }
        let Some((a, b, gap)) = difference(lhs, rhs).or_else(|| difference(rhs, lhs)) else {
            continue;
        };
        forbidden.push((a, b, gap));
        if gap.unsigned_abs() == 1 {
            for (u, v) in [(a, b), (b, a)] {
                if !edges[u].contains(&v) {
                    if edges[u].len() == 2 {
                        return None;
                    }
                    edges[u].push(v);
                }
            }
        }
    }
    // Isolated variables need a model value, but are outside the cycle.
    let width = edges.iter().filter(|e| !e.is_empty()).count();
    let mut current = edges
        .iter()
        .position(|e| e.len() == 1)
        .or_else(|| edges.iter().position(|e| !e.is_empty()))?;
    let mut rank = vec![n; n];
    for i in 0..width {
        meter.take(1).ok()?;
        rank[current] = i;
        if i + 1 < width {
            current = *edges[current].iter().find(|&&to| rank[to] == n)?;
        }
    }
    for step in 2..width.min(16) {
        meter.take(n).ok()?;
        let mut values = vec![0; n];
        let mut used = vec![false; width];
        for (value, &i) in values.iter_mut().zip(&rank) {
            if i == n {
                continue;
            }
            let label = i * step % width;
            used[label] = true;
            *value = label as i64;
        }
        if used.contains(&false) {
            continue;
        }
        meter.take(forbidden.len()).ok()?;
        if forbidden
            .iter()
            .all(|&(a, b, gap)| values[a] - values[b] != gap)
        {
            let integers: Vec<_> = values.into_iter().map(q).collect();
            return pipe::candidate(originals, lowered, &integers, &[], &mut meter).ok();
        }
    }
    None
}
