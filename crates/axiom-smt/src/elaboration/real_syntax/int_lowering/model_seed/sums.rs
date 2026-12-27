//! A tree of binary sums with total one and nonnegative integer leaves
//! describes an exact-cover constraint. A forced leaf can cover several
//! trees. Use a private leaf for each remaining tree, then let the ordinary
//! exact model checker decide whether all the original constraints hold.
use super::super::{pipe, q, Boolean, Expression, Lowered, Relation};
use super::{Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;

fn variable(expr: &Expression) -> Option<usize> {
    let [(v, c)] = &expr.terms[..] else {
        return None;
    };
    (c.is_integer(1) && expr.constant.is_zero()).then_some(*v as usize)
}

fn children(expr: &Expression) -> Option<[usize; 2]> {
    let [(x, a), (y, b)] = &expr.terms[..] else {
        return None;
    };
    (a.is_integer(1) && b.is_integer(1) && expr.constant.is_zero())
        .then_some([*x as usize, *y as usize])
}

pub(in super::super) fn propose(
    originals: &Originals,
    lowered: &Lowered,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let input = &lowered.input;
    let n = input.integer_variables as usize;
    if n < 3
        || n != lowered.integer_symbols.len()
        || input.boolean_variables != 0
        || input.atoms.len() < n
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    meter.take(n + input.atoms.len()).ok()?;
    if !input.atoms.iter().any(|(a, r, b)| {
        *r == Relation::Equal && matches!((a.terms.len(), b.terms.len()), (1, 2) | (2, 1))
    }) {
        return None;
    }
    let mut definitions = vec![None; n];
    let mut occurrences = vec![0usize; n];
    let mut selected = vec![false; n];
    let mut pending: Vec<_> = input.assertions.iter().map(|&id| (id, true)).collect();
    while let Some((id, positive)) = pending.pop() {
        meter.take(1).ok()?;
        let atom = match input.nodes[id] {
            Boolean::Not(c) => {
                pending.push((c, !positive));
                continue;
            }
            Boolean::And(a, b) if positive => {
                pending.extend([(a, true), (b, true)]);
                continue;
            }
            Boolean::Or(a, b) if !positive => {
                pending.extend([(a, false), (b, false)]);
                continue;
            }
            Boolean::Atom(i) => i,
            _ => continue,
        };
        let (a, r, b) = &input.atoms[atom];
        let relation = if positive { *r } else { r.complement() };
        for (lhs, rhs, reversed) in [(a, b, false), (b, a, true)] {
            let Some(x) = variable(lhs) else { continue };
            if relation == Relation::Equal {
                if let Some(pair) = children(rhs) {
                    if definitions[x].replace(pair).is_some() {
                        return None;
                    }
                    for child in pair {
                        occurrences[child] += 1;
                    }
                }
            }
            if rhs.terms.is_empty() {
                selected[x] |= match (relation, reversed) {
                    (Relation::Equal, _)
                    | (Relation::GreaterEqual, false)
                    | (Relation::LessEqual, true) => rhs.constant.is_integer(1),
                    (Relation::Greater, false) | (Relation::Less, true) => rhs.constant.is_zero(),
                    _ => false,
                };
            }
        }
    }

    let mut stack = Vec::new();
    let mut order = Vec::new();
    let mut seen = vec![false; n];
    for root in 0..n {
        if !selected[root] || occurrences[root] != 0 || definitions[root].is_none() {
            continue;
        }
        let mut private = None;
        let mut covered = false;
        stack.push(root);
        while let Some(x) = stack.pop() {
            meter.take(1).ok()?;
            if let Some(pair) = definitions[x] {
                // Shared leaves are fine. Internal nodes must form a forest.
                if std::mem::replace(&mut seen[x], true) {
                    return None;
                }
                order.push(x);
                stack.extend(pair);
            } else {
                covered |= selected[x];
                if occurrences[x] == 1 {
                    private = Some(x);
                }
            }
        }
        if !covered {
            selected[private?] = true;
        }
    }
    if order.is_empty() {
        return None;
    }
    for x in order.into_iter().rev() {
        meter.take(1).ok()?;
        let [a, b] = definitions[x]?;
        if selected[a] && selected[b] {
            return None;
        }
        selected[x] = selected[a] || selected[b];
    }
    let point: Vec<_> = selected.into_iter().map(|on| q(i64::from(on))).collect();
    pipe::candidate(originals, lowered, &point, &[], &mut meter).ok()
}
