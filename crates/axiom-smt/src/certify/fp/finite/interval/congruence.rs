//! Check forced equalities and comparisons before subdividing FP domains.
//! Only core equality identifies terms. IEEE equality can equate opposite
//! signed zeros and is false even on identical operands when they are NaN.
use super::{BoxState, CheckControl, Expr, HashMap, Id};

fn root(parent: &mut [Id], mut x: Id) -> Id {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn merge(parent: &mut [Id], x: Id, y: Id) -> bool {
    let a = root(parent, x);
    let b = root(parent, y);
    parent[a] = b;
    a != b
}

pub(super) fn conflict(
    nodes: &[Expr<'_>],
    state: &mut BoxState,
    control: &CheckControl,
) -> Option<bool> {
    let domains = &state.values;
    let mut parent: Vec<_> = (0..nodes.len()).collect();
    let mut choices = false;
    let mut active = false;
    for (id, &expr) in nodes.iter().enumerate() {
        control.poll().ok()?;
        match (expr, domains[id].truth()) {
            (Expr::Choose(..), _) => choices = true,
            (Expr::Eq(x, y), Some(true)) if domains[x].format().is_some() => {
                active |= merge(&mut parent, x, y);
            }
            (Expr::FpEq(..), Some(false)) | (Expr::IsNan(_), Some(true)) => active = true,
            _ => {}
        }
    }
    if !active && !choices {
        return Some(false);
    }

    // A signature includes the operation and rounding mode. Addition
    // and multiplication commute even on signed zeros and infinities.
    let mut signatures = HashMap::new();
    loop {
        let mut changed = false;
        signatures.clear();
        for (id, &expr) in nodes.iter().enumerate() {
            control.poll().ok()?;
            let key = match expr {
                Expr::Neg(x) => ("fp.neg", 0, root(&mut parent, x), 0, 0),
                Expr::Le(x, y, strict) if choices => (
                    "cmp",
                    strict as u8,
                    root(&mut parent, x),
                    root(&mut parent, y),
                    0,
                ),
                Expr::Choose(c, a, b) => (
                    "ite",
                    0,
                    root(&mut parent, c),
                    root(&mut parent, a),
                    root(&mut parent, b),
                ),
                Expr::Binary(op, m, x, y) => {
                    let a = root(&mut parent, x);
                    let b = root(&mut parent, y);
                    if matches!(op, "fp.add" | "fp.mul") && a > b {
                        (op, m, b, a, 0)
                    } else {
                        (op, m, a, b, 0)
                    }
                }
                _ => continue,
            };
            if let Some(previous) = signatures.insert(key, id) {
                changed |= merge(&mut parent, id, previous);
            }
        }
        if !changed {
            break;
        }
    }
    for id in 0..parent.len() {
        control.poll().ok()?;
        parent[id] = root(&mut parent, id);
    }
    let class = |id| parent[id];
    let mut nan = vec![false; nodes.len()];
    let mut comparisons = HashMap::new();
    for (id, &expr) in nodes.iter().enumerate() {
        control.poll().ok()?;
        match (expr, domains[id].truth()) {
            (Expr::FpEq(x, y), Some(false)) if class(x) == class(y) => nan[class(x)] = true,
            (Expr::IsNan(x), Some(true)) => nan[class(x)] = true,
            (Expr::Le(x, y, strict), Some(truth)) => {
                if comparisons
                    .insert((class(x), class(y), strict), truth)
                    .is_some_and(|old| old != truth)
                {
                    return Some(true);
                }
            }
            _ => {}
        }
    }

    // There is a single NaN in each format. Every operation below
    // propagates it even when the other operand is not yet constrained.
    loop {
        let mut changed = false;
        for (id, &expr) in nodes.iter().enumerate() {
            control.poll().ok()?;
            let forced = match expr {
                Expr::Neg(x) | Expr::Convert(_, _, x) => nan[class(x)],
                Expr::Binary("fp.add" | "fp.sub" | "fp.mul" | "fp.div", _, x, y) => {
                    nan[class(x)] || nan[class(y)]
                }
                Expr::Eq(x, y) if domains[id].truth() == Some(false) => {
                    if class(x) == class(y) || (nan[class(x)] && nan[class(y)]) {
                        return Some(true);
                    }
                    false
                }
                _ => false,
            };
            if forced && !nan[class(id)] {
                nan[class(id)] = true;
                changed = true;
            }
        }
        if !changed {
            if choices {
                super::midpoint::narrow(nodes, &parent, state, control)?;
            }
            return Some(state.conflict);
        }
    }
}
