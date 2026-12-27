//! Bound the difference of products with the same factors. Real products
//! cancel, but each evaluation tree accumulates its own rounding errors.

use super::{BoxState, CheckControl, Domain, Expr, Float, Id, Range};
use crate::certify::fp::finite::affine::roundoff;
use rug::Rational;

// Return bounds on the magnitude of the exact product and on the absolute
// error of the rounded tree relative to that product.
fn bounds(
    nodes: &[Expr<'_>],
    values: &[Domain],
    id: Id,
    factors: &mut Vec<Id>,
    depth: usize,
) -> Option<(Rational, Rational)> {
    if depth > 4 {
        return None;
    }
    if let Expr::Binary("fp.mul", _, x, y) = nodes[id] {
        let (a, da) = bounds(nodes, values, x, factors, depth + 1)?;
        let (b, db) = bounds(nodes, values, y, factors, depth + 1)?;
        // |(x + dx)(y + dy) - xy| <= da (b + db) + a db.
        let mut error = da * (b.clone() + &db) + a.clone() * db;
        let magnitude = a * b;
        error += roundoff(magnitude.clone() + &error, values[id].format()?)?;
        return Some((magnitude, error));
    }
    let range = values[id].range()?;
    if !range.finite() {
        return None;
    }
    factors.push(id);
    let lo = range.0.rational().abs();
    let hi = range.1.rational().abs();
    Some((std::cmp::max(lo, hi), Rational::new()))
}

fn difference(nodes: &[Expr<'_>], values: &[Domain], m: u8, x: Id, y: Id) -> Option<Range> {
    if ![x, y]
        .iter()
        .all(|&i| matches!(nodes[i], Expr::Binary("fp.mul", ..)))
    {
        return None;
    }
    let (mut left, mut right) = (Vec::new(), Vec::new());
    let (_, a) = bounds(nodes, values, x, &mut left, 0)?;
    let (_, b) = bounds(nodes, values, y, &mut right, 0)?;
    left.sort_unstable();
    right.sort_unstable();
    if left != right {
        return None;
    }
    let radius = a + b;
    let f = values[x].format()?;
    Some(Range(
        Float::round(f, m, -radius.clone(), true).ok()?,
        Float::round(f, m, radius, false).ok()?,
    ))
}

pub(super) fn narrow(
    nodes: &[Expr<'_>],
    state: &mut BoxState,
    control: &CheckControl,
) -> Option<()> {
    for (id, &expr) in nodes.iter().enumerate() {
        let (mode, x, y) = match expr {
            Expr::Binary("fp.sub", mode, x, y) => (mode, x, y),
            Expr::Binary("fp.add", mode, x, y) => match (nodes[x], nodes[y]) {
                (Expr::Neg(a), _) => (mode, y, a),
                (_, Expr::Neg(b)) => (mode, x, b),
                _ => continue,
            },
            _ => continue,
        };
        control.poll().ok()?;
        if let Some(range) = difference(nodes, &state.values, mode, x, y) {
            state.restrict(id, range);
        }
    }
    Some(())
}
