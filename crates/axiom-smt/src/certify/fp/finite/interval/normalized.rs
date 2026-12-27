//! Bound a rounded two-component dot product divided by the product
//! of its rounded Euclidean norms. Only nearest-even operations qualify.
//! The ordinary interval pass must first establish finiteness.

use super::*;
use rug::Rational;

pub(super) fn same(nodes: &[Expr<'_>], x: Id, y: Id) -> bool {
    x == y
        || matches!((nodes[x], nodes[y]),
        (Expr::Binary("fp.sub", m, a, b), Expr::Binary("fp.sub", n, c, d))
            if (m,a,b)==(n,c,d))
}

// Reversing a nearest-even difference preserves magnitude, including
// at signed zero. No such symmetry is assumed for directed rounding.
fn magnitude(nodes: &[Expr<'_>], x: Id, y: Id) -> bool {
    same(nodes, x, y)
        || matches!((nodes[x],nodes[y]),
        (Expr::Binary("fp.sub",0,a,b),Expr::Binary("fp.sub",0,c,d))
            if a == d && b == c)
}

struct Tree<'a> {
    nodes: &'a [Expr<'a>],
    values: &'a [Domain],
}

impl Tree<'_> {
    fn finite(&self, id: Id) -> Option<Range> {
        self.values[id].range().filter(|r| r.finite())
    }

    fn pair(&self, id: Id, expected: &str) -> Option<[Id; 2]> {
        let Expr::Binary(op, 0, x, y) = self.nodes[id] else {
            return None;
        };
        self.finite(id)?;
        (op == expected).then_some([x, y])
    }

    fn products(&self, id: Id) -> Option<[[Id; 2]; 2]> {
        let [a, b] = self.pair(id, "fp.add")?;
        Some([self.pair(a, "fp.mul")?, self.pair(b, "fp.mul")?])
    }

    fn norm(&self, id: Id) -> Option<([Id; 2], Rational)> {
        let Expr::Sqrt(sum) = self.nodes[id] else {
            return None;
        };
        let minimum = self.finite(id)?.0.rational();
        if minimum <= 0 {
            return None;
        }
        let [[a, b], [c, d]] = self.products(sum)?;
        self.finite(a)?;
        self.finite(c)?;
        if !same(self.nodes, a, b) || !same(self.nodes, c, d) {
            return None;
        }
        Some(([a, c], minimum))
    }

    fn bound(&self, id: Id) -> Option<Range> {
        let [dot, denominator] = self.pair(id, "fp.div")?;
        let [first, second] = self.products(dot)?;
        let [x, y] = self.pair(denominator, "fp.mul")?;
        let (u, lower_x) = self.norm(x)?;
        let (v, lower_y) = self.norm(y)?;
        let matches = |[a, b]: [Id; 2], i: usize, j: usize| {
            (magnitude(self.nodes, a, u[i]) && magnitude(self.nodes, b, v[j]))
                || (magnitude(self.nodes, b, u[i]) && magnitude(self.nodes, a, v[j]))
        };
        if !(0..2).any(|i| (0..2).any(|j| matches(first, i, j) && matches(second, 1 - i, 1 - j))) {
            return None;
        }
        let f = self.values[id].format()?;
        let radius = limit(f, lower_x.min(lower_y))?;
        let hi = Float::round(f, 2, radius, false).ok()?;
        Some(Range(hi.neg(), hi))
    }
}

// For finite nearest-even results use |round(z)-z| <= e|z| + t,
// where t covers subnormal results. Write L for a positive lower bound
// on both computed lengths and let D = 1-e, P = 1+e.
fn limit(f: Format, lower: Rational) -> Option<Rational> {
    let t = Float { format: f, bits: 1 }.rational();
    let e = Rational::from(1) >> f.precision;
    let down = Rational::from(1) - &e;
    let up = Rational::from(1) + e;
    let scaled = t.clone() / &lower;
    let tiny = scaled.clone() / &lower;
    // Exact length U, rounded sum of squares S, rounded length A:
    // S >= D² U² - 3t and A >= D sqrt(S) - t. Consequently
    // (D² U/A)² <= (1+t/L)² + 3t/L².
    let ratio: Rational = (Rational::from(1) + scaled + tiny.clone() * 3) / (down.clone() * &down);
    let divisor = down - &tiny;
    if divisor <= 0 {
        return None;
    }
    // Cauchy-Schwarz on absolute components bounds the sum of the
    // absolute products by U V. Divide both magnitude bounds by A B:
    // |numerator|/(A B) <= P² ratio² + 4t/L²,
    // denominator/(A B) >= D - t/L². Round the quotient once more.
    let product = up.clone() * ratio;
    let numerator: Rational = product.clone() * product + tiny * 4;
    Some(up * numerator / divisor + t)
}

pub(super) fn narrow(
    nodes: &[Expr<'_>],
    state: &mut BoxState,
    control: &CheckControl,
) -> Option<()> {
    if !nodes.iter().any(|expr| matches!(expr, Expr::Sqrt(_))) {
        return Some(());
    }
    for (id, expr) in nodes.iter().enumerate() {
        if matches!(expr, Expr::Binary("fp.div", 0, _, _)) {
            control.poll().ok()?;
            if let Some(range) = (Tree {
                nodes,
                values: &state.values,
            })
            .bound(id)
            {
                state.restrict(id, range);
            }
        }
    }
    Some(())
}
