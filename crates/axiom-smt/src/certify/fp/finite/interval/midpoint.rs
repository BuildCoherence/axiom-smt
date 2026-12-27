//! Order and separation of intervals repeatedly cut at a rounded midpoint.
//! The choice of half can be arbitrary but both endpoints must use the
//! same Boolean at each step.

use super::*;

struct Chain<'a> {
    nodes: &'a [Expr<'a>],
    classes: &'a [Id],
    values: &'a [Domain],
}

impl Chain<'_> {
    fn midpoint(&self, m: Id, lo: Id, hi: Id) -> bool {
        let Expr::Binary("fp.mul", 0, a, b) = self.nodes[m] else {
            return false;
        };
        [(a, b), (b, a)].into_iter().any(|(factor, sum)| {
            let Some(Range(x, y)) = self.values[factor].range() else {
                return false;
            };
            if x != y || x.inf() || x.rational() != rug::Rational::from((1, 2)) {
                return false;
            }
            let Expr::Binary("fp.add", 0, i, j) = self.nodes[sum] else {
                return false;
            };
            let same = |x: Id, y: Id| self.classes[x] == self.classes[y];
            (same(i, lo) && same(j, hi)) || (same(j, lo) && same(i, hi))
        })
    }

    fn base(&self, mut lo: Id, mut hi: Id) -> Option<(Id, u32)> {
        let mut steps = 0;
        while let (Expr::Choose(c, l, m), Expr::Choose(d, n, h)) = (self.nodes[lo], self.nodes[hi])
        {
            if self.classes[c] != self.classes[d]
                || self.classes[m] != self.classes[n]
                || !self.midpoint(m, l, h)
            {
                return None;
            }
            steps += 1;
            lo = l;
            hi = h;
        }
        let Range(a, b) = self.values[lo].range()?;
        let Range(x, y) = self.values[hi].range()?;
        if steps == 0
            || !a.zero()
            || !b.zero()
            || (x.sign() && !x.zero())
            || y.arithmetic("fp.add", 0, y).ok()?.inf()
        {
            return None;
        }
        Some((hi, steps))
    }
}

pub(super) fn narrow(
    nodes: &[Expr<'_>],
    classes: &[Id],
    state: &mut BoxState,
    control: &CheckControl,
) -> Option<()> {
    for (id, &node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        let chain = Chain {
            nodes,
            classes,
            values: &state.values,
        };
        // Doubling a representable nonnegative endpoint is exact if
        // finite. Monotonicity traps the rounded midpoint between the
        // endpoints, even when halving rounds a subnormal.
        match node {
            Expr::Le(hi, lo, true) if chain.base(lo, hi).is_some() => state.assign(id, false),
            Expr::FpEq(a, b) | Expr::Eq(a, b) if state.values[id].truth() == Some(true) => {
                let Some((x, k)) = chain.base(a, b).or_else(|| chain.base(b, a)) else {
                    continue;
                };
                let f = state.values[x].format()?;
                // For X >= 4 minNormal, t = minSubnormal <= e X/2
                // where e = 2^-precision. Applying e|z|+t at both
                // roundings bounds the midpoint error by 4e X.
                // The retained width is at least half the previous
                // width minus this error, hence >= (2^-k - 8e) X.
                // Equal endpoints then require a tiny initial X.
                if k + 4 <= f.precision {
                    let tiny = Float {
                        format: f,
                        bits: 3u128 << (f.precision - 1),
                    };
                    state.restrict(x, Range(Float::special(f, "+zero"), tiny));
                }
            }
            _ => {}
        }
    }
    Some(())
}
