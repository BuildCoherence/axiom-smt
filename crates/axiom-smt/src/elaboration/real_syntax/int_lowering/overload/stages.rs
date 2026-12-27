//! A weighted capacity bound for two-stage chains. Each tick has a
//! nonnegative price in each stage. No schedule can spend more than the
//! machine count times the sum of prices. Each chain must spend at least
//! the cost of its cheapest placement, even ignoring the other chains.
use super::{Interval, Meter};

pub(super) fn verify(
    jobs: &[Option<&Interval>],
    after: &[Vec<usize>],
    disjoint: &[Vec<bool>],
    horizon: i128,
    machines: i128,
    meter: &mut Meter<'_>,
) -> Option<()> {
    if !(2..=64).contains(&horizon) {
        return None;
    }
    let h = horizon as usize;
    let mut used = vec![false; jobs.len()];
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    let mut durations = Vec::new();
    for (i, next) in after.iter().enumerate() {
        if next.is_empty() {
            continue;
        }
        let &[j] = next.as_slice() else { return None };
        if i == j || used[i] || used[j] {
            return None;
        }
        used[i] = true;
        used[j] = true;
        // Require every pair within each stage to be separated when
        // assigned the same machine. No cross-stage conflict is assumed.
        meter.take(1 + pairs.len()).ok()?;
        if pairs
            .iter()
            .any(|&(x, y)| !disjoint[i][x] || !disjoint[j][y])
        {
            return None;
        }
        pairs.push((i, j));
        let a = usize::try_from(jobs[i]?.duration).ok()?;
        let b = usize::try_from(jobs[j]?.duration).ok()?;
        if a.checked_add(b)? > h {
            return None;
        }
        durations.push((a, b));
    }
    if pairs.is_empty() {
        return None;
    }
    let mut prices = vec![0i128; 2 * h];
    for _ in 0..128 {
        let mut demand = vec![0i128; 2 * h];
        let mut lower = 0;
        for &(a, b) in &durations {
            meter.take(h * h).ok()?;
            let (cost, x, y) = cheapest(&prices, h, a, b);
            lower += cost;
            for t in (x..x + a).chain(h + y..h + y + b) {
                demand[t] += 1;
            }
        }
        let capacity = machines.checked_mul(prices.iter().sum())?;
        if lower > capacity {
            return Some(());
        }
        // Projected subgradient ascent proposes the next prices. Only
        // the exact bound above can establish a contradiction.
        for (price, load) in prices.iter_mut().zip(demand) {
            *price = (*price + load - machines).max(0);
        }
    }
    None
}

// Minimize over every feasible start of the second operation. As that
// start advances, one more first operation placement becomes available.
fn cheapest(prices: &[i128], h: usize, a: usize, b: usize) -> (i128, usize, usize) {
    let mut first = (i128::MAX, 0);
    let mut best = (i128::MAX, 0, 0);
    for y in a..=h - b {
        let x = y - a;
        first = first.min((prices[x..y].iter().sum(), x));
        let cost = first.0 + prices[h + y..h + y + b].iter().sum::<i128>();
        best = best.min((cost, first.1, y));
    }
    best
}
