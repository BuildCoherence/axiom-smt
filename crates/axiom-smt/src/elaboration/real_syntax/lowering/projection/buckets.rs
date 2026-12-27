//! A second projection for groups linked by a few shared variables.
//! Each join enumerates a bounded Cartesian product. Retain its lifting
//! steps until all later joins have been undone.
use super::{connective, solve, Branch, Budget, Row};
use rug::Rational;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Group = Vec<Branch>;

fn join(
    groups: &[Group],
    ids: &BTreeSet<usize>,
    local: &BTreeSet<u32>,
    budget: &mut Budget<'_>,
) -> Option<Group> {
    let mut result = Vec::<Branch>::new();
    let combinations = ids
        .iter()
        .try_fold(1usize, |n, &i| n.checked_mul(groups[i].len()))?;
    if combinations > 128 {
        return None;
    }
    for mut n in 0..combinations {
        let mut rows = Vec::new();
        for &i in ids {
            let g = &groups[i];
            let b = &g[n % g.len()];
            n /= g.len();
            budget.spend(b.rows.iter().map(|r| r.1.terms.len() + 1).sum())?;
            rows.extend(b.rows.iter().cloned());
            if rows.len() > 512 {
                return None;
            }
        }
        let branch = Branch::project(rows, local, &BTreeMap::new(), budget)?;
        if branch.rows.iter().any(|r| r.1.terms.is_empty()) {
            continue;
        }
        if branch.rows.is_empty() {
            return Some(vec![branch]);
        }
        budget.spend(result.len() + 1)?;
        if result.iter().any(|b| b.rows.is_subset(&branch.rows)) {
            continue;
        }
        result.retain(|b| !branch.rows.is_subset(&b.rows));
        result.push(branch);
    }
    (!result.is_empty()).then_some(result)
}

fn variables(g: &Group) -> BTreeSet<u32> {
    g.iter()
        .flat_map(|b| b.rows.iter())
        .flat_map(|r| r.1.terms.keys().copied())
        .collect()
}

fn reduce(groups: &mut Vec<Group>, budget: &mut Budget<'_>) -> Option<BTreeSet<usize>> {
    let mut active = (0..groups.len()).collect::<BTreeSet<_>>();
    let mut uses = BTreeMap::<u32, BTreeSet<usize>>::new();
    let mut vars = Vec::new();
    for (i, g) in groups.iter().enumerate() {
        budget.spend(g.len())?;
        let xs = variables(g);
        for &x in &xs {
            uses.entry(x).or_default().insert(i);
        }
        vars.push(xs);
    }
    // Join the cheapest sets first. Independent buckets can be processed
    // in one pass. Recompute costs for affected variables in the next.
    for _ in 0..16 {
        let mut candidates = Vec::new();
        for (&x, ids) in &uses {
            if ids.is_empty() || ids.len() > 8 {
                continue;
            }
            let cost = ids
                .iter()
                .fold(1usize, |a, &i| a.saturating_mul(groups[i].len()));
            if cost <= 128 {
                candidates.push((cost, ids.len(), x));
            }
        }
        if candidates.is_empty() {
            break;
        }
        let start = groups.len();
        candidates.sort_unstable();
        for (_, _, x) in candidates {
            let ids = &uses[&x];
            if ids.last().is_none_or(|&i| i >= start) {
                continue;
            }
            let xs = ids
                .iter()
                .flat_map(|&i| vars[i].iter().copied())
                .collect::<BTreeSet<_>>();
            let local = xs
                .iter()
                .copied()
                .filter(|v| uses[v].is_subset(ids))
                .collect();
            let joined = join(groups, ids, &local, budget)?;
            for i in ids {
                active.remove(i);
            }
            let ids = ids.clone();
            for v in xs {
                uses.get_mut(&v)?.retain(|i| !ids.contains(i));
            }
            let index = groups.len();
            let xs = variables(&joined);
            for &v in &xs {
                uses.get_mut(&v)?.insert(index);
            }
            vars.push(xs);
            active.insert(index);
            groups.push(joined);
        }
    }
    Some(active)
}

pub(super) fn solve_joined(
    groups: &mut Vec<Group>,
    values: &mut [Rational],
    budget: &mut Budget<'_>,
    pivots: usize,
) -> Option<()> {
    let before = groups.len();
    let active = reduce(groups, budget)?;
    if groups.len() == before {
        return None;
    }
    let mut assertions = String::new();
    let mut shared = BTreeSet::new();
    for i in active {
        let g = &groups[i];
        budget.spend(g.len())?;
        if g.iter().any(|b| b.rows.is_empty()) {
            continue;
        }
        shared.extend(variables(g));
        let alternatives = g
            .iter()
            .map(|b| connective("and", b.rows.iter().map(Row::render).collect()))
            .collect();
        writeln!(assertions, "(assert {})", connective("or", alternatives)).ok()?;
        if assertions.len() > 4_000_000 {
            return None;
        }
    }
    solve(&assertions, &shared, values, budget.control, pivots)
}
