//! Short consequences of asserted polynomial equalities. Every map here
//! represents a polynomial that must vanish in any satisfying assignment.

use super::{proves_positive, term, BTreeMap, CheckControl, Node, Powers, Term};

type Poly = BTreeMap<Powers, i64>;

fn accumulate(p: &mut Poly, key: Powers, value: i64) -> Option<()> {
    let c = p.entry(key).or_default();
    *c = c.checked_add(value)?;
    if *c == 0 {
        p.remove(&key);
    }
    Some(())
}

// A common factor may be zero. Divide only by strictly positive variables.
fn strip(p: Poly, positive: &[bool; 16]) -> Poly {
    let mut common = positive.map(|pos| if pos { u16::MAX } else { 0 });
    for key in p.keys() {
        for (n, &power) in common.iter_mut().zip(key) {
            *n = (*n).min(power);
        }
    }
    p.into_iter()
        .map(|(mut key, c)| {
            for (n, power) in key.iter_mut().zip(common) {
                *n -= power;
            }
            (key, c)
        })
        .collect()
}

// Cancel one term by adding an integral monomial multiple of the entire rule.
fn cancel(
    p: &Poly,
    key: &Powers,
    rule: &Poly,
    pivot: &Powers,
    control: &CheckControl,
) -> Option<Poly> {
    control.poll().ok()?;
    if *pivot == Powers::default() || p[key].checked_rem(rule[pivot])? != 0 {
        return None;
    }
    let scale = p[key].checked_div(rule[pivot])?.checked_neg()?;
    let mut shift = *key;
    for (n, &power) in shift.iter_mut().zip(pivot) {
        *n = n.checked_sub(power)?;
    }
    let mut result = p.clone();
    for (&base, c) in rule {
        control.poll().ok()?;
        let mut powers = base;
        for (n, power) in powers.iter_mut().zip(shift) {
            *n = n.checked_add(power)?;
        }
        accumulate(&mut result, powers, c.checked_mul(scale)?)?;
    }
    Some(result)
}

fn reduce(
    p: &Poly,
    rules: &[Poly],
    positive: &[bool; 16],
    control: &CheckControl,
    depth: usize,
) -> Option<()> {
    control.poll().ok()?;
    let terms = p
        .iter()
        .map(|(&powers, &coefficient)| Term {
            powers,
            coefficient,
        })
        .collect::<Vec<_>>();
    if proves_positive(&terms, positive, control).is_some() {
        return Some(());
    }
    if depth == 0 {
        return None;
    }
    let key = p
        .keys()
        .find(|k| !super::known(k, positive))
        .or_else(|| p.keys().find(|k| p[*k] < 0))?;
    for rule in rules {
        for pivot in rule.keys() {
            control.poll().ok()?;
            if let Some(next) = cancel(p, key, rule, pivot, control) {
                if reduce(&next, rules, positive, control, depth - 1).is_some() {
                    return Some(());
                }
            }
        }
    }
    None
}

pub(super) fn refute(
    nodes: &[Node],
    equations: Vec<&Node>,
    positive: &[bool; 16],
    control: &CheckControl,
) -> Option<()> {
    if equations.len() < 2 || !positive.contains(&true) {
        return None;
    }
    let targets = equations
        .into_iter()
        .filter_map(|node| {
            let mut p = Poly::new();
            for &id in &node.args {
                let t = term(nodes, id, control)?;
                accumulate(&mut p, t.powers, t.coefficient)?;
            }
            Some(strip(p, positive))
        })
        .collect::<Vec<_>>();
    let short = targets
        .iter()
        .filter(|p| (2..=8).contains(&p.len()))
        .collect::<Vec<_>>();
    let mut rules = short.iter().copied().cloned().collect::<Vec<_>>();
    // One round of cancellation can expose a variable equality hidden
    // behind a common sum in two short equations.
    'pairs: for &p in &short {
        for &rule in &short {
            if p == rule {
                continue;
            }
            for key in p.keys() {
                for pivot in rule.keys() {
                    control.poll().ok()?;
                    if rules.len() >= 16 {
                        break 'pairs;
                    }
                    let Some(next) = cancel(p, key, rule, pivot, control) else {
                        continue;
                    };
                    if !next.is_empty() && next.len() < p.len() {
                        let next = strip(next, positive);
                        if !rules.contains(&next) {
                            rules.push(next);
                        }
                    }
                }
            }
        }
    }
    targets
        .iter()
        .find_map(|p| reduce(p, &rules, positive, control, 2))
}
