//! Bounded integer equalities can describe the digits of another term.
//! Try to repair a violated equality by filling one side in descending
//! weight order. Every move is speculative, including the initial bounds.
//! The driver checks the resulting point against the original assertions.

use super::super::{pipe, q, Boolean, ExactRational, Expression, Lowered, Relation};
use super::{Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;
use std::collections::BTreeMap;

struct Row {
    terms: Vec<(usize, i128)>,
    rhs: i128,
}

fn small(value: &ExactRational) -> Option<i128> {
    let number = if let Some((n, 1)) = value.as_small() {
        i128::from(n)
    } else {
        let q = value.to_rug();
        if !q.is_integer() {
            return None;
        }
        q.numer().to_i128()?
    };
    // At most 128 summands with 32-bit nonnegative variable values.
    (number.unsigned_abs() < 1 << 80).then_some(number)
}

impl Row {
    fn read(a: &Expression, b: &Expression) -> Option<Self> {
        if a.terms.len() + b.terms.len() > 128 {
            return None;
        }
        let mut terms = Vec::new();
        for (expr, sign) in [(a, 1), (b, -1)] {
            for (x, c) in &expr.terms {
                terms.push((*x as usize, sign * small(c)?));
            }
        }
        Some(Self {
            terms,
            rhs: small(&b.constant)? - small(&a.constant)?,
        })
    }

    fn residual(&self, values: &[i128]) -> i128 {
        self.rhs - self.terms.iter().map(|&(x, c)| values[x] * c).sum::<i128>()
    }

    fn repair(&self, vars: &[Variable], values: &mut [i128]) {
        let gap = self.residual(values);
        if gap == 0 {
            return;
        }
        let mut best = None;
        for sign in [1, -1] {
            // Prefer private digits, then those shared with one other
            // equality. A larger group can change an already repaired row.
            for limit in [1, 2, usize::MAX] {
                let group = self
                    .terms
                    .iter()
                    .copied()
                    .filter(|&(x, c)| c.signum() == sign && vars[x].degree <= limit);
                let mut target = gap * sign;
                for (x, c) in group.clone() {
                    target += (values[x] - vars[x].lo) * c.abs();
                }
                if target < 0 {
                    continue;
                }
                let mut changes = Vec::new();
                let mut shared = 0;
                let mut distance = 0;
                for (x, c) in group {
                    let var = &vars[x];
                    let digit = (target / c.abs()).min(var.hi - var.lo);
                    target -= digit * c.abs();
                    let new = var.lo + digit;
                    if new != values[x] {
                        shared += var.degree - 1;
                        distance += (new - values[x]).abs();
                        changes.push((x, new));
                    }
                }
                let cost = (shared, changes.len(), distance);
                if target == 0 && best.as_ref().is_none_or(|(old, _)| cost < *old) {
                    best = Some((cost, changes));
                }
            }
        }
        if let Some((_, changes)) = best {
            for (x, new) in changes {
                values[x] = new
            }
        } else {
            // Try again from a smaller sum on the next sweep.
            for &(x, _) in &self.terms {
                values[x] = vars[x].lo
            }
        }
    }
}

struct Variable {
    lo: i128,
    hi: i128,
    degree: usize,
    conditional: bool,
}

impl Variable {
    fn bound(&mut self, relation: Relation, value: i128) {
        match relation {
            Relation::Equal => {
                self.lo = self.lo.max(value);
                self.hi = self.hi.min(value)
            }
            Relation::GreaterEqual => self.lo = self.lo.max(value),
            Relation::Greater => self.lo = self.lo.max(value + 1),
            Relation::LessEqual => self.hi = self.hi.min(value),
            Relation::Less => self.hi = self.hi.min(value - 1),
            Relation::Distinct => {
                if self.lo == value {
                    self.lo += 1
                }
                if self.hi == value {
                    self.hi -= 1
                }
            }
        }
    }
}

fn root(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

struct System {
    vars: Vec<Variable>,
    parent: Vec<usize>,
    rows: Vec<Row>,
}

impl System {
    fn read(lowered: &Lowered, meter: &mut Meter<'_>) -> Option<Self> {
        let input = &lowered.input;
        let n = input.integer_variables as usize;
        meter
            .take(n + input.nodes.len() + input.assertions.len())
            .ok()?;
        let mut parent: Vec<_> = (0..n).collect();
        let mut vars: Vec<_> = (0..n)
            .map(|_| Variable {
                lo: 0,
                hi: i128::from(u32::MAX),
                degree: 0,
                conditional: false,
            })
            .collect();
        let mut rows = Vec::new();
        let mut bounds = Vec::new();
        let mut pending: Vec<_> = input
            .assertions
            .iter()
            .rev()
            .map(|&id| (id, Some(true)))
            .collect();
        let mut seen = vec![[false; 3]; input.nodes.len()];
        while let Some((id, polarity)) = pending.pop() {
            meter.take(1).ok()?;
            let slot = polarity.map_or(2, usize::from);
            if std::mem::replace(&mut seen[id][slot], true) {
                continue;
            }
            let index = match input.nodes[id] {
                Boolean::Not(c) => {
                    pending.push((c, polarity.map(|p| !p)));
                    continue;
                }
                Boolean::And(a, b) | Boolean::Or(a, b) => {
                    let child =
                        polarity.filter(|&p| p == matches!(input.nodes[id], Boolean::And(..)));
                    pending.extend([(b, child), (a, child)]);
                    continue;
                }
                Boolean::Constant(_) => continue,
                Boolean::Atom(i) => i,
                _ => return None,
            };
            let (a, r, b) = &input.atoms[index];
            meter.take(a.terms.len() + b.terms.len()).ok()?;
            let Some(positive) = polarity else {
                for &(x, _) in a.terms.iter().chain(&b.terms) {
                    vars[x as usize].conditional = true;
                }
                continue;
            };
            let relation = if positive { *r } else { r.complement() };
            let row = if matches!(relation, Relation::Less | Relation::LessEqual) {
                Row::read(b, a)?
            } else {
                Row::read(a, b)?
            };
            match row.terms.as_slice() {
                [(x, 1)] => bounds.push((
                    *x,
                    match relation {
                        Relation::Less => Relation::Greater,
                        Relation::LessEqual => Relation::GreaterEqual,
                        _ => relation,
                    },
                    row.rhs,
                )),
                [(x, -1)] => bounds.push((
                    *x,
                    match relation {
                        Relation::Less | Relation::Greater => Relation::Less,
                        Relation::LessEqual | Relation::GreaterEqual => Relation::LessEqual,
                        _ => relation,
                    },
                    -row.rhs,
                )),
                [(x, c), (y, d)] if relation == Relation::Equal && row.rhs == 0 && *c == -*d => {
                    let i = root(&mut parent, *x);
                    parent[i] = root(&mut parent, *y);
                }
                _ if relation == Relation::Equal => rows.push(row),
                _ if matches!(relation, Relation::GreaterEqual | Relation::LessEqual) => {
                    // Guess the other terms zero for a lower bound on a sum.
                    if let Some(&(x, _)) = row.terms.iter().find(|&&(_, a)| a == 1) {
                        bounds.push((x, Relation::GreaterEqual, row.rhs));
                    }
                }
                _ => (),
            }
        }
        for i in 0..n {
            let rep = root(&mut parent, i);
            vars[rep].conditional |= vars[i].conditional;
        }
        bounds.sort_by_key(|&(_, r, _)| r == Relation::Distinct);
        for (x, r, v) in bounds {
            vars[parent[x]].bound(r, v)
        }
        if vars.iter().any(|v| v.lo > v.hi) {
            return None;
        }
        for row in &mut rows {
            meter.take(row.terms.len()).ok()?;
            let mut combined = BTreeMap::new();
            for &(x, c) in &row.terms {
                *combined.entry(parent[x]).or_insert(0i128) += c;
            }
            row.terms = combined.into_iter().filter(|&(_, a)| a != 0).collect();
            for &(x, _) in &row.terms {
                vars[x].degree += 1
            }
        }
        for row in &mut rows {
            row.terms.sort_by_key(|&(x, c)| (-c.abs(), vars[x].degree));
        }
        Some(Self { vars, parent, rows })
    }

    fn point(&self, meter: &mut Meter<'_>) -> Option<Vec<ExactRational>> {
        let mut offsets = BTreeMap::new();
        for row in &self.rows {
            if row.rhs != 0 {
                *offsets.entry(row.rhs.abs()).or_insert(0usize) += 1;
            }
        }
        // Use a common offset only where there is room to square it.
        // Start small domains and variables in alternatives at their floor.
        let seed = offsets
            .into_iter()
            .max_by_key(|&(_, count)| count)
            .map_or(0, |(a, _)| a);
        let mut values: Vec<_> = self
            .vars
            .iter()
            .map(|v| {
                if !v.conditional && seed > 0 && seed < v.hi / seed {
                    v.lo.max(seed)
                } else {
                    v.lo
                }
            })
            .collect();
        for _ in 0..16 {
            let mut solved = true;
            for row in &self.rows {
                meter.take(1 + row.terms.len()).ok()?;
                if row.residual(&values) != 0 {
                    meter.take(24 * row.terms.len()).ok()?;
                    row.repair(&self.vars, &mut values);
                    solved = false;
                }
            }
            if solved {
                return Some(self.parent.iter().map(|&i| q(values[i] as i64)).collect());
            }
        }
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
    if input.boolean_variables != 0
        || n != lowered.integer_symbols.len()
        || input.atoms.len() < n
        || n < 3
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    meter.take(input.atoms.len()).ok()?;
    if !input.atoms.iter().any(|(a, r, b)| {
        *r == Relation::Equal
            && a.terms.len() + b.terms.len() >= 3
            && a.terms
                .iter()
                .chain(&b.terms)
                .any(|(_, c)| !c.is_integer(1) && !c.is_integer(-1))
    }) {
        return None;
    }
    let system = System::read(lowered, &mut meter)?;
    let point = system.point(&mut meter)?;
    pipe::candidate(originals, lowered, &point, &[], &mut meter).ok()
}
