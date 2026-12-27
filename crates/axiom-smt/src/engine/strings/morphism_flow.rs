//! Necessary equations for equality of two images of a nonempty word.
//! Each accepting run induces nonnegative transition counts. It conserves
//! flow and produces the same number of occurrences of every factor on
//! both sides, including those crossing image boundaries.

use super::{CheckControl, Word};
use std::cmp::Reverse;
use std::collections::BTreeMap;

const EDGES: usize = 64;
const ROWS: usize = 96;
type Row = [i64; EDGES + 1]; // last column multiplies the constant one

#[derive(Ord, PartialOrd, Eq, PartialEq)]
enum Key {
    State(usize),
    Factor(Vec<u32>),
}

#[derive(Default)]
struct Equations {
    index: BTreeMap<Key, usize>,
    rows: Vec<Row>,
    edges: Vec<(usize, usize)>,
}

impl Equations {
    fn row(&mut self, key: Key) -> Option<&mut Row> {
        let index = *self.index.entry(key).or_insert(self.rows.len());
        if index == self.rows.len() {
            if index == ROWS {
                return None;
            }
            self.rows.push([0; EDGES + 1]);
        }
        self.rows.get_mut(index)
    }

    fn edge(&mut self, from: usize, to: usize) -> Option<usize> {
        if self.edges.len() == EDGES {
            return None;
        }
        self.edges.push((from, to));
        Some(self.edges.len() - 1)
    }

    // Conservation alone admits disconnected circulations. An actual
    // word starts at state zero and cannot use any edge already forced
    // to zero. Every unreachable state's outgoing counts must also vanish.
    fn prune(&self, zero: &mut [bool; EDGES + 1], control: &CheckControl) -> Option<()> {
        // Each edge can introduce at most one new state, including the exit.
        let mut reached = [false; EDGES + 1];
        reached[0] = true;
        loop {
            control.poll().ok()?;
            let mut changed = false;
            for (id, &(from, to)) in self.edges.iter().enumerate() {
                if !zero[id] && reached[from] && !reached[to] {
                    reached[to] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (id, &(from, _)) in self.edges.iter().enumerate() {
            zero[id] |= !reached[from];
        }
        Some(())
    }
}

pub(super) fn refute(a: &[Word], b: &[Word], control: &CheckControl) -> Option<()> {
    if a.iter()
        .chain(b)
        .any(|w| w.is_empty() || w.len() > super::TAIL)
    {
        return None;
    }
    for width in 2..=7 {
        control.poll().ok()?;
        if equations(a, b, width, control)
            .and_then(|eq| contradiction(eq, control))
            .is_some()
        {
            return Some(());
        }
    }
    None
}

fn equations(a: &[Word], b: &[Word], width: usize, control: &CheckControl) -> Option<Equations> {
    let mut eq = Equations::default();
    // A state remembers up to width-1 final letters of each output.
    // Every window in old_tail + image ends in the new image.
    let keep = width - 1;
    let mut states: Vec<(Vec<u32>, Vec<u32>)> = vec![(Vec::new(), Vec::new())];
    let mut from = 0;
    while from < states.len() {
        for (left, right) in a.iter().zip(b) {
            control.poll().ok()?;
            let (l, r) = &states[from];
            let x = [l.as_slice(), left.points()].concat();
            let y = [r.as_slice(), right.points()].concat();
            // Below the cap both tails are the entire outputs so far.
            if l.len() < keep && r.len() < keep && !x.starts_with(&y) && !y.starts_with(&x) {
                continue;
            }
            let next = (
                x[x.len().saturating_sub(keep)..].to_vec(),
                y[y.len().saturating_sub(keep)..].to_vec(),
            );
            let to = states.iter().position(|s| *s == next).unwrap_or_else(|| {
                states.push(next);
                states.len() - 1
            });
            let edge = eq.edge(from, to)?;
            eq.row(Key::State(from))?[edge] += 1;
            eq.row(Key::State(to))?[edge] -= 1;
            for (word, sign) in [(&x, 1), (&y, -1)] {
                for factor in word.windows(width) {
                    eq.row(Key::Factor(factor.to_vec()))?[edge] += sign;
                }
            }
        }
        from += 1;
    }
    // One unit enters at the empty word. Only equal nonempty tails
    // permit an exit. Non-erasing images never return to the start.
    eq.row(Key::State(0))?[EDGES] = -1;
    for (id, (left, right)) in states.iter().enumerate().skip(1) {
        if left == right {
            let exit = eq.edge(id, states.len())?;
            eq.row(Key::State(id))?[exit] = 1;
        }
    }
    Some(eq)
}

// Every new equality is an exact combination of two necessary equalities.
// If arithmetic overflows, abandon this width.
fn contradiction(eq: Equations, control: &CheckControl) -> Option<()> {
    let mut rows = eq.rows.clone();
    for i in 0..rows.len() {
        control.poll().ok()?;
        let Some((index, _)) = rows[i..]
            .iter()
            .enumerate()
            .filter(|(_, r)| r[..eq.edges.len()].iter().any(|&v| v != 0))
            .min_by_key(|(_, r)| r.iter().filter(|&&v| v != 0).count())
        else {
            break;
        };
        let pivot = rows.remove(i + index);
        let col = (0..eq.edges.len())
            .filter(|&j| pivot[j] != 0)
            .min_by_key(|&j| {
                (
                    rows[i..].iter().filter(|r| r[j] != 0).count(),
                    pivot[j].unsigned_abs(),
                    Reverse(j),
                )
            })?;
        for row in &mut rows {
            let scale = row[col];
            if scale == 0 {
                continue;
            }
            control.poll().ok()?;
            for (cell, &factor) in row.iter_mut().zip(&pivot) {
                *cell = cell
                    .checked_mul(pivot[col])?
                    .checked_sub(factor.checked_mul(scale)?)?;
            }
        }
        rows.insert(i, pivot);
    }
    // A sum of terms of one sign can vanish only if every term vanishes.
    // Forcing the constant one to vanish contradicts the assumed run.
    let mut zero = [false; EDGES + 1];
    loop {
        let mut changed = false;
        for row in rows.iter().chain(&eq.rows) {
            control.poll().ok()?;
            let mut sign = 0;
            for (j, &v) in row.iter().enumerate() {
                if !zero[j] && v != 0 {
                    if sign != 0 && sign != v.signum() {
                        sign = 0;
                        break;
                    }
                    sign = v.signum();
                }
            }
            if sign == 0 {
                continue;
            }
            if row[EDGES] != 0 {
                return Some(());
            }
            for (j, &v) in row.iter().enumerate() {
                if !zero[j] && v != 0 {
                    zero[j] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return None;
        }
        eq.prune(&mut zero, control)?;
    }
}
