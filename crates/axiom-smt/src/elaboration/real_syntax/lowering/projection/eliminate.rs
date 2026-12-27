//! Fourier–Motzkin elimination within a single alternative.
use super::linear::{Relation, Row};
use super::Budget;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Branch {
    pub rows: BTreeSet<Row>,
    pub steps: Vec<(u32, Vec<Row>)>,
}

#[derive(Default)]
struct Occurrences {
    positive: usize,
    negative: usize,
    equation: Option<usize>,
}

impl Occurrences {
    fn cost(&self) -> (bool, usize, usize) {
        match self.equation {
            Some(len) => (false, self.positive + self.negative, len),
            None => (true, self.positive * self.negative, 0),
        }
    }
}

impl Branch {
    pub fn project(
        rows: Vec<Row>,
        local: &BTreeSet<u32>,
        bounds: &BTreeMap<u32, Vec<Row>>,
        budget: &mut Budget<'_>,
    ) -> Option<Self> {
        let mut rows = rows.into_iter().collect::<BTreeSet<_>>();
        let variables = rows
            .iter()
            .flat_map(|r| r.1.terms.keys().copied())
            .collect::<BTreeSet<_>>();
        // Bounds of absent variables are met by their initial values.
        for x in variables.intersection(local) {
            if let Some(extra) = bounds.get(x) {
                budget.spend(extra.len())?;
                rows.extend(extra.iter().cloned());
            }
        }
        let mut steps = Vec::new();
        loop {
            if rows.len() > 512 {
                return None;
            }
            let mut counts = BTreeMap::<u32, Occurrences>::new();
            for Row(op, form) in &rows {
                budget.spend(form.terms.len() + 1)?;
                for (&x, &c) in &form.terms {
                    if !local.contains(&x) {
                        continue;
                    }
                    let count = counts.entry(x).or_default();
                    if c > 0 {
                        count.positive += 1;
                    } else {
                        count.negative += 1;
                    }
                    if *op == Relation::Eq {
                        let len = form.terms.len();
                        count.equation = Some(count.equation.unwrap_or(len).min(len));
                    }
                }
            }
            let Some((x, _)) = counts.into_iter().min_by_key(|(_, n)| n.cost()) else {
                break;
            };
            let (used, rest): (Vec<_>, Vec<_>) =
                rows.into_iter().partition(|r| r.1.terms.contains_key(&x));
            rows = rest.into_iter().collect();
            if let Some(pivot) = used
                .iter()
                .filter(|r| r.0 == Relation::Eq)
                .min_by_key(|r| r.1.terms.len())
            {
                for row in &used {
                    if row != pivot {
                        rows.insert(row.cancel(x, pivot)?);
                    }
                }
                steps.push((x, vec![pivot.clone()]));
            } else {
                for a in used.iter().filter(|r| r.1.terms[&x] > 0) {
                    for b in used.iter().filter(|r| r.1.terms[&x] < 0) {
                        budget.spend(a.1.terms.len() + b.1.terms.len())?;
                        rows.insert(a.cancel(x, b)?);
                        if rows.len() > 512 {
                            return None;
                        }
                    }
                }
                steps.push((x, used));
            }
            rows.retain(|r| !r.1.terms.is_empty() || !r.holds(&[]));
            if rows.iter().any(|r| r.1.terms.is_empty()) {
                break;
            }
        }
        Some(Self { rows, steps })
    }
}
