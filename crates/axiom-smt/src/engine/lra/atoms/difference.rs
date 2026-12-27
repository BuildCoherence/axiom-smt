use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::{hash_map::Entry, BTreeMap, BinaryHeap};
use std::rc::Rc;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::exact::{ExactInteger, ExactRational};

use super::super::delta::{rational, Delta};
use super::super::tableau::{Conflict, Side};
use super::table::{AtomTable, Bound};

const CONTROL_POLL_INTERVAL: usize = 1024;

#[derive(Debug)]
pub(crate) struct DifferenceBudget {
    remaining: Cell<usize>,
    exhausted: Cell<bool>,
}

impl DifferenceBudget {
    fn new(limit: usize) -> Self {
        Self {
            remaining: Cell::new(limit),
            exhausted: Cell::new(false),
        }
    }

    #[cfg(test)]
    pub(crate) fn exhausted(&self) -> bool {
        self.exhausted.get()
    }

    fn poll(&self, control: &CheckControl) -> Result<(), Stop> {
        let remaining = self.remaining.get();
        if remaining.is_multiple_of(CONTROL_POLL_INTERVAL) {
            control.poll()?;
        }
        match remaining.checked_sub(1) {
            Some(remaining) => {
                self.remaining.set(remaining);
                Ok(())
            }
            None => {
                control.poll()?;
                self.exhausted.set(true);
                Err(Stop::Budget)
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Stop {
    Control(StopReason),
    Budget,
}

impl From<StopReason> for Stop {
    fn from(reason: StopReason) -> Self {
        Self::Control(reason)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Mark {
    trail: usize,
    inserted: usize,
    undo: usize,
    propagated: usize,
}

#[derive(Clone, Debug)]
struct Edge {
    from: usize,
    to: usize,
    weight: Delta,
    tag: u32,
    previous: Option<usize>,
    /// Whether the edge is the strongest between its endpoints, the one `strongest` maps them to.
    strong: bool,
    /// The weight as two machine integers, when both of its parts are integers that fit.
    fixed: Option<Fixed>,
}

/// A `Delta` whose real and infinitesimal parts are both integers that fit in an `i64`.
pub(super) type Fixed = (i64, i64);

pub(super) fn fixed(value: &Delta) -> Option<Fixed> {
    match (value.real.as_small(), value.infinitesimal.as_small()) {
        (Some((real, 1)), Some((infinitesimal, 1))) => Some((real, infinitesimal)),
        _ => None,
    }
}

/// The `Delta` with integer parts `real` and `infinitesimal`.
pub(super) fn wide_delta((real, infinitesimal): (i128, i128)) -> Delta {
    let part = |value: i128| match i64::try_from(value) {
        Ok(small) => rational(small),
        Err(_) => ExactRational::from_integer(ExactInteger::from_rug(rug::Integer::from(value))),
    };
    Delta {
        real: part(real),
        infinitesimal: part(infinitesimal),
    }
}

#[derive(Clone, Debug)]
pub(super) struct Graph {
    edges: Vec<Edge>,
    outgoing: Vec<Vec<usize>>,
    incoming: Vec<Vec<usize>>,
    propagated: usize,
    targets: path_propagation::Targets,
    #[cfg(test)]
    path_searches: Cell<usize>,
    potential: Vec<Delta>,
    /// `potential` as machine integers where it fits; `inexact_potentials` counts the nodes where it does not.
    fixed_potential: Vec<Option<Fixed>>,
    inexact_potentials: usize,
    /// Applied edges without a machine-integer weight.
    inexact_edges: usize,
    repairs: Vec<Vec<(usize, Delta)>>,
    applied: usize,
    strongest: FxHashMap<(usize, usize), usize>,
    budget: Rc<DifferenceBudget>,
    /// Reusable search state of a potential repair: only the nodes in `touched` hold entries, so a
    /// repair costs the nodes it reaches rather than the whole graph.
    repair: Search,
    /// Reusable path-search states, reset to empty before they are kept.
    pub(super) path_scratch: std::cell::RefCell<Vec<Search>>,
}

/// A shortest-path search over the graph's nodes: `distance` and `parent` are `None` outside
/// `touched`, which lists every node with an entry once.
#[derive(Clone, Debug, Default)]
pub(super) struct Search {
    pub(super) distance: Vec<Option<Delta>>,
    pub(super) parent: Vec<Option<usize>>,
    pub(super) touched: Vec<usize>,
    /// The nodes a path search must settle; set only during the search.
    pub(super) goal: Vec<bool>,
    /// Reduced distances of a machine-integer path search, before they become `distance`.
    pub(super) fixed: Vec<Option<(i128, i128)>>,
}

impl Search {
    pub(super) fn with_nodes(nodes: usize) -> Self {
        Self {
            distance: vec![None; nodes],
            parent: vec![None; nodes],
            touched: Vec::new(),
            goal: vec![false; nodes],
            fixed: vec![None; nodes],
        }
    }

    /// Records `distance` and `parent` for `node`, listing it on its first entry.
    pub(super) fn set(&mut self, node: usize, distance: Delta, parent: Option<usize>) {
        if self.distance[node].is_none() {
            self.touched.push(node);
        }
        self.distance[node] = Some(distance);
        self.parent[node] = parent;
    }

    /// Clears every entry, leaving the search empty for reuse.
    pub(super) fn reset(&mut self) {
        for node in self.touched.drain(..) {
            self.distance[node] = None;
            self.parent[node] = None;
            self.fixed[node] = None;
        }
    }
}

impl Graph {
    pub(super) fn new(variables: u32) -> Self {
        let nodes = usize::try_from(variables).expect("graph variable capacity") + 1;
        Self {
            edges: Vec::new(),
            outgoing: vec![Vec::new(); nodes],
            incoming: vec![Vec::new(); nodes],
            propagated: 0,
            targets: path_propagation::Targets::default(),
            #[cfg(test)]
            path_searches: Cell::new(0),
            potential: vec![Delta::zero(); nodes],
            fixed_potential: vec![Some((0, 0)); nodes],
            inexact_potentials: 0,
            inexact_edges: 0,
            repairs: Vec::new(),
            applied: 0,
            strongest: FxHashMap::default(),
            budget: Rc::new(DifferenceBudget::new(usize::MAX)),
            repair: Search::with_nodes(nodes),
            path_scratch: std::cell::RefCell::new(Vec::new()),
        }
    }

    #[cfg(test)]
    pub(super) fn limit_work(&mut self, limit: usize) -> Rc<DifferenceBudget> {
        assert!(self.edges.is_empty());
        self.budget = Rc::new(DifferenceBudget::new(limit));
        self.budget.clone()
    }

    pub(super) fn mark(&self) -> Mark {
        Mark {
            trail: self.edges.len(),
            inserted: self.applied,
            undo: self.repairs.len(),
            propagated: self.propagated,
        }
    }

    fn weight(bound: &Bound) -> Delta {
        let value = match bound.side {
            Side::Lower => bound.value.neg(),
            Side::Upper => bound.value.clone(),
        };
        Delta::bound(value, false, bound.strict)
    }

    fn accepts_bound(bound: &Bound, nodes: usize) -> bool {
        !(bound.terms.is_empty()
            || bound.terms.iter().any(|(variable, _)| {
                usize::try_from(*variable).map_or(true, |variable| variable >= nodes - 1)
            })
            || bound.terms.len() > 2
            || !bound.terms[0].1.is_integer(1)
            || bound
                .terms
                .get(1)
                .is_some_and(|(_, coefficient)| !coefficient.is_integer(-1)))
    }

    pub(super) fn assert(&mut self, bound: &Bound) -> bool {
        if !Self::accepts_bound(bound, self.potential.len()) {
            return false;
        }
        let zero = self.potential.len() - 1;
        let positive = usize::try_from(bound.terms[0].0).expect("checked graph variable");
        let negative = bound.terms.get(1).map_or(zero, |term| {
            usize::try_from(term.0).expect("checked graph variable")
        });
        let (from, to) = match bound.side {
            Side::Upper => (negative, positive),
            Side::Lower => (positive, negative),
        };
        let weight = Self::weight(bound);
        let (previous, strong) = match self.strongest.entry((from, to)) {
            Entry::Vacant(entry) => {
                entry.insert(self.edges.len());
                (None, true)
            }
            Entry::Occupied(mut entry) => {
                let index = *entry.get();
                let stronger = weight < self.edges[index].weight;
                if stronger {
                    self.edges[index].strong = false;
                    entry.insert(self.edges.len());
                }
                (Some(index), stronger)
            }
        };
        let fixed = fixed(&weight);
        self.edges.push(Edge {
            from,
            to,
            weight,
            tag: bound.tag,
            previous,
            strong,
            fixed,
        });
        true
    }

    fn swap_potential(&mut self, node: usize, value: &mut Delta) {
        let fixed = fixed(value);
        match (self.fixed_potential[node].is_some(), fixed.is_some()) {
            (true, false) => self.inexact_potentials += 1,
            (false, true) => self.inexact_potentials -= 1,
            _ => {}
        }
        self.fixed_potential[node] = fixed;
        std::mem::swap(&mut self.potential[node], value);
    }

    /// `limit` as machine integers when every applied edge weight and every potential is one, so a path search
    /// can run on machine integers.
    fn fixed_limit(&self, limit: &Delta) -> Option<(i128, i128)> {
        (self.inexact_edges == 0 && self.inexact_potentials == 0)
            .then(|| fixed(limit))
            .flatten()
            .map(|(real, infinitesimal)| (i128::from(real), i128::from(infinitesimal)))
    }

    pub(super) fn backtrack(&mut self, mark: Mark) {
        let length = mark.trail;
        self.propagated = mark.propagated;
        let inserted = mark.inserted.min(length);
        while self.applied > inserted {
            self.applied -= 1;
            let edge = &self.edges[self.applied];
            assert_eq!(self.outgoing[edge.from].pop(), Some(self.applied));
            assert_eq!(self.incoming[edge.to].pop(), Some(self.applied));
            if edge.fixed.is_none() {
                self.inexact_edges -= 1;
            }
            for (node, mut old) in self.repairs.pop().expect("applied edge has a repair") {
                self.swap_potential(node, &mut old);
            }
        }
        assert_eq!(self.repairs.len(), mark.undo.min(inserted));
        while self.edges.len() > length {
            let index = self.edges.len() - 1;
            let edge = self.edges.pop().expect("edge above mark");
            let key = (edge.from, edge.to);
            if edge.strong {
                debug_assert_eq!(self.strongest.get(&key), Some(&index));
                if let Some(previous) = edge.previous {
                    self.edges[previous].strong = true;
                    self.strongest.insert(key, previous);
                } else {
                    self.strongest.remove(&key);
                }
            }
        }
    }

    pub(super) fn check(
        &mut self,
        control: &CheckControl,
        table: &AtomTable,
    ) -> Result<Option<Conflict>, Stop> {
        control.poll()?;
        let result = self.check_body(control, table);
        control.poll()?;
        result
    }

    fn check_body(
        &mut self,
        control: &CheckControl,
        table: &AtomTable,
    ) -> Result<Option<Conflict>, Stop> {
        while self.applied < self.edges.len() {
            self.budget.poll(control)?;
            if let Some(conflict) = self.insert(control, table)? {
                return Ok(Some(conflict));
            }
        }
        Ok(None)
    }

    fn insert(
        &mut self,
        control: &CheckControl,
        table: &AtomTable,
    ) -> Result<Option<Conflict>, Stop> {
        let mut search = std::mem::take(&mut self.repair);
        let result = self.insert_with(&mut search, control, table);
        search.reset();
        self.repair = search;
        result
    }

    fn reduced_fixed(&self, edge: &Edge) -> (i128, i128) {
        let weight = edge.fixed.expect("exact edge weight");
        let from = self.fixed_potential[edge.from].expect("exact potential");
        let to = self.fixed_potential[edge.to].expect("exact potential");
        (
            i128::from(weight.0) + i128::from(from.0) - i128::from(to.0),
            i128::from(weight.1) + i128::from(from.1) - i128::from(to.1),
        )
    }

    /// Search below the violation limit. Reaching the tail closes a
    /// negative cycle. Both distance representations use the same queue
    /// ordering, parents, and work accounting.
    fn repair_paths<T: Ord + Clone>(
        &self,
        search: &mut Search,
        control: &CheckControl,
        zero: T,
        limit: T,
        distances: fn(&mut Search) -> &mut [Option<T>],
        extend: impl Fn(&T, &Edge) -> T,
    ) -> Result<bool, Stop> {
        let edge = &self.edges[self.applied];
        let mut queue = BinaryHeap::new();
        distances(search)[edge.to] = Some(zero.clone());
        search.parent[edge.to] = None;
        search.touched.push(edge.to);
        queue.push(Reverse((zero, edge.to)));
        while let Some(Reverse((value, node))) = queue.pop() {
            self.budget.poll(control)?;
            if distances(search)[node].as_ref() != Some(&value) {
                continue;
            }
            if node == edge.from {
                return Ok(true);
            }
            for &index in &self.outgoing[node] {
                self.budget.poll(control)?;
                let old = &self.edges[index];
                let next = extend(&value, old);
                let slot = &mut distances(search)[old.to];
                if next < limit && slot.as_ref().is_none_or(|current| next < *current) {
                    if slot.replace(next.clone()).is_none() {
                        search.touched.push(old.to);
                    }
                    search.parent[old.to] = Some(index);
                    queue.push(Reverse((next, old.to)));
                }
            }
        }
        Ok(false)
    }

    fn insert_with(
        &mut self,
        search: &mut Search,
        control: &CheckControl,
        table: &AtomTable,
    ) -> Result<Option<Conflict>, Stop> {
        let edge = &self.edges[self.applied];
        let mut changes = Vec::new();
        if self.inexact_edges == 0 && self.inexact_potentials == 0 && edge.fixed.is_some() {
            // Each component sums at most three i64s per edge. A shortest
            // path needs at most the u32 variable count in edges.
            let cost = self.reduced_fixed(edge);
            if cost < (0, 0) {
                let cycle = self.repair_paths(
                    search,
                    control,
                    (0, 0),
                    (-cost.0, -cost.1),
                    |s| &mut s.fixed,
                    |value, old| {
                        let reduced = self.reduced_fixed(old);
                        debug_assert!(reduced >= (0, 0));
                        (value.0 + reduced.0, value.1 + reduced.1)
                    },
                )?;
                if cycle {
                    return self.cycle(&search.parent, control, table).map(Some);
                }
                for &node in &search.touched {
                    self.budget.poll(control)?;
                    let distance = search.fixed[node].expect("touched distance");
                    let p = self.fixed_potential[node].expect("exact potential");
                    let new = wide_delta((
                        i128::from(p.0) + cost.0 + distance.0,
                        i128::from(p.1) + cost.1 + distance.1,
                    ));
                    changes.push((node, new));
                }
            }
        } else {
            let reduced = |e: &Edge| {
                e.weight
                    .add(&self.potential[e.from])
                    .sub(&self.potential[e.to])
            };
            let cost = reduced(edge);
            if cost < Delta::zero() {
                let cycle = self.repair_paths(
                    search,
                    control,
                    Delta::zero(),
                    Delta::zero().sub(&cost),
                    |s| &mut s.distance,
                    |value, old| {
                        let reduced = reduced(old);
                        debug_assert!(reduced >= Delta::zero());
                        value.add(&reduced)
                    },
                )?;
                if cycle {
                    return self.cycle(&search.parent, control, table).map(Some);
                }
                for &node in &search.touched {
                    self.budget.poll(control)?;
                    let distance = search.distance[node].as_ref().expect("touched distance");
                    changes.push((node, self.potential[node].add(&cost).add(distance)));
                }
            }
        }
        if !changes.is_empty() {
            control.poll()?;
        }
        // No potential changes until the whole repair has completed under the caller's control.
        // Swapping turns the staged changes into the undo log in place.
        for (node, value) in &mut changes {
            self.swap_potential(*node, value);
        }
        let edge = &self.edges[self.applied];
        self.outgoing[edge.from].push(self.applied);
        self.incoming[edge.to].push(self.applied);
        if edge.fixed.is_none() {
            self.inexact_edges += 1;
        }
        self.repairs.push(changes);
        self.applied += 1;
        Ok(None)
    }

    fn cycle(
        &self,
        parent: &[Option<usize>],
        control: &CheckControl,
        table: &AtomTable,
    ) -> Result<Conflict, Stop> {
        let edge = &self.edges[self.applied];
        let mut tags = Vec::new();
        let strongest = &self.edges[self.strongest[&(edge.from, edge.to)]];
        tags.push(strongest.tag);
        let mut total = Self::weight(table.bound(strongest.tag).expect("registered edge bound"));
        let mut node = edge.from;
        while node != edge.to {
            self.budget.poll(control)?;
            let old = &self.edges[parent[node].expect("reached node has a predecessor")];
            let strongest = &self.edges[self.strongest[&(old.from, old.to)]];
            total = total.add(&Self::weight(
                table.bound(strongest.tag).expect("registered edge bound"),
            ));
            tags.push(strongest.tag);
            node = old.from;
        }
        assert!(total < Delta::zero(), "recovered cycle is negative");
        merge_premises(&tags, control).map_err(Stop::Control)
    }

    pub(super) fn model(&self, control: &CheckControl) -> Result<Vec<ExactRational>, Stop> {
        control.poll()?;
        let result = self.model_body(control);
        control.poll()?;
        result
    }

    fn model_body(&self, control: &CheckControl) -> Result<Vec<ExactRational>, Stop> {
        assert_eq!(self.applied, self.edges.len());
        let mut epsilon = rational(1);
        for edge in &self.edges {
            self.budget.poll(control)?;
            let gap = edge
                .weight
                .sub(&self.potential[edge.to].sub(&self.potential[edge.from]));
            debug_assert!(gap >= Delta::zero());
            if gap.real > rational(0) && gap.infinitesimal < rational(0) {
                let candidate = gap
                    .real
                    .div(&gap.infinitesimal.neg().mul(&rational(2)))
                    .expect("positive infinitesimal divisor");
                epsilon = epsilon.min(candidate);
            }
        }
        let zero = self
            .potential
            .last()
            .expect("graph has zero")
            .concrete(&epsilon);
        self.potential[..self.potential.len() - 1]
            .iter()
            .map(|value| {
                self.budget.poll(control)?;
                Ok(value.concrete(&epsilon).sub(&zero))
            })
            .collect()
    }
}

pub(super) fn merge_premises(tags: &[u32], control: &CheckControl) -> Result<Conflict, StopReason> {
    control.poll()?;
    let mut premises = BTreeMap::new();
    for (index, &tag) in tags.iter().enumerate() {
        if index.is_multiple_of(CONTROL_POLL_INTERVAL) {
            control.poll()?;
        }
        let weight = premises.entry(tag).or_insert_with(|| rational(0));
        *weight = weight.add(&rational(1));
    }
    let conflict = Conflict {
        premises: premises.into_iter().collect(),
    };
    control.poll()?;
    Ok(conflict)
}

#[cfg(test)]
mod tests {
    use super::super::Literal;
    use super::*;

    #[test]
    fn difference_polling_batches_control_checks_but_counts_every_operation() {
        let calls = Rc::new(Cell::new(0));
        let clock = calls.clone();
        let control = CheckControl::with_test_clock(
            &crate::query::CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                ..Default::default()
            },
            move || {
                clock.set(clock.get() + 1);
                std::time::Duration::ZERO
            },
        );
        let budget = DifferenceBudget::new(usize::MAX);
        for _ in 0..CONTROL_POLL_INTERVAL - 1 {
            budget.poll(&control).unwrap();
        }
        assert_eq!(calls.get(), 0);
        budget.poll(&control).unwrap();
        assert_eq!(calls.get(), 1);
        assert_eq!(budget.remaining.get(), usize::MAX - CONTROL_POLL_INTERVAL);
        let budget = DifferenceBudget::new(3);
        for _ in 0..3 {
            budget.poll(&control).unwrap();
        }
        assert!(matches!(budget.poll(&control), Err(Stop::Budget)));
        assert!(budget.exhausted());
    }

    #[test]
    fn difference_polling_observes_cancellation_within_one_batch() {
        let token = crate::query::CancellationToken::new();
        let control = CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(token.clone()),
            ..Default::default()
        });
        control.poll().unwrap();
        let budget = DifferenceBudget::new(usize::MAX);
        token.cancel();
        for _ in 0..CONTROL_POLL_INTERVAL - 1 {
            budget.poll(&control).unwrap();
        }
        assert!(matches!(
            budget.poll(&control),
            Err(Stop::Control(StopReason::Cancelled))
        ));
    }

    #[test]
    fn difference_empty_check_polls_before_returning_feasible() {
        let calls = Rc::new(Cell::new(0));
        let clock = calls.clone();
        let control = CheckControl::with_test_clock(
            &crate::query::CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                ..Default::default()
            },
            move || {
                clock.set(clock.get() + 1);
                if clock.get() == 1 {
                    std::time::Duration::ZERO
                } else {
                    std::time::Duration::from_secs(2)
                }
            },
        );
        let mut graph = Graph::new(0);
        let table = AtomTable::new(0).unwrap();
        assert!(matches!(
            graph.check(&control, &table),
            Err(Stop::Control(StopReason::TimedOut))
        ));
    }

    #[test]
    fn difference_edges_refuse_non_difference_forms_and_unknown_variables() {
        let mut graph = Graph::new(2);
        let mut bound = Bound {
            tag: 0,
            literal: Literal(0),
            variable: Some(2),
            terms: vec![(0, rational(1)), (1, rational(1))],
            side: Side::Upper,
            value: rational(0),
            strict: false,
        };
        assert!(!graph.assert(&bound));
        bound.terms = vec![(2, rational(1))];
        assert!(!graph.assert(&bound));
        assert_eq!(graph.mark().trail, 0);
    }
}

#[path = "path_propagation.rs"]
mod path_propagation;
