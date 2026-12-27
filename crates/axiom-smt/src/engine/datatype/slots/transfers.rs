//! Necessary distance between two ground triples of stacks. Admission
//! has already checked every guard valuation for a single transfer or
//! stutter and a fixed correspondence between the three fields.

use super::super::TransferSearch;
use super::super::{Stacks, TransferCut, MAX_CUT_STATES};
use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Endpoints {
    pub(crate) equalities: [Term; 6],
    pub(crate) start: Stacks,
    pub(crate) goal: Stacks,
    pub(crate) steps: usize,
    pub(crate) records: Vec<Declaration>,
}

impl Reader<'_> {
    fn fixed_stack(&self, term: Term) -> Result<Option<(Place, Term)>, Refused> {
        let (op, _, args) = self.view(term)?;
        if op == Operator::Equal && args.len() == 2 {
            for (a, b) in [(args[0], args[1]), (args[1], args[0])] {
                if let Some(place) = self.place(a)? {
                    if self.ground(b)?.is_some_and(|len| len <= 64) {
                        return Ok(Some((place, b)));
                    }
                }
            }
        }
        Ok(None)
    }

    // Called only on ground constructor lists checked by fixed_stack.
    fn elements(&self, mut list: Term) -> Result<Vec<Declaration>, Refused> {
        let mut items = Vec::new();
        loop {
            let (_, sort, args) = self.view(list)?;
            if args.is_empty() {
                return Ok(items);
            }
            let Some(SortShape::List { head, tail, .. }) =
                self.sort_index(sort).map(|s| self.shapes[s])
            else {
                return Err(Refused::Shape(Refusal::FOREIGN));
            };
            let (Operator::Apply(element), _, _) = self.view(args[head])? else {
                return Err(Refused::Shape(Refusal::FOREIGN));
            };
            items.push(element);
            list = args[tail];
        }
    }
}

impl Classes {
    pub(super) fn endpoints(
        &mut self,
        reader: &Reader<'_>,
        assertions: &[Term],
        previous: &FxHashMap<Declaration, Declaration>,
        reads: &FxHashMap<Declaration, State>,
        control: &CheckControl,
    ) -> Result<Option<Endpoints>, Refused> {
        let mut initial = FxHashMap::default();
        for &term in assertions {
            control.poll().map_err(Refused::Stopped)?;
            if let Some((place, list)) = reader.fixed_stack(term)? {
                initial.insert(self.find(place), (term, list));
            }
        }
        for &root in assertions {
            control.poll().map_err(Refused::Stopped)?;
            let mut node = reader.view(root)?;
            while node.0 == Operator::Not {
                control.poll().map_err(Refused::Stopped)?;
                node = reader.view(node.2[0])?;
            }
            if node.0 != Operator::And || node.2.len() != 3 {
                continue;
            }
            let mut targets = [None; 3];
            let mut record = None;
            for eq in node.2 {
                let Some((Place::Field(r, field @ 0..=2), list)) = reader.fixed_stack(eq)? else {
                    break;
                };
                if *record.get_or_insert(r) != r {
                    break;
                }
                targets[field] = Some((eq, list));
            }
            let Some(mut next) = record.filter(|r| reads.contains_key(r)) else {
                continue;
            };
            if targets.iter().any(Option::is_none) {
                continue;
            }
            let mut records = vec![next];
            while let State::Result(prior) = reads[&next] {
                control.poll().map_err(Refused::Stopped)?;
                next = prior;
                records.push(prior);
            }
            records.reverse();
            let first = previous[&next];
            let mut pair = Endpoints {
                equalities: [root; 6],
                start: Default::default(),
                goal: Default::default(),
                steps: records.len(),
                records,
            };
            for (field, target) in targets.into_iter().enumerate() {
                let key = self.find(Place::Field(first, field));
                let Some(&(eq, list)) = initial.get(&key) else {
                    return Ok(None);
                };
                let (final_eq, final_list) = target.expect("all fields present");
                pair.equalities[field] = eq;
                pair.equalities[3 + field] = final_eq;
                pair.start[field] = reader.elements(list)?;
                pair.goal[field] = reader.elements(final_list)?;
            }
            // Distinct elements let the two endpoints identify each token.
            let tokens = |stacks: &[Vec<Declaration>; 3]| {
                let mut set = FxHashSet::default();
                stacks
                    .iter()
                    .flatten()
                    .all(|&x| set.insert(x))
                    .then_some(set)
            };
            let Some(start) = tokens(&pair.start) else {
                continue;
            };
            if tokens(&pair.goal) == Some(start) {
                return Ok(Some(pair));
            }
        }
        Ok(None)
    }
}

impl Endpoints {
    pub(crate) fn too_far(&self) -> bool {
        Self::excluded(&self.start, &self.goal, self.steps)
    }

    // Ignore guards and allow every top transfer. Breadth-first discovery
    // gives each state its greatest remaining budget. A stutter or a later
    // revisit can only decrease it. Keep only states needing expansion.
    pub(crate) fn search(&self, control: &CheckControl) -> Result<TransferSearch, Refused> {
        use TransferSearch::{Cut, Open, Plan};
        if self.start == self.goal
            || self.too_far()
            || self.start.iter().map(Vec::len).sum::<usize>() > 64
        {
            return Ok(Open);
        }
        // Every abstract transfer is reversible. Try the other endpoint
        // once if the forward search branches widely.
        'direction: for (start, goal, limit) in [
            (&self.start, &self.goal, MAX_CUT_STATES / 3),
            (&self.goal, &self.start, MAX_CUT_STATES),
        ] {
            let mut cut = TransferCut::default();
            cut.insert(start.clone(), self.steps);
            let mut parents = Vec::new();
            let mut queue = std::collections::VecDeque::from([(start.clone(), self.steps, None)]);
            while let Some((state, remaining, parent)) = queue.pop_front() {
                control.poll().map_err(Refused::Stopped)?;
                let here = parents.len();
                parents.push((parent, state.each_ref().map(Vec::len)));
                let Some(left) = remaining.checked_sub(1) else {
                    continue;
                };
                for (from, stack) in state.iter().enumerate() {
                    let Some((&item, rest)) = stack.split_first() else {
                        continue;
                    };
                    for to in [(from + 1) % 3, (from + 2) % 3] {
                        let mut next = std::array::from_fn(|i| {
                            if i == from {
                                rest.to_vec()
                            } else {
                                state[i].clone()
                            }
                        });
                        next[to].insert(0, item);
                        if &next == goal {
                            // A shorter path may require stutters that
                            // the concrete guards do not allow.
                            if left != 0 || here == 0 {
                                return Ok(Open);
                            }
                            let mut heights = Vec::new();
                            let mut at = here;
                            while let (Some(previous), lengths) = parents[at] {
                                control.poll().map_err(Refused::Stopped)?;
                                heights.push(lengths);
                                at = previous;
                            }
                            if start == &self.start {
                                heights.reverse();
                            }
                            return Ok(Plan(heights));
                        }
                        if cut.contains_key(&next) || Self::excluded(&next, goal, left) {
                            continue;
                        }
                        if cut.len() == limit {
                            continue 'direction;
                        }
                        cut.insert(next.clone(), left);
                        queue.push_back((next, left, Some(here)));
                    }
                }
            }
            return Ok(Cut(cut));
        }
        Ok(Open)
    }

    // Only a common bottom suffix can stay put. Every other element
    // needs two moves unless it goes directly from source to destination.
    // Order the stacks by their last first removal of a required element
    // (zero if none). A direct transfer i -> j must come after all those
    // removals from j: nothing below that element can ever move again.
    // Thus i ranks strictly later than j. Within a pair, directly moved
    // elements pop top-first and finish in reverse order.
    fn excluded(start: &Stacks, goal: &Stacks, steps: usize) -> bool {
        let mut required = 0;
        let mut capacity = [[0usize; 3]; 3];
        for (i, source) in start.iter().enumerate() {
            let fixed = source
                .iter()
                .rev()
                .zip(goal[i].iter().rev())
                .take_while(|(x, y)| x == y)
                .count();
            required += source.len() - fixed;
            for (j, dest) in goal.iter().enumerate() {
                if i == j {
                    continue;
                }
                let mut tails = Vec::new();
                for element in source {
                    if let Some(pos) = dest.iter().rev().position(|x| x == element) {
                        let at = tails.partition_point(|&p| p < pos);
                        if at == tails.len() {
                            tails.push(pos);
                        } else {
                            tails[at] = pos;
                        }
                    }
                }
                capacity[i][j] = tails.len();
            }
        }
        // Try each earliest stack. The remaining pair can transfer
        // directly in at most one direction.
        (0..3).all(|a| {
            let b = (a + 1) % 3;
            let c = (a + 2) % 3;
            let direct = capacity[b][a] + capacity[c][a] + capacity[b][c].max(capacity[c][b]);
            2 * required > steps + direct
        })
    }
}
