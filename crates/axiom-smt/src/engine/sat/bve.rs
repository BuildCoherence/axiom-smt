use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::{LBool, Lit, Var};

pub(crate) const MAX_RESOLVENT_WIDTH: usize = 100;
const CLAUSE_GROWTH: usize = 0;
// `crate::engine::encode::bv_terminal::bve_check` rejects clause growth.
const _: () = assert!(CLAUSE_GROWTH == 0);

struct Effort {
    remaining: usize,
}

impl Effort {
    fn spend(&mut self, work: usize) -> bool {
        let Some(remaining) = self.remaining.checked_sub(work) else {
            return false;
        };
        self.remaining = remaining;
        true
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Elimination {
    pub(crate) pivot: Var,
    pub(crate) removed: Vec<usize>,
    pub(crate) added: Vec<(usize, [usize; 2])>,
    pub(crate) gate: Vec<usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct Plan {
    pub(crate) clauses: Vec<Vec<Lit>>,
    pub(crate) original_count: usize,
    pub(crate) live: Vec<bool>,
    pub(crate) steps: Vec<Elimination>,
}

fn exhausted(control: &CheckControl, kind: ResourceKind) -> StopReason {
    control
        .exhaust(kind)
        .expect_err("exhaustion stops the check")
}

fn reserve<T>(v: &mut Vec<T>, n: usize, control: &CheckControl) -> Result<(), StopReason> {
    control.poll()?;
    v.try_reserve(n)
        .map_err(|_| exhausted(control, ResourceKind::Memory))
}

fn tautological(clause: &[Lit]) -> bool {
    clause.windows(2).any(|pair| pair[0] == !pair[1])
}

/// Writes the resolvent of `a` and `b` on `pivot` into `result`; false when it is tautological.
fn resolvent(
    mut a: &[Lit],
    mut b: &[Lit],
    pivot: Var,
    result: &mut Vec<Lit>,
    control: &CheckControl,
) -> Result<bool, StopReason> {
    result.clear();
    reserve(result, a.len() + b.len(), control)?;
    // Live parents are sorted and contain at most one sign per variable.
    // The pivot occurs on both sides, so it cannot survive into either tail.
    while let (Some(&x), Some(&y)) = (a.first(), b.first()) {
        match x.var().cmp(&y.var()) {
            std::cmp::Ordering::Less => {
                result.push(x);
                a = &a[1..];
            }
            std::cmp::Ordering::Greater => {
                result.push(y);
                b = &b[1..];
            }
            std::cmp::Ordering::Equal => {
                if x == y {
                    result.push(x);
                } else if x.var() != pivot {
                    return Ok(false);
                }
                a = &a[1..];
                b = &b[1..];
            }
        }
    }
    result.extend_from_slice(a);
    result.extend_from_slice(b);
    Ok(true)
}

fn gate(
    clauses: &[Vec<Lit>],
    positive: &[usize],
    negative: &[usize],
    pivot: Var,
    unit: bool,
    control: &CheckControl,
    effort: &mut Effort,
) -> Result<Option<Vec<usize>>, StopReason> {
    let mut definition = Vec::new();
    if unit {
        for &id in positive.iter().chain(negative) {
            control.poll()?;
            if !effort.spend(1) {
                return Ok(None);
            }
            if clauses[id].len() == 1 {
                reserve(&mut definition, 1, control)?;
                definition.push(id);
                return Ok(Some(definition));
            }
        }
    } else if !effort.spend(positive.len() + negative.len()) {
        // Charge the skipped scan to preserve the elimination frontier.
        return Ok(None);
    }
    for (same, opposite, output) in [
        (positive, negative, pivot.pos()),
        (negative, positive, pivot.neg()),
    ] {
        for &long in same {
            control.poll()?;
            if !effort.spend(1) {
                return Ok(None);
            }
            if clauses[long].len() < 3 || clauses[long].len() > MAX_RESOLVENT_WIDTH {
                continue;
            }
            reserve(&mut definition, clauses[long].len(), control)?;
            definition.push(long);
            for &input in &clauses[long] {
                control.poll()?;
                if !effort.spend(1) {
                    return Ok(None);
                }
                if input == output {
                    continue;
                }
                let mut binary = None;
                for &id in opposite {
                    control.poll()?;
                    if !effort.spend(1) {
                        return Ok(None);
                    }
                    if clauses[id].len() == 2 {
                        if !effort.spend(2 * clauses[id].len()) {
                            return Ok(None);
                        }
                        // Every opposite occurrence already contains !output.
                        if clauses[id].contains(&!input) {
                            binary = Some(id);
                            break;
                        }
                    }
                }
                if let Some(binary) = binary {
                    definition.push(binary);
                } else {
                    definition.clear();
                    break;
                }
            }
            if !definition.is_empty() {
                definition.sort_unstable();
                definition.dedup();
                return Ok(Some(definition));
            }
        }
    }
    Ok(Some(Vec::new()))
}

fn priority(positive: usize, negative: usize, unit: bool) -> Option<usize> {
    if unit || positive == 0 || negative == 0 {
        (positive != 0 || negative != 0).then_some(0)
    } else {
        Some(positive.saturating_mul(negative))
    }
}

/// Plans solve-local elimination without changing variable identities or original clauses.
#[cfg(test)]
pub(crate) fn plan(
    variables: usize,
    originals: &[Vec<Lit>],
    frozen: &[Var],
    control: &CheckControl,
) -> Result<Plan, StopReason> {
    plan_owned(variables, originals.to_vec(), frozen, control)
}

/// [`plan`] over owned originals, which become the plan's first clauses, sorted and without
/// repeats.
pub(crate) fn plan_owned(
    variables: usize,
    originals: Vec<Vec<Lit>>,
    frozen: &[Var],
    control: &CheckControl,
) -> Result<Plan, StopReason> {
    control.poll()?;
    if variables > (u32::MAX as usize / 2) + 1 {
        return Err(exhausted(control, ResourceKind::IdentityCapacity));
    }
    let literal_slots = variables
        .checked_mul(2)
        .ok_or_else(|| exhausted(control, ResourceKind::IdentityCapacity))?;
    let mut pinned = Vec::new();
    reserve(&mut pinned, variables, control)?;
    pinned.resize(variables, false);
    for &variable in frozen {
        let Some(slot) = pinned.get_mut(variable.index()) else {
            return Err(exhausted(control, ResourceKind::IdentityCapacity));
        };
        *slot = true;
    }
    let mut result = Plan {
        clauses: Vec::new(),
        original_count: originals.len(),
        live: Vec::new(),
        steps: Vec::new(),
    };
    reserve(&mut result.clauses, originals.len(), control)?;
    reserve(&mut result.live, originals.len(), control)?;
    let mut occurrences = Vec::new();
    reserve(&mut occurrences, literal_slots, control)?;
    occurrences.resize_with(literal_slots, Vec::<usize>::new);
    let mut counts = Vec::new();
    reserve(&mut counts, literal_slots, control)?;
    counts.resize(literal_slots, 0usize);
    let mut units = Vec::new();
    reserve(&mut units, variables, control)?;
    units.resize(variables, false);
    for mut clause in originals {
        control.poll()?;
        if clause
            .iter()
            .any(|literal| literal.var().index() >= variables)
        {
            return Err(exhausted(control, ResourceKind::IdentityCapacity));
        }
        clause.sort_unstable();
        clause.dedup();
        let live = !tautological(&clause);
        if live {
            for literal in &clause {
                reserve(&mut occurrences[literal.index()], 1, control)?;
                occurrences[literal.index()].push(result.clauses.len());
                counts[literal.index()] += 1;
            }
        }
        if let [literal] = clause.as_slice() {
            units[literal.var().index()] = true;
        }
        result.clauses.push(clause);
        result.live.push(live);
    }
    // One maximum-width scan per input literal also bounds repeated pair checks.
    let mut effort = Effort {
        remaining: result
            .clauses
            .iter()
            .fold(0usize, |size, clause| size.saturating_add(clause.len()))
            .saturating_mul(MAX_RESOLVENT_WIDTH),
    };
    // Queue entries carry only a priority and a variable. Even if a cost
    // changes and later returns to the same value, either copy can serve:
    // clearing the pending cost consumes both, and we read live occurrences.
    let mut pending = Vec::new();
    reserve(&mut pending, variables, control)?;
    pending.resize(variables, None);
    let mut touched_at = Vec::new();
    reserve(&mut touched_at, variables, control)?;
    touched_at.resize(variables, 0usize);
    let mut queue = BinaryHeap::new();
    queue
        .try_reserve(variables)
        .map_err(|_| exhausted(control, ResourceKind::Memory))?;
    for variable in 0..variables {
        if !pinned[variable] {
            if let Some(cost) = priority(
                counts[2 * variable],
                counts[2 * variable + 1],
                units[variable],
            ) {
                pending[variable] = Some(cost);
                queue.push(Reverse((cost, variable)));
            }
        }
    }
    // Per-pivot scratch, emptied before each use.
    let mut gate_negative = Vec::new();
    let mut other_negative = Vec::new();
    let mut additions = FxHashMap::default();
    let mut scratch = Vec::new();
    let mut touched = Vec::new();
    let mut ordered = Vec::new();
    while let Some(Reverse((cost, variable))) = queue.pop() {
        control.poll()?;
        if pinned[variable] || pending[variable] != Some(cost) {
            continue;
        }
        pending[variable] = None;
        let pivot = Var(variable as u32);
        occurrences[pivot.pos().index()].retain(|&id| result.live[id]);
        occurrences[pivot.neg().index()].retain(|&id| result.live[id]);
        let positive = &occurrences[pivot.pos().index()];
        let negative = &occurrences[pivot.neg().index()];
        if priority(positive.len(), negative.len(), units[variable]).is_none() {
            continue;
        }
        let Some(definition) = gate(
            &result.clauses,
            positive,
            negative,
            pivot,
            units[variable],
            control,
            &mut effort,
        )?
        else {
            break;
        };
        gate_negative.clear();
        other_negative.clear();
        if !definition.is_empty() {
            reserve(&mut gate_negative, definition.len(), control)?;
            reserve(&mut other_negative, negative.len(), control)?;
            for &id in negative {
                if definition.binary_search(&id).is_ok() {
                    gate_negative.push(id);
                } else {
                    other_negative.push(id);
                }
            }
        }
        additions.clear();
        let allowance = positive.len() + negative.len() + CLAUSE_GROWTH;
        let mut affordable = true;
        'pairs: for &a in positive {
            control.poll()?;
            let partners = if definition.is_empty() {
                negative.as_slice()
            } else if definition.binary_search(&a).is_ok() {
                other_negative.as_slice()
            } else {
                gate_negative.as_slice()
            };
            for &b in partners {
                control.poll()?;
                if !effort.spend(
                    result.clauses[a]
                        .len()
                        .saturating_add(result.clauses[b].len())
                        .saturating_add(1),
                ) {
                    return Ok(result);
                }
                if result.clauses[a].len() > MAX_RESOLVENT_WIDTH + 1
                    || result.clauses[b].len() > MAX_RESOLVENT_WIDTH + 1
                {
                    affordable = false;
                    break 'pairs;
                }
                if !resolvent(
                    &result.clauses[a],
                    &result.clauses[b],
                    pivot,
                    &mut scratch,
                    control,
                )? {
                    continue;
                }
                if scratch.len() > MAX_RESOLVENT_WIDTH {
                    affordable = false;
                    break 'pairs;
                }
                if !additions.contains_key(scratch.as_slice()) {
                    let mut clause = Vec::new();
                    clause
                        .try_reserve_exact(scratch.len())
                        .map_err(|_| exhausted(control, ResourceKind::Memory))?;
                    clause.extend_from_slice(&scratch);
                    additions
                        .try_reserve(1)
                        .map_err(|_| exhausted(control, ResourceKind::Memory))?;
                    additions.insert(clause, [a, b]);
                }
                if additions.len() > allowance {
                    affordable = false;
                    break 'pairs;
                }
            }
        }
        if !affordable {
            continue;
        }
        let mut removed = Vec::new();
        reserve(&mut removed, positive.len() + negative.len(), control)?;
        removed.extend(positive.iter().chain(negative).copied());
        touched.clear();
        let stamp = result.steps.len() + 1;
        for &id in &removed {
            for literal in &result.clauses[id] {
                let neighbor = literal.var().index();
                if touched_at[neighbor] != stamp {
                    reserve(&mut touched, 1, control)?;
                    touched.push(neighbor);
                    touched_at[neighbor] = stamp;
                }
                counts[literal.index()] -= 1;
            }
            result.live[id] = false;
        }
        let mut added = Vec::new();
        reserve(&mut added, additions.len(), control)?;
        reserve(&mut result.clauses, additions.len(), control)?;
        reserve(&mut result.live, additions.len(), control)?;
        ordered.clear();
        reserve(&mut ordered, additions.len(), control)?;
        ordered.extend(additions.drain());
        ordered.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        for (clause, parents) in ordered.drain(..) {
            control.poll()?;
            let id = result.clauses.len();
            if let [literal] = clause.as_slice() {
                units[literal.var().index()] = true;
            }
            for literal in &clause {
                reserve(&mut occurrences[literal.index()], 1, control)?;
                occurrences[literal.index()].push(id);
                counts[literal.index()] += 1;
                let neighbor = literal.var().index();
                if touched_at[neighbor] != stamp {
                    reserve(&mut touched, 1, control)?;
                    touched.push(neighbor);
                    touched_at[neighbor] = stamp;
                }
            }
            result.clauses.push(clause);
            result.live.push(true);
            added.push((id, parents));
        }
        pinned[variable] = true;
        reserve(&mut result.steps, 1, control)?;
        result.steps.push(Elimination {
            pivot,
            removed,
            added,
            gate: definition,
        });
        for &neighbor in &touched {
            if pinned[neighbor] {
                continue;
            }
            let next = priority(
                counts[2 * neighbor],
                counts[2 * neighbor + 1],
                units[neighbor],
            );
            if pending[neighbor] == next {
                continue;
            }
            pending[neighbor] = next;
            if let Some(cost) = next {
                queue
                    .try_reserve(1)
                    .map_err(|_| exhausted(control, ResourceKind::Memory))?;
                queue.push(Reverse((cost, neighbor)));
            }
        }
    }
    control.poll()?;
    Ok(result)
}

impl Plan {
    pub(crate) fn live_clauses(&self) -> impl Iterator<Item = &[Lit]> {
        self.clauses
            .iter()
            .zip(&self.live)
            .filter_map(|(clause, &live)| live.then_some(clause.as_slice()))
    }

    pub(crate) fn reconstruct(
        &self,
        model: &mut [LBool],
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        for value in model.iter_mut() {
            if value.is_undef() {
                *value = LBool::False;
            }
        }
        for step in self.steps.iter().rev() {
            control.poll()?;
            let mut required = None;
            for &id in &step.removed {
                control.poll()?;
                let clause = &self.clauses[id];
                if clause
                    .iter()
                    .any(|&lit| lit.var() != step.pivot && value(model, lit) == Some(true))
                {
                    continue;
                }
                let Some(literal) = clause.iter().find(|lit| lit.var() == step.pivot) else {
                    return Ok(false);
                };
                let choice = !literal.is_negated();
                if required.is_some_and(|previous| previous != choice) {
                    return Ok(false);
                }
                required = Some(choice);
            }
            let Some(slot) = model.get_mut(step.pivot.index()) else {
                return Ok(false);
            };
            if let Some(required) = required {
                *slot = LBool::from_bool(required);
            }
        }
        self.original_satisfied(model, control)
    }

    pub(crate) fn original_satisfied(
        &self,
        model: &[LBool],
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        for clause in &self.clauses[..self.original_count] {
            control.poll()?;
            if !clause
                .iter()
                .any(|&literal| value(model, literal) == Some(true))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn value(model: &[LBool], literal: Lit) -> Option<bool> {
    match model.get(literal.var().index())? {
        LBool::True => Some(!literal.is_negated()),
        LBool::False => Some(literal.is_negated()),
        LBool::Undef => None,
    }
}

#[cfg(test)]
mod tests;
