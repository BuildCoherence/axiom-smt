//! Segments of a frozen automaton: the states a word moves a state to,
//! the states reachable from a state and those that reach acceptance, and
//! the segment from one state to another, the automaton restarted at the
//! first and accepting at the second only. A word is in the segment from
//! `q` to `q'` exactly when reading it from `q`, epsilon edges included,
//! can end at `q'`; a concatenation is accepted exactly when some sequence
//! of states from a start to an accepting state splits it into segments.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::regular_language::{CodePoint, Nfa, NfaContents, NfaSource, NfaStateId};

use super::{NfaBudget, NfaBuilder, NfaError};

/// The states reachable from `seeds` through epsilon edges, `seeds`
/// included, as a membership vector.
fn epsilon_closure(
    contents: &NfaContents,
    seeds: &[u32],
    control: &CheckControl,
) -> Result<Vec<bool>, NfaError> {
    let mut seen = vec![false; contents.state_count() as usize];
    let mut stack = Vec::new();
    for &s in seeds {
        if !seen[s as usize] {
            seen[s as usize] = true;
            stack.push(s);
        }
    }
    while let Some(s) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        for &to in contents.epsilon(NfaStateId::from_index(s)) {
            if !seen[to.as_usize()] {
                seen[to.as_usize()] = true;
                stack.push(to.index());
            }
        }
    }
    Ok(seen)
}

fn members(set: &[bool]) -> Vec<u32> {
    (0..set.len() as u32).filter(|&s| set[s as usize]).collect()
}

/// The states reading `word` from `from` can end at, epsilon edges
/// before, between and after the letters.
pub(crate) fn word_successors(
    nfa: &Nfa,
    from: NfaStateId,
    word: &[CodePoint],
    control: &CheckControl,
) -> Result<Vec<NfaStateId>, NfaError> {
    let contents = nfa.contents();
    let mut current = members(&epsilon_closure(contents, &[from.index()], control)?);
    for &letter in word {
        let mut next = Vec::new();
        for &s in &current {
            control.poll().map_err(NfaError::Stopped)?;
            for &(label, to) in contents.labelled(NfaStateId::from_index(s)) {
                if label.contains(letter) {
                    next.push(to.index());
                }
            }
        }
        current = members(&epsilon_closure(contents, &next, control)?);
    }
    Ok(current.into_iter().map(NfaStateId::from_index).collect())
}

/// Every edge reversed when `backward`: the adjacency the reachability
/// walks follow, labels dropped.
fn adjacency(contents: &NfaContents, backward: bool) -> Vec<Vec<u32>> {
    let mut out = vec![Vec::new(); contents.state_count() as usize];
    for from in 0..contents.state_count() {
        let id = NfaStateId::from_index(from);
        let targets = contents
            .epsilon(id)
            .iter()
            .copied()
            .chain(contents.labelled(id).iter().map(|&(_, to)| to));
        for to in targets {
            if backward {
                out[to.as_usize()].push(from);
            } else {
                out[from as usize].push(to.index());
            }
        }
    }
    out
}

/// The states some walk over `adjacency` from `seeds` reaches, `seeds`
/// included.
fn walk(
    adjacency: &[Vec<u32>],
    seeds: &[u32],
    control: &CheckControl,
) -> Result<Vec<bool>, NfaError> {
    let mut seen = vec![false; adjacency.len()];
    let mut stack = Vec::new();
    for &s in seeds {
        if !seen[s as usize] {
            seen[s as usize] = true;
            stack.push(s);
        }
    }
    while let Some(s) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        for &to in &adjacency[s as usize] {
            if !seen[to as usize] {
                seen[to as usize] = true;
                stack.push(to);
            }
        }
    }
    Ok(seen)
}

/// The states some word moves `from` to, `from` itself included.
pub(crate) fn reachable_from(
    nfa: &Nfa,
    from: NfaStateId,
    control: &CheckControl,
) -> Result<Vec<bool>, NfaError> {
    walk(&adjacency(nfa.contents(), false), &[from.index()], control)
}

/// The states from which some word reaches an accepting state.
pub(crate) fn reaching_acceptance(
    nfa: &Nfa,
    control: &CheckControl,
) -> Result<Vec<bool>, NfaError> {
    let contents = nfa.contents();
    let accepting: Vec<u32> = (0..contents.state_count())
        .filter(|&s| contents.is_accepting(NfaStateId::from_index(s)))
        .collect();
    walk(&adjacency(contents, true), &accepting, control)
}

/// The segment from `from` to `to`: the words reading which from `from`
/// can end at `to`. Only the states on some path from `from` to `to` are
/// copied; the copy starts at `from` alone and accepts at `to` alone, and
/// is the empty language when `to` is not reachable from `from`.
pub(crate) fn segment(
    nfa: &Nfa,
    from: NfaStateId,
    to: NfaStateId,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let contents = nfa.contents();
    let forward = walk(&adjacency(contents, false), &[from.index()], control)?;
    let backward = walk(&adjacency(contents, true), &[to.index()], control)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    let kept: Vec<u32> = (0..contents.state_count())
        .filter(|&s| forward[s as usize] && backward[s as usize])
        .collect();
    if kept.is_empty() {
        let dead = builder.add_state()?;
        builder.set_start(dead)?;
        return builder.freeze();
    }
    let mut renamed: Vec<Option<NfaStateId>> = vec![None; contents.state_count() as usize];
    for &s in &kept {
        renamed[s as usize] = Some(builder.add_state()?);
    }
    for &s in &kept {
        control.poll().map_err(NfaError::Stopped)?;
        let id = NfaStateId::from_index(s);
        let state = renamed[s as usize].expect("a kept state");
        if s == from.index() {
            builder.set_start(state)?;
        }
        if s == to.index() {
            builder.set_accepting(state)?;
        }
        for &target in contents.epsilon(id) {
            if let Some(t) = renamed[target.as_usize()] {
                builder.add_epsilon(state, t)?;
            }
        }
        for &(label, target) in contents.labelled(id) {
            if let Some(t) = renamed[target.as_usize()] {
                builder.add_labelled(state, label.lo().as_u32(), label.hi().as_u32(), t)?;
            }
        }
    }
    builder.freeze()
}

/// A state's labelled edges as (lowest, highest, block of target) and its
/// epsilon targets' blocks.
type Signature = (Vec<(u32, u32, u32)>, Vec<u32>);

/// The labelled edges of `state` as (lowest, highest, block of target),
/// and its epsilon targets' blocks, each sorted and without repeats.
fn signature(contents: &NfaContents, state: u32, block: &[u32]) -> Signature {
    let id = NfaStateId::from_index(state);
    let mut labelled: Vec<(u32, u32, u32)> = contents
        .labelled(id)
        .iter()
        .map(|&(label, to)| {
            (
                label.lo().as_u32(),
                label.hi().as_u32(),
                block[to.as_usize()],
            )
        })
        .collect();
    labelled.sort_unstable();
    labelled.dedup();
    let mut epsilon: Vec<u32> = contents
        .epsilon(id)
        .iter()
        .map(|to| block[to.as_usize()])
        .collect();
    epsilon.sort_unstable();
    epsilon.dedup();
    (labelled, epsilon)
}

/// The quotient by the coarsest forward bisimulation: states are first
/// split by acceptance, then a block is split until its states have the
/// same edges, label for label, into the same blocks. Bisimilar states
/// accept the same words, so the quotient, one state per block with a
/// member's edges, accepts the same language; on a deterministic
/// automaton whose equivalent states share their labels it is the
/// minimal one.
pub(crate) fn bisimulation_quotient(
    nfa: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let contents = nfa.contents();
    let n = contents.state_count();
    let mut block: Vec<u32> = (0..n)
        .map(|s| u32::from(contents.is_accepting(NfaStateId::from_index(s))))
        .collect();
    let mut blocks = 0;
    loop {
        control.poll().map_err(NfaError::Stopped)?;
        let mut ids: HashMap<(u32, Signature), u32> = HashMap::new();
        let mut next = vec![0u32; n as usize];
        for s in 0..n {
            let found = signature(contents, s, &block);
            let fresh = ids.len() as u32;
            next[s as usize] = *ids.entry((block[s as usize], found)).or_insert(fresh);
        }
        // A round only splits blocks, so an unchanged count is a fixed point.
        let stable = ids.len() == blocks;
        blocks = ids.len();
        block = next;
        if stable {
            break;
        }
    }
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    let states: Vec<NfaStateId> = (0..blocks)
        .map(|_| builder.add_state())
        .collect::<Result<_, _>>()?;
    let mut built = vec![false; blocks];
    for s in 0..n {
        let b = block[s as usize] as usize;
        let id = NfaStateId::from_index(s);
        if contents.is_start(id) {
            builder.set_start(states[b])?;
        }
        if built[b] {
            continue;
        }
        built[b] = true;
        control.poll().map_err(NfaError::Stopped)?;
        if contents.is_accepting(id) {
            builder.set_accepting(states[b])?;
        }
        let (labelled, epsilon) = signature(contents, s, &block);
        for (lo, hi, to) in labelled {
            builder.add_labelled(states[b], lo, hi, states[to as usize])?;
        }
        for to in epsilon {
            builder.add_epsilon(states[b], states[to as usize])?;
        }
    }
    builder.freeze()
}
