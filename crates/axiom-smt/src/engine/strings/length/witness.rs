//! A word of a given length accepted by an automaton: a breadth-first
//! search by length over the states, each state reached at a length
//! recorded with the state and letter it was reached from, so the word
//! is spelled back from an accepting state at the last length.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;

use super::LengthBudgets;
use crate::check_control::CheckControl;
use crate::engine::nfa::NfaError;
use crate::exact::ExactInteger;
use crate::regular_language::{CodePoint, Interval, Nfa, NfaStateId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WitnessError {
    /// The length, or the length times the states, exceeds the bounds.
    Bound,
    Automaton(NfaError),
}

/// How a state was first reached at a length: from a state at the same
/// length by an epsilon edge, or from a state one shorter by a letter.
#[derive(Clone, Copy)]
enum Reached {
    Start,
    Epsilon(u32),
    Letter(u32, CodePoint),
}

/// What a word construction asks of one position: exactly this letter,
/// or this letter where the automaton allows it and its least allowed
/// letter otherwise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Letter {
    Fixed(CodePoint),
    Prefer(CodePoint),
}

/// A word of exactly `length` letters the automaton accepts, or `None`
/// when it accepts none of that length.
pub(super) fn word_of_length(
    nfa: &Nfa,
    length: &ExactInteger,
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, WitnessError> {
    let length = match length.as_small().and_then(|l| u64::try_from(l).ok()) {
        Some(l) if l <= budgets.witness_length => l,
        _ => return Err(WitnessError::Bound),
    };
    word_by(
        nfa,
        length,
        &|_, label| Some((label.lo(), 0)),
        budgets,
        control,
    )
}

/// A word the automaton accepts with one letter per pattern position,
/// each as its [`Letter`] asks and the fewest positions away from their
/// preferred letters, or `None` when it accepts no such word.
pub(crate) fn word_of_pattern(
    nfa: &Nfa,
    pattern: &[Letter],
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, WitnessError> {
    let length = match u64::try_from(pattern.len()) {
        Ok(l) if l <= budgets.witness_length => l,
        _ => return Err(WitnessError::Bound),
    };
    let letter = |position: usize, label: Interval| match pattern[position] {
        Letter::Fixed(letter) => label.contains(letter).then_some((letter, 0)),
        Letter::Prefer(letter) if label.contains(letter) => Some((letter, 0)),
        Letter::Prefer(_) => Some((label.lo(), 1)),
    };
    word_by(nfa, length, &letter, budgets, control)
}

/// The search behind both entries: a word of `length` letters of least
/// cost, the letter read on an edge into position `p` and its cost
/// chosen by `letter(p, label)`, which is `None` when the edge cannot be
/// taken there. A state keeps its first way of being reached among those
/// of least cost, and the word ends in the least accepting state among
/// those of least cost.
fn word_by(
    nfa: &Nfa,
    length: u64,
    letter: &dyn Fn(usize, Interval) -> Option<(CodePoint, u64)>,
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, WitnessError> {
    let contents = nfa.contents();
    let states = u64::from(contents.state_count());
    if (length + 1).saturating_mul(states) > budgets.witness_work {
        return Err(WitnessError::Bound);
    }
    let mut layers: Vec<BTreeMap<u32, (u64, Reached)>> = Vec::new();
    let mut first: BTreeMap<u32, (u64, Reached)> = BTreeMap::new();
    for s in 0..contents.state_count() {
        if contents.is_start(NfaStateId::from_index(s)) {
            first.insert(s, (0, Reached::Start));
        }
    }
    // Keeps `way` for `state` when no way of lower or equal cost is kept.
    let relax =
        |layer: &mut BTreeMap<u32, (u64, Reached)>, state: u32, way: (u64, Reached)| match layer
            .entry(state)
        {
            Entry::Vacant(slot) => {
                slot.insert(way);
                true
            }
            Entry::Occupied(mut slot) if way.0 < slot.get().0 => {
                slot.insert(way);
                true
            }
            Entry::Occupied(_) => false,
        };
    for depth in 0..=length {
        control
            .poll()
            .map_err(|r| WitnessError::Automaton(NfaError::Stopped(r)))?;
        let mut layer = if depth == 0 {
            std::mem::take(&mut first)
        } else {
            let previous = &layers[depth as usize - 1];
            let mut next: BTreeMap<u32, (u64, Reached)> = BTreeMap::new();
            for (&s, &(cost, _)) in previous {
                for &(label, to) in contents.labelled(NfaStateId::from_index(s)) {
                    if let Some((read, extra)) = letter(depth as usize - 1, label) {
                        relax(
                            &mut next,
                            to.index(),
                            (cost + extra, Reached::Letter(s, read)),
                        );
                    }
                }
            }
            next
        };
        let mut stack: Vec<u32> = layer.keys().copied().collect();
        while let Some(s) = stack.pop() {
            let cost = layer[&s].0;
            for &to in contents.epsilon(NfaStateId::from_index(s)) {
                if relax(&mut layer, to.index(), (cost, Reached::Epsilon(s))) {
                    stack.push(to.index());
                }
            }
        }
        layers.push(layer);
    }
    let last = &layers[length as usize];
    let Some((_, end)) = last
        .iter()
        .filter(|(&s, _)| contents.is_accepting(NfaStateId::from_index(s)))
        .map(|(&s, &(cost, _))| (cost, s))
        .min()
    else {
        return Ok(None);
    };
    let mut word = Vec::with_capacity(length as usize);
    let (mut depth, mut state) = (length as usize, end);
    loop {
        match layers[depth][&state].1 {
            Reached::Start => break,
            Reached::Epsilon(from) => state = from,
            Reached::Letter(from, letter) => {
                word.push(letter);
                state = from;
                depth -= 1;
            }
        }
    }
    word.reverse();
    Ok(Some(word))
}
