//! A variable's membership automaton and its accepted lengths as lasso
//! pairs. The automaton is projected onto one letter, determinized, and
//! trimmed to the states that reach acceptance; its path from the start
//! is a tail and then a cycle, so the accepted lengths are the accepting
//! tail positions and, for each accepting cycle position, every length
//! that position repeats at.

use crate::check_control::CheckControl;
use crate::engine::nfa::boolean::{complement, determinize, intersection};
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::engine::strings::{Builder, RegExpr};
use crate::regular_language::{Nfa, NfaContents, NfaSource, NfaStateId, MAX_STRING_CODE_POINT};

/// Accepted lengths `offset + k * period` for every `k >= 0`; a period
/// of zero is the one length `offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LassoPair {
    pub(super) offset: u32,
    pub(super) period: u32,
}

/// The intersection of the variable's memberships, each asserted
/// language as built and each negated one complemented; every word when
/// the variable has none.
pub(super) fn variable_automaton(
    memberships: &[(RegExpr, bool)],
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let mut builder = Builder::new(*budget);
    let mut current: Option<Nfa> = None;
    for (language, positive) in memberships {
        let built = builder.build(language, control)?;
        let side = if *positive {
            built.into_nfa()
        } else {
            complement(built.nfa(), budget, control)?.into_nfa()
        };
        current = Some(match current {
            None => side,
            Some(acc) => intersection(&acc, &side, budget, control)?.into_nfa(),
        });
    }
    Ok(current.unwrap_or_else(|| Nfa::universal().into_nfa()))
}

/// The automaton with every letter renamed to one: the same states,
/// starts, acceptance, and edges, so the same accepted lengths.
fn one_letter(nfa: &Nfa, budget: &NfaBudget) -> Result<Nfa, NfaError> {
    let contents = nfa.contents();
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    let states: Vec<NfaStateId> = (0..contents.state_count())
        .map(|_| builder.add_state())
        .collect::<Result<_, _>>()?;
    for (index, &state) in states.iter().enumerate() {
        let original = NfaStateId::from_index(index as u32);
        if contents.is_start(original) {
            builder.set_start(state)?;
        }
        if contents.is_accepting(original) {
            builder.set_accepting(state)?;
        }
        for &to in contents.epsilon(original) {
            builder.add_epsilon(state, states[to.as_usize()])?;
        }
        for &(_, to) in contents.labelled(original) {
            builder.add_labelled(state, 0, MAX_STRING_CODE_POINT, states[to.as_usize()])?;
        }
    }
    builder.freeze()
}

/// The states from which an accepting state is reachable.
fn reaching_acceptance(
    contents: &NfaContents,
    control: &CheckControl,
) -> Result<Vec<bool>, NfaError> {
    let n = contents.state_count() as usize;
    let mut reverse: Vec<Vec<u32>> = vec![Vec::new(); n];
    for from in 0..n {
        let id = NfaStateId::from_index(from as u32);
        for &(_, to) in contents.labelled(id) {
            reverse[to.as_usize()].push(from as u32);
        }
        for &to in contents.epsilon(id) {
            reverse[to.as_usize()].push(from as u32);
        }
    }
    let mut live = vec![false; n];
    let mut stack: Vec<u32> = (0..n as u32)
        .filter(|&s| contents.is_accepting(NfaStateId::from_index(s)))
        .collect();
    for &s in &stack {
        live[s as usize] = true;
    }
    while let Some(s) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        for &p in &reverse[s as usize] {
            if !live[p as usize] {
                live[p as usize] = true;
                stack.push(p);
            }
        }
    }
    Ok(live)
}

/// The lasso pairs of the automaton's accepted lengths; empty exactly
/// when the automaton accepts no word.
pub(super) fn length_pairs(
    nfa: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Vec<LassoPair>, NfaError> {
    let unary = one_letter(nfa, budget)?;
    let dfa = determinize(&unary, budget, control)?;
    let contents = dfa.contents();
    let live = reaching_acceptance(contents, control)?;
    let n = contents.state_count() as usize;
    let Some(start) = (0..n as u32).find(|&s| contents.is_start(NfaStateId::from_index(s))) else {
        return Ok(Vec::new());
    };
    // The deterministic path: the position each state is first met at.
    let mut position: Vec<Option<u32>> = vec![None; n];
    let mut path: Vec<u32> = Vec::new();
    let mut state = start;
    let cycle_start = loop {
        control.poll().map_err(NfaError::Stopped)?;
        if !live[state as usize] {
            break None;
        }
        if let Some(at) = position[state as usize] {
            break Some(at);
        }
        position[state as usize] = Some(path.len() as u32);
        path.push(state);
        let edges = contents.labelled(NfaStateId::from_index(state));
        match edges.first() {
            Some(&(_, to)) => state = to.index(),
            None => break None,
        }
    };
    let accepting = |s: u32| contents.is_accepting(NfaStateId::from_index(s));
    let tail_end = cycle_start.unwrap_or(path.len() as u32);
    let period = path.len() as u32 - tail_end;
    let mut pairs = Vec::new();
    for (at, &s) in path.iter().enumerate() {
        if accepting(s) {
            let at = at as u32;
            pairs.push(LassoPair {
                offset: at,
                period: if at < tail_end { 0 } else { period },
            });
        }
    }
    Ok(pairs)
}
