//! The case split of memberships of concatenations. For `t1 ... tk` in
//! the language of a deterministic automaton `A` (the complement's when
//! the membership is negated), a case is a state sequence `q0 ... qk`, `q0`
//! the start and `qk` accepting, with each literal piece moving `q(i-1)` to
//! `qi`; each variable piece then lies in the segment of `A` from `q(i-1)`
//! to `qi`, and a variable gets the intersection of all its segments with
//! its own memberships. The membership holds exactly when some case does,
//! so the split is exact: `Sat` from the first case with a candidate, re-
//! checked on the original script by the caller; `Unsat` only when every
//! case is refuted; a bound, or a case left undecided, is `Incomplete`.

use std::rc::Rc;

use super::{
    case_candidate, lasso, IntegerPolicy, LengthBudgets, LengthIncomplete, LengthVerdict, Piece,
    Script, Split, UnsatBasis,
};
use crate::check_control::CheckControl;
use crate::engine::nfa::boolean::{complement, determinize, emptiness, intersection};
use crate::engine::nfa::segment::{
    bisimulation_quotient, reachable_from, reaching_acceptance, segment, word_successors,
};
use crate::engine::nfa::NfaError;
use crate::engine::strings::Builder;
use crate::exact::ExactInteger;
use crate::regular_language::{CodePoint, Nfa, NfaStateId};

/// A membership's place in the search: the next of its sequences to
/// choose, and every variable's automaton under the choices above it.
struct Frame {
    next: usize,
    automata: Vec<Nfa>,
}

/// One membership of a concatenation: its pieces, its deterministic
/// automaton, and the states from which acceptance is reachable.
struct Concat<'a> {
    pieces: &'a [Piece],
    automaton: Nfa,
    live: Vec<bool>,
}

fn automaton_error(e: NfaError) -> LengthVerdict {
    LengthVerdict::Incomplete(LengthIncomplete::Automaton(e))
}

fn case_bound(cases: u64) -> LengthVerdict {
    LengthVerdict::Incomplete(LengthIncomplete::CaseBound { cases })
}

impl Concat<'_> {
    /// Every state sequence of the membership, in order, each the states
    /// after the pieces with the start first; at most `bound` of them.
    fn sequences(
        &self,
        bound: u64,
        control: &CheckControl,
    ) -> Result<Vec<Vec<NfaStateId>>, LengthVerdict> {
        let contents = self.automaton.contents();
        let mut out = Vec::new();
        let mut stack: Vec<Vec<NfaStateId>> = (0..contents.state_count())
            .map(NfaStateId::from_index)
            .filter(|&s| contents.is_start(s) && self.live[s.as_usize()])
            .map(|s| vec![s])
            .collect();
        while let Some(prefix) = stack.pop() {
            control
                .poll()
                .map_err(|r| automaton_error(NfaError::Stopped(r)))?;
            let at = *prefix.last().expect("a sequence starts at a state");
            let Some(piece) = self.pieces.get(prefix.len() - 1) else {
                if contents.is_accepting(at) {
                    if out.len() as u64 >= bound {
                        return Err(case_bound(bound));
                    }
                    out.push(prefix);
                }
                continue;
            };
            let next: Vec<NfaStateId> = match piece {
                // A literal moves the state; a sequence it cannot move is
                // pruned here, before any later piece is tried.
                Piece::Word(word) => {
                    word_successors(&self.automaton, at, word, control).map_err(automaton_error)?
                }
                Piece::Var(_) => {
                    let reached =
                        reachable_from(&self.automaton, at, control).map_err(automaton_error)?;
                    (0..contents.state_count())
                        .map(NfaStateId::from_index)
                        .filter(|s| reached[s.as_usize()])
                        .collect()
                }
            };
            for state in next.into_iter().rev() {
                if self.live[state.as_usize()] {
                    let mut longer = prefix.clone();
                    longer.push(state);
                    stack.push(longer);
                }
            }
        }
        Ok(out)
    }
}

/// The automaton of one membership of a concatenation: the language
/// determinized, or complemented (determinized, then acceptance
/// exchanged) when negated, then merged by bisimulation so equivalent
/// states do not multiply the cases; all under the automaton budget.
fn concat_automaton(
    language: &crate::engine::strings::RegExpr,
    positive: bool,
    budgets: &LengthBudgets,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let built = Builder::new(budgets.automaton).build(language, control)?;
    let deterministic = if positive {
        determinize(built.nfa(), &budgets.automaton, control)?
    } else {
        complement(built.nfa(), &budgets.automaton, control)?
    };
    bisimulation_quotient(deterministic.nfa(), &budgets.automaton, control)
}

/// The candidate of the first satisfiable case, or the verdict of the
/// split: `Unsat` when every case is refuted, `Incomplete` when a bound
/// was reached or a case was left undecided. `cases` counts the sequences
/// chosen, partial cases included, against the case bound.
pub(super) fn candidate(
    script: &Script,
    parts: &Split<'_>,
    budgets: &LengthBudgets,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<(Vec<Vec<CodePoint>>, Vec<ExactInteger>), LengthVerdict> {
    let mut own = Vec::new();
    for memberships in &parts.memberships {
        own.push(
            lasso::variable_automaton(memberships, &budgets.automaton, control)
                .map_err(automaton_error)?,
        );
    }
    let mut concats = Vec::new();
    for &(pieces, language, positive) in &parts.concats {
        let automaton =
            concat_automaton(language, positive, budgets, control).map_err(automaton_error)?;
        let live = reaching_acceptance(&automaton, control).map_err(automaton_error)?;
        concats.push(Concat {
            pieces,
            automaton,
            live,
        });
    }
    let mut sequences = Vec::new();
    for concat in &concats {
        sequences.push(concat.sequences(budgets.cases, control)?);
    }
    // One sequence per membership, chosen membership by membership; each
    // choice narrows its variables to their segments, and a choice that
    // empties a variable refutes every case below it.
    let mut stack = vec![Frame {
        next: 0,
        automata: own,
    }];
    let mut cases = 0u64;
    let mut undecided: Option<LengthIncomplete> = None;
    while !stack.is_empty() {
        let m = stack.len() - 1;
        if m == concats.len() {
            let automata = stack.pop().expect("a frame").automata;
            let mut automaton = |var: usize| Ok(automata[var].clone());
            match case_candidate(
                script,
                &parts.integer,
                &mut automaton,
                budgets,
                policy,
                control,
            ) {
                Ok(found) => return Ok(found),
                Err(LengthVerdict::Unsat(_)) => {}
                Err(LengthVerdict::Incomplete(reason)) => {
                    undecided.get_or_insert(reason);
                }
                Err(other) => return Err(other),
            }
            continue;
        }
        let frame = stack.last_mut().expect("a frame");
        let Some(states) = sequences[m].get(frame.next) else {
            stack.pop();
            continue;
        };
        frame.next += 1;
        if cases >= budgets.cases {
            return Err(case_bound(budgets.cases));
        }
        cases += 1;
        let concat = &concats[m];
        let mut automata = frame.automata.clone();
        let mut refuted = false;
        for (i, piece) in concat.pieces.iter().enumerate() {
            let Piece::Var(var) = piece else {
                continue;
            };
            let var = *var as usize;
            let found = segment(
                &concat.automaton,
                states[i],
                states[i + 1],
                &budgets.automaton,
                control,
            )
            .and_then(|found| intersection(&automata[var], &found, &budgets.automaton, control))
            .map_err(automaton_error)?;
            automata[var] = found.nfa().clone();
            if emptiness(&automata[var], &budgets.automaton, control)
                .map_err(automaton_error)?
                .is_none()
            {
                refuted = true;
                break;
            }
        }
        if !refuted {
            stack.push(Frame { next: 0, automata });
        }
    }
    match undecided {
        Some(reason) => Err(LengthVerdict::Incomplete(reason)),
        None => Err(LengthVerdict::Unsat(UnsatBasis::CaseSplit { cases })),
    }
}
