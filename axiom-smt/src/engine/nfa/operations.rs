//! Budgeted regular-language operations on frozen NFAs: word membership and
//! the constructions union, concatenation, star, plus, option, power, and
//! bounded loop. Checked size arithmetic and reservations precede every
//! expansion; the caller's check control is polled at the loops; a refusal
//! builds nothing, leaves the operands untouched, and never yields a partial
//! automaton.

#![allow(
    dead_code,
    reason = "Production callers for the operations land with the strings theory; the oracle, law, and budget tests exercise them now."
)]

use crate::check_control::CheckControl;
use crate::regular_language::{CodePoint, Nfa, NfaContents, NfaSource, NfaStateId};

use super::provenance::{freeze_provenanced, NfaProvenance, OperationCounts, Provenanced};
use super::{NfaBound, NfaBudget, NfaBuilder, NfaError, NfaOperation};

/// The frozen facts of one operand the constructions copy: its state count,
/// its start and accepting states, and its edge counts.
pub(crate) struct Facts<'a> {
    pub(crate) contents: &'a NfaContents,
    pub(crate) states: u32,
    pub(crate) starts: Vec<NfaStateId>,
    pub(crate) accepting: Vec<NfaStateId>,
    pub(crate) epsilon: u32,
    pub(crate) labelled: u32,
}

/// Scans the frozen contents for the facts a construction sizes from.
pub(crate) fn facts<'a>(contents: &'a NfaContents) -> Facts<'a> {
    let states = contents.state_count();
    let mut starts = Vec::new();
    let mut accepting = Vec::new();
    let mut epsilon = 0u32;
    let mut labelled = 0u32;
    for state in 0..states {
        let state = NfaStateId::from_index(state);
        if contents.is_start(state) {
            starts.push(state);
        }
        if contents.is_accepting(state) {
            accepting.push(state);
        }
        epsilon += contents.epsilon(state).len() as u32;
        labelled += contents.labelled(state).len() as u32;
    }
    Facts {
        contents,
        states,
        starts,
        accepting,
        epsilon,
        labelled,
    }
}

/// A checked total that overflows, or that exceeds the caller's bound, is an
/// exact incompleteness naming the operation and the bound.
pub(crate) fn checked_total(
    operation: NfaOperation,
    bound: NfaBound,
    total: Option<u64>,
    limit: u64,
) -> Result<u64, NfaError> {
    match total {
        Some(total) if total <= limit => Ok(total),
        _ => Err(NfaError::Incomplete { operation, bound }),
    }
}

fn sum(terms: &[u64]) -> Option<u64> {
    terms
        .iter()
        .try_fold(0u64, |acc, term| acc.checked_add(*term))
}

fn product(terms: &[u64]) -> Option<u64> {
    terms
        .iter()
        .try_fold(1u64, |acc, term| acc.checked_mul(*term))
}

/// Copies one operand's states and edges into the builder under a fresh name;
/// the map sends each old state to its copy.
pub(crate) fn copy_operand(
    builder: &mut NfaBuilder,
    facts: &Facts,
    control: &CheckControl,
) -> Result<Vec<NfaStateId>, NfaError> {
    let mut map = Vec::with_capacity(facts.states as usize);
    for _ in 0..facts.states {
        control.poll().map_err(NfaError::Stopped)?;
        map.push(builder.add_state()?);
    }
    for old in 0..facts.states {
        let old = NfaStateId::from_index(old);
        for &to in facts.contents.epsilon(old) {
            builder.add_epsilon(map[old.as_usize()], map[to.as_usize()])?;
        }
        for &(label, to) in facts.contents.labelled(old) {
            builder.add_labelled(
                map[old.as_usize()],
                label.lo().as_u32(),
                label.hi().as_u32(),
                map[to.as_usize()],
            )?;
        }
    }
    Ok(map)
}

/// Decides whether one word is in the frozen language. The reachable set
/// after each symbol is epsilon-closed by a worklist with a visited set,
/// never by recursion; work is counted per visited (state, position) and
/// checked against the budget.
pub(crate) fn membership(
    nfa: &Nfa,
    word: &[CodePoint],
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let contents = nfa.contents();
    let mut work = 0u64;
    let mut current = Vec::new();
    for state in 0..contents.state_count() {
        let state = NfaStateId::from_index(state);
        if contents.is_start(state) {
            current.push(state);
        }
    }
    current = epsilon_closure(contents, &current, control, &mut work, budget)?;
    for &symbol in word {
        control.poll().map_err(NfaError::Stopped)?;
        let mut next = Vec::new();
        for &state in &current {
            for &(label, to) in contents.labelled(state) {
                if label.contains(symbol) {
                    next.push(to);
                }
            }
        }
        current = epsilon_closure(contents, &next, control, &mut work, budget)?;
    }
    Ok(current.iter().any(|state| contents.is_accepting(*state)))
}

/// The epsilon closure of one seed set at one position, counted as work per
/// visited state.
fn epsilon_closure(
    contents: &NfaContents,
    seeds: &[NfaStateId],
    control: &CheckControl,
    work: &mut u64,
    budget: &NfaBudget,
) -> Result<Vec<NfaStateId>, NfaError> {
    let state_count = contents.state_count() as usize;
    let mut visited = vec![false; state_count];
    let mut out = Vec::new();
    let mut stack = Vec::new();
    for &seed in seeds {
        if !visited[seed.as_usize()] {
            visited[seed.as_usize()] = true;
            stack.push(seed);
        }
    }
    while let Some(state) = stack.pop() {
        control.poll().map_err(NfaError::Stopped)?;
        *work += 1;
        if *work > budget.work {
            return Err(NfaError::Incomplete {
                operation: NfaOperation::Membership,
                bound: NfaBound::Work,
            });
        }
        out.push(state);
        for &next in contents.epsilon(state) {
            if !visited[next.as_usize()] {
                visited[next.as_usize()] = true;
                stack.push(next);
            }
        }
    }
    Ok(out)
}

/// Union of two languages: `1 + |A| + |B|` states; `eps(A) + eps(B) +
/// |start(A)| + |start(B)|` epsilon edges.
pub(crate) fn union(
    a: &Nfa,
    b: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Union;
    let fa = facts(a.contents());
    let fb = facts(b.contents());
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[1, fa.states as u64, fb.states as u64]),
        budget.states as u64,
    )?;
    let epsilon = sum(&[
        fa.epsilon as u64,
        fb.epsilon as u64,
        fa.starts.len() as u64,
        fb.starts.len() as u64,
    ]);
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, fa.labelled as u64, fb.labelled as u64])),
        budget.edges as u64,
    )?;
    let work = states + edges + 1 + fa.accepting.len() as u64 + fb.accepting.len() as u64;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let start = builder.add_state()?;
    builder.set_start(start)?;
    let ma = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.add_epsilon(start, ma[old.as_usize()])?;
    }
    for &old in &fa.accepting {
        builder.set_accepting(ma[old.as_usize()])?;
    }
    let mb = copy_operand(&mut builder, &fb, control)?;
    for &old in &fb.starts {
        builder.add_epsilon(start, mb[old.as_usize()])?;
    }
    for &old in &fb.accepting {
        builder.set_accepting(mb[old.as_usize()])?;
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(
            OP,
            vec![a.structural().clone(), b.structural().clone()],
            OperationCounts::Plain,
        ),
    )
}

/// Concatenation of two languages: `|A| + |B|` states; `eps(A) + eps(B) +
/// |acc(A)| · |start(B)|` epsilon edges.
pub(crate) fn concat(
    a: &Nfa,
    b: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Concat;
    let fa = facts(a.contents());
    let fb = facts(b.contents());
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[fa.states as u64, fb.states as u64]),
        budget.states as u64,
    )?;
    let bridges = product(&[fa.accepting.len() as u64, fb.starts.len() as u64]);
    let epsilon = bridges.and_then(|b| sum(&[fa.epsilon as u64, fb.epsilon as u64, b]));
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, fa.labelled as u64, fb.labelled as u64])),
        budget.edges as u64,
    )?;
    let work = states + edges + fa.starts.len() as u64 + fb.accepting.len() as u64;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let ma = copy_operand(&mut builder, &fa, control)?;
    let mb = copy_operand(&mut builder, &fb, control)?;
    for &old in &fa.starts {
        builder.set_start(ma[old.as_usize()])?;
    }
    for &old in &fb.accepting {
        builder.set_accepting(mb[old.as_usize()])?;
    }
    for &from in &fa.accepting {
        for &to in &fb.starts {
            builder.add_epsilon(ma[from.as_usize()], mb[to.as_usize()])?;
        }
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(
            OP,
            vec![a.structural().clone(), b.structural().clone()],
            OperationCounts::Plain,
        ),
    )
}

/// Star (Kleene closure): `2 + |A|` states; `eps(A) + 2 · |start(A)| +
/// |acc(A)| + 1` epsilon edges — the skip edge, the enter edges, the
/// return edges, and the finish edges — through a fresh start and a fresh
/// accepting state; the operand's start is never reused as the loop target.
pub(crate) fn star(
    a: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Star;
    let fa = facts(a.contents());
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[2, fa.states as u64]),
        budget.states as u64,
    )?;
    let epsilon = sum(&[
        fa.epsilon as u64,
        product(&[2, fa.starts.len() as u64]).unwrap_or(u64::MAX),
        fa.accepting.len() as u64,
        1,
    ]);
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, fa.labelled as u64])),
        budget.edges as u64,
    )?;
    let work = states + edges + 2;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let start = builder.add_state()?;
    builder.set_start(start)?;
    let loop_target = builder.add_state()?;
    builder.set_accepting(loop_target)?;
    builder.add_epsilon(start, loop_target)?;
    let map = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.add_epsilon(start, map[old.as_usize()])?;
        builder.add_epsilon(loop_target, map[old.as_usize()])?;
    }
    for &old in &fa.accepting {
        builder.add_epsilon(map[old.as_usize()], loop_target)?;
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(OP, vec![a.structural().clone()], OperationCounts::Plain),
    )
}

/// Plus (one or more copies): `2 + |A|` states; `eps(A) + |start(A)| +
/// |acc(A)| · (1 + |start(A)|)` epsilon edges.
pub(crate) fn plus(
    a: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Plus;
    let fa = facts(a.contents());
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[2, fa.states as u64]),
        budget.states as u64,
    )?;
    let per_accepting = product(&[
        fa.accepting.len() as u64,
        sum(&[1, fa.starts.len() as u64]).unwrap_or(u64::MAX),
    ]);
    let epsilon = per_accepting.and_then(|b| sum(&[fa.epsilon as u64, fa.starts.len() as u64, b]));
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, fa.labelled as u64])),
        budget.edges as u64,
    )?;
    let work = states + edges + 2;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let start = builder.add_state()?;
    builder.set_start(start)?;
    let accept = builder.add_state()?;
    builder.set_accepting(accept)?;
    let map = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.add_epsilon(start, map[old.as_usize()])?;
    }
    for &old in &fa.accepting {
        builder.add_epsilon(map[old.as_usize()], accept)?;
        for &to in &fa.starts {
            builder.add_epsilon(map[old.as_usize()], map[to.as_usize()])?;
        }
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(OP, vec![a.structural().clone()], OperationCounts::Plain),
    )
}

/// Option (zero or one copy): `2 + |A|` states; `eps(A) + |start(A)| + 1 +
/// |acc(A)|` epsilon edges.
pub(crate) fn option(
    a: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Option;
    let fa = facts(a.contents());
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[2, fa.states as u64]),
        budget.states as u64,
    )?;
    let epsilon = sum(&[
        fa.epsilon as u64,
        fa.starts.len() as u64,
        1,
        fa.accepting.len() as u64,
    ]);
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, fa.labelled as u64])),
        budget.edges as u64,
    )?;
    let work = states + edges + 2;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let start = builder.add_state()?;
    builder.set_start(start)?;
    let accept = builder.add_state()?;
    builder.set_accepting(accept)?;
    let map = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.add_epsilon(start, map[old.as_usize()])?;
    }
    builder.add_epsilon(start, accept)?;
    for &old in &fa.accepting {
        builder.add_epsilon(map[old.as_usize()], accept)?;
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(OP, vec![a.structural().clone()], OperationCounts::Plain),
    )
}

/// Power (exactly `copies` copies): `copies · |A|` states, or the one-state
/// empty-word language for `copies = 0`; `copies · eps(A) + (copies − 1) ·
/// |acc(A)| · |start(A)|` epsilon edges, none for `copies = 0`. The size is
/// checked before any state is built.
pub(crate) fn power(
    a: &Nfa,
    copies: u32,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Power;
    let fa = facts(a.contents());
    if copies == 0 {
        let states = checked_total(OP, NfaBound::States, Some(1), budget.states as u64)?;
        let work = states + 1 + 1;
        checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
        let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
        let state = builder.add_state()?;
        builder.set_start(state)?;
        builder.set_accepting(state)?;
        return freeze_provenanced(
            builder,
            NfaProvenance::operation(
                OP,
                vec![a.structural().clone()],
                OperationCounts::Power(copies),
            ),
        );
    }
    let copies64 = copies as u64;
    let states = checked_total(
        OP,
        NfaBound::States,
        product(&[copies64, fa.states as u64]),
        budget.states as u64,
    )?;
    let bridges = product(&[
        copies64 - 1,
        fa.accepting.len() as u64,
        fa.starts.len() as u64,
    ]);
    let epsilon = bridges
        .and_then(|b| product(&[copies64, fa.epsilon as u64]).and_then(|e| e.checked_add(b)));
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| {
            sum(&[
                e,
                product(&[copies64, fa.labelled as u64]).unwrap_or(u64::MAX),
            ])
        }),
        budget.edges as u64,
    )?;
    let work = states + edges + fa.starts.len() as u64 + fa.accepting.len() as u64;
    checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let mut previous = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.set_start(previous[old.as_usize()])?;
    }
    for _ in 1..copies {
        control.poll().map_err(NfaError::Stopped)?;
        let current = copy_operand(&mut builder, &fa, control)?;
        for &from in &fa.accepting {
            for &to in &fa.starts {
                builder.add_epsilon(previous[from.as_usize()], current[to.as_usize()])?;
            }
        }
        previous = current;
    }
    for &old in &fa.accepting {
        builder.set_accepting(previous[old.as_usize()])?;
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(
            OP,
            vec![a.structural().clone()],
            OperationCounts::Power(copies),
        ),
    )
}

/// Bounded loop (`lo` to `hi` copies; the empty-word language for
/// `lo = hi = 0`; the empty language when `lo > hi`): one chain of `hi`
/// copies with a fresh start; `1 + hi · |A|` states; `hi · (eps(A) +
/// lab(A))` copy edges, `(hi − 1) · |acc(A)| · |start(A)|` bridge edges
/// from copy k's accepting states to copy k+1's start states, and
/// `|start(A)|` edges from the fresh start to the first copy; the
/// result's accepting states are the copies' accepting states for
/// k ∈ lo..=hi, plus the fresh start when `lo = 0`. The size is checked
/// before any state is built.
pub(crate) fn loop_(
    a: &Nfa,
    lo: u32,
    hi: u32,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    const OP: NfaOperation = NfaOperation::Loop;
    let fa = facts(a.contents());
    if lo > hi {
        let states = checked_total(OP, NfaBound::States, Some(1), budget.states as u64)?;
        let work = states + 1;
        checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
        let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
        let state = builder.add_state()?;
        builder.set_start(state)?;
        return freeze_provenanced(
            builder,
            NfaProvenance::operation(
                OP,
                vec![a.structural().clone()],
                OperationCounts::Loop { lo, hi },
            ),
        );
    }
    if hi == 0 {
        let states = checked_total(OP, NfaBound::States, Some(1), budget.states as u64)?;
        let work = states + 2;
        checked_total(OP, NfaBound::Work, Some(work), budget.work)?;
        let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
        let state = builder.add_state()?;
        builder.set_start(state)?;
        builder.set_accepting(state)?;
        return freeze_provenanced(
            builder,
            NfaProvenance::operation(
                OP,
                vec![a.structural().clone()],
                OperationCounts::Loop { lo, hi },
            ),
        );
    }
    let hi64 = hi as u64;
    let states = checked_total(
        OP,
        NfaBound::States,
        sum(&[1, product(&[hi64, fa.states as u64]).unwrap_or(u64::MAX)]),
        budget.states as u64,
    )?;
    let bridges = product(&[hi64 - 1, fa.accepting.len() as u64, fa.starts.len() as u64]);
    let zero = lo == 0;
    let epsilon = bridges.and_then(|b| {
        sum(&[
            product(&[hi64, fa.epsilon as u64]).unwrap_or(u64::MAX),
            b,
            fa.starts.len() as u64,
        ])
    });
    let edges = checked_total(
        OP,
        NfaBound::Edges,
        epsilon.and_then(|e| sum(&[e, product(&[hi64, fa.labelled as u64]).unwrap_or(u64::MAX)])),
        budget.edges as u64,
    )?;
    let accepting_flags = product(&[hi64 - lo as u64 + 1, fa.accepting.len() as u64]);
    let work = states + edges + 1 + zero as u64;
    checked_total(
        OP,
        NfaBound::Work,
        accepting_flags.and_then(|f| work.checked_add(f)),
        budget.work,
    )?;
    let mut builder = NfaBuilder::with_budget(*budget, NfaSource::Mathematical);
    builder.reserve(states as u32)?;
    let start = builder.add_state()?;
    builder.set_start(start)?;
    let first = copy_operand(&mut builder, &fa, control)?;
    for &old in &fa.starts {
        builder.add_epsilon(start, first[old.as_usize()])?;
    }
    if zero {
        builder.set_accepting(start)?;
    }
    if lo <= 1 {
        for &old in &fa.accepting {
            builder.set_accepting(first[old.as_usize()])?;
        }
    }
    let mut previous = first;
    for copy in 2..=hi {
        control.poll().map_err(NfaError::Stopped)?;
        let current = copy_operand(&mut builder, &fa, control)?;
        for &from in &fa.accepting {
            for &to in &fa.starts {
                builder.add_epsilon(previous[from.as_usize()], current[to.as_usize()])?;
            }
        }
        if copy >= lo {
            for &old in &fa.accepting {
                builder.set_accepting(current[old.as_usize()])?;
            }
        }
        previous = current;
    }
    freeze_provenanced(
        builder,
        NfaProvenance::operation(
            OP,
            vec![a.structural().clone()],
            OperationCounts::Loop { lo, hi },
        ),
    )
}
