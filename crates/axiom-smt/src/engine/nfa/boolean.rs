//! The boolean operations on frozen NFAs: emptiness with a shortest witness,
//! determinization over the coarsest alphabet partition on which every label
//! is constant, complement, intersection (product), and difference. Every
//! size and work unit is checked against the caller's budget before anything
//! is reserved or created, so a refusal names the operation and the bound
//! and builds nothing; the operands are left untouched, and the caller's
//! check control is polled in every loop.

#![allow(
    dead_code,
    reason = "Production callers for the operations land with the strings theory; the oracle, law, and budget tests exercise them now."
)]

use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::regular_language::{
    CodePoint, Nfa, NfaContents, NfaSource, NfaStateId, MAX_STRING_CODE_POINT,
};
use std::collections::VecDeque;
use std::rc::Rc;

use super::operations::{copy_operand, facts};
use super::provenance::{freeze_provenanced, NfaProvenance, OperationCounts, Provenanced};
use super::{NfaBound, NfaBudget, NfaBuilder, NfaError, NfaOperation};

/// The running sizes and work of one budgeted operation. The state and edge
/// bounds apply to each automaton the operation builds; the work bound
/// applies to the whole operation. Every check names the operation and the
/// bound; every unit a builder counts is counted here first, so a builder's
/// own checks can never fire ahead of these.
struct Checked {
    op: NfaOperation,
    budget: NfaBudget,
    work: u64,
    phase_states: u64,
    phase_edges: u64,
}

impl Checked {
    fn new(op: NfaOperation, budget: NfaBudget) -> Self {
        Self {
            op,
            budget,
            work: 0,
            phase_states: 0,
            phase_edges: 0,
        }
    }

    /// Starts a fresh automaton within the operation: the state and edge
    /// counts restart, the work total does not.
    fn begin_phase(&mut self) {
        self.phase_states = 0;
        self.phase_edges = 0;
    }

    /// Checks an exact further size against the remaining budget before
    /// anything is reserved.
    fn fits(&self, states: u64, edges: u64, work: u64) -> Result<(), NfaError> {
        if self.phase_states + states > self.budget.states as u64 {
            return Err(self.incomplete(NfaBound::States));
        }
        if self.phase_edges + edges > self.budget.edges as u64 {
            return Err(self.incomplete(NfaBound::Edges));
        }
        if self.work + work > self.budget.work {
            return Err(self.incomplete(NfaBound::Work));
        }
        Ok(())
    }

    fn add_state(&mut self) -> Result<(), NfaError> {
        self.fits(1, 0, 1)?;
        self.phase_states += 1;
        self.work += 1;
        Ok(())
    }

    fn add_edge(&mut self) -> Result<(), NfaError> {
        self.fits(0, 1, 1)?;
        self.phase_edges += 1;
        self.work += 1;
        Ok(())
    }

    fn add_flag(&mut self) -> Result<(), NfaError> {
        self.fits(0, 0, 1)?;
        self.work += 1;
        Ok(())
    }

    fn add_work(&mut self, units: u64) -> Result<(), NfaError> {
        self.fits(0, 0, units)?;
        self.work += units;
        Ok(())
    }

    fn incomplete(&self, bound: NfaBound) -> NfaError {
        NfaError::Incomplete {
            operation: self.op,
            bound,
        }
    }
}

/// The coarsest partition of the alphabet into closed ranges on which every
/// given interval is constant: the class boundaries are the sorted,
/// de-duplicated split points 0, one past the top code point, and each
/// interval's lo and hi+1, because an interval's membership can change only
/// between lo-1 and lo and between hi and hi+1.
pub(crate) fn alphabet_partition(intervals: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut points = vec![0, MAX_STRING_CODE_POINT + 1];
    for &(lo, hi) in intervals {
        points.push(lo);
        points.push(hi + 1);
    }
    points.sort_unstable();
    points.dedup();
    let mut classes = Vec::new();
    for window in points.windows(2) {
        classes.push((window[0], window[1] - 1));
    }
    classes
}

#[derive(Debug, Eq, Hash, PartialEq)]
enum Subset {
    Sparse(Box<[u32]>),
    Dense(Box<[u64]>),
}

impl Subset {
    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        let (sparse, dense): (&[u32], &[u64]) = match self {
            Self::Sparse(states) => (states, &[]),
            Self::Dense(words) => (&[], words),
        };
        sparse
            .iter()
            .copied()
            .chain(dense.iter().enumerate().flat_map(|(index, &word)| {
                let mut bits = word;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let bit = bits.trailing_zeros();
                    bits &= bits - 1;
                    Some((index * u64::BITS as usize + bit as usize) as u32)
                })
            }))
    }
}

struct ClosureScratch {
    visited: Vec<u64>,
    touched_words: Vec<usize>,
    stack: Vec<u32>,
    out: Vec<u32>,
}

impl ClosureScratch {
    fn new(states: u32) -> Self {
        Self {
            visited: vec![0; (states as usize).div_ceil(u64::BITS as usize)],
            touched_words: Vec::new(),
            stack: Vec::new(),
            out: Vec::new(),
        }
    }

    fn insert(&mut self, state: u32) {
        let word = state as usize / u64::BITS as usize;
        let bit = 1u64 << (state % u64::BITS);
        if self.visited[word] & bit == 0 {
            if self.visited[word] == 0 {
                self.touched_words.push(word);
            }
            self.visited[word] |= bit;
            self.stack.push(state);
        }
    }

    fn close(
        &mut self,
        contents: &NfaContents,
        seeds: &[u32],
        checked: &mut Checked,
        control: &CheckControl,
    ) -> Result<(), NfaError> {
        while let Some(word) = self.touched_words.pop() {
            self.visited[word] = 0;
            control.poll().map_err(NfaError::Stopped)?;
        }
        self.stack.clear();
        self.out.clear();
        for &seed in seeds {
            self.insert(seed);
        }
        while let Some(state) = self.stack.pop() {
            control.poll().map_err(NfaError::Stopped)?;
            checked.add_work(1)?;
            self.out.push(state);
            for &next in contents.epsilon(NfaStateId::from_index(state)) {
                self.insert(next.index());
            }
        }
        Ok(())
    }

    fn subset(&self) -> Subset {
        // Equal sets in one operand choose the same representation.
        if self
            .visited
            .len()
            .saturating_mul(std::mem::size_of::<u64>())
            < self.out.len().saturating_mul(std::mem::size_of::<u32>())
        {
            Subset::Dense(self.visited.clone().into_boxed_slice())
        } else {
            Subset::Sparse(sort_unique(self.out.clone()).into_boxed_slice())
        }
    }
}

/// The emptiness search's budget and control, one argument to the closure
/// walk.
struct Ctx<'a> {
    checked: &'a mut Checked,
    control: &'a CheckControl,
}

/// Enqueues the epsilon closure of `state` (including `state`) under `path`;
/// an already-enqueued state keeps its earlier path, which is no longer.
fn enqueue_closure(
    contents: &NfaContents,
    state: u32,
    path: &[CodePoint],
    enqueued: &mut [bool],
    path_of: &mut [Vec<CodePoint>],
    queue: &mut VecDeque<u32>,
    ctx: &mut Ctx<'_>,
) -> Result<(), NfaError> {
    let mut seen = FxHashSet::default();
    let mut stack = vec![state];
    seen.insert(state);
    while let Some(s) = stack.pop() {
        ctx.control.poll().map_err(NfaError::Stopped)?;
        ctx.checked.add_work(1)?;
        if !enqueued[s as usize] {
            enqueued[s as usize] = true;
            path_of[s as usize] = path.to_vec();
            queue.push_back(s);
        }
        for &next in contents.epsilon(NfaStateId::from_index(s)) {
            if seen.insert(next.index()) {
                stack.push(next.index());
            }
        }
    }
    Ok(())
}

/// Emptiness with a witness: `None` when the language is empty, else the
/// shortest accepted word. The search is breadth-first over states through
/// epsilon edges, level by level, so the first accepting state reached is
/// at minimal symbol length and its path is the witness; a labelled edge
/// contributes the lowest code point of its range to the word. Work is one
/// unit per state visited in an epsilon-closure walk; nothing is allocated,
/// so only the work bound applies.
pub(crate) fn emptiness(
    nfa: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut checked = Checked::new(NfaOperation::Emptiness, *budget);
    checked.fits(0, 0, 1)?;
    let mut ctx = Ctx {
        checked: &mut checked,
        control,
    };
    let contents = nfa.contents();
    let state_count = contents.state_count() as usize;
    let mut enqueued = vec![false; state_count];
    let mut path_of: Vec<Vec<CodePoint>> = vec![Vec::new(); state_count];
    let mut queue: VecDeque<u32> = VecDeque::new();
    for state in 0..state_count {
        if contents.is_start(NfaStateId::from_index(state as u32)) {
            enqueue_closure(
                contents,
                state as u32,
                &[],
                &mut enqueued,
                &mut path_of,
                &mut queue,
                &mut ctx,
            )?;
        }
    }
    while let Some(state) = queue.pop_front() {
        if contents.is_accepting(NfaStateId::from_index(state)) {
            return Ok(Some(path_of[state as usize].clone()));
        }
        for &(label, to) in contents.labelled(NfaStateId::from_index(state)) {
            let mut path = path_of[state as usize].clone();
            path.push(label.lo());
            enqueue_closure(
                contents,
                to.index(),
                &path,
                &mut enqueued,
                &mut path_of,
                &mut queue,
                &mut ctx,
            )?;
        }
    }
    Ok(None)
}

/// The deterministic, complete automaton of one operand: the subset
/// construction over the alphabet partition, epsilon closures first. Every
/// subset state has exactly one successor edge per partition class, over
/// the whole alphabet including surrogates and the top code point; when a
/// successor subset is empty, a single non-accepting sink with a full-
/// alphabet self-loop stands in. The result has at most 2^n subset states
/// plus the sink and at most that many times the number of classes edges;
/// the subset count is checked against the state bound as subsets are
/// created, so the construction stops with an incompleteness at the bound
/// and returns nothing partial.
pub(crate) fn determinize(
    nfa: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut checked = Checked::new(NfaOperation::Determinize, *budget);
    let result = determinize_contents(nfa.contents(), &mut checked, control)?;
    Ok(Provenanced::new(
        result,
        NfaProvenance::operation(
            NfaOperation::Determinize,
            vec![nfa.structural().clone()],
            OperationCounts::Plain,
        ),
    ))
}

fn determinize_contents(
    contents: &NfaContents,
    checked: &mut Checked,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    let mut intervals = Vec::new();
    for state in 0..contents.state_count() {
        for &(label, _) in contents.labelled(NfaStateId::from_index(state)) {
            intervals.push((label.lo().as_u32(), label.hi().as_u32()));
        }
    }
    let classes = alphabet_partition(&intervals);
    checked.fits(1, classes.len() as u64, 2 + classes.len() as u64)?;
    let mut builder = NfaBuilder::with_budget(checked.budget, NfaSource::Mathematical);
    let mut seeds = Vec::new();
    for state in 0..contents.state_count() {
        if contents.is_start(NfaStateId::from_index(state)) {
            seeds.push(state);
        }
    }
    let mut closure = ClosureScratch::new(contents.state_count());
    closure.close(contents, &seeds, checked, control)?;
    let mut subsets: Vec<Rc<Subset>> = Vec::new();
    let mut subset_state: Vec<NfaStateId> = Vec::new();
    let mut by_subset: FxHashMap<Rc<Subset>, u32> = FxHashMap::default();
    let mut queue: VecDeque<u32> = VecDeque::new();
    let mut sink: Option<NfaStateId> = None;
    let start_key = Rc::new(closure.subset());
    checked.add_state()?;
    let start = builder.add_state()?;
    checked.add_flag()?;
    builder.set_start(start)?;
    by_subset.insert(start_key.clone(), 0);
    subsets.push(start_key);
    subset_state.push(start);
    queue.push_back(0);
    let mut next = Vec::new();
    while let Some(index) = queue.pop_front() {
        control.poll().map_err(NfaError::Stopped)?;
        let state = subset_state[index as usize];
        let subset = subsets[index as usize].clone();
        if subset
            .iter()
            .any(|u| contents.is_accepting(NfaStateId::from_index(u)))
        {
            checked.add_flag()?;
            builder.set_accepting(state)?;
        }
        for &(lo, hi) in &classes {
            next.clear();
            for u in subset.iter() {
                for &(label, to) in contents.labelled(NfaStateId::from_index(u)) {
                    if label.lo().as_u32() <= hi && label.hi().as_u32() >= lo {
                        next.push(to.index());
                    }
                }
            }
            closure.close(contents, &next, checked, control)?;
            let target = if closure.out.is_empty() {
                match sink {
                    Some(s) => s,
                    None => {
                        let s = sink_state(&mut builder, checked)?;
                        sink = Some(s);
                        s
                    }
                }
            } else {
                let key = closure.subset();
                match by_subset.get(&key) {
                    Some(&existing) => subset_state[existing as usize],
                    None => {
                        checked.add_state()?;
                        let new_state = builder.add_state()?;
                        let subset_index = subsets.len() as u32;
                        let key = Rc::new(key);
                        by_subset.insert(key.clone(), subset_index);
                        subsets.push(key);
                        subset_state.push(new_state);
                        queue.push_back(subset_index);
                        new_state
                    }
                }
            };
            checked.add_edge()?;
            builder.add_labelled(state, lo, hi, target)?;
        }
    }
    builder.freeze()
}

/// The sink: one non-accepting state with a full-alphabet self-loop, so it
/// is the successor of every class for the automata it stands in for.
fn sink_state(builder: &mut NfaBuilder, checked: &mut Checked) -> Result<NfaStateId, NfaError> {
    checked.add_state()?;
    let state = builder.add_state()?;
    checked.add_edge()?;
    builder.add_labelled(state, 0, MAX_STRING_CODE_POINT, state)?;
    Ok(state)
}

fn sort_unique(mut states: Vec<u32>) -> Vec<u32> {
    states.sort_unstable();
    states.dedup();
    states
}

/// The complement of one language: determinize, then exchange accepting and
/// non-accepting on the deterministic automaton. The result has the
/// deterministic automaton's state and edge counts, checked exactly against
/// the budget before the copy is built; the whole operation's work is one
/// total against the work bound.
pub(crate) fn complement(
    nfa: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut checked = Checked::new(NfaOperation::Complement, *budget);
    let det = determinize_contents(nfa.contents(), &mut checked, control)?;
    let fd = facts(det.contents());
    let flipped = fd.states as u64 - fd.accepting.len() as u64;
    let copy_work = fd.states as u64 + fd.epsilon as u64 + fd.labelled as u64 + 1 + flipped;
    checked.begin_phase();
    checked.fits(
        fd.states as u64,
        fd.epsilon as u64 + fd.labelled as u64,
        copy_work,
    )?;
    let mut builder = NfaBuilder::with_budget(checked.budget, NfaSource::Mathematical);
    let map = copy_operand(&mut builder, &fd, control)?;
    checked.add_flag()?;
    builder.set_start(map[fd.starts[0].as_usize()])?;
    for old in 0..fd.states {
        if !det.contents().is_accepting(NfaStateId::from_index(old)) {
            checked.add_flag()?;
            builder.set_accepting(map[old as usize])?;
        }
    }
    checked.add_work(fd.states as u64 + fd.epsilon as u64 + fd.labelled as u64)?;
    freeze_provenanced(
        builder,
        NfaProvenance::operation(
            NfaOperation::Complement,
            vec![nfa.structural().clone()],
            OperationCounts::Plain,
        ),
    )
}

/// The intersection of two languages: the product, with epsilon edges
/// removed first. Each operand's per-state epsilon closure replaces its
/// epsilon edges, so every product edge is labelled; the product's epsilon
/// closure from its single start pair is exactly the product of the
/// operands' start closures, which are set as the multiple start states,
/// so no epsilon edges are needed and the language is the same. Only
/// reachable pairs are built; the pair count is `|ReachA| · |ReachB|`,
/// checked exactly against the state bound before anything is reserved.
/// Edges: at most the product of the operands' reachable labelled out-
/// degrees, one edge per overlapping interval pair, de-duplicated per
/// state; no epsilon edges.
pub(crate) fn intersection(
    a: &Nfa,
    b: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut checked = Checked::new(NfaOperation::Intersection, *budget);
    let result = product(a.contents(), b.contents(), false, &mut checked, control)?;
    Ok(Provenanced::new(
        result,
        NfaProvenance::operation(
            NfaOperation::Intersection,
            vec![a.structural().clone(), b.structural().clone()],
            OperationCounts::Plain,
        ),
    ))
}

/// The difference of two languages, `A ∩ ¬B`: B is determinized and its
/// accepting flag negated in place, then the product with A. Composed from
/// the two other constructions above, so the product code path is one;
/// every refusal names this operation, from the determinization phase to
/// the product phase.
pub(crate) fn difference(
    a: &Nfa,
    b: &Nfa,
    budget: &NfaBudget,
    control: &CheckControl,
) -> Result<Provenanced, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut checked = Checked::new(NfaOperation::Difference, *budget);
    let det = determinize_contents(b.contents(), &mut checked, control)?;
    let result = product(a.contents(), det.contents(), true, &mut checked, control)?;
    Ok(Provenanced::new(
        result,
        NfaProvenance::operation(
            NfaOperation::Difference,
            vec![a.structural().clone(), b.structural().clone()],
            OperationCounts::Plain,
        ),
    ))
}

/// One operand's product-side facts: its per-state epsilon closures and its
/// reachable states in index order.
struct Side<'a> {
    contents: &'a NfaContents,
    closures: Vec<Vec<u32>>,
    reachable: Vec<u32>,
}
fn side<'a>(
    contents: &'a NfaContents,
    checked: &mut Checked,
    control: &CheckControl,
) -> Result<Side<'a>, NfaError> {
    let state_count = contents.state_count();
    let mut closures = Vec::with_capacity(state_count as usize);
    let mut closure = ClosureScratch::new(state_count);
    for state in 0..state_count {
        closure.close(contents, &[state], checked, control)?;
        closures.push(std::mem::take(&mut closure.out));
    }
    let mut visited = vec![false; state_count as usize];
    let mut queue: VecDeque<u32> = VecDeque::new();
    for state in 0..state_count {
        if contents.is_start(NfaStateId::from_index(state)) {
            for &u in &closures[state as usize] {
                if !visited[u as usize] {
                    visited[u as usize] = true;
                    queue.push_back(u);
                }
            }
        }
    }
    let mut reachable = Vec::new();
    while let Some(state) = queue.pop_front() {
        control.poll().map_err(NfaError::Stopped)?;
        checked.add_work(1)?;
        reachable.push(state);
        for &(_, to) in contents.labelled(NfaStateId::from_index(state)) {
            for &u in &closures[to.index() as usize] {
                if !visited[u as usize] {
                    visited[u as usize] = true;
                    queue.push_back(u);
                }
            }
        }
    }
    reachable.sort_unstable();
    Ok(Side {
        contents,
        closures,
        reachable,
    })
}

fn start_closure(side: &Side) -> Vec<u32> {
    let mut seen = FxHashSet::default();
    let mut out = Vec::new();
    for state in 0..side.contents.state_count() {
        if side.contents.is_start(NfaStateId::from_index(state)) {
            for &u in &side.closures[state as usize] {
                if seen.insert(u) {
                    out.push(u);
                }
            }
        }
    }
    out.sort_unstable();
    out
}

fn product(
    a: &NfaContents,
    b: &NfaContents,
    flip_b: bool,
    checked: &mut Checked,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    checked.begin_phase();
    let side_a = side(a, checked, control)?;
    let side_b = side(b, checked, control)?;
    let pairs = (side_a.reachable.len() as u64)
        .checked_mul(side_b.reachable.len() as u64)
        .ok_or_else(|| checked.incomplete(NfaBound::States))?;
    checked.fits(pairs, 0, 0)?;
    let starts_a = start_closure(&side_a);
    let starts_b = start_closure(&side_b);
    let start_pairs = (starts_a.len() as u64)
        .checked_mul(starts_b.len() as u64)
        .ok_or_else(|| checked.incomplete(NfaBound::States))?;
    let mut accepting_pairs = 0u64;
    for &si in &side_a.reachable {
        let sa = NfaStateId::from_index(si);
        if !a.is_accepting(sa) {
            continue;
        }
        for &tj in &side_b.reachable {
            let tb = NfaStateId::from_index(tj);
            let accepting = if flip_b {
                !b.is_accepting(tb)
            } else {
                b.is_accepting(tb)
            };
            if accepting {
                accepting_pairs += 1;
            }
        }
    }
    let mut rank_a = vec![0u32; a.state_count() as usize];
    for (rank, &state) in side_a.reachable.iter().enumerate() {
        rank_a[state as usize] = rank as u32;
    }
    let mut rank_b = vec![0u32; b.state_count() as usize];
    for (rank, &state) in side_b.reachable.iter().enumerate() {
        rank_b[state as usize] = rank as u32;
    }
    let rb_len = side_b.reachable.len() as u32;
    let pair_index = |si: u32, tj: u32| -> NfaStateId {
        NfaStateId::from_index(rank_a[si as usize] * rb_len + rank_b[tj as usize])
    };
    // One sorted, de-duplicated edge list per reachable pair: the pre-check
    // reads its exact total from these, and the build consumes them.
    let mut pair_edges: Vec<Vec<(u32, u32, u32)>> = Vec::with_capacity(pairs as usize);
    let mut edges_count = 0u64;
    for &si in &side_a.reachable {
        let sa = NfaStateId::from_index(si);
        for &tj in &side_b.reachable {
            control.poll().map_err(NfaError::Stopped)?;
            let tb = NfaStateId::from_index(tj);
            let mut edges: Vec<(u32, u32, u32)> = Vec::new();
            for &(label_a, sa_to) in a.labelled(sa) {
                for &sa2 in &side_a.closures[sa_to.index() as usize] {
                    for &(label_b, tb_to) in b.labelled(tb) {
                        for &tb2 in &side_b.closures[tb_to.index() as usize] {
                            let lo = label_a.lo().as_u32().max(label_b.lo().as_u32());
                            let hi = label_a.hi().as_u32().min(label_b.hi().as_u32());
                            if lo <= hi {
                                edges.push((
                                    lo,
                                    hi,
                                    rank_a[sa2 as usize] * rb_len + rank_b[tb2 as usize],
                                ));
                            }
                        }
                    }
                }
            }
            edges.sort_unstable();
            edges.dedup();
            edges_count = edges_count
                .checked_add(edges.len() as u64)
                .ok_or_else(|| checked.incomplete(NfaBound::Edges))?;
            pair_edges.push(edges);
        }
    }
    checked.fits(
        pairs,
        edges_count,
        pairs + edges_count + start_pairs + accepting_pairs,
    )?;
    let mut builder = NfaBuilder::with_budget(checked.budget, NfaSource::Mathematical);
    builder.reserve(pairs as u32)?;
    for &si in &side_a.reachable {
        for &tj in &side_b.reachable {
            checked.add_state()?;
            builder.add_state()?;
            let sa = NfaStateId::from_index(si);
            let tb = NfaStateId::from_index(tj);
            let accepting = if flip_b {
                a.is_accepting(sa) && !b.is_accepting(tb)
            } else {
                a.is_accepting(sa) && b.is_accepting(tb)
            };
            if accepting {
                checked.add_flag()?;
                builder.set_accepting(pair_index(si, tj))?;
            }
        }
    }
    let mut pair_edges = pair_edges.into_iter();
    for &si in &side_a.reachable {
        for &tj in &side_b.reachable {
            let edges = pair_edges.next().expect("one edge list per reachable pair");
            for &(lo, hi, target) in &edges {
                checked.add_edge()?;
                builder.add_labelled(pair_index(si, tj), lo, hi, NfaStateId::from_index(target))?;
            }
        }
    }
    for &si in &starts_a {
        for &tj in &starts_b {
            checked.add_flag()?;
            builder.set_start(pair_index(si, tj))?;
        }
    }
    builder.freeze()
}

#[cfg(test)]
#[path = "boolean_subset_tests.rs"]
mod subset_tests;
