//! The checked NFA builder and its resource contract: private reservation,
//! checked validation of every destination, label and size, a single freeze,
//! and the source constructors that need no operation. A failed build commits
//! nothing.

use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::regular_language::{
    CodePoint, Interval, Nfa, NfaContents, NfaSource, NfaStateId, MAX_STRING_CODE_POINT,
};

use crate::engine::nfa::provenance::{NfaProvenance, Provenanced};

/// Caller-supplied internal budgets that bound a build's states, edges and
/// work. There is no public flag; the caller sizes every build.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct NfaBudget {
    states: u32,
    edges: u32,
    work: u64,
}

impl NfaBudget {
    /// A budget that never exhausts a source constructor.
    pub(crate) const fn unbounded() -> Self {
        Self {
            states: u32::MAX,
            edges: u32::MAX,
            work: u64::MAX,
        }
    }

    pub(crate) const fn new(states: u32, edges: u32, work: u64) -> Self {
        Self {
            states,
            edges,
            work,
        }
    }
}

/// A structurally malformed input the builder refuses.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NfaInvalid {
    DestinationOutOfRange,
    UnorderedInterval,
    OutOfAlphabet,
    SecondFreeze,
    SizeOverflow,
}

/// The operation running when a budget bound stopped the build, or when a
/// budgeted operation refused to expand.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NfaOperation {
    Build,
    Membership,
    Union,
    Concat,
    Star,
    Plus,
    Option,
    Power,
    Loop,
    Emptiness,
    Determinize,
    Complement,
    Intersection,
    Difference,
}

/// The budget bound that stopped the build.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NfaBound {
    States,
    Edges,
    Work,
}

/// The three distinct outcomes of a checked NFA build and of a budgeted
/// regular-language operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NfaError {
    Invalid(NfaInvalid),
    Stopped(StopReason),
    Incomplete {
        operation: NfaOperation,
        bound: NfaBound,
    },
}

/// The stop of a build whose next allocation the allocator refused.
const MEMORY_REFUSED: NfaError =
    NfaError::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory));

/// Latches a memory refusal met by a builder on the check's control, so every
/// later poll of the check reports it; the control's own earlier stop keeps
/// its priority. Every other error is returned unchanged.
pub(crate) fn latched(error: NfaError, control: &CheckControl) -> NfaError {
    match error {
        NfaError::Stopped(StopReason::ResourceExhausted(kind)) => {
            control.exhaust(kind).err().map_or(error, NfaError::Stopped)
        }
        other => other,
    }
}

/// A checked NFA builder. It reserves privately, validates every destination,
/// label and size with checked arithmetic, and freezes exactly once; a failed
/// build poisons the builder and commits nothing.
pub(crate) struct NfaBuilder {
    budget: NfaBudget,
    source: NfaSource,
    states: u32,
    used_edges: u32,
    work: u64,
    frozen: bool,
    error: Option<NfaError>,
    starts: Vec<bool>,
    accepting: Vec<bool>,
    epsilon: Vec<Vec<NfaStateId>>,
    labelled: Vec<Vec<(Interval, NfaStateId)>>,
}

impl NfaBuilder {
    pub(crate) fn with_budget(budget: NfaBudget, source: NfaSource) -> Self {
        Self {
            budget,
            source,
            states: 0,
            used_edges: 0,
            work: 0,
            frozen: false,
            error: None,
            starts: Vec::new(),
            accepting: Vec::new(),
            epsilon: Vec::new(),
            labelled: Vec::new(),
        }
    }

    pub(crate) fn unbounded(source: NfaSource) -> Self {
        Self::with_budget(NfaBudget::unbounded(), source)
    }

    /// Pre-reserves capacity for `count` further states using checked size
    /// arithmetic; no state is created.
    pub(crate) fn reserve(&mut self, count: u32) -> Result<(), NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let total = self
            .states
            .checked_add(count)
            .ok_or_else(|| self.poison(NfaError::Invalid(NfaInvalid::SizeOverflow)))?;
        if total > self.budget.states {
            return Err(self.poison(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::States,
            }));
        }
        self.starts
            .try_reserve(count as usize)
            .and_then(|()| self.accepting.try_reserve(count as usize))
            .and_then(|()| self.epsilon.try_reserve(count as usize))
            .and_then(|()| self.labelled.try_reserve(count as usize))
            .map_err(|_| {
                self.poison(NfaError::Incomplete {
                    operation: NfaOperation::Build,
                    bound: NfaBound::States,
                })
            })?;
        Ok(())
    }

    pub(crate) fn add_state(&mut self) -> Result<NfaStateId, NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let next = self
            .states
            .checked_add(1)
            .ok_or_else(|| self.poison(NfaError::Invalid(NfaInvalid::SizeOverflow)))?;
        if next > self.budget.states {
            return Err(self.poison(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::States,
            }));
        }
        self.check_work()?;
        self.reserve_state()?;
        self.states = next;
        self.starts.push(false);
        self.accepting.push(false);
        self.epsilon.push(Vec::new());
        self.labelled.push(Vec::new());
        self.bump_work();
        Ok(NfaStateId::from_index(next - 1))
    }

    pub(crate) fn add_epsilon(&mut self, from: NfaStateId, to: NfaStateId) -> Result<(), NfaError> {
        self.add_edge_checked(from, to, EdgeSlot::Epsilon)
    }

    pub(crate) fn add_labelled(
        &mut self,
        from: NfaStateId,
        lo: u32,
        hi: u32,
        to: NfaStateId,
    ) -> Result<(), NfaError> {
        let lo = CodePoint::new(lo)
            .ok_or_else(|| self.poison(NfaError::Invalid(NfaInvalid::OutOfAlphabet)))?;
        let hi = CodePoint::new(hi)
            .ok_or_else(|| self.poison(NfaError::Invalid(NfaInvalid::OutOfAlphabet)))?;
        let label = Interval::new(lo, hi)
            .ok_or_else(|| self.poison(NfaError::Invalid(NfaInvalid::UnorderedInterval)))?;
        self.add_edge_checked(from, to, EdgeSlot::Labelled(label))
    }

    pub(crate) fn set_start(&mut self, state: NfaStateId) -> Result<(), NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        self.validate_state(state)?;
        self.check_work()?;
        self.starts[state.as_usize()] = true;
        self.bump_work();
        Ok(())
    }

    pub(crate) fn set_accepting(&mut self, state: NfaStateId) -> Result<(), NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        self.validate_state(state)?;
        self.check_work()?;
        self.accepting[state.as_usize()] = true;
        self.bump_work();
        Ok(())
    }

    /// Sorts every adjacency to canonical order and takes the contents,
    /// producing the frozen language. Exactly one call succeeds.
    pub(crate) fn freeze(&mut self) -> Result<Nfa, NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if self.frozen {
            return Err(self.poison(NfaError::Invalid(NfaInvalid::SecondFreeze)));
        }
        for edges in self.epsilon.iter_mut() {
            edges.sort();
        }
        for edges in self.labelled.iter_mut() {
            edges.sort();
        }
        self.frozen = true;
        let contents = NfaContents::new(
            self.states,
            std::mem::take(&mut self.starts),
            std::mem::take(&mut self.accepting),
            std::mem::take(&mut self.epsilon),
            std::mem::take(&mut self.labelled),
        );
        Nfa::frozen(contents, self.source).map_err(|_| self.poison(MEMORY_REFUSED))
    }

    fn add_edge_checked(
        &mut self,
        from: NfaStateId,
        to: NfaStateId,
        slot: EdgeSlot,
    ) -> Result<(), NfaError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if from.index() >= self.states || to.index() >= self.states {
            return Err(self.poison(NfaError::Invalid(NfaInvalid::DestinationOutOfRange)));
        }
        let edges = self.used_edges;
        if edges.checked_add(1).is_none() || edges + 1 > self.budget.edges {
            return Err(self.poison(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::Edges,
            }));
        }
        self.check_work()?;
        let reserved = match slot {
            EdgeSlot::Epsilon => self.epsilon[from.as_usize()].try_reserve(1),
            EdgeSlot::Labelled(_) => self.labelled[from.as_usize()].try_reserve(1),
        };
        reserved.map_err(|_| self.poison(MEMORY_REFUSED))?;
        match slot {
            EdgeSlot::Epsilon => self.epsilon[from.as_usize()].push(to),
            EdgeSlot::Labelled(label) => self.labelled[from.as_usize()].push((label, to)),
        }
        self.used_edges = edges + 1;
        self.bump_work();
        Ok(())
    }

    /// Reserves one more state's slots, so a state the allocator cannot hold
    /// is a memory refusal that commits nothing.
    fn reserve_state(&mut self) -> Result<(), NfaError> {
        self.starts
            .try_reserve(1)
            .and_then(|()| self.accepting.try_reserve(1))
            .and_then(|()| self.epsilon.try_reserve(1))
            .and_then(|()| self.labelled.try_reserve(1))
            .map_err(|_| self.poison(MEMORY_REFUSED))
    }

    fn validate_state(&mut self, state: NfaStateId) -> Result<(), NfaError> {
        if state.index() >= self.states {
            return Err(self.poison(NfaError::Invalid(NfaInvalid::DestinationOutOfRange)));
        }
        Ok(())
    }

    fn check_work(&mut self) -> Result<(), NfaError> {
        if self.work.checked_add(1).is_none() || self.work + 1 > self.budget.work {
            return Err(self.poison(NfaError::Incomplete {
                operation: NfaOperation::Build,
                bound: NfaBound::Work,
            }));
        }
        Ok(())
    }

    fn bump_work(&mut self) {
        self.work += 1;
    }

    fn poison(&mut self, error: NfaError) -> NfaError {
        self.error = Some(error);
        error
    }
}

enum EdgeSlot {
    Epsilon,
    Labelled(Interval),
}

impl Nfa {
    /// The empty language: one dead start state, never accepting, no edges.
    pub(crate) fn empty() -> Provenanced {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let start = builder
            .add_state()
            .expect("empty language fits its unbounded budget");
        builder
            .set_start(start)
            .expect("empty language fits its unbounded budget");
        Provenanced::new(
            frozen(builder),
            NfaProvenance::Leaf(NfaSource::Mathematical),
        )
    }

    /// The language of the empty word: exactly one accepting start state.
    pub(crate) fn epsilon() -> Provenanced {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let start = builder
            .add_state()
            .expect("the empty word fits its unbounded budget");
        builder
            .set_start(start)
            .expect("the empty word fits its unbounded budget");
        builder
            .set_accepting(start)
            .expect("the empty word fits its unbounded budget");
        Provenanced::new(
            frozen(builder),
            NfaProvenance::Leaf(NfaSource::Mathematical),
        )
    }

    /// The language of exactly one word: a chain of single-symbol edges.
    pub(crate) fn literal(word: &[CodePoint]) -> Provenanced {
        literal_source(word, NfaSource::Mathematical)
    }

    /// The language of exactly one word, tagged with one source occurrence so
    /// that equal-spelling occurrences stay distinct.
    pub(crate) fn literal_occurrence(word: &[CodePoint], occurrence: u32) -> Provenanced {
        literal_source(word, NfaSource::Occurrence(occurrence))
    }

    /// The single-symbol language of `lo..=hi`; reversed bounds are empty.
    pub(crate) fn range(lo: CodePoint, hi: CodePoint) -> Provenanced {
        if lo.as_u32() > hi.as_u32() {
            return Self::empty();
        }
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let from = builder
            .add_state()
            .expect("a range fits its unbounded budget");
        let to = builder
            .add_state()
            .expect("a range fits its unbounded budget");
        builder
            .set_start(from)
            .expect("a range fits its unbounded budget");
        builder
            .set_accepting(to)
            .expect("a range fits its unbounded budget");
        builder
            .add_labelled(from, lo.as_u32(), hi.as_u32(), to)
            .expect("ordered in-alphabet range endpoints");
        Provenanced::new(
            frozen(builder),
            NfaProvenance::Leaf(NfaSource::Mathematical),
        )
    }

    /// Any single code point: the full-alphabet interval as one symbol.
    pub(crate) fn allchar() -> Provenanced {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let from = builder
            .add_state()
            .expect("allchar fits its unbounded budget");
        let to = builder
            .add_state()
            .expect("allchar fits its unbounded budget");
        builder
            .set_start(from)
            .expect("allchar fits its unbounded budget");
        builder
            .set_accepting(to)
            .expect("allchar fits its unbounded budget");
        builder
            .add_labelled(from, 0, MAX_STRING_CODE_POINT, to)
            .expect("the full alphabet interval is ordered");
        Provenanced::new(
            frozen(builder),
            NfaProvenance::Leaf(NfaSource::Mathematical),
        )
    }

    /// All words, including the empty word: one accepting start state with a
    /// self-loop over the full alphabet.
    pub(crate) fn universal() -> Provenanced {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let state = builder
            .add_state()
            .expect("all words fit their unbounded budget");
        builder
            .set_start(state)
            .expect("all words fit their unbounded budget");
        builder
            .set_accepting(state)
            .expect("all words fit their unbounded budget");
        builder
            .add_labelled(state, 0, MAX_STRING_CODE_POINT, state)
            .expect("the full alphabet interval is ordered");
        Provenanced::new(
            frozen(builder),
            NfaProvenance::Leaf(NfaSource::Mathematical),
        )
    }
}

fn literal_source(word: &[CodePoint], source: NfaSource) -> Provenanced {
    let mut builder = NfaBuilder::unbounded(source);
    builder
        .reserve(u32::try_from(word.len()).unwrap_or(u32::MAX))
        .expect("literal words fit their unbounded budget");
    let first = builder
        .add_state()
        .expect("literal words fit their unbounded budget");
    builder
        .set_start(first)
        .expect("literal words fit their unbounded budget");
    let mut from = first;
    for &symbol in word {
        let to = builder
            .add_state()
            .expect("literal words fit their unbounded budget");
        builder
            .add_labelled(from, symbol.as_u32(), symbol.as_u32(), to)
            .expect("literal symbols are in the alphabet");
        from = to;
    }
    builder
        .set_accepting(from)
        .expect("literal words fit their unbounded budget");
    Provenanced::new(frozen(builder), NfaProvenance::Leaf(source))
}

fn frozen(mut builder: NfaBuilder) -> Nfa {
    builder
        .freeze()
        .expect("a source constructor never exceeds its unbounded budget")
}

pub(crate) mod boolean;
pub(crate) mod operations;

pub(crate) mod provenance;
pub(crate) mod segment;
#[cfg(test)]
mod segment_tests;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod oracle_tests;

#[cfg(test)]
mod table_tests;
