//! Frozen, engine-free data for SMT-LIB regular languages: the fixed integer
//! alphabet, its closed intervals, the immutable automaton contents, and the
//! canonical structural identity of those contents. No automaton algorithm
//! lives here; the checked builder owns construction and validation.

use std::collections::TryReserveError;

/// The largest SMT-LIB UnicodeStrings code point. The alphabet is every
/// integer in `0..=MAX_STRING_CODE_POINT`, including surrogate code points.
pub(crate) const MAX_STRING_CODE_POINT: u32 = 0x2ffff;

/// A code point of the fixed alphabet, validated to `0..=MAX_STRING_CODE_POINT`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct CodePoint(u32);

impl CodePoint {
    /// Validates a raw integer against the fixed alphabet.
    pub(crate) fn new(raw: u32) -> Option<Self> {
        (raw <= MAX_STRING_CODE_POINT).then_some(Self(raw))
    }

    pub(crate) fn as_u32(self) -> u32 {
        self.0
    }
}

/// A closed interval of code points with ordered endpoints, `lo <= hi`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Interval {
    lo: CodePoint,
    hi: CodePoint,
}

impl Interval {
    /// Validates that both endpoints are in the alphabet and `lo <= hi`.
    pub(crate) fn new(lo: CodePoint, hi: CodePoint) -> Option<Self> {
        (lo.as_u32() <= hi.as_u32()).then_some(Self { lo, hi })
    }

    /// The full alphabet interval, `0..=MAX_STRING_CODE_POINT`.
    pub(crate) fn full() -> Self {
        Self {
            lo: CodePoint(0),
            hi: CodePoint(MAX_STRING_CODE_POINT),
        }
    }

    pub(crate) fn lo(self) -> CodePoint {
        self.lo
    }

    pub(crate) fn hi(self) -> CodePoint {
        self.hi
    }

    pub(crate) fn contains(self, point: CodePoint) -> bool {
        self.lo.as_u32() <= point.as_u32() && point.as_u32() <= self.hi.as_u32()
    }
}

/// A dense local NFA state id, `0..state_count`. Distinct from every other
/// engine id type: it indexes the frozen contents and is never an `IrId`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct NfaStateId(u32);

impl NfaStateId {
    pub(crate) fn index(self) -> u32 {
        self.0
    }

    pub(crate) fn as_usize(self) -> usize {
        self.0 as usize
    }

    /// Rebuilds an id from its dense index; the caller guarantees the range.
    pub(crate) fn from_index(index: u32) -> Self {
        Self(index)
    }
}

/// The frozen, immutable contents of one NFA, canonical: states
/// `0..state_count`, each epsilon and labelled adjacency sorted, start and
/// accepting flags per state. Equal contents compare equal and serialize
/// identically, which is a structural identity, not a language equality.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct NfaContents {
    state_count: u32,
    starts: Vec<bool>,
    accepting: Vec<bool>,
    epsilon: Vec<Vec<NfaStateId>>,
    labelled: Vec<Vec<(Interval, NfaStateId)>>,
}

impl NfaContents {
    pub(crate) fn new(
        state_count: u32,
        starts: Vec<bool>,
        accepting: Vec<bool>,
        epsilon: Vec<Vec<NfaStateId>>,
        labelled: Vec<Vec<(Interval, NfaStateId)>>,
    ) -> Self {
        Self {
            state_count,
            starts,
            accepting,
            epsilon,
            labelled,
        }
    }

    pub(crate) fn state_count(&self) -> u32 {
        self.state_count
    }

    pub(crate) fn is_start(&self, state: NfaStateId) -> bool {
        self.starts[state.as_usize()]
    }

    pub(crate) fn is_accepting(&self, state: NfaStateId) -> bool {
        self.accepting[state.as_usize()]
    }

    pub(crate) fn epsilon(&self, state: NfaStateId) -> &[NfaStateId] {
        &self.epsilon[state.as_usize()]
    }

    pub(crate) fn labelled(&self, state: NfaStateId) -> &[(Interval, NfaStateId)] {
        &self.labelled[state.as_usize()]
    }

    fn encode_into(&self, out: &mut Vec<u8>) {
        push_u32(out, self.state_count);
        push_u32(out, self.starts.len() as u32);
        for &start in &self.starts {
            out.push(start as u8);
        }
        push_u32(out, self.accepting.len() as u32);
        for &accepting in &self.accepting {
            out.push(accepting as u8);
        }
        for edges in &self.epsilon {
            push_u32(out, edges.len() as u32);
            for &to in edges {
                push_u32(out, to.index());
            }
        }
        for edges in &self.labelled {
            push_u32(out, edges.len() as u32);
            for &(label, to) in edges {
                push_u32(out, label.lo().as_u32());
                push_u32(out, label.hi().as_u32());
                push_u32(out, to.index());
            }
        }
    }

    /// The exact length `encode_into` writes. The sum saturates, so a length
    /// past the address space is refused by the reservation, never wrapped.
    fn encoded_len(&self) -> usize {
        let flags = 12usize
            .saturating_add(self.starts.len())
            .saturating_add(self.accepting.len());
        let epsilon = self.epsilon.iter().fold(0usize, |total, edges| {
            total.saturating_add(4 + 4 * edges.len())
        });
        let labelled = self.labelled.iter().fold(0usize, |total, edges| {
            total.saturating_add(4 + 12 * edges.len())
        });
        flags.saturating_add(epsilon).saturating_add(labelled)
    }
}

fn push_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

/// The canonical structural identity of frozen contents: the exact
/// little-endian serialization of the contents. Equal contents give an equal
/// identity; any changed edge, flag, or label gives a different one. It never
/// claims language equality.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct StructuralIdentity(Vec<u8>);

impl StructuralIdentity {
    /// Reserves the serialization at its exact length before writing it, so
    /// contents whose identity cannot be held are refused, never an abort.
    pub(crate) fn from_contents(contents: &NfaContents) -> Result<Self, TryReserveError> {
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(contents.encoded_len())?;
        contents.encode_into(&mut bytes);
        Ok(Self(bytes))
    }
}

/// The facet of how a frozen language was built: a source-free mathematical
/// constructor, or one source occurrence of a spelling. Occurrences stay
/// distinct even when their contents are equal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NfaSource {
    Mathematical,
    Occurrence(u32),
}

/// A frozen regular language: immutable contents, its canonical structural
/// identity, and its source facet.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Nfa {
    contents: NfaContents,
    structural: StructuralIdentity,
    source: NfaSource,
}

impl Nfa {
    /// Freezes the contents; refused when their structural identity cannot be
    /// reserved.
    pub(crate) fn frozen(
        contents: NfaContents,
        source: NfaSource,
    ) -> Result<Self, TryReserveError> {
        let structural = StructuralIdentity::from_contents(&contents)?;
        Ok(Self {
            contents,
            structural,
            source,
        })
    }

    pub(crate) fn contents(&self) -> &NfaContents {
        &self.contents
    }

    pub(crate) fn structural(&self) -> &StructuralIdentity {
        &self.structural
    }

    pub(crate) fn source(&self) -> NfaSource {
        self.source
    }
}
