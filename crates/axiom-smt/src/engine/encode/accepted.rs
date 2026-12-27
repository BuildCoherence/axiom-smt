//! Content keys and live handles for checked clauses. Short clauses
//! and unique occurrences need no auxiliary allocation.
use super::{AcceptedClauseId, Lit};
use std::hash::{Hash, Hasher};

const INLINE: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ClauseKey {
    Short { len: u8, lits: [Lit; INLINE] },
    Long(Box<[Lit]>),
}

impl ClauseKey {
    pub(super) fn new(input: impl ExactSizeIterator<Item = Lit>) -> Self {
        let mut lits = [Lit(0); INLINE];
        if input.len() > INLINE {
            let mut sorted = input.collect::<Vec<_>>();
            sorted.sort_unstable();
            sorted.dedup();
            // A long input with repeated literals must have the same
            // key as its short, deduplicated form.
            if sorted.len() > INLINE {
                return Self::Long(sorted.into_boxed_slice());
            }
            lits[..sorted.len()].copy_from_slice(&sorted);
            return Self::Short {
                len: sorted.len() as u8,
                lits,
            };
        }
        let mut len = 0;
        for lit in input {
            if let Err(i) = lits[..len].binary_search(&lit) {
                lits.copy_within(i..len, i + 1);
                lits[i] = lit;
                len += 1;
            }
        }
        Self::Short {
            len: len as u8,
            lits,
        }
    }
}

impl std::ops::Deref for ClauseKey {
    type Target = [Lit];

    fn deref(&self) -> &[Lit] {
        match self {
            Self::Short { len, lits } => &lits[..*len as usize],
            Self::Long(lits) => lits,
        }
    }
}

impl Hash for ClauseKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self[..].hash(state);
    }
}

pub(super) enum Handles {
    One(AcceptedClauseId),
    Many(Vec<AcceptedClauseId>),
}

impl Handles {
    pub(super) fn push(&mut self, handle: AcceptedClauseId) {
        match self {
            Self::One(first) => *self = Self::Many(vec![*first, handle]),
            Self::Many(handles) => handles.push(handle),
        }
    }

    pub(super) fn latest(&self) -> Option<AcceptedClauseId> {
        match self {
            Self::One(handle) => Some(*handle),
            Self::Many(handles) => handles.last().copied(),
        }
    }

    // Whether another occurrence remains live.
    pub(super) fn remove(&mut self, handle: AcceptedClauseId) -> bool {
        match self {
            Self::One(only) => *only != handle,
            Self::Many(handles) => {
                handles.retain(|&other| other != handle);
                !handles.is_empty()
            }
        }
    }
}
