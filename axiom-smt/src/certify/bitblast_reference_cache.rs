use std::borrow::Cow;
use std::mem::size_of;

use super::bitblast_ops::BvParameterizedOperation;
use super::bitblast_reference::{Node, RefLit, Reference};
use super::bitblast_work::{Cost, Work, WorkError};
use super::hash::IdentityHashMap;

const MAX_ENTRIES: usize = 4096;
const MAX_BYTES: usize = 64 * 1024 * 1024;
// Keep hashing and equality bounded between control polls for variadic records.
const MAX_OPERANDS: usize = 64;

#[derive(Eq, Hash, PartialEq)]
struct ReferenceKey {
    operation: BvParameterizedOperation,
    width: usize,
    lengths: Vec<usize>,
}

struct CachedReference {
    reference: Reference,
    cost: Cost,
}

#[derive(Clone, Copy)]
struct Limits {
    entries: usize,
    bytes: usize,
}

pub(super) struct ReferenceCache {
    built: IdentityHashMap<ReferenceKey, CachedReference>,
    retained_bytes: usize,
    limits: Limits,
}

impl Default for ReferenceCache {
    fn default() -> Self {
        Self {
            built: IdentityHashMap::default(),
            retained_bytes: 0,
            limits: Limits {
                entries: MAX_ENTRIES,
                bytes: MAX_BYTES,
            },
        }
    }
}

impl ReferenceCache {
    pub(super) fn reference(
        &mut self,
        operation: BvParameterizedOperation,
        width: usize,
        lengths: Vec<usize>,
        work: &mut Work<'_>,
    ) -> Result<Cow<'_, Reference>, WorkError> {
        work.poll()?;
        if lengths.len() > MAX_OPERANDS {
            return Reference::build_controlled(operation, width, &lengths, work).map(Cow::Owned);
        }
        let key = ReferenceKey {
            operation,
            width,
            lengths,
        };
        if let Some(cost) = self.built.get(&key).map(|entry| entry.cost) {
            match work.charge(cost) {
                Ok(()) => {}
                Err(WorkError::BudgetExceeded { .. }) => {
                    return Reference::build_controlled(operation, width, &key.lengths, work)
                        .map(Cow::Owned);
                }
                Err(error) => return Err(error),
            }
            return Ok(Cow::Borrowed(&self.built[&key].reference));
        }
        if self.built.len() >= self.limits.entries || self.retained_bytes >= self.limits.bytes {
            return Reference::build_controlled(operation, width, &key.lengths, work)
                .map(Cow::Owned);
        }
        let (reference, cost) =
            work.measure(|work| Reference::build_controlled(operation, width, &key.lengths, work))?;
        let Some(bytes) = retained_bytes(
            reference.nodes.capacity(),
            reference.results.capacity(),
            key.lengths.capacity(),
        ) else {
            return Ok(Cow::Owned(reference));
        };
        if bytes > self.limits.bytes - self.retained_bytes {
            return Ok(Cow::Owned(reference));
        }
        work.poll()?;
        if self.built.capacity() == 0 && self.built.try_reserve(self.limits.entries).is_err() {
            return Ok(Cow::Owned(reference));
        }
        self.retained_bytes += bytes;
        let entry = self
            .built
            .entry(key)
            .or_insert(CachedReference { reference, cost });
        Ok(Cow::Borrowed(&entry.reference))
    }
}

fn retained_bytes(nodes: usize, results: usize, lengths: usize) -> Option<usize> {
    nodes
        .checked_mul(size_of::<Node>())?
        .checked_add(results.checked_mul(size_of::<RefLit>())?)?
        .checked_add(lengths.checked_mul(size_of::<usize>())?)
}

#[cfg(test)]
#[path = "bitblast_reference_cache_tests.rs"]
mod tests;

#[cfg(test)]
impl ReferenceCache {
    pub(super) fn disabled() -> Self {
        Self {
            limits: Limits {
                entries: 0,
                bytes: 0,
            },
            ..Self::default()
        }
    }
}
