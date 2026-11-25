//! Congruence (signature) table: an open-addressing set of nodes keyed by the signatures they
//! were stored under.

use super::{Sig, NONE};

/// A stored node and its signature; `node == NONE` marks an empty slot.
#[derive(Clone, Copy)]
struct Slot {
    node: u32,
    sig: Sig,
}

const EMPTY: Slot = Slot {
    node: NONE,
    sig: Sig {
        func: NONE,
        first: NONE,
        second: NONE,
    },
};

/// Linear probing with backward-shift deletion.
#[derive(Default)]
pub(super) struct SigTable {
    slots: Vec<Slot>,
    len: usize,
}

impl SigTable {
    /// Keeps the load factor at most one half once `entries` nodes are stored.
    pub(super) fn reserve(&mut self, entries: usize) {
        let wanted = (entries * 2).next_power_of_two().max(16);
        if wanted > self.slots.len() {
            self.resize(wanted);
        }
    }

    fn resize(&mut self, slots: usize) {
        let old = std::mem::replace(&mut self.slots, vec![EMPTY; slots]);
        for slot in old.into_iter().filter(|slot| slot.node != NONE) {
            self.place(slot);
        }
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[cfg(test)]
    pub(super) fn entries(&self) -> impl Iterator<Item = (u32, Sig)> + '_ {
        self.slots
            .iter()
            .filter(|slot| slot.node != NONE)
            .map(|slot| (slot.node, slot.sig))
    }

    #[inline]
    fn mask(&self) -> usize {
        self.slots.len() - 1
    }

    fn place(&mut self, slot: Slot) {
        let mask = self.mask();
        let mut i = slot.sig.hash() as usize & mask;
        while self.slots[i].node != NONE {
            i = (i + 1) & mask;
        }
        self.slots[i] = slot;
    }

    /// A stored node whose signature agrees with `sig` and that `accept` takes, if any.
    #[cfg(test)]
    pub(super) fn find(&self, sig: Sig, mut accept: impl FnMut(u32, Sig) -> bool) -> Option<u32> {
        let mask = self.mask();
        let mut i = sig.hash() as usize & mask;
        loop {
            let slot = self.slots[i];
            if slot.node == NONE {
                return None;
            }
            if slot.sig.agrees(sig) && accept(slot.node, slot.sig) {
                return Some(slot.node);
            }
            i = (i + 1) & mask;
        }
    }

    /// The stored node and signature matching `sig`, or `node` stored under `sig`. Signatures
    /// that record too little to decide a match also need `verify` to accept the node.
    pub(super) fn find_or_insert(
        &mut self,
        node: u32,
        sig: Sig,
        mut verify: impl FnMut(u32) -> bool,
    ) -> (u32, Sig) {
        let mask = self.mask();
        let mut i = sig.hash() as usize & mask;
        loop {
            let slot = self.slots[i];
            if slot.node == NONE {
                self.len += 1;
                let slot = Slot { node, sig };
                if 2 * self.len > self.slots.len() {
                    self.resize(2 * self.slots.len());
                    self.place(slot);
                } else {
                    self.slots[i] = slot;
                }
                return (node, sig);
            }
            if slot.sig.agrees(sig) && (!sig.is_wide() || verify(slot.node)) {
                return (slot.node, slot.sig);
            }
            i = (i + 1) & mask;
        }
    }

    /// Removes `node`, stored under `sig`.
    pub(super) fn remove(&mut self, node: u32, sig: Sig) {
        let mask = self.mask();
        let mut hole = sig.hash() as usize & mask;
        while self.slots[hole].node != node || self.slots[hole].sig != sig {
            debug_assert!(self.slots[hole].node != NONE, "removing absent node {node}");
            hole = (hole + 1) & mask;
        }
        let mut j = (hole + 1) & mask;
        loop {
            let slot = self.slots[j];
            if slot.node == NONE {
                break;
            }
            let ideal = slot.sig.hash() as usize & mask;
            // The entry may move back only while the hole lies between its ideal slot and `j`.
            if j.wrapping_sub(ideal) & mask >= j.wrapping_sub(hole) & mask {
                self.slots[hole] = slot;
                hole = j;
            }
            j = (j + 1) & mask;
        }
        self.slots[hole] = EMPTY;
        self.len -= 1;
    }
}
