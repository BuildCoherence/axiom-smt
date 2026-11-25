use std::collections;
use std::hash::BuildHasherDefault;
use std::hash::Hasher;

/// The identity hash in every build, for checker work that the default build also runs.
pub(super) type IdentityHashMap<K, V> = collections::HashMap<K, V, BuildHasherDefault<IdHasher>>;

#[cfg(any(test, feature = "certify"))]
pub(super) type IdHashMap<K, V> = collections::HashMap<K, V, BuildHasherDefault<IdHasher>>;
#[cfg(any(test, feature = "certify"))]
pub(super) type IdHashSet<K> = collections::HashSet<K, BuildHasherDefault<IdHasher>>;
// Retain disabled-build monomorphizations to preserve the shared executable sections.
#[cfg(not(any(test, feature = "certify")))]
pub(super) type IdHashMap<K, V> = collections::HashMap<K, V>;
#[cfg(not(any(test, feature = "certify")))]
pub(super) type IdHashSet<K> = collections::HashSet<K>;

const MULTIPLIER: u64 = 0x9e37_79b1_85eb_ca87;
const FINAL_MULTIPLIER_FIRST: u64 = 0xff51_afd7_ed55_8ccd;
const FINAL_MULTIPLIER_SECOND: u64 = 0xc4ce_b9fe_1a85_ec53;

/// Hashes checker-assigned identities; input text requires a keyed hasher.
#[derive(Default)]
pub(super) struct IdHasher(u64);

impl IdHasher {
    #[inline]
    fn add(&mut self, value: u64) {
        self.0 = self.0.wrapping_add(value).wrapping_mul(MULTIPLIER);
    }
}

impl Hasher for IdHasher {
    #[inline]
    fn finish(&self) -> u64 {
        // The fmix64 finalizer spreads high identity bits into bucket and tag bits.
        let mut value = self.0;
        value ^= value >> 33;
        value = value.wrapping_mul(FINAL_MULTIPLIER_FIRST);
        value ^= value >> 33;
        value = value.wrapping_mul(FINAL_MULTIPLIER_SECOND);
        value ^ (value >> 33)
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            self.add(u64::from_le_bytes(chunk.try_into().unwrap()));
        }
        let remainder = chunks.remainder();
        if !remainder.is_empty() {
            let mut tail = [0; 8];
            tail[..remainder.len()].copy_from_slice(remainder);
            self.add(u64::from_le_bytes(tail));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.add(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        self.add(value as u64);
        self.add((value >> 64) as u64);
    }
}

#[cfg(test)]
#[path = "hash_tests.rs"]
mod tests;
