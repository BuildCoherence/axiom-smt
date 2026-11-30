use std::collections;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, BuildHasherDefault, Hasher};
use std::sync::OnceLock;

pub(super) type IdentityHashMap<K, V> = collections::HashMap<K, V, BuildHasherDefault<IdHasher>>;
pub(super) type IdHashMap<K, V> = collections::HashMap<K, V, BuildHasherDefault<IdHasher>>;
pub(super) type IdHashSet<K> = collections::HashSet<K, BuildHasherDefault<IdHasher>>;

const MULTIPLIER: u64 = 6_364_136_223_846_793_005;
const PAIR_ROTATION: u32 = 23;
static STATE: OnceLock<Seed> = OnceLock::new();

struct Seed {
    initial: u64,
    pad: u64,
    pair: [u64; 2],
    zero: u64,
    first: [u64; 2],
}

#[inline]
fn fold_product(left: u64, right: u64) -> u64 {
    let product = u128::from(left) * u128::from(right);
    product as u64 ^ (product >> 64) as u64
}

impl Seed {
    fn random() -> Self {
        let random = RandomState::new();
        Self::from_words(std::array::from_fn(|index| random.hash_one(index)))
    }

    fn from_words(words: [u64; 4]) -> Self {
        let pad = words[1] | 1;
        let first = [
            fold_product(words[0], MULTIPLIER),
            fold_product(words[0] ^ 1, MULTIPLIER),
        ];
        Self {
            initial: words[0],
            pad,
            pair: [words[2], words[3]],
            zero: fold_product(first[0], pad).rotate_left(first[0] as u32 & 63),
            first,
        }
    }
}

/// Keyed folded multiplication for checker identities and identity sequences.
pub(super) struct IdHasher {
    buffer: u64,
    seed: &'static Seed,
    pad: u64,
    zero: u64,
}

impl Default for IdHasher {
    #[inline]
    fn default() -> Self {
        let seed = STATE.get_or_init(Seed::random);
        Self {
            buffer: seed.initial,
            seed,
            pad: seed.pad,
            zero: seed.zero,
        }
    }
}

impl IdHasher {
    #[inline]
    fn word(&mut self, value: u64) {
        self.buffer = fold_product(self.buffer ^ value, MULTIPLIER);
    }

    #[inline]
    fn pair(&mut self, left: u64, right: u64) {
        let mixed = fold_product(left ^ self.seed.pair[0], right ^ self.seed.pair[1]);
        self.buffer = (self.buffer.wrapping_add(self.pad) ^ mixed).rotate_left(PAIR_ROTATION);
    }
}

impl Hasher for IdHasher {
    #[inline]
    fn finish(&self) -> u64 {
        fold_product(self.buffer, self.pad).rotate_left(self.buffer as u32 & 63) ^ self.zero
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.buffer = self
            .buffer
            .wrapping_add(bytes.len() as u64)
            .wrapping_mul(MULTIPLIER);
        let word = |part: &[u8]| u64::from_le_bytes(part.try_into().unwrap());
        if bytes.len() > 16 {
            let last = bytes.len() - 16;
            self.pair(word(&bytes[last..last + 8]), word(&bytes[last + 8..]));
            let mut rest = bytes;
            while rest.len() > 16 {
                self.pair(word(&rest[..8]), word(&rest[8..16]));
                rest = &rest[16..];
            }
        } else {
            let (left, right) = match bytes.len() {
                9..=16 => (word(&bytes[..8]), word(&bytes[bytes.len() - 8..])),
                4..=8 => {
                    let low = u32::from_le_bytes(bytes[..4].try_into().unwrap());
                    let high = u32::from_le_bytes(bytes[bytes.len() - 4..].try_into().unwrap());
                    (u64::from(low), u64::from(high))
                }
                2..=3 => (
                    u64::from(u16::from_le_bytes(bytes[..2].try_into().unwrap())),
                    u64::from(bytes[bytes.len() - 1]),
                ),
                1 => (u64::from(bytes[0]), u64::from(bytes[0])),
                _ => (0, 0),
            };
            self.pair(left, right);
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.word(u64::from(value));
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.word(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.word(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.word(value);
    }

    #[inline]
    fn write_isize(&mut self, value: isize) {
        let value = value as usize;
        if value < self.seed.first.len() && self.buffer == self.seed.initial {
            self.buffer = self.seed.first[value];
        } else {
            self.word(value as u64);
        }
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.word(value as u64);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        self.pair(value as u64, (value >> 64) as u64);
    }
}

#[cfg(test)]
#[path = "hash_tests.rs"]
mod tests;
