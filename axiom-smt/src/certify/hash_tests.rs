use super::*;
use std::hash::{BuildHasher, Hash};

fn hash(key: impl Hash) -> u64 {
    BuildHasherDefault::<IdHasher>::default().hash_one(key)
}

#[test]
fn identity_hash_distribution_has_no_shifted_or_packed_key_cliff() {
    for bits in [8, 12, 16, 20, 22] {
        let buckets = 1usize << bits;
        for shape in 0..6 {
            let mut occupancy = vec![0u32; buckets];
            let mut tags = [0u32; 128];
            for id in 0..buckets as u64 {
                let hashed = match shape {
                    0 => hash(id),
                    1 => hash((id & 1023, id >> 10)),
                    2 => hash(((id & 1023) << 32) | (id >> 10)),
                    3 => hash(id << 32),
                    4 => hash((1u64, 0u64, id << 22, 0u32)),
                    _ => hash((id, id.wrapping_mul(17))),
                };
                occupancy[hashed as usize & (buckets - 1)] += 1;
                tags[(hashed >> 57) as usize] += 1;
            }
            let occupied = occupancy.iter().filter(|&&count| count != 0).count();
            let chi_square = occupancy
                .iter()
                .map(|&count| (f64::from(count) - 1.0).powi(2))
                .sum::<f64>();
            assert!(occupied * 100 >= buckets * 55, "bits={bits} shape={shape}");
            assert!(occupancy.iter().all(|&count| count <= 16));
            assert!(chi_square <= buckets as f64 * 1.25 + 64.0);
            let mean = buckets as f64 / 128.0;
            let bound = mean + 8.0 * mean.sqrt() + 16.0;
            assert!(tags.iter().all(|&count| f64::from(count) <= bound));
        }
    }
}

#[test]
fn integer_writes_preserve_every_identity_bit() {
    for value in [0, 1, 255, 256, 65535, u32::MAX as u64, u64::MAX] {
        let expected = hash(value);
        let mut bytes = IdHasher::default();
        bytes.write(&value.to_le_bytes());
        assert_eq!(bytes.finish(), expected);
        let mut pointer = IdHasher::default();
        pointer.write_usize(value as usize);
        assert_eq!(pointer.finish(), expected);
        if let Ok(value) = u32::try_from(value) {
            let mut small = IdHasher::default();
            small.write_u32(value);
            assert_eq!(small.finish(), expected);
        }
        if let Ok(value) = u16::try_from(value) {
            let mut small = IdHasher::default();
            small.write_u16(value);
            assert_eq!(small.finish(), expected);
        }
        if let Ok(value) = u8::try_from(value) {
            let mut small = IdHasher::default();
            small.write_u8(value);
            assert_eq!(small.finish(), expected);
        }
    }
    let value = 0x1234_5678_9abc_def0_fedc_ba98_7654_3210u128;
    let mut wide = IdHasher::default();
    wide.write_u128(value);
    let mut halves = IdHasher::default();
    halves.write_u64(value as u64);
    halves.write_u64((value >> 64) as u64);
    assert_eq!(wide.finish(), halves.finish());
    assert_ne!(hash(value), hash(value ^ (1 << 100)));
}

#[test]
fn byte_writes_preserve_full_chunks_and_partial_tails() {
    for length in 0..32 {
        let bytes = (1..=length).collect::<Vec<u8>>();
        let mut actual = IdHasher::default();
        actual.write(&bytes);
        let mut expected = IdHasher::default();
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            expected.write_u64(u64::from_le_bytes(word));
        }
        assert_eq!(actual.finish(), expected.finish());
        for index in 0..bytes.len() {
            let mut changed = bytes.clone();
            changed[index] ^= 1;
            let mut other = IdHasher::default();
            other.write(&changed);
            assert_ne!(actual.finish(), other.finish());
        }
    }
}

#[test]
fn identity_structures_keep_order_and_sequence_length() {
    assert_ne!(hash((0u64, 1u64)), hash((1u64, 0u64)));
    assert_ne!(hash(vec![1u32, 2]), hash(vec![2u32, 1]));
    assert_ne!(hash(vec![1u32]), hash(vec![1u32, 0]));
    assert_ne!(hash((0u32, false)), hash((0u32, true)));
    let mut map = IdHashMap::default();
    assert_eq!(map.hasher().hash_one((1u32, 2u32)), hash((1u32, 2u32)));
    map.insert((1u32, 2u32), 17);
    map.insert((2u32, 1u32), 23);
    assert_eq!(map[&(1, 2)], 17);
    assert_eq!(map[&(2, 1)], 23);
    let mut set = IdHashSet::default();
    assert_eq!(set.hasher().hash_one((1u32, 2u32)), hash((1u32, 2u32)));
    assert!(set.insert((1u32, 2u32)));
    assert!(!set.insert((1u32, 2u32)));
}
