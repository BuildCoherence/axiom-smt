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
    for bits in [64, 128] {
        let hashes = (0..bits)
            .map(|bit| {
                if bits == 64 {
                    hash(1u64 << bit)
                } else {
                    hash(1u128 << bit)
                }
            })
            .collect::<collections::HashSet<_>>();
        assert_eq!(hashes.len(), bits);
    }
    for value in [0, 1, 255, 256, 65535, u32::MAX as u64, u64::MAX] {
        let expected = hash(value);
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
}

#[test]
fn byte_writes_preserve_full_chunks_partial_tails_and_length() {
    for length in 0..=257 {
        let bytes = (0..length).map(|index| index as u8).collect::<Vec<_>>();
        let hashed = hash(&bytes);
        for index in 0..bytes.len() {
            let mut changed = bytes.clone();
            changed[index] ^= 1;
            assert_ne!(hashed, hash(&changed), "length={length} index={index}");
        }
        let mut extended = bytes.clone();
        extended.push(0);
        assert_ne!(hashed, hash(&extended));
        let mut direct = IdHasher::default();
        direct.write(&bytes);
        let finished = direct.finish();
        assert_eq!(direct.finish(), finished);
        direct.write_u64(17);
        assert_ne!(direct.finish(), finished);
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

#[test]
fn randomized_keys_defeat_the_fixed_polynomial_collision_family() {
    const OLD_MULTIPLIER: u64 = 0x9e37_79b1_85eb_ca87;
    const COUNT: i64 = 256;
    let mut coefficients = [0i64; 33];
    let mut binomial = 1;
    for index in 0..=16 {
        coefficients[index * 2] = if index % 2 == 0 { binomial } else { -binomial };
        if index < 16 {
            binomial = binomial * (16 - index as i64) / (index as i64 + 1);
        }
    }
    // (M² - 1)^16 is zero modulo 2^64 for every odd multiplier M.
    let keys = (0..COUNT)
        .map(|t| {
            coefficients
                .map(|c| (12870 * COUNT + t * c) as u64)
                .to_vec()
        })
        .collect::<Vec<_>>();
    let old_states = keys
        .iter()
        .map(|key| {
            key.iter().fold(0u64, |state, &word| {
                state.wrapping_add(word).wrapping_mul(OLD_MULTIPLIER)
            })
        })
        .collect::<collections::HashSet<_>>();
    assert_eq!(
        old_states.len(),
        1,
        "fixture must collide with the old recurrence"
    );
    let mut signatures = collections::HashSet::new();
    for _ in 0..4 {
        let seed = Box::leak(Box::new(Seed::random()));
        let hashes = keys
            .iter()
            .map(|key| {
                let mut hasher = IdHasher {
                    buffer: seed.initial,
                    seed,
                    pad: seed.pad,
                    zero: seed.zero,
                };
                (1u32, key).hash(&mut hasher);
                hasher.finish()
            })
            .collect::<Vec<_>>();
        assert_eq!(
            hashes.iter().collect::<collections::HashSet<_>>().len(),
            COUNT as usize
        );
        assert!(
            signatures.insert(hashes),
            "fresh random keys must change the family hashes"
        );
    }
    let mut map = IdentityHashMap::default();
    for (index, key) in keys.iter().enumerate() {
        map.insert((1u32, key.clone()), index);
    }
    assert_eq!(map.len(), COUNT as usize);
    assert_eq!(
        keys.iter()
            .map(|key| map.hasher().hash_one((1u32, key)))
            .collect::<collections::HashSet<_>>()
            .len(),
        COUNT as usize
    );
    for (index, key) in keys.iter().enumerate() {
        assert_eq!(map.get(&(1u32, key.clone())), Some(&index));
    }
}

#[test]
fn process_key_is_stable_across_maps_clones_and_threads() {
    let key = (1u32, vec![3u64, 8, 21]);
    let expected = hash(&key);
    let mut map = IdHashMap::default();
    map.insert(key.clone(), 17);
    assert_eq!(map.hasher().hash_one(&key), expected);
    let clone = map.clone();
    assert_eq!(clone[&key], 17);
    assert_eq!(clone.hasher().hash_one(&key), expected);
    std::thread::spawn(move || {
        assert_eq!(clone[&key], 17);
        assert_eq!(hash(&key), expected);
    })
    .join()
    .unwrap();
    assert_eq!(hash(0u64), 0);
}
