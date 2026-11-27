//! The store's interner on values whose hashes all collide.

use super::Interner;
use std::hash::{Hash, Hasher};

/// A value whose hash is the same for every value.
#[derive(Debug, Eq, PartialEq)]
struct Colliding(u32);

impl Hash for Colliding {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

#[test]
fn values_of_one_hash_keep_their_own_ids() {
    let mut interner = Interner::default();
    let ids: Vec<_> = (0..4)
        .map(|value| interner.intern(Colliding(value)).unwrap())
        .collect();
    assert_eq!(ids, [0, 1, 2, 3]);
    for value in (0..4).rev() {
        assert_eq!(interner.intern(Colliding(value)), Ok(value));
        assert_eq!(interner[value as usize], Colliding(value));
    }
}
