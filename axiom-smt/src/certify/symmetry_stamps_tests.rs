use super::*;
use crate::certify::schema::FreshTermId;
use crate::term::Term;

#[test]
fn a_failed_frontier_walk_does_not_hide_leaves_on_retry() {
    use super::super::{associative_leaves, QfUfOrbitCanonicalScratchV1};
    use crate::session::Session;
    let session = Session::new();
    let sort = session.bool_sort();
    let root = original(9, 7, 1, 0);
    let first = original(9, 7, 1, 1);
    let second = original(9, 7, 1, 2);
    let term = |reference| {
        Some(OrbitTerm {
            operator: if reference == root {
                Operator::And
            } else {
                Operator::BoolConst(true)
            },
            sort,
            arguments: if reference == root {
                vec![first, second]
            } else {
                vec![]
            }
            .into_iter(),
        })
    };
    let missing = |reference| {
        if reference == first {
            None
        } else {
            term(reference)
        }
    };
    let mut scratch = QfUfOrbitCanonicalScratchV1::default();
    assert_eq!(
        associative_leaves(root, Operator::And, &missing, &mut scratch),
        Err(CertificateError::InvalidSymmetryWitness)
    );
    let start = associative_leaves(root, Operator::And, &term, &mut scratch).unwrap();
    assert_eq!(&scratch.frontier_arguments[start..], &[second, first]);
    scratch.frontier_generation = usize::MAX;
    scratch.frontiers.clear();
    let start = associative_leaves(root, Operator::And, &term, &mut scratch).unwrap();
    assert_eq!(&scratch.frontier_arguments[start..], &[second, first]);
    assert_eq!(scratch.frontier_generation, 1);
}

#[test]
fn adjacent_incarnations_remain_distinct_in_one_dense_slot() {
    let mut stamps = TermStamps::default();
    let first = original(9, 7, 2, 0);
    let next = original(9, 7, 3, 0);
    assert_eq!(stamps.insert_current(first, 11), None);
    assert_eq!(stamps.insert_current(next, 13), None);
    assert_eq!(stamps.insert_current(first, 17), Some(11));
    assert_eq!(stamps.insert_current(next, 19), Some(13));
    assert_eq!(stamps.len(), 2);
}

#[test]
fn stamp_incarnations_share_indices_without_sharing_marks() {
    let mut stamps = TermStamps::default();
    let keys = [
        original(9, 7, 1, 0),
        original(9, 7, 3, 0),
        original(9, 7, 2, 0),
    ];
    for (index, key) in keys.into_iter().enumerate() {
        assert_eq!(stamps.insert_current(key, index + 1), None);
    }
    for (index, key) in keys.into_iter().enumerate().rev() {
        assert_eq!(stamps.insert_current(key, index + 11), Some(index + 1));
    }
    assert_eq!(stamps.len(), keys.len());
}

#[test]
fn dense_admission_uses_the_current_distinct_key_budget() {
    let mut stamps = TermStamps::default();
    let boundary = TermRef::Fresh(FreshTermId::new(511));
    assert_eq!(stamps.insert_current(boundary, 1), None);
    assert_eq!(stamps.dense.len(), 1024);
    assert!(stamps.sparse.is_empty());
    let next = original(5, 7, 9, 515);
    assert_eq!(stamps.insert_current(next, 2), None);
    assert_eq!(stamps.dense.len(), 1031);
    assert!(stamps.sparse.is_empty());
    assert_eq!(stamps.len(), 2);
}

fn original(context: u64, generation: u64, incarnation: u64, index: u32) -> TermRef {
    TermRef::Original(Term::from_identity_key((
        context,
        generation,
        incarnation,
        index,
    )))
}

#[test]
fn stamps_keep_full_identities_and_previous_generations() {
    let mut stamps = TermStamps::default();
    let keys = [
        original(1, 1, 1, 3),
        original(2, 1, 1, 3),
        original(1, 2, 1, 3),
        original(1, 1, 2, 3),
        TermRef::Fresh(FreshTermId::new(3)),
        original(1, 1, 1, u32::MAX),
        TermRef::Fresh(FreshTermId::new(u32::MAX)),
    ];
    for (index, &key) in keys.iter().enumerate() {
        assert_eq!(stamps.insert(key, index), None);
        assert_eq!(stamps.len(), index + 1);
    }
    for (index, &key) in keys.iter().enumerate().rev() {
        assert_eq!(stamps.insert(key, index + 9), Some(index));
        assert_eq!(stamps.insert(key, index + 10), Some(index + 9));
    }
    assert_eq!(stamps.len(), keys.len());
    assert_eq!(stamps.dense.len(), 8);
    assert_eq!(stamps.sparse.len(), 5);
}

#[test]
fn clearing_stamps_removes_dense_sparse_and_count_state() {
    let mut stamps = TermStamps::default();
    let keys = [
        original(1, 1, 1, 0),
        original(2, 1, 1, 0),
        original(1, 1, 1, u32::MAX),
    ];
    for key in keys {
        stamps.insert(key, 1);
    }
    let capacity = stamps.dense.capacity();
    stamps.clear();
    assert_eq!(stamps.len(), 0);
    assert_eq!(stamps.dense.capacity(), capacity);
    for (index, key) in keys.into_iter().enumerate() {
        assert_eq!(stamps.insert(key, 1), None);
        assert_eq!(stamps.len(), index + 1);
    }
}

#[test]
fn clearing_stamps_admits_a_new_original_context_and_generation() {
    let mut stamps = TermStamps::default();
    let first = original(1, 2, 3, 0);
    let next = original(4, 5, 6, 0);
    assert_eq!(stamps.insert(first, 1), None);
    stamps.clear();
    assert_eq!(stamps.insert(next, 1), None);
    assert_eq!(stamps.insert(next, 2), Some(1));
    assert_eq!(stamps.dense_count, 1);
    assert!(stamps.sparse.is_empty());
}

#[test]
fn sparse_context_indices_use_the_bounded_dense_budget() {
    let mut stamps = TermStamps::default();
    let anchor = original(1, 2, 3, 0);
    stamps.insert(anchor, 1);
    let index = ((INITIAL_SLOTS + SLOTS_PER_TERM - 1) / IDENTITY_SLOTS) as u32;
    let next = original(1, 2, 3, index);
    assert_eq!(stamps.insert(next, 1), None);
    assert_eq!(stamps.insert(next, 2), Some(1));
    assert_eq!(stamps.dense_count, 2);
    assert!(stamps.sparse.is_empty());
}

#[test]
fn sparse_stamps_migrate_without_losing_the_previous_stamp() {
    let mut stamps = TermStamps::default();
    let sparse = original(1, 1, 1, (INITIAL_SLOTS / 2) as u32);
    assert_eq!(stamps.insert(sparse, 7), None);
    assert_eq!(stamps.sparse.len(), 1);
    assert_eq!(stamps.insert(original(1, 1, 1, 0), 3), None);
    assert_eq!(stamps.insert(sparse, 8), Some(7));
    assert_eq!(stamps.insert(sparse, 9), Some(8));
    assert_eq!(stamps.sparse.len(), 0);
    assert_eq!(stamps.len(), 2);
}

#[test]
fn stamp_operations_match_the_identity_map_across_resets() {
    let mut stamps = TermStamps::default();
    let mut reference = HashMap::default();
    let mut random = 17u64;
    for round in 0..20_000 {
        random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
        let key = match random & 3 {
            0 => TermRef::Fresh(FreshTermId::new((random >> 32) as u32 % 2048)),
            1 => original(
                random % 5,
                random % 7,
                random % 11,
                (random >> 32) as u32 % 2048,
            ),
            _ => original(1, 1, 1, (random >> 32) as u32),
        };
        assert_eq!(stamps.insert(key, round), reference.insert(key, round));
        assert_eq!(stamps.len(), reference.len());
        assert!(stamps.dense.len() <= stamps.len() * SLOTS_PER_TERM + INITIAL_SLOTS);
        if round % 997 == 0 {
            stamps.clear();
            reference.clear();
        }
    }
}
