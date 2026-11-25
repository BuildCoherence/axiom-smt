use super::{retained_bytes, Limits, ReferenceCache, MAX_OPERANDS};
use crate::certify::bitblast_ops::{BvOp, BvOpKind, BvParameter, BvParameterizedOperation};
use crate::certify::bitblast_reference::{Node, RefLit, Reference};
use crate::certify::bitblast_work::{Work, WorkError};
use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits};
use std::borrow::Cow;
use std::mem::size_of;

const WORK_LIMIT: usize = 16_000_000;
type Key = (BvParameterizedOperation, usize, Vec<usize>);

fn operation(kind: BvOp, parameter: BvParameter) -> BvParameterizedOperation {
    BvParameterizedOperation {
        kind: BvOpKind::Bv(kind),
        parameter,
    }
}

fn multiplication() -> Key {
    (BvOp::Mul.into(), 6, vec![6, 6])
}

fn fresh(key: &Key, control: &CheckControl) -> (Reference, usize) {
    let mut work = Work::new(control, WORK_LIMIT).unwrap();
    let reference = Reference::build_controlled(key.0, key.1, &key.2, &mut work).unwrap();
    (reference, work.spent())
}

fn cached(
    cache: &mut ReferenceCache,
    key: &Key,
    control: &CheckControl,
    limit: usize,
) -> Result<(Reference, usize, bool), WorkError> {
    let mut work = Work::new(control, limit)?;
    let reference = cache.reference(key.0, key.1, key.2.clone(), &mut work)?;
    let borrowed = matches!(&reference, Cow::Borrowed(_));
    let reference = reference.into_owned();
    Ok((reference, work.spent(), borrowed))
}

#[test]
fn cache_miss_and_hits_preserve_reference_and_logical_work() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let expected = fresh(&key, &control);
    let mut cache = ReferenceCache::default();
    for _ in 0..3 {
        let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
        assert_eq!(reference, expected.0);
        assert_eq!(spent, expected.1);
        assert!(borrowed);
        assert_eq!(cache.built.len(), 1);
    }
    let mut work = Work::new(&control, WORK_LIMIT).unwrap();
    for _ in 0..7 {
        work.step().unwrap();
    }
    cache
        .reference(key.0, key.1, key.2.clone(), &mut work)
        .unwrap();
    assert_eq!(work.spent(), 7 + expected.1);
}

#[test]
fn cache_key_distinguishes_every_reference_input_in_both_orders() {
    let op = operation;
    let pairs = [
        (
            (op(BvOp::RotateLeft, BvParameter::Count(1)), 4, vec![4]),
            (op(BvOp::RotateRight, BvParameter::Count(1)), 4, vec![4]),
        ),
        (
            (op(BvOp::RotateLeft, BvParameter::Count(1)), 4, vec![4]),
            (op(BvOp::RotateLeft, BvParameter::Count(2)), 4, vec![4]),
        ),
        (
            (
                op(BvOp::Extract, BvParameter::Extract { high: 3, low: 0 }),
                4,
                vec![4],
            ),
            (
                op(BvOp::Extract, BvParameter::Extract { high: 3, low: 1 }),
                4,
                vec![4],
            ),
        ),
        (
            (op(BvOp::Repeat, BvParameter::Count(2)), 2, vec![2]),
            (op(BvOp::Repeat, BvParameter::Count(3)), 2, vec![2]),
        ),
        (
            (op(BvOp::ZeroExtend, BvParameter::Count(1)), 2, vec![2]),
            (op(BvOp::ZeroExtend, BvParameter::Count(2)), 2, vec![2]),
        ),
        (
            (op(BvOp::SignExtend, BvParameter::Count(1)), 2, vec![2]),
            (op(BvOp::SignExtend, BvParameter::Count(2)), 2, vec![2]),
        ),
        (
            (
                BvParameterizedOperation {
                    kind: BvOpKind::Bit,
                    parameter: BvParameter::Bit(1),
                },
                4,
                vec![4],
            ),
            (
                BvParameterizedOperation {
                    kind: BvOpKind::Bit,
                    parameter: BvParameter::Bit(2),
                },
                4,
                vec![4],
            ),
        ),
        (
            (op(BvOp::Mul, BvParameter::None), 4, vec![4, 4]),
            (op(BvOp::Mul, BvParameter::None), 3, vec![4, 4]),
        ),
        (
            (op(BvOp::Concat, BvParameter::None), 2, vec![2, 1]),
            (op(BvOp::Concat, BvParameter::None), 2, vec![2, 2]),
        ),
    ];
    let control = CheckControl::new(&CheckLimits::default());
    for (first, second) in pairs {
        assert_ne!(fresh(&first, &control).0, fresh(&second, &control).0);
        for order in [[&first, &second], [&second, &first]] {
            let mut cache = ReferenceCache::default();
            for key in order.into_iter().cycle().take(4) {
                let expected = fresh(key, &control);
                let (reference, spent, borrowed) =
                    cached(&mut cache, key, &control, WORK_LIMIT).unwrap();
                assert_eq!((reference, spent), expected);
                assert!(borrowed);
            }
            assert_eq!(cache.built.len(), 2);
        }
    }
}

#[test]
fn zero_entry_or_byte_limit_uses_uncached_builds() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let expected = fresh(&key, &control);
    for limits in [
        Limits {
            entries: 0,
            bytes: usize::MAX,
        },
        Limits {
            entries: 2,
            bytes: 0,
        },
    ] {
        let mut cache = ReferenceCache {
            limits,
            ..ReferenceCache::default()
        };
        for _ in 0..2 {
            let (reference, spent, borrowed) =
                cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
            assert_eq!((reference, spent), expected);
            assert!(!borrowed);
        }
        assert!(cache.built.is_empty());
        assert_eq!(cache.retained_bytes, 0);
        assert_eq!(cache.built.capacity(), 0);
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn full_cache_preserves_hits_and_builds_new_keys_without_retaining_them() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let other = (BvOp::Add.into(), 6, vec![6, 6]);
    let expected = fresh(&other, &control);
    let mut cache = ReferenceCache {
        limits: Limits {
            entries: 1,
            bytes: usize::MAX,
        },
        ..ReferenceCache::default()
    };
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    let retained = cache.retained_bytes;
    let (reference, spent, borrowed) = cached(&mut cache, &other, &control, WORK_LIMIT).unwrap();
    assert_eq!((reference, spent), expected);
    assert!(!borrowed);
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    assert_eq!(cache.built.len(), 1);
    assert_eq!(cache.retained_bytes, retained);
    cache.limits.entries = 2;
    cache.limits.bytes = retained;
    assert!(!cached(&mut cache, &other, &control, WORK_LIMIT).unwrap().2);
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    assert_eq!(cache.retained_bytes, retained);
}

#[test]
fn oversized_reference_falls_back_without_reserving_cache_storage() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let expected = fresh(&key, &control);
    let mut cache = ReferenceCache {
        limits: Limits {
            entries: 2,
            bytes: 1,
        },
        ..ReferenceCache::default()
    };
    let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
    assert_eq!((reference, spent), expected);
    assert!(!borrowed);
    assert!(cache.built.is_empty());
    assert_eq!(cache.built.capacity(), 0);
    assert_eq!(cache.retained_bytes, 0);
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn retained_capacity_accounting_accepts_exact_limit_and_refuses_one_less() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let (reference, _) = fresh(&key, &control);
    let bytes = retained_bytes(
        reference.nodes.capacity(),
        reference.results.capacity(),
        key.2.len(),
    )
    .unwrap();
    for (limit, retained) in [(bytes - 1, false), (bytes, true)] {
        let mut cache = ReferenceCache {
            limits: Limits {
                entries: 1,
                bytes: limit,
            },
            ..ReferenceCache::default()
        };
        assert_eq!(
            cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2,
            retained
        );
        assert_eq!(cache.retained_bytes, if retained { bytes } else { 0 });
    }
}

#[test]
fn cache_reservation_failure_falls_back_without_poisoning_control() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let expected = fresh(&key, &control);
    let mut cache = ReferenceCache {
        limits: Limits {
            entries: usize::MAX,
            bytes: usize::MAX,
        },
        ..ReferenceCache::default()
    };
    for _ in 0..2 {
        let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
        assert_eq!((reference, spent), expected);
        assert!(!borrowed);
        assert!(cache.built.is_empty());
        assert_eq!(cache.built.capacity(), 0);
        assert_eq!(cache.retained_bytes, 0);
        assert_eq!(control.poll(), Ok(()));
    }
    assert_eq!(fresh(&key, &control), expected);
}

#[test]
fn variadic_records_beyond_operand_limit_bypass_cache() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = (
        BvParameterizedOperation {
            kind: BvOpKind::And,
            parameter: BvParameter::None,
        },
        1,
        vec![1; MAX_OPERANDS + 1],
    );
    let expected = fresh(&key, &control);
    let mut cache = ReferenceCache::default();
    for _ in 0..2 {
        let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
        assert_eq!((reference, spent), expected);
        assert!(!borrowed);
    }
    assert!(cache.built.is_empty());
    assert_eq!(cache.retained_bytes, 0);
    assert_eq!(control.poll(), Ok(()));
    let mut boundary = key;
    boundary.2.pop();
    let expected = fresh(&boundary, &control);
    let (reference, spent, borrowed) = cached(&mut cache, &boundary, &control, WORK_LIMIT).unwrap();
    assert_eq!((reference, spent), expected);
    assert!(borrowed);
    assert_eq!(cache.built.len(), 1);
}

#[test]
fn failed_reference_build_is_not_cached_and_does_not_latch_a_stop() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let mut cache = ReferenceCache::default();
    assert_eq!(
        cached(&mut cache, &key, &control, 0),
        Err(WorkError::BudgetExceeded { limit: 0 })
    );
    assert!(cache.built.is_empty());
    assert_eq!(cache.retained_bytes, 0);
    assert_eq!(control.poll(), Ok(()));
    let expected = fresh(&key, &control);
    let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
    assert_eq!((reference, spent), expected);
    assert!(borrowed);
}

#[test]
fn cached_hit_observes_cancellation_before_reusing_reference() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    let key = multiplication();
    let mut cache = ReferenceCache::default();
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    let mut work = Work::new(&control, WORK_LIMIT).unwrap();
    token.cancel();
    assert_eq!(
        cache
            .reference(key.0, key.1, key.2.clone(), &mut work)
            .unwrap_err(),
        WorkError::Stopped(StopReason::Cancelled),
    );
    assert_eq!(cache.built.len(), 1);
}

#[test]
fn cached_hit_observes_memory_pressure_before_reusing_reference() {
    use crate::__runtime::{AccountingScope, MemoryGovernor, PRESSURE};
    use crate::check_control::ResourceKind;
    use std::sync::atomic::Ordering;

    let governor =
        MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, || {
            Ok(false)
        });
    let resources = governor.resources();
    let signal = resources.pressure_flag();
    let control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources));
    let key = multiplication();
    let mut cache = ReferenceCache::default();
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    let mut work = Work::new(&control, WORK_LIMIT).unwrap();
    signal.store(PRESSURE, Ordering::Relaxed);
    let result = cache.reference(key.0, key.1, key.2.clone(), &mut work);
    signal.store(0, Ordering::Relaxed);
    assert_eq!(
        result.unwrap_err(),
        WorkError::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory)),
    );
    assert_eq!(cache.built.len(), 1);
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory)),
    );
}

#[test]
fn retained_byte_calculation_checks_products_and_sums() {
    assert_eq!(retained_bytes(0, 0, 0), Some(0));
    assert_eq!(
        retained_bytes(3, 2, 4),
        Some(3 * size_of::<Node>() + 2 * size_of::<RefLit>() + 4 * size_of::<usize>())
    );
    for counts in [(usize::MAX, 0, 0), (0, usize::MAX, 0), (0, 0, usize::MAX)] {
        assert_eq!(retained_bytes(counts.0, counts.1, counts.2), None);
    }
    assert_eq!(
        retained_bytes(
            usize::MAX / size_of::<Node>(),
            usize::MAX / size_of::<RefLit>(),
            0
        ),
        None
    );
}

#[test]
fn warm_cache_matches_fresh_error_and_partial_work_at_every_budget() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let fresh_at = |limit, prefix| {
        let mut work = Work::new(&control, limit).unwrap();
        for _ in 0..prefix {
            work.step().unwrap();
        }
        let result = Reference::build_controlled(key.0, key.1, &key.2, &mut work);
        (result, work.spent())
    };
    let (mut low, mut high) = (0, WORK_LIMIT);
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if fresh_at(middle, 0).0.is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let mut cache = ReferenceCache::default();
    assert!(cached(&mut cache, &key, &control, WORK_LIMIT).unwrap().2);
    for prefix in [0, 7] {
        for budget in 0..=high + 1 {
            let limit = prefix + budget;
            let expected = fresh_at(limit, prefix);
            let mut work = Work::new(&control, limit).unwrap();
            for _ in 0..prefix {
                work.step().unwrap();
            }
            let result = cache
                .reference(key.0, key.1, key.2.clone(), &mut work)
                .map(Cow::into_owned);
            assert_eq!(
                (result, work.spent()),
                expected,
                "prefix={prefix}, budget={budget}"
            );
        }
    }
    assert_eq!(cache.built.len(), 1);
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn retained_total_near_integer_limit_falls_back_without_wrapping() {
    let control = CheckControl::new(&CheckLimits::default());
    let key = multiplication();
    let expected = fresh(&key, &control);
    let mut cache = ReferenceCache {
        retained_bytes: usize::MAX - 1,
        limits: Limits {
            entries: 2,
            bytes: usize::MAX,
        },
        ..ReferenceCache::default()
    };
    let (reference, spent, borrowed) = cached(&mut cache, &key, &control, WORK_LIMIT).unwrap();
    assert_eq!((reference, spent), expected);
    assert!(!borrowed);
    assert!(cache.built.is_empty());
    assert_eq!(cache.retained_bytes, usize::MAX - 1);
    assert_eq!(control.poll(), Ok(()));
}
