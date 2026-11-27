use super::test_support::*;
use super::*;
use crate::check_control::CheckControl;
use crate::query::{CancellationToken, CheckLimits};

fn incomplete(bound: ArrayBound, operation: ArrayOperation) -> ArrayRefusal {
    ArrayRefusal::Incomplete { bound, operation }
}

#[test]
fn exact_instance_formula_includes_same_index_and_witnesses() {
    let mut f = Fixture::new();
    let store = f.store(f.a, f.i);
    let read = f.select(f.a, f.j);
    let equality = f.context.equal(store, f.b).unwrap();
    let shape = f.check(&[read, equality]);
    assert_eq!(shape.instances, 4);
    assert_eq!(
        shape.indices,
        vec![IndexSet {
            sort: f.roles.index,
            terms: vec![f.i, f.j],
            witnesses: 1
        }]
    );
    assert_eq!(
        shape.arrays[0].pairs,
        vec![ArrayPair {
            left: f.b,
            right: store
        }]
    );
}

#[test]
fn lemma_bound_is_inclusive_and_one_over_is_incomplete() {
    small_stack(|| {
        let mut f = Fixture::new();
        let store = f.store(f.a, f.i);
        let equality = f.context.equal(store, f.b).unwrap();
        for (limit, expected) in [
            (3, Ok(3)),
            (
                2,
                Err(incomplete(
                    ArrayBound::Lemmas,
                    ArrayOperation::InstanceCount,
                )),
            ),
        ] {
            let budget = ArrayBudget {
                lemmas: limit,
                nodes: 6,
            };
            let result = admit(
                &f.context,
                &[equality],
                &[],
                &[f.roles],
                &budget,
                &CheckControl::new(&CheckLimits::default()),
            )
            .map(|shape| shape.instances);
            assert_eq!(result, expected);
        }
    });
}

#[test]
fn node_bound_is_inclusive_and_one_over_is_incomplete() {
    small_stack(|| {
        let f = Fixture::new();
        for (limit, expected) in [
            (1, Ok(1)),
            (
                0,
                Err(incomplete(ArrayBound::Nodes, ArrayOperation::Admission)),
            ),
        ] {
            let budget = ArrayBudget {
                nodes: limit,
                ..ArrayBudget::default()
            };
            let result = admit(
                &f.context,
                &[f.a],
                &[],
                &[f.roles],
                &budget,
                &CheckControl::new(&CheckLimits::default()),
            )
            .map(|shape| shape.nodes);
            assert_eq!(result, expected);
        }
    });
}

#[test]
fn already_stopped_precedes_zero_budget_and_bad_roles() {
    small_stack(|| {
        let f = Fixture::new();
        let token = CancellationToken::new();
        token.cancel();
        let control = CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: Some(token),
        });
        let mut roles = f.roles;
        roles.store = roles.select;
        assert_eq!(
            admit(
                &f.context,
                &[f.a],
                &[],
                &[roles],
                &ArrayBudget {
                    nodes: 0,
                    lemmas: 0
                },
                &control
            ),
            Err(ArrayRefusal::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        );
    });
}

#[test]
fn cancellation_during_term_traversal_is_observed() {
    let mut f = Fixture::new();
    let mut term = f.a;
    for _ in 0..40 {
        term = f.store(term, f.i);
    }
    let token = CancellationToken::new();
    let cancel = token.clone();
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = calls.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::MAX),
            cancellation: Some(token),
        },
        move || {
            observed.set(observed.get() + 1);
            if observed.get() == 40 {
                cancel.cancel();
            }
            std::time::Duration::ZERO
        },
    );
    assert_eq!(
        admit(
            &f.context,
            &[term],
            &[],
            &[f.roles],
            &ArrayBudget::default(),
            &control
        ),
        Err(ArrayRefusal::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    );
    assert_eq!(calls.get(), 40);
}

#[test]
fn timeout_at_last_counting_poll_cannot_publish_shape() {
    small_stack(|| {
        let mut f = Fixture::new();
        let term = f.store(f.a, f.i);
        let calls = std::cell::Cell::new(0);
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                calls.set(calls.get() + 1);
                if calls.get() < 32 {
                    std::time::Duration::ZERO
                } else {
                    std::time::Duration::from_secs(1)
                }
            },
        );
        assert_eq!(
            admit(
                &f.context,
                &[term],
                &[],
                &[f.roles],
                &ArrayBudget::default(),
                &control
            ),
            Err(ArrayRefusal::Stopped(
                crate::check_control::StopReason::TimedOut
            )),
        );
    });
}

#[test]
fn timeout_with_pair_collection_cannot_publish_shape() {
    let mut f = Fixture::new();
    let equality = f.context.equal(f.a, f.b).unwrap();
    let calls = std::cell::Cell::new(0);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            calls.set(calls.get() + 1);
            if calls.get() < 33 {
                std::time::Duration::ZERO
            } else {
                std::time::Duration::from_secs(1)
            }
        },
    );
    assert_eq!(
        admit(
            &f.context,
            &[equality],
            &[],
            &[f.roles],
            &ArrayBudget::default(),
            &control
        ),
        Err(ArrayRefusal::Stopped(
            crate::check_control::StopReason::TimedOut
        )),
    );
}

#[test]
fn different_index_sorts_keep_witnesses_separate() {
    let mut f = Fixture::new();
    let array = f.context.fresh_sort("B").unwrap();
    let index = f.context.fresh_sort("J").unwrap();
    let second = roles(&mut f.context, array, index, f.roles.element);
    let b = constant(&mut f.context, "b2", array);
    let c = constant(&mut f.context, "c2", array);
    let equality = f.context.equal(b, c).unwrap();
    let store = f.store(f.a, f.i);
    let shape = check(&f.context, &[store, equality], &[f.roles, second]).unwrap();
    assert_eq!(
        shape.indices,
        vec![
            IndexSet {
                sort: f.roles.index,
                terms: vec![f.i],
                witnesses: 0
            },
            IndexSet {
                sort: index,
                terms: vec![],
                witnesses: 1
            },
        ]
    );
    assert_eq!(shape.instances, 2);
}

#[test]
fn overflow_is_the_same_typed_lemma_refusal() {
    for inputs in [
        (0, 1, u64::MAX, 1),
        (0, 2, u64::MAX, 0),
        (0, u64::MAX, 2, 0),
        (0, 1, 0, u64::MAX / 2 + 1),
        (u64::MAX, 1, 1, 0),
    ] {
        let total = super::admit::count_group(inputs.0, inputs.1, inputs.2, inputs.3);
        assert_eq!(
            checked_total(
                total,
                u64::MAX,
                ArrayBound::Lemmas,
                ArrayOperation::InstanceCount
            ),
            Err(incomplete(
                ArrayBound::Lemmas,
                ArrayOperation::InstanceCount
            ))
        );
    }
    assert_eq!(super::admit::count_group(0, 1, 1, 1), Some(3));
}

#[test]
fn ten_thousand_deep_store_chain_fits_unique_node_budget() {
    small_stack(|| {
        let mut f = Fixture::new();
        let mut term = f.a;
        for number in 0..10_000 {
            let index = constant(&mut f.context, &format!("index{number}"), f.roles.index);
            term = f.store(term, index);
        }
        let budget = ArrayBudget {
            nodes: 20_002,
            lemmas: 100_010_000,
        };
        let shape = admit(
            &f.context,
            &[term],
            &[],
            &[f.roles],
            &budget,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(shape.nodes, 20_002);
        assert_eq!(shape.arrays[0].terms.len(), 10_001);
        assert_eq!(shape.arrays[0].stores.len(), 10_000);
        assert_eq!(shape.indices[0].terms.len(), 10_000);
        assert_eq!(shape.instances, 100_000_000);
    });
}

#[test]
fn forty_shared_levels_fit_unique_node_budget() {
    small_stack(|| {
        let mut f = Fixture::new();
        let mut term = f.context.equal(f.a, f.b).unwrap();
        for _ in 0..40 {
            term = f.context.and(&[term, term]).unwrap();
        }
        let budget = ArrayBudget {
            nodes: 43,
            lemmas: 1,
        };
        let shape = admit(
            &f.context,
            &[term],
            &[],
            &[f.roles],
            &budget,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(shape.nodes, 43);
        assert_eq!(
            contents(shape),
            f.expected(
                &[f.a, f.b],
                &[],
                &[],
                &[ArrayPair {
                    left: f.a,
                    right: f.b
                }],
                &[],
                1
            )
        );
    });
}

#[test]
fn array_sorts_with_shared_index_sort_share_witnesses_and_indices() {
    let mut f = Fixture::new();
    let array = f.context.fresh_sort("B").unwrap();
    let second = roles(&mut f.context, array, f.roles.index, f.roles.element);
    let b = constant(&mut f.context, "b2", array);
    let c = constant(&mut f.context, "c2", array);
    let store = f.store(f.a, f.i);
    let read = f.context.apply(second.select, &[b, f.j]).unwrap();
    let equality = f.context.equal(b, c).unwrap();
    let shape = check(&f.context, &[store, read, equality], &[f.roles, second]).unwrap();
    assert_eq!(
        shape.indices,
        vec![IndexSet {
            sort: f.roles.index,
            terms: vec![f.i, f.j],
            witnesses: 1
        }]
    );
    assert_eq!(shape.instances, 4);
}

#[test]
fn pair_expansion_refuses_before_exceeding_the_lemma_bound() {
    let mut f = Fixture::new();
    let distinct = f.context.distinct(&[f.a, f.b, f.c, f.d]).unwrap();
    let budget = ArrayBudget {
        lemmas: 5,
        ..ArrayBudget::default()
    };
    assert_eq!(
        admit(
            &f.context,
            &[distinct],
            &[],
            &[f.roles],
            &budget,
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(incomplete(
            ArrayBound::Lemmas,
            ArrayOperation::InstanceCount
        ))
    );
}

#[test]
fn default_budget_covers_the_library_maximum() {
    let budget = ArrayBudget::default();
    assert_eq!(budget.lemmas, DEFAULT_LEMMA_BOUND);
    assert_eq!(budget.nodes, DEFAULT_NODE_BOUND);
    assert!(budget.lemmas > 21_841);
}

#[test]
fn pair_bound_precedes_later_timeout() {
    small_stack(|| {
        let mut f = Fixture::new();
        let equality = f.context.equal(f.a, f.b).unwrap();
        let calls = std::cell::Cell::new(0);
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                calls.set(calls.get() + 1);
                if calls.get() < 24 {
                    std::time::Duration::ZERO
                } else {
                    std::time::Duration::from_secs(1)
                }
            },
        );
        assert_eq!(
            admit(
                &f.context,
                &[equality],
                &[],
                &[f.roles],
                &ArrayBudget {
                    lemmas: 0,
                    ..ArrayBudget::default()
                },
                &control
            ),
            Err(incomplete(
                ArrayBound::Lemmas,
                ArrayOperation::InstanceCount
            )),
        );
    });
}

#[test]
fn duplicate_pairs_spend_one_witness_at_the_bound() {
    small_stack(|| {
        let mut f = Fixture::new();
        let ab = f.context.equal(f.a, f.b).unwrap();
        let ba = f.context.equal(f.b, f.a).unwrap();
        let distinct = f.context.distinct(&[f.b, f.a]).unwrap();
        let shape = admit(
            &f.context,
            &[ab, ba, distinct],
            &[],
            &[f.roles],
            &ArrayBudget {
                lemmas: 1,
                ..ArrayBudget::default()
            },
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(shape.instances, 1);
        assert_eq!(
            shape.arrays[0].pairs,
            vec![ArrayPair {
                left: f.a,
                right: f.b
            }]
        );
    });
}
