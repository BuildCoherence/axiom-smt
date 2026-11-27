use super::*;
use crate::query::CheckLimits;

#[test]
fn select_returns_the_latest_matching_store_and_skips_concrete_misses() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let array = b.variable(0, Sort::Array(8, 8));
    let one = b.literal(1, 8);
    let two = b.literal(2, 8);
    let old = b.literal(41, 8);
    let value = b.literal(42, 8);
    let stores = b.store(b.store(b.store(array, one, old), one, value), two, old);
    assert_eq!(b.select(stores, one, 8, &control).unwrap(), value);
    assert_eq!(
        b.select(stores, b.decimal("01".into(), 8), 8, &control)
            .unwrap(),
        value
    );
    let read = b.select(stores, b.literal(3, 8), 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == array));
}

#[test]
fn select_preserves_symbolic_barriers_but_matches_the_same_index() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let array = b.variable(0, Sort::Array(8, 8));
    let index = b.variable(1, Sort::Bits(8));
    let value = b.literal(42, 8);
    let store = b.store(array, index, value);
    assert_eq!(b.select(store, index, 8, &control).unwrap(), value);
    let read = b.select(store, b.literal(1, 8), 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == store));
}

#[test]
fn select_skips_conditional_indices_only_when_every_leaf_is_distinct() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let array = b.variable(0, Sort::Array(8, 8));
    let condition = b.variable(1, Sort::Bool);
    let one = b.literal(1, 8);
    let two = b.literal(2, 8);
    let index = b.op(Op::Ite, &[condition, one, b.literal(0, 8)]);
    let store = b.store(array, index, b.literal(42, 8));
    let read = b.select(store, two, 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == array));
    let read = b.select(store, one, 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == store));
    let nested = b.op(Op::Ite, &[condition, index, b.literal(3, 8)]);
    let store = b.store(array, nested, b.literal(42, 8));
    let read = b.select(store, two, 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == array));
    let symbolic = b.op(Op::Ite, &[condition, one, b.variable(2, Sort::Bits(8))]);
    let store = b.store(array, symbolic, b.literal(42, 8));
    let read = b.select(store, two, 8, &control).unwrap();
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == store));
}

#[test]
fn conditional_index_proofs_keep_the_residual_when_local_bounds_end() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let condition = b.variable(0, Sort::Bool);
    let one = b.literal(1, 8);
    let index = b.op(Op::Ite, &[condition, one, b.literal(0, 8)]);
    let nodes = b.nodes.borrow();
    let mut remaining = 1;
    assert!(!Blast::distinct_indices(&nodes, one, index, &mut remaining, &control).unwrap());
    assert_eq!(remaining, 0);
}

#[test]
fn conditional_index_proofs_bound_the_pending_stack_and_refuse_malformed_nodes() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let condition = b.variable(0, Sort::Bool);
    let one = b.literal(1, 8);
    let two = b.literal(2, 8);
    let mut index = one;
    for _ in 0..65 {
        index = b.op(Op::Ite, &[condition, one, index]);
    }
    let malformed = b.intern(Kind::Apply(Op::Ite, vec![condition, one]), Some(8));
    let symbolic = b.variable(1, Sort::Bits(8));
    let invalid = b.decimal("invalid".into(), 8);
    let wide = b.decimal("1".into(), 129);
    let other_width = b.literal(1, 16);
    let other_symbol = b.variable(2, Sort::Bits(8));
    let conditional = b.op(Op::Ite, &[condition, one, b.literal(0, 8)]);
    let nodes = b.nodes.borrow();
    for other in [index, malformed, symbolic, invalid, wide, other_width] {
        let mut remaining = 1024;
        assert!(!Blast::distinct_indices(&nodes, two, other, &mut remaining, &control).unwrap());
    }
    let mut remaining = 1024;
    assert!(
        !Blast::distinct_indices(&nodes, symbolic, other_symbol, &mut remaining, &control).unwrap()
    );
    let mut remaining = 1024;
    assert!(Blast::distinct_indices(&nodes, conditional, two, &mut remaining, &control).unwrap());
    let mut remaining = 1024;
    let sliced = control.within_work(1);
    assert!(Blast::distinct_indices(&nodes, conditional, two, &mut remaining, &sliced).is_err());
}

#[test]
fn select_chain_work_leaves_a_residual_and_observes_cancellation() {
    let b = Blast::default();
    let control = CheckControl::new(&CheckLimits::default());
    let array = b.variable(0, Sort::Array(16, 8));
    let mut stores = array;
    for index in 0..1025 {
        stores = b.store(stores, b.literal(index, 16), b.literal(42, 8));
    }
    let read = b.select(stores, b.literal(2000, 16), 8, &control).unwrap();
    let first = b.store(array, b.literal(0, 16), b.literal(42, 8));
    assert!(matches!(b.nodes.borrow()[read.index], Kind::Select(a, _) if a == first));
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(cancellation),
    });
    assert!(b.select(stores, b.literal(2000, 16), 8, &stopped).is_err());
}
