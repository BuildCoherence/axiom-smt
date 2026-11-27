//! The stop control and the work budget reach the new kinds: a stopped control halts inside
//! a long concat chain, a budget exhausts inside a single repeat node, a budget exhausts
//! mid distinct-pair charging, and deep chains of extracts and concats run on a small stack
//! (no recursion on depth).

use super::super::*;
use super::{control, int_all_ones, int_one, int_pow2, stopped_control, Cb};
use crate::query::CheckLimits;

/// The cost of one node of a concat chain: node `i` has width `i + 1` (a width-1 constant
/// concatenated with the width-`i` previous node).
fn chain_node_cost(i: usize) -> usize {
    1 + (i + 1) / 64
}

/// A concat chain of `depth` nodes: node 0 is a width-1 constant, node `i > 0` concatenates
/// node `i - 1` with node 0. Node `i` has width `i + 1`.
fn build_concat_chain(builder: &mut Cb, depth: usize) -> u32 {
    let first = builder.const_word(1, 1);
    let mut prev = first;
    for i in 1..depth {
        prev = builder.op(
            BvKind::Concat,
            BvSort::BitVec {
                width: i as u32 + 1,
            },
            &[prev, first],
            BvPayload::None,
        );
    }
    prev
}

#[test]
fn a_stopped_control_halts_mid_concat_chain() {
    let depth = 10_000;
    let mut b = Cb::new();
    let last = build_concat_chain(&mut b, depth);
    let expected = b.const_word_int(depth as u32, int_all_ones(depth as u32));
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[last, expected],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    let outcome = evaluate(&problem, &stopped_control(), usize::MAX);
    assert_eq!(outcome, BvEvalResult::Stopped(StopReason::Cancelled));
}

#[test]
fn a_budget_exhausts_mid_concat_chain() {
    let depth = 10_000;
    let horizon = 5_000usize;
    // The exact work of the first `horizon` nodes: the charge is refused the moment the
    // bound would be exceeded, so a budget of exactly this exhausts at node `horizon`.
    let budget: usize = (0..horizon).map(chain_node_cost).sum();
    let mut b = Cb::new();
    let last = build_concat_chain(&mut b, depth);
    let expected = b.const_word_int(depth as u32, int_all_ones(depth as u32));
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[last, expected],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    let outcome = evaluate(&problem, &control(), budget);
    assert_eq!(
        outcome,
        BvEvalResult::Incomplete {
            node: horizon as u32,
            reason: BvIncompleteReason::Bound {
                bound: budget,
                operation: BvKind::Concat,
            },
        },
    );
}

#[test]
fn a_budget_exhausts_inside_a_repeat_node() {
    // Node 0: a width-4 constant (cost 1). Node 1: repeat count 1000, result width 4000
    // (cost 1 + 4000 / 64 = 63). A budget of 1 exhausts at the repeat node.
    let mut b = Cb::new();
    b.const_word(4, 15);
    let repeated = b.op(
        BvKind::Repeat,
        BvSort::BitVec { width: 4000 },
        &[0],
        BvPayload::RepeatCount(1000),
    );
    let expected = b.const_word_int(4000, int_all_ones(4000));
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[repeated, expected],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    let outcome = evaluate(&problem, &control(), 1);
    assert_eq!(
        outcome,
        BvEvalResult::Incomplete {
            node: 1,
            reason: BvIncompleteReason::Bound {
                bound: 1,
                operation: BvKind::Repeat,
            },
        },
    );
}

#[test]
fn a_budget_exhausts_mid_distinct_pair_charging() {
    // 100 width-8 constants (cost 1 each), then a distinct over all of them: pair cost 1,
    // 4950 pairs. A budget of 100 + 500 exhausts after 500 pair charges at the distinct.
    let n = 100usize;
    let mut b = Cb::new();
    for v in 0..n {
        b.const_word(8, v as u64);
    }
    let args: Vec<u32> = (0..n as u32).collect();
    let root = b.op(BvKind::Distinct, BvSort::Boolean, &args, BvPayload::None);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    let budget = n + 500;
    let outcome = evaluate(&problem, &control(), budget);
    assert_eq!(
        outcome,
        BvEvalResult::Incomplete {
            node: n as u32,
            reason: BvIncompleteReason::Bound {
                bound: budget,
                operation: BvKind::Distinct,
            },
        },
    );
}

#[test]
fn ten_thousand_nested_extracts_run_on_a_small_stack() {
    // Every extract keeps the full width 65 (high = 64, low = 0), so the value is unchanged
    // down the chain: the last node equals the first constant.
    let depth = 10_000;
    let mut b = Cb::new();
    let value = int_pow2(64) + int_one();
    let first = b.const_word_int(65, value.clone());
    let mut prev = first;
    for _ in 0..depth {
        prev = b.op(
            BvKind::Extract,
            BvSort::BitVec { width: 65 },
            &[prev],
            BvPayload::Extract { high: 64, low: 0 },
        );
    }
    let expected = b.const_word_int(65, value);
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[prev, expected],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);

    let (tx, rx) = std::sync::mpsc::channel();
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let outcome = evaluate(
                &problem,
                &CheckControl::new(&CheckLimits::default()),
                usize::MAX,
            );
            let _ = tx.send(matches!(outcome, BvEvalResult::Satisfied));
        })
        .expect("spawn the small-stack thread");
    handle.join().expect("join the small-stack thread");
    assert!(
        rx.recv().expect("receive the outcome"),
        "the 10,000-deep extract chain must evaluate on a 256 KiB stack"
    );
}

#[test]
fn ten_thousand_nested_concats_run_on_a_small_stack() {
    // Each concat appends the width-1 constant one, so node `i` has value 2^(i+1) - 1 at
    // width i + 1; the last of `depth` nodes has value 2^depth - 1 at width depth.
    let depth = 10_000;
    let mut b = Cb::new();
    let last = build_concat_chain(&mut b, depth);
    let expected = int_all_ones(depth as u32);
    let expected_node = b.const_word_int(depth as u32, expected);
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[last, expected_node],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);

    let (tx, rx) = std::sync::mpsc::channel();
    let handle = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let outcome = evaluate(
                &problem,
                &CheckControl::new(&CheckLimits::default()),
                usize::MAX,
            );
            let _ = tx.send(matches!(outcome, BvEvalResult::Satisfied));
        })
        .expect("spawn the small-stack thread");
    handle.join().expect("join the small-stack thread");
    assert!(
        rx.recv().expect("receive the outcome"),
        "the 10,000-deep concat chain must evaluate on a 256 KiB stack"
    );
}
