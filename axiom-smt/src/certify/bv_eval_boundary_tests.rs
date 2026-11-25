//! Typed refusals at the boundaries: the constant width match, the root index, the select
//! index, the ite branch sorts, the operand width match in both orders, and the index rules
//! of the shape kinds (extract at the edge, repeat count zero, overflowing result widths,
//! zero-width sorts, payload mismatches). Each refusal names the node and the reason.

use super::super::*;
use super::{Cb, CheckControl, IntConst};
use crate::query::CheckLimits;

fn artifact(problem: BvProblem, node: u32, reason: BvArtifactReason) {
    let outcome = evaluate(
        &problem,
        &CheckControl::new(&CheckLimits::default()),
        usize::MAX,
    );
    assert_eq!(outcome, BvEvalResult::Artifact { node, reason },);
}

fn problem_with(root: u32, builder: Cb) -> BvProblem {
    let (nodes, values) = builder.into_parts();
    BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![])
}

#[test]
fn a_constant_word_width_mismatch_is_refused() {
    // A narrow word on a wide sort.
    let mut b = Cb::new();
    b.nodes.push(BvNode::constant(64, &Word::from_u64(63, 5)));
    b.values.push(None);
    artifact(
        problem_with(0, b),
        0,
        BvArtifactReason::ConstantSortMismatch,
    );
    // A wide word on a narrow sort.
    let mut b = Cb::new();
    b.nodes
        .push(BvNode::constant(63, &Word::from_int(64, Integer::from(5))));
    b.values.push(None);
    artifact(
        problem_with(0, b),
        0,
        BvArtifactReason::ConstantSortMismatch,
    );
}

#[test]
fn a_root_index_at_the_table_end_is_refused() {
    let mut b = Cb::new();
    b.var_bool(true);
    b.var_bool(true);
    // Root index 2 is one past the end of a two-node table.
    artifact(problem_with(2, b), 2, BvArtifactReason::RootOutOfRange);
    // The last index (count - 1) is accepted.
    let mut b = Cb::new();
    b.var_bool(true);
    let root = b.var_bool(true);
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn a_select_index_at_the_width_is_refused() {
    let mut b = Cb::new();
    b.const_word(4, 5);
    let bad = b.op(
        BvKind::BvSelect,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::SelectIndex(4),
    );
    artifact(
        problem_with(bad, b),
        1,
        BvArtifactReason::SelectIndexOutOfRange,
    );
    // The top index (width - 1) is accepted.
    let mut b = Cb::new();
    b.const_word(4, 5);
    let sel = b.op(
        BvKind::BvSelect,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::SelectIndex(3),
    );
    let zero = b.const_word(1, 0);
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[sel, zero],
        BvPayload::None,
    );
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn an_ite_with_mixed_branch_sorts_is_refused() {
    // A Boolean branch against a word branch.
    let mut b = Cb::new();
    let cond = b.var_bool(true);
    let then = b.var_bool(false);
    b.var_word_mis_width(4, 4, 1);
    let bad = b.op(
        BvKind::Ite,
        BvSort::Boolean,
        &[cond, then, 2],
        BvPayload::None,
    );
    artifact(problem_with(bad, b), 3, BvArtifactReason::ArgumentSort);
    // Two word branches of different widths.
    let mut b = Cb::new();
    let cond = b.var_bool(true);
    b.var_word_mis_width(4, 4, 1);
    b.var_word_mis_width(5, 5, 1);
    let bad = b.op(
        BvKind::Ite,
        BvSort::BitVec { width: 4 },
        &[cond, 1, 2],
        BvPayload::None,
    );
    artifact(problem_with(bad, b), 3, BvArtifactReason::ArgumentSort);
    // Same-width word branches are accepted.
    let mut b = Cb::new();
    let cond = b.var_bool(true);
    b.var_word_mis_width(4, 4, 1);
    b.var_word_mis_width(4, 4, 2);
    let ite = b.op(
        BvKind::Ite,
        BvSort::BitVec { width: 4 },
        &[cond, 1, 2],
        BvPayload::None,
    );
    let expected = b.const_word(4, 1);
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[ite, expected],
        BvPayload::None,
    );
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn an_operand_width_mismatch_is_refused_in_both_orders() {
    // The first operand wider.
    let mut b = Cb::new();
    b.var_word_mis_width(5, 5, 1);
    b.var_word_mis_width(4, 4, 1);
    let bad = b.op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 5 },
        &[0, 1],
        BvPayload::None,
    );
    artifact(problem_with(bad, b), 2, BvArtifactReason::ArgumentSort);
    // The second operand wider.
    let mut b = Cb::new();
    b.var_word_mis_width(4, 4, 1);
    b.var_word_mis_width(5, 5, 1);
    let bad = b.op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[0, 1],
        BvPayload::None,
    );
    artifact(problem_with(bad, b), 2, BvArtifactReason::ArgumentSort);
}

#[test]
fn an_extract_at_the_width_edge_is_refused() {
    // high == width.
    let mut b = Cb::new();
    b.const_word(8, 128);
    let bad = b.op(
        BvKind::Extract,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::Extract { high: 8, low: 7 },
    );
    artifact(
        problem_with(bad, b),
        1,
        BvArtifactReason::ExtractRangeInvalid,
    );
    // low above high.
    let mut b = Cb::new();
    b.const_word(8, 128);
    let bad = b.op(
        BvKind::Extract,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::Extract { high: 3, low: 5 },
    );
    artifact(
        problem_with(bad, b),
        1,
        BvArtifactReason::ExtractRangeInvalid,
    );
    // high == width - 1 (the top bit) is accepted.
    let mut b = Cb::new();
    b.const_word(8, 128);
    let ext = b.op(
        BvKind::Extract,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::Extract { high: 7, low: 7 },
    );
    let one = b.const_word(1, 1);
    let root = b.op(BvKind::Equal, BvSort::Boolean, &[ext, one], BvPayload::None);
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
    // low == high (a one-bit extract) is accepted.
    let mut b = Cb::new();
    b.const_word(8, 5);
    let ext = b.op(
        BvKind::Extract,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::Extract { high: 2, low: 2 },
    );
    let one = b.const_word(1, 1);
    let root = b.op(BvKind::Equal, BvSort::Boolean, &[ext, one], BvPayload::None);
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn a_repeat_count_of_zero_is_refused() {
    let mut b = Cb::new();
    b.const_word(8, 1);
    let bad = b.op(
        BvKind::Repeat,
        BvSort::BitVec { width: 8 },
        &[0],
        BvPayload::RepeatCount(0),
    );
    artifact(problem_with(bad, b), 1, BvArtifactReason::RepeatCountZero);
    // Count 1 is accepted.
    let mut b = Cb::new();
    b.const_word(8, 1);
    let rep = b.op(
        BvKind::Repeat,
        BvSort::BitVec { width: 8 },
        &[0],
        BvPayload::RepeatCount(1),
    );
    let one = b.const_word(8, 1);
    let root = b.op(BvKind::Equal, BvSort::Boolean, &[rep, one], BvPayload::None);
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn an_overflowing_result_width_is_refused() {
    // Concat: u32::MAX + 1 overflows the width type.
    let mut b = Cb::new();
    b.nodes.push(BvNode::constant(
        u32::MAX,
        &Word::from_int(u32::MAX, Integer::zero()),
    ));
    b.const_word(1, 1);
    let bad = b.op(
        BvKind::Concat,
        BvSort::BitVec { width: 1 },
        &[0, 1],
        BvPayload::None,
    );
    artifact(
        problem_with(bad, b),
        2,
        BvArtifactReason::ResultSortMismatch,
    );
    // Extend: u32::MAX + 1 overflows.
    let mut b = Cb::new();
    b.nodes.push(BvNode::constant(
        u32::MAX,
        &Word::from_int(u32::MAX, Integer::zero()),
    ));
    let bad = b.op(
        BvKind::ZeroExtend,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::ExtendAmount(1),
    );
    artifact(
        problem_with(bad, b),
        1,
        BvArtifactReason::ResultSortMismatch,
    );
    // Repeat: u32::MAX * 2 overflows.
    let mut b = Cb::new();
    b.nodes.push(BvNode::constant(
        u32::MAX,
        &Word::from_int(u32::MAX, Integer::zero()),
    ));
    let bad = b.op(
        BvKind::Repeat,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::RepeatCount(2),
    );
    artifact(
        problem_with(bad, b),
        1,
        BvArtifactReason::ResultSortMismatch,
    );
    // A result width that fits exactly (64 from 32 + 32) is accepted and evaluates.
    let mut b = Cb::new();
    b.const_word(32, 1);
    b.const_word(32, 1);
    let c = b.op(
        BvKind::Concat,
        BvSort::BitVec { width: 64 },
        &[0, 1],
        BvPayload::None,
    );
    let expected = b.const_word_int(64, (Integer::one() << 32) + 1);
    let root = b.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[c, expected],
        BvPayload::None,
    );
    let problem = problem_with(root, b);
    assert_eq!(
        evaluate(
            &problem,
            &CheckControl::new(&CheckLimits::default()),
            usize::MAX
        ),
        BvEvalResult::Satisfied
    );
}

#[test]
fn a_zero_width_sort_is_refused() {
    let mut b = Cb::new();
    b.nodes.push(BvNode::constant(0, &Word::from_u64(1, 0)));
    b.values.push(None);
    artifact(problem_with(0, b), 0, BvArtifactReason::ZeroWidthSort);
}

#[test]
fn an_operator_with_the_wrong_payload_is_refused() {
    // An add carrying a select index.
    let mut b = Cb::new();
    b.var_word_mis_width(4, 4, 1);
    b.var_word_mis_width(4, 4, 1);
    let bad = b.op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[0, 1],
        BvPayload::SelectIndex(0),
    );
    artifact(problem_with(bad, b), 2, BvArtifactReason::PayloadMismatch);
    // An extract carrying a rotate amount.
    let mut b = Cb::new();
    b.const_word(8, 5);
    let bad = b.op(
        BvKind::Extract,
        BvSort::BitVec { width: 1 },
        &[0],
        BvPayload::RotateAmount(0),
    );
    artifact(problem_with(bad, b), 1, BvArtifactReason::PayloadMismatch);
    // A repeat carrying no count.
    let mut b = Cb::new();
    b.const_word(8, 5);
    let bad = b.op(
        BvKind::Repeat,
        BvSort::BitVec { width: 8 },
        &[0],
        BvPayload::None,
    );
    artifact(problem_with(bad, b), 1, BvArtifactReason::PayloadMismatch);
}
