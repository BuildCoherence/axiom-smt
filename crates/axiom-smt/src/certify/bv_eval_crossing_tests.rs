//! The two representations cross at width 64: the narrow path (host words) covers widths at
//! most 63, the wide path (exact integers) covers 64 and above. Every kind of this unit is
//! exercised at the exact crossings — operand widths 63, 64 and 65, and result widths 63, 64
//! and 65 — so a kind that mishandles one side of the line fails one of these tests. The
//! expected values are computed here from integer arithmetic, independent of the kernel.

use super::super::*;
use super::{check_word_int, int_one, int_pow2, IntConst};

fn crossing(
    kind: BvKind,
    payload: BvPayload,
    widths: &[u32],
    args: &[Integer],
    result_width: u32,
    expected: Integer,
) {
    check_word_int(
        |b| {
            let nodes: Vec<u32> = widths
                .iter()
                .zip(args)
                .map(|(w, v)| b.const_word_int(*w, v.clone()))
                .collect();
            b.op(
                kind,
                BvSort::BitVec {
                    width: result_width,
                },
                &nodes,
                payload,
            )
        },
        result_width,
        expected,
    );
}

fn all_ones(w: u32) -> Integer {
    (Integer::one() << w) - Integer::one()
}

#[test]
fn bitwise_kinds_cross_at_64() {
    for &w in &[63, 64, 65] {
        let top = Integer::one() << (w - 1);
        crossing(
            BvKind::BvNot,
            BvPayload::None,
            &[w],
            &[Integer::one()],
            w,
            all_ones(w) - Integer::one(),
        );
        crossing(
            BvKind::BvNot,
            BvPayload::None,
            &[w],
            &[Integer::one() << (w - 1)],
            w,
            all_ones(w) - top.clone(),
        );
        crossing(
            BvKind::BvAnd,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            Integer::zero(),
        );
        crossing(
            BvKind::BvAnd,
            BvPayload::None,
            &[w, w],
            &[top.clone() + Integer::one(), top.clone()],
            w,
            top.clone(),
        );
        crossing(
            BvKind::BvOr,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            top.clone() + Integer::one(),
        );
        crossing(
            BvKind::BvXor,
            BvPayload::None,
            &[w, w],
            &[top.clone() + Integer::one(), top.clone()],
            w,
            Integer::one(),
        );
        crossing(
            BvKind::BvNand,
            BvPayload::None,
            &[w, w],
            &[top.clone(), top.clone()],
            w,
            all_ones(w) - top.clone(),
        );
        crossing(
            BvKind::BvNor,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            all_ones(w) - top.clone() - Integer::one(),
        );
        crossing(
            BvKind::BvXnor,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            all_ones(w) - top - Integer::one(),
        );
    }
}

#[test]
fn concat_crosses_the_line() {
    // Result widths 63, 64, 65 from operand widths on both sides of the line.
    crossing(
        BvKind::Concat,
        BvPayload::None,
        &[32, 31],
        &[Integer::one() << 31, Integer::one() << 30],
        63,
        (Integer::one() << 62) + (Integer::one() << 30),
    );
    crossing(
        BvKind::Concat,
        BvPayload::None,
        &[32, 32],
        &[Integer::one() << 31, Integer::one() << 31],
        64,
        (Integer::one() << 63) + (Integer::one() << 31),
    );
    crossing(
        BvKind::Concat,
        BvPayload::None,
        &[32, 33],
        &[Integer::one() << 31, Integer::one() << 32],
        65,
        (Integer::one() << 64) + (Integer::one() << 32),
    );
    // A wide operand feeding a narrow result is covered by extract below; a wide operand
    // feeding a wide result:
    crossing(
        BvKind::Concat,
        BvPayload::None,
        &[64, 1],
        &[Integer::one() << 63, Integer::one()],
        65,
        (Integer::one() << 64) + Integer::one(),
    );
}

#[test]
fn extract_crosses_the_line() {
    // Wide operand, narrow result (result widths 63, 64, 65).
    let a = int_pow2(99) + int_pow2(62) + int_one();
    crossing(
        BvKind::Extract,
        BvPayload::Extract { high: 62, low: 0 },
        &[100],
        std::slice::from_ref(&a),
        63,
        (Integer::one() << 62) + Integer::one(),
    );
    crossing(
        BvKind::Extract,
        BvPayload::Extract { high: 63, low: 0 },
        &[100],
        std::slice::from_ref(&a),
        64,
        (Integer::one() << 62) + Integer::one(),
    );
    crossing(
        BvKind::Extract,
        BvPayload::Extract { high: 64, low: 0 },
        &[100],
        &[a],
        65,
        (Integer::one() << 62) + Integer::one(),
    );
    // An operand at each crossing width: narrow at 63, wide at 64 and 65.
    for &w in &[63, 64, 65] {
        let a = (Integer::one() << (w - 1)) + Integer::one();
        crossing(
            BvKind::Extract,
            BvPayload::Extract {
                high: w - 1,
                low: w - 3,
            },
            &[w],
            &[a],
            3,
            Integer::from(4i64),
        );
    }
}

#[test]
fn extend_crosses_the_line() {
    for &w in &[62, 63, 64] {
        let a = (Integer::one() << (w - 1)) + Integer::one(); // top bit set: negative
        crossing(
            BvKind::ZeroExtend,
            BvPayload::ExtendAmount(1),
            &[w],
            std::slice::from_ref(&a),
            w + 1,
            a.clone(),
        );
        crossing(
            BvKind::SignExtend,
            BvPayload::ExtendAmount(1),
            &[w],
            std::slice::from_ref(&a),
            w + 1,
            (Integer::one() << w) + a.clone(),
        );
    }
    // Result widths 63, 64, 65 exactly: 62+1, 63+1, 64+1 — the loop above covers all three.
}

#[test]
fn repeat_crosses_the_line() {
    // A 21-bit word repeated three times gives width 63 (the crossing from below).
    let a = int_pow2(20) + int_one();
    let expected = a.clone() * (int_pow2(42) + int_pow2(21) + int_one());
    crossing(
        BvKind::Repeat,
        BvPayload::RepeatCount(3),
        &[21],
        &[a],
        63,
        expected.clone(),
    );
    assert!(!expected.is_zero());
    // A 33-bit word repeated twice gives width 66 (the crossing from above), with the
    // low half narrow and the high half wide.
    let a = int_pow2(32) + int_one();
    let expected = a.clone() * (int_pow2(33) + int_one());
    crossing(
        BvKind::Repeat,
        BvPayload::RepeatCount(2),
        &[33],
        &[a],
        66,
        expected,
    );
    // Width 64 exactly: a 32-bit word repeated twice.
    let a = int_pow2(31) + int_one();
    let expected = a.clone() * (int_pow2(32) + int_one());
    crossing(
        BvKind::Repeat,
        BvPayload::RepeatCount(2),
        &[32],
        &[a],
        64,
        expected,
    );
}

#[test]
fn rotate_crosses_the_line() {
    for &w in &[63, 64, 65] {
        let top = Integer::one() << (w - 1);
        // The top bit wraps to the low bit.
        crossing(
            BvKind::RotateLeft,
            BvPayload::RotateAmount(1),
            &[w],
            std::slice::from_ref(&top),
            w,
            Integer::one(),
        );
        // Rotating by exactly the width is the identity.
        crossing(
            BvKind::RotateLeft,
            BvPayload::RotateAmount(w),
            &[w],
            &[top.clone() + Integer::one()],
            w,
            top.clone() + Integer::one(),
        );
        // The low bit wraps to the top bit.
        crossing(
            BvKind::RotateRight,
            BvPayload::RotateAmount(1),
            &[w],
            &[Integer::one()],
            w,
            top.clone(),
        );
        crossing(
            BvKind::RotateRight,
            BvPayload::RotateAmount(w),
            &[w],
            &[top.clone() + Integer::one()],
            w,
            top + Integer::one(),
        );
    }
}

#[test]
fn shift_crosses_the_line() {
    for &w in &[63, 64, 65] {
        let top = Integer::one() << (w - 1);
        crossing(
            BvKind::BvShl,
            BvPayload::None,
            &[w, w],
            &[Integer::one(), Integer::one()],
            w,
            Integer::one() << 1,
        );
        // The top bit shifts out: zero.
        crossing(
            BvKind::BvShl,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            Integer::zero(),
        );
        // Shifting by exactly the width: zero, not a modulo reduction.
        crossing(
            BvKind::BvShl,
            BvPayload::None,
            &[w, w],
            &[top.clone(), top.clone()],
            w,
            Integer::zero(),
        );
        crossing(
            BvKind::Bvlshr,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            Integer::one() << (w - 2),
        );
        crossing(
            BvKind::Bvlshr,
            BvPayload::None,
            &[w, w],
            &[top.clone(), top.clone()],
            w,
            Integer::zero(),
        );
        // Arithmetic: the negative word fills with ones.
        crossing(
            BvKind::BvAshr,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::one()],
            w,
            (Integer::one() << (w - 1)) + (Integer::one() << (w - 2)),
        );
        // Shifting by the width: full sign fill for a negative word.
        crossing(
            BvKind::BvAshr,
            BvPayload::None,
            &[w, w],
            &[top.clone(), top],
            w,
            all_ones(w),
        );
    }
}

#[test]
fn division_crosses_the_line() {
    for &w in &[63, 64, 65] {
        let top = Integer::one() << (w - 1);
        crossing(
            BvKind::BvUdiv,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::from(2)],
            w,
            Integer::one() << (w - 2),
        );
        // Division by zero: all ones.
        crossing(
            BvKind::BvUdiv,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::zero()],
            w,
            all_ones(w),
        );
        crossing(
            BvKind::BvUrem,
            BvPayload::None,
            &[w, w],
            &[top.clone() + Integer::from(3i64), Integer::from(4)],
            w,
            Integer::from(3),
        );
        // Remainder by zero: the dividend.
        crossing(
            BvKind::BvUrem,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::zero()],
            w,
            top.clone(),
        );
        // Signed: -2^(w-1) div 2 = -2^(w-2).
        crossing(
            BvKind::BvSdiv,
            BvPayload::None,
            &[w, w],
            &[top.clone(), Integer::from(2)],
            w,
            (Integer::one() << w) - (Integer::one() << (w - 2)),
        );
        // Signed: (-2^(w-1) + 1) rem 2 = -1.
        crossing(
            BvKind::BvSrem,
            BvPayload::None,
            &[w, w],
            &[top.clone() + Integer::one(), Integer::from(2)],
            w,
            all_ones(w),
        );
        // Signed: (-2^(w-1) + 1) mod 2 = 1 (the sign of the divisor).
        crossing(
            BvKind::BvSmod,
            BvPayload::None,
            &[w, w],
            &[top + Integer::one(), Integer::from(2)],
            w,
            Integer::one(),
        );
    }
}
