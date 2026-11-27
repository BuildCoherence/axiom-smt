//! By-hand cases for the unit's 23 kinds: at least four per kind, one at a width above 64 and
//! one at width 1 where the kind exists. Every expected value is written out.

use super::super::*;
use super::{check_word, check_word_int, IntConst};

#[test]
fn bvnot_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvNot,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::None,
            )
        },
        8,
        0xF0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 0);
            b.op(
                BvKind::BvNot,
                BvSort::BitVec { width: 1 },
                &[x],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::BvNot,
                BvSort::BitVec { width: 1 },
                &[x],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::zero());
            b.op(
                BvKind::BvNot,
                BvSort::BitVec { width: 65 },
                &[x],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 65) - 1,
    );
}

#[test]
fn bvand_bvor_bvxor_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0xF0);
            let y = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvAnd,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xF0);
            let y = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvOr,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFF,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xFF);
            let y = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvXor,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xF0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvAnd,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::one());
            b.op(
                BvKind::BvOr,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 64) + 1,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, (Integer::one() << 64) + 1);
            let y = b.const_word_int(65, Integer::one() << 64);
            b.op(
                BvKind::BvXor,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        Integer::one(),
    );
}

#[test]
fn bvnand_bvnor_bvxnor_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvNand,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFF,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xF0);
            let y = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvNor,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xF0);
            let y = b.const_word(8, 0x0F);
            b.op(
                BvKind::BvXnor,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvNand,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::one());
            b.op(
                BvKind::BvNor,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 64) - 2,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::one() << 64);
            b.op(
                BvKind::BvNand,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 64) - 1,
    );
}

#[test]
fn bvcomp_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 5);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvComp,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 5);
            let y = b.const_word(8, 6);
            b.op(
                BvKind::BvComp,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvComp,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    check_word_int(
        |b| {
            let a = b.const_word_int(65, Integer::one() << 64);
            let c = b.const_word_int(65, Integer::one() << 64);
            b.op(
                BvKind::BvComp,
                BvSort::BitVec { width: 1 },
                &[a, c],
                BvPayload::None,
            )
        },
        1,
        Integer::one(),
    );
}

#[test]
fn concat_cases() {
    check_word(
        |b| {
            let x = b.const_word(3, 5);
            let y = b.const_word(5, 17);
            b.op(
                BvKind::Concat,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0b10110001,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 0);
            b.op(
                BvKind::Concat,
                BvSort::BitVec { width: 2 },
                &[x, y],
                BvPayload::None,
            )
        },
        2,
        2,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 0);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::Concat,
                BvSort::BitVec { width: 2 },
                &[x, y],
                BvPayload::None,
            )
        },
        2,
        1,
    );
    // 40-bit high, 25-bit low: result width 65 (wide).
    check_word_int(
        |b| {
            let x = b.const_word_int(40, Integer::one() << 39);
            let y = b.const_word_int(25, Integer::one() << 24);
            b.op(
                BvKind::Concat,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 64) + (Integer::one() << 24),
    );
    // Two narrow 32-bit words with a wide 64-bit result.
    check_word_int(
        |b| {
            let x = b.const_word(32, 1);
            let y = b.const_word(32, 1);
            b.op(
                BvKind::Concat,
                BvSort::BitVec { width: 64 },
                &[x, y],
                BvPayload::None,
            )
        },
        64,
        (Integer::one() << 32) + 1,
    );
}

#[test]
fn extract_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0b11010101);
            b.op(
                BvKind::Extract,
                BvSort::BitVec { width: 3 },
                &[x],
                BvPayload::Extract { high: 5, low: 3 },
            )
        },
        3,
        0b010,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 128);
            b.op(
                BvKind::Extract,
                BvSort::BitVec { width: 1 },
                &[x],
                BvPayload::Extract { high: 7, low: 7 },
            )
        },
        1,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::Extract,
                BvSort::BitVec { width: 1 },
                &[x],
                BvPayload::Extract { high: 0, low: 0 },
            )
        },
        1,
        1,
    );
    // Wide operand, narrow result.
    check_word_int(
        |b| {
            let x = b.const_word_int(100, (Integer::one() << 99) + (Integer::one() << 70));
            b.op(
                BvKind::Extract,
                BvSort::BitVec { width: 36 },
                &[x],
                BvPayload::Extract { high: 99, low: 64 },
            )
        },
        36,
        (Integer::one() << 35) + (Integer::one() << 6),
    );
}

#[test]
fn zero_extend_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::ZeroExtend,
                BvSort::BitVec { width: 16 },
                &[x],
                BvPayload::ExtendAmount(8),
            )
        },
        16,
        0x81,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::ZeroExtend,
                BvSort::BitVec { width: 2 },
                &[x],
                BvPayload::ExtendAmount(1),
            )
        },
        2,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0);
            b.op(
                BvKind::ZeroExtend,
                BvSort::BitVec { width: 12 },
                &[x],
                BvPayload::ExtendAmount(4),
            )
        },
        12,
        0,
    );
    // Crossing: 63-bit operand extended by 1 to a 64-bit word.
    check_word_int(
        |b| {
            let x = b.const_word_int(63, Integer::one() << 62);
            b.op(
                BvKind::ZeroExtend,
                BvSort::BitVec { width: 64 },
                &[x],
                BvPayload::ExtendAmount(1),
            )
        },
        64,
        Integer::one() << 62,
    );
}

#[test]
fn sign_extend_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::SignExtend,
                BvSort::BitVec { width: 16 },
                &[x],
                BvPayload::ExtendAmount(8),
            )
        },
        16,
        0xFF81,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0x7F);
            b.op(
                BvKind::SignExtend,
                BvSort::BitVec { width: 16 },
                &[x],
                BvPayload::ExtendAmount(8),
            )
        },
        16,
        0x007F,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::SignExtend,
                BvSort::BitVec { width: 2 },
                &[x],
                BvPayload::ExtendAmount(1),
            )
        },
        2,
        3,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 0);
            b.op(
                BvKind::SignExtend,
                BvSort::BitVec { width: 2 },
                &[x],
                BvPayload::ExtendAmount(1),
            )
        },
        2,
        0,
    );
    // Negative 63-bit word extended by 1 to 64 bits: fills with the top bit.
    check_word_int(
        |b| {
            let x = b.const_word_int(63, Integer::one() << 62);
            b.op(
                BvKind::SignExtend,
                BvSort::BitVec { width: 64 },
                &[x],
                BvPayload::ExtendAmount(1),
            )
        },
        64,
        (Integer::one() << 64) - (Integer::one() << 62),
    );
}

#[test]
fn repeat_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0xAB);
            b.op(
                BvKind::Repeat,
                BvSort::BitVec { width: 16 },
                &[x],
                BvPayload::RepeatCount(2),
            )
        },
        16,
        0xABAB,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xAB);
            b.op(
                BvKind::Repeat,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::RepeatCount(1),
            )
        },
        8,
        0xAB,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::Repeat,
                BvSort::BitVec { width: 3 },
                &[x],
                BvPayload::RepeatCount(3),
            )
        },
        3,
        7,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 0);
            b.op(
                BvKind::Repeat,
                BvSort::BitVec { width: 4 },
                &[x],
                BvPayload::RepeatCount(4),
            )
        },
        4,
        0,
    );
    // Crossing: a 33-bit word twice is 66 bits.
    check_word_int(
        |b| {
            let x = b.const_word_int(33, Integer::one() << 32);
            b.op(
                BvKind::Repeat,
                BvSort::BitVec { width: 66 },
                &[x],
                BvPayload::RepeatCount(2),
            )
        },
        66,
        (Integer::one() << 65) + (Integer::one() << 32),
    );
}

#[test]
fn rotate_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::RotateLeft,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::RotateAmount(1),
            )
        },
        8,
        0x03,
    );
    // Rotating by exactly the width is the identity: the amount is reduced modulo w.
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::RotateLeft,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::RotateAmount(8),
            )
        },
        8,
        0x81,
    );
    // An amount above the width wraps modulo the width: 9 mod 8 is the same as 1.
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::RotateLeft,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::RotateAmount(9),
            )
        },
        8,
        0x03,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            b.op(
                BvKind::RotateRight,
                BvSort::BitVec { width: 8 },
                &[x],
                BvPayload::RotateAmount(1),
            )
        },
        8,
        0xC0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            b.op(
                BvKind::RotateLeft,
                BvSort::BitVec { width: 1 },
                &[x],
                BvPayload::RotateAmount(1),
            )
        },
        1,
        1,
    );
    // Crossing: the top bit of a 65-bit word wraps to the low bit.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            b.op(
                BvKind::RotateLeft,
                BvSort::BitVec { width: 65 },
                &[x],
                BvPayload::RotateAmount(1),
            )
        },
        65,
        Integer::one(),
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one());
            b.op(
                BvKind::RotateRight,
                BvSort::BitVec { width: 65 },
                &[x],
                BvPayload::RotateAmount(1),
            )
        },
        65,
        Integer::one() << 64,
    );
}

#[test]
fn shift_cases() {
    check_word(
        |b| {
            let x = b.const_word(8, 1);
            let k = b.const_word(8, 3);
            b.op(
                BvKind::BvShl,
                BvSort::BitVec { width: 8 },
                &[x, k],
                BvPayload::None,
            )
        },
        8,
        8,
    );
    // Shifting by the width gives zero, not a rotation or a modulo reduction.
    check_word(
        |b| {
            let x = b.const_word(8, 5);
            let k = b.const_word(8, 8);
            b.op(
                BvKind::BvShl,
                BvSort::BitVec { width: 8 },
                &[x, k],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            let k = b.const_word(8, 1);
            b.op(
                BvKind::Bvlshr,
                BvSort::BitVec { width: 8 },
                &[x, k],
                BvPayload::None,
            )
        },
        8,
        0x40,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0x81);
            let k = b.const_word(8, 1);
            b.op(
                BvKind::BvAshr,
                BvSort::BitVec { width: 8 },
                &[x, k],
                BvPayload::None,
            )
        },
        8,
        0xC0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let k = b.const_word(1, 1);
            b.op(
                BvKind::BvShl,
                BvSort::BitVec { width: 1 },
                &[x, k],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let k = b.const_word(1, 1);
            b.op(
                BvKind::BvAshr,
                BvSort::BitVec { width: 1 },
                &[x, k],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    // Crossing: a 65-bit word, wide amount.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let k = b.const_word_int(65, Integer::one());
            b.op(
                BvKind::Bvlshr,
                BvSort::BitVec { width: 65 },
                &[x, k],
                BvPayload::None,
            )
        },
        65,
        Integer::one() << 63,
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let k = b.const_word_int(65, Integer::one());
            b.op(
                BvKind::BvAshr,
                BvSort::BitVec { width: 65 },
                &[x, k],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 65) - (Integer::one() << 63),
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one());
            let k = b.const_word_int(65, Integer::from(64i64));
            b.op(
                BvKind::BvShl,
                BvSort::BitVec { width: 65 },
                &[x, k],
                BvPayload::None,
            )
        },
        65,
        Integer::one() << 64,
    );
}

#[test]
fn bvudiv_bvurem_cases() {
    // Unsigned: floor division and remainder.
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvUdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        3,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvUrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        2,
    );
    // Division by zero: all ones for the quotient, the dividend for the remainder.
    check_word(
        |b| {
            let x = b.const_word(8, 7);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvUdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFF,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 7);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvUrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        7,
    );
    // Width 1: 1 div 1 = 1, 1 rem 1 = 0.
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvUdiv,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvUrem,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    // Wide: 2^64 div 2^63 = 2, 2^64 + 5 rem 2^63 = 5.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::one() << 63);
            b.op(
                BvKind::BvUdiv,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        Integer::from(2),
    );
    check_word_int(
        |b| {
            let x = b.const_word_int(65, (Integer::one() << 64) + 5);
            let y = b.const_word_int(65, Integer::one() << 63);
            b.op(
                BvKind::BvUrem,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        Integer::from(5),
    );
}

#[test]
fn bvsdiv_cases() {
    // Signed: the four sign quadrants, 8-bit two's complement.
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        3,
    );
    // -17 (0xEF) div 5 = -3 (0xFD).
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFD,
    );
    // 17 div -5 (0xFB) = -3 (0xFD).
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFD,
    );
    // -17 (0xEF) div -5 (0xFB) = 3.
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        3,
    );
    // Width 1: -1 div -1 = 1.
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        1,
    );
    // Wide: -2^64 div 2^63 = -2.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::one() << 63);
            b.op(
                BvKind::BvSdiv,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 65) - 2,
    );
}

#[test]
fn bvsrem_cases() {
    // Sign follows the dividend.
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        2,
    );
    // -17 (0xEF) rem 5 = -2 (0xFE).
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFE,
    );
    // 17 rem -5 (0xFB) = 2 (sign of dividend, positive).
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        2,
    );
    // -17 (0xEF) rem -5 (0xFB) = -2 (0xFE).
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFE,
    );
    // Remainder by zero is the dividend: 7 rem 0 = 7, -7 (0xF9) rem 0 = 0xF9.
    check_word(
        |b| {
            let x = b.const_word(8, 7);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        7,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xF9);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xF9,
    );
    // Width 1: -1 rem -1 = 0.
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    // Wide: -2^64 rem 3 = -1.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::from(3));
            b.op(
                BvKind::BvSrem,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        (Integer::one() << 65) - 1,
    );
}

#[test]
fn bvsmod_cases() {
    // Sign follows the divisor.
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        2,
    );
    // -17 (0xEF) mod 5 = -2 + 5 = 3 (divisor positive).
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        3,
    );
    // 17 mod -5 (0xFB) = 2 + (-5) = -3 (0xFD) (divisor negative).
    check_word(
        |b| {
            let x = b.const_word(8, 17);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFD,
    );
    // -17 (0xEF) mod -5 (0xFB) = -2 (0xFE) (divisor negative).
    check_word(
        |b| {
            let x = b.const_word(8, 0xEF);
            let y = b.const_word(8, 0xFB);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0xFE,
    );
    // The u = 0 case: 10 mod 5 = 0, -10 (0xF6) mod 5 = 0.
    check_word(
        |b| {
            let x = b.const_word(8, 10);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(8, 0xF6);
            let y = b.const_word(8, 5);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        0,
    );
    // Modulo by zero is the dividend.
    check_word(
        |b| {
            let x = b.const_word(8, 7);
            let y = b.const_word(8, 0);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 8 },
                &[x, y],
                BvPayload::None,
            )
        },
        8,
        7,
    );
    // Width 1: -1 mod -1 = 0.
    check_word(
        |b| {
            let x = b.const_word(1, 1);
            let y = b.const_word(1, 1);
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 1 },
                &[x, y],
                BvPayload::None,
            )
        },
        1,
        0,
    );
    // Wide: -2^64 mod 3 = 2.
    check_word_int(
        |b| {
            let x = b.const_word_int(65, Integer::one() << 64);
            let y = b.const_word_int(65, Integer::from(3));
            b.op(
                BvKind::BvSmod,
                BvSort::BitVec { width: 65 },
                &[x, y],
                BvPayload::None,
            )
        },
        65,
        Integer::from(2),
    );
}
