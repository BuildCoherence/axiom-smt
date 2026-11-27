use super::*;
use crate::check_control::StopReason;
use crate::query::{CancellationToken, CheckLimits};

/// A fresh control that never stops.
fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// A control that is already stopped, so the first poll reports it.
fn stopped_control() -> CheckControl {
    let token = CancellationToken::new();
    token.cancel();
    CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    })
}

/// Evaluate with no node budget (the table always fits) and a fresh control.
fn eval_max(problem: &BvProblem) -> BvEvalResult {
    evaluate(problem, &control(), usize::MAX)
}

/// Accumulates a node table and the value for each variable node.
struct Cb {
    nodes: Vec<BvNode>,
    values: Vec<Option<Value>>,
}

impl Cb {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            values: Vec::new(),
        }
    }

    fn const_word(&mut self, width: u32, value: u64) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes
            .push(BvNode::constant(width, &Word::from_u64(width, value)));
        self.values.push(None);
        index
    }

    fn const_word_int(&mut self, width: u32, value: Integer) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes
            .push(BvNode::constant(width, &Word::from_int(width, value)));
        self.values.push(None);
        index
    }

    fn var_bool(&mut self, value: bool) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(BvNode::variable(BvSort::Boolean));
        self.values.push(Some(Value::Bool(value)));
        index
    }

    /// A Boolean variable left without a value (malformed).
    fn var_bool_missing(&mut self) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(BvNode::variable(BvSort::Boolean));
        self.values.push(None);
        index
    }

    /// A word variable left without a value (malformed).
    fn var_word_missing(&mut self, width: u32) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(BvNode::variable(BvSort::BitVec { width }));
        self.values.push(None);
        index
    }

    /// A word variable whose value has a different width than its declared sort (malformed).
    fn var_word_mis_width(&mut self, declared: u32, value_width: u32, value: u64) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes
            .push(BvNode::variable(BvSort::BitVec { width: declared }));
        self.values
            .push(Some(Value::Word(Word::from_u64(value_width, value))));
        index
    }

    fn op(&mut self, kind: BvKind, sort: BvSort, args: &[u32], payload: BvPayload) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(BvNode::op(kind, sort, args, payload));
        self.values.push(None);
        index
    }

    fn pred(&mut self, kind: BvKind, args: &[u32]) -> u32 {
        self.op(kind, BvSort::Boolean, args, BvPayload::None)
    }

    fn add(&mut self, width: u32, a: u32, b: u32) -> u32 {
        self.op(
            BvKind::BvAdd,
            BvSort::BitVec { width },
            &[a, b],
            BvPayload::None,
        )
    }

    fn sub(&mut self, width: u32, a: u32, b: u32) -> u32 {
        self.op(
            BvKind::BvSub,
            BvSort::BitVec { width },
            &[a, b],
            BvPayload::None,
        )
    }

    fn mul(&mut self, width: u32, a: u32, b: u32) -> u32 {
        self.op(
            BvKind::BvMul,
            BvSort::BitVec { width },
            &[a, b],
            BvPayload::None,
        )
    }

    fn neg(&mut self, width: u32, a: u32) -> u32 {
        self.op(
            BvKind::BvNeg,
            BvSort::BitVec { width },
            &[a],
            BvPayload::None,
        )
    }

    fn select(&mut self, word: u32, index: u32) -> u32 {
        self.op(
            BvKind::BvSelect,
            BvSort::BitVec { width: 1 },
            &[word],
            BvPayload::SelectIndex(index),
        )
    }

    fn ite_word(&mut self, width: u32, cond: u32, then: u32, els: u32) -> u32 {
        self.op(
            BvKind::Ite,
            BvSort::BitVec { width },
            &[cond, then, els],
            BvPayload::None,
        )
    }

    fn into_parts(self) -> (Vec<BvNode>, Vec<Option<Value>>) {
        (self.nodes, self.values)
    }
}

fn one_assertion(builder: Cb, assertion: u32) -> BvProblem {
    let (nodes, values) = builder.into_parts();
    BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![])
}

/// Check that a Boolean-root problem evaluates to `expected`.
fn check_bool(build: impl FnOnce(&mut Cb) -> u32, expected: bool) {
    let mut builder = Cb::new();
    let root = build(&mut builder);
    let result = eval_max(&one_assertion(builder, root));
    let actual = matches!(result, BvEvalResult::Satisfied);
    assert_eq!(actual, expected, "expected {expected}, got {result:?}");
}

/// Check that a word-root problem equals the expected value.
fn check_word(build: impl FnOnce(&mut Cb) -> u32, width: u32, expected: u64) {
    let mut builder = Cb::new();
    let root = build(&mut builder);
    let expected_node = builder.const_word(width, expected);
    let cmp = builder.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[root, expected_node],
        BvPayload::None,
    );
    let result = eval_max(&one_assertion(builder, cmp));
    assert!(
        matches!(result, BvEvalResult::Satisfied),
        "word {expected} at width {width} mismatch: {result:?}"
    );
}

/// Check that a word-root problem equals an exact-integer value (for wide widths).
fn check_word_int(build: impl FnOnce(&mut Cb) -> u32, width: u32, expected: Integer) {
    let mut builder = Cb::new();
    let root = build(&mut builder);
    let expected_node = builder.const_word_int(width, expected);
    let cmp = builder.op(
        BvKind::Equal,
        BvSort::Boolean,
        &[root, expected_node],
        BvPayload::None,
    );
    let result = eval_max(&one_assertion(builder, cmp));
    assert!(
        matches!(result, BvEvalResult::Satisfied),
        "wide word mismatch: {result:?}"
    );
}
/// The exact-integer constants the wide tests write, as `rug` integers.
trait IntConst {
    fn zero() -> Integer;
    fn one() -> Integer;
}

impl IntConst for Integer {
    fn zero() -> Integer {
        Integer::from(0i64)
    }
    fn one() -> Integer {
        Integer::from(1i64)
    }
}

// --- Exact-integer helpers for the wide tests. The kernel carries wide words as `rug`
// integers; these build and inspect them without going through the kernel. ---

fn int_zero() -> Integer {
    Integer::from(0i64)
}

fn int_one() -> Integer {
    Integer::from(1i64)
}

/// 2^width.
fn int_pow2(width: u32) -> Integer {
    Integer::from(1i64) << width
}

/// 2^width - 1.
fn int_all_ones(width: u32) -> Integer {
    int_pow2(width) - Integer::from(1i64)
}

/// The `width` least significant bits of a non-negative value, index 0 the low bit.
fn int_bits(value: &Integer, width: u32) -> Vec<bool> {
    (0..width).map(|i| value.get_bit(i)).collect()
}

/// The value of a bit list, index 0 the low bit.
fn int_from_bits(bits: &[bool]) -> Integer {
    let mut v = Integer::from(0i64);
    for (i, b) in bits.iter().enumerate() {
        if *b {
            v += Integer::from(1i64) << (i as u32);
        }
    }
    v
}

// --- By-hand tests: the expected value is written out in each. ---

#[test]
fn bvnego_fires_only_at_the_minimum_signed() {
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            b.pred(BvKind::BvNegO, &[x])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 0);
            b.pred(BvKind::BvNegO, &[x])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 7);
            b.pred(BvKind::BvNegO, &[x])
        },
        false,
    );
}

#[test]
fn bvuaddo_fires_at_the_unsigned_carry() {
    // 15 + 1 = 16 >= 16; 14 + 1 = 15 < 16; 15 + 0 = 15 < 16.
    check_bool(
        |b| {
            let x = b.const_word(4, 15);
            let y = b.const_word(4, 1);
            b.pred(BvKind::BvUAddO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 14);
            let y = b.const_word(4, 1);
            b.pred(BvKind::BvUAddO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 15);
            let y = b.const_word(4, 0);
            b.pred(BvKind::BvUAddO, &[x, y])
        },
        false,
    );
}

#[test]
fn bvsaddo_fires_at_both_signed_boundaries() {
    // signed range for width 4 is [-8, 7].
    check_bool(
        |b| {
            let x = b.const_word(4, 7);
            let y = b.const_word(4, 1);
            b.pred(BvKind::BvSAddO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 7);
            let y = b.const_word(4, 0);
            b.pred(BvKind::BvSAddO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 15);
            b.pred(BvKind::BvSAddO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 0);
            b.pred(BvKind::BvSAddO, &[x, y])
        },
        false,
    );
}

#[test]
fn bvusubo_fires_exactly_when_underflow() {
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 5);
            b.pred(BvKind::BvUSubO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 5);
            let y = b.const_word(4, 3);
            b.pred(BvKind::BvUSubO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 3);
            b.pred(BvKind::BvUSubO, &[x, y])
        },
        false,
    );
}

#[test]
fn bvssubo_fires_at_both_signed_boundaries() {
    // 3 - (-8) = 11 >= 8; (-8) - 3 = -11 < -8; 3 - 2 = 1 in range.
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 8);
            b.pred(BvKind::BvSSubO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 3);
            b.pred(BvKind::BvSSubO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 2);
            b.pred(BvKind::BvSSubO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            // 7 - (-1) = 8 == 2^(4-1): the exact upper boundary is overflow.
            let x = b.const_word(4, 7);
            let y = b.const_word(4, 15);
            b.pred(BvKind::BvSSubO, &[x, y])
        },
        true,
    );
}

#[test]
fn bvumulo_fires_at_the_unsigned_product_boundary() {
    check_bool(
        |b| {
            let x = b.const_word(4, 4);
            let y = b.const_word(4, 4);
            b.pred(BvKind::BvUMulO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 4);
            b.pred(BvKind::BvUMulO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 4);
            let y = b.const_word(4, 3);
            b.pred(BvKind::BvUMulO, &[x, y])
        },
        false,
    );
}

#[test]
fn bvsmulo_fires_at_the_signed_product_boundaries() {
    // signed range [-8, 7]: 4*4=16, 4*2=8 overflow; 3*2=6 does not; -4*-2=8 does; -4*2=-8 is min, does not.
    check_bool(
        |b| {
            let x = b.const_word(4, 4);
            let y = b.const_word(4, 4);
            b.pred(BvKind::BvSMulO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 4);
            let y = b.const_word(4, 2);
            b.pred(BvKind::BvSMulO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 2);
            b.pred(BvKind::BvSMulO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 12);
            let y = b.const_word(4, 14);
            b.pred(BvKind::BvSMulO, &[x, y])
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 12);
            let y = b.const_word(4, 2);
            b.pred(BvKind::BvSMulO, &[x, y])
        },
        false,
    );
}

#[test]
fn bvsdivo_fires_only_for_min_divided_by_minus_one() {
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 15);
            b.pred(BvKind::BvSDivO, &[x, y])
        },
        true,
    );
    // a zero divisor is never an overflow.
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 0);
            b.pred(BvKind::BvSDivO, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 4);
            let y = b.const_word(4, 3);
            b.pred(BvKind::BvSDivO, &[x, y])
        },
        false,
    );
}

#[test]
fn signed_and_unsigned_orders_can_disagree() {
    // width 4, value 8 is unsigned 8 but signed -8; value 1 is the same in both.
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 1);
            b.pred(BvKind::BvUlt, &[x, y])
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 8);
            let y = b.const_word(4, 1);
            b.pred(BvKind::BvSlt, &[x, y])
        },
        true,
    );
}

#[test]
fn boolean_distinct_evaluates_every_pair() {
    for arity in 2..=5 {
        for mask in 0..(1 << arity) {
            let mut b = Cb::new();
            let args: Vec<_> = (0..arity)
                .map(|bit| b.var_bool(mask & (1 << bit) != 0))
                .collect();
            let root = b.pred(BvKind::Distinct, &args);
            let expected = if arity == 2 && (mask == 1 || mask == 2) {
                BvEvalResult::Satisfied
            } else {
                BvEvalResult::False {
                    occurrence: BvOccurrence::Assertion(0),
                }
            };
            assert_eq!(
                eval_max(&one_assertion(b, root)),
                expected,
                "{arity}, {mask}"
            );
        }
    }
}

#[test]
fn boolean_distinct_rejects_mixed_sorts() {
    let mut b = Cb::new();
    let x = b.var_bool(true);
    let y = b.const_word(1, 1);
    let root = b.pred(BvKind::Distinct, &[x, y]);
    assert_eq!(
        eval_max(&one_assertion(b, root)),
        BvEvalResult::Artifact {
            node: root,
            reason: BvArtifactReason::ArgumentSort,
        }
    );
}

#[test]
fn distinct_and_equality_over_three_words() {
    check_bool(
        |b| {
            let x = b.const_word(4, 1);
            let y = b.const_word(4, 1);
            let z = b.const_word(4, 2);
            b.op(
                BvKind::Distinct,
                BvSort::Boolean,
                &[x, y, z],
                BvPayload::None,
            )
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 1);
            let y = b.const_word(4, 2);
            let z = b.const_word(4, 3);
            b.op(
                BvKind::Distinct,
                BvSort::Boolean,
                &[x, y, z],
                BvPayload::None,
            )
        },
        true,
    );
    check_bool(
        |b| {
            // 1, 2, 1: the equal pair is non-adjacent; an adjacent-only check would miss it.
            let x = b.const_word(4, 1);
            let y = b.const_word(4, 2);
            let z = b.const_word(4, 1);
            b.op(
                BvKind::Distinct,
                BvSort::Boolean,
                &[x, y, z],
                BvPayload::None,
            )
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 1);
            let y = b.const_word(4, 1);
            let z = b.const_word(4, 1);
            b.op(BvKind::Equal, BvSort::Boolean, &[x, y, z], BvPayload::None)
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.const_word(4, 1);
            let y = b.const_word(4, 1);
            let z = b.const_word(4, 2);
            b.op(BvKind::Equal, BvSort::Boolean, &[x, y, z], BvPayload::None)
        },
        false,
    );
}

#[test]
fn ite_selects_the_right_word_branch() {
    check_word(
        |b| {
            let lo = b.const_word(4, 1);
            let hi = b.const_word(4, 2);
            let cond = b.pred(BvKind::BvUlt, &[lo, hi]);
            let then = b.const_word(4, 5);
            let els = b.const_word(4, 6);
            b.ite_word(4, cond, then, els)
        },
        4,
        5,
    );
    check_word(
        |b| {
            let lo = b.const_word(4, 2);
            let hi = b.const_word(4, 1);
            let cond = b.pred(BvKind::BvUlt, &[lo, hi]);
            let then = b.const_word(4, 5);
            let els = b.const_word(4, 6);
            b.ite_word(4, cond, then, els)
        },
        4,
        6,
    );
}

#[test]
fn selected_bit_of_a_sum() {
    // 3 + 4 = 7 = 0b0111: bit 0 is 1, bit 3 is 0.
    check_word(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 4);
            let sum = b.add(4, x, y);
            b.select(sum, 0)
        },
        1,
        1,
    );
    check_word(
        |b| {
            let x = b.const_word(4, 3);
            let y = b.const_word(4, 4);
            let sum = b.add(4, x, y);
            b.select(sum, 3)
        },
        1,
        0,
    );
}

#[test]
fn boolean_combinators_respect_arity() {
    check_bool(
        |b| {
            let x = b.var_bool(true);
            let y = b.var_bool(true);
            let z = b.var_bool(false);
            b.op(BvKind::And, BvSort::Boolean, &[x, y, z], BvPayload::None)
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.var_bool(true);
            let y = b.var_bool(true);
            let z = b.var_bool(true);
            b.op(BvKind::And, BvSort::Boolean, &[x, y, z], BvPayload::None)
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.var_bool(true);
            let y = b.var_bool(true);
            b.op(BvKind::Xor, BvSort::Boolean, &[x, y], BvPayload::None)
        },
        false,
    );
    check_bool(
        |b| {
            let x = b.var_bool(true);
            let y = b.var_bool(true);
            let z = b.var_bool(true);
            b.op(BvKind::Xor, BvSort::Boolean, &[x, y, z], BvPayload::None)
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.var_bool(false);
            let y = b.var_bool(false);
            b.op(BvKind::Implies, BvSort::Boolean, &[x, y], BvPayload::None)
        },
        true,
    );
    check_bool(
        |b| {
            let x = b.var_bool(true);
            let y = b.var_bool(false);
            b.op(BvKind::Implies, BvSort::Boolean, &[x, y], BvPayload::None)
        },
        false,
    );
}

#[test]
fn addition_and_subtraction_wrap_modulo() {
    check_word(
        |b| {
            let x = b.const_word(4, 15);
            let y = b.const_word(4, 1);
            b.add(4, x, y)
        },
        4,
        0,
    );
    check_word(
        |b| {
            let x = b.const_word(4, 0);
            let y = b.const_word(4, 1);
            b.sub(4, x, y)
        },
        4,
        15,
    );
}

#[test]
fn multiplication_and_negation_modulo() {
    check_word(
        |b| {
            let x = b.const_word(4, 6);
            let y = b.const_word(4, 7);
            b.mul(4, x, y)
        },
        4,
        10,
    );
    check_word(
        |b| {
            let x = b.const_word(4, 3);
            b.neg(4, x)
        },
        4,
        13,
    );
    check_word(
        |b| {
            let x = b.const_word(4, 0);
            b.neg(4, x)
        },
        4,
        0,
    );
}

#[test]
fn word_paths_agree_across_widths() {
    // width 63 (narrow top): bvadd(2^63 - 1, 1) = 0.
    check_word(
        |b| {
            let x = b.const_word(63, (1u64 << 63) - 1);
            let y = b.const_word(63, 1);
            b.add(63, x, y)
        },
        63,
        0,
    );
    // width 64 (wide, the crossing): bvadd(2^64 - 1, 1) = 0.
    check_word(
        |b| {
            let x = b.const_word(64, u64::MAX);
            let y = b.const_word(64, 1);
            b.add(64, x, y)
        },
        64,
        0,
    );
    // width 65 (wide, above the crossing): bvuaddo(2^65 - 1, 1) is true.
    check_bool(
        |b| {
            let x = b.const_word_int(65, two_to(65) - Integer::from(1i64));
            let y = b.const_word_int(65, Integer::from(1i64));
            b.pred(BvKind::BvUAddO, &[x, y])
        },
        true,
    );
    // width 128: bvsub(0, 1) = 2^128 - 1.
    check_word_int(
        |b| {
            let x = b.const_word(128, 0);
            let y = b.const_word(128, 1);
            b.sub(128, x, y)
        },
        128,
        two_to(128) - Integer::from(1i64),
    );
    // width 257: bvadd(2^257 - 1, 1) = 0.
    check_word_int(
        |b| {
            let x = b.const_word_int(257, two_to(257) - Integer::from(1i64));
            let y = b.const_word_int(257, Integer::from(1i64));
            b.add(257, x, y)
        },
        257,
        Integer::from(0i64),
    );
}

#[test]
fn a_false_assumption_is_reported_even_when_assertions_hold() {
    let mut b = Cb::new();
    let assertion = b.var_bool(true);
    let assumption = b.var_bool(false);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(
        nodes,
        values,
        vec![BvRoot::new(assertion, 0)],
        vec![BvRoot::new(assumption, 0)],
    );
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::False {
            occurrence: BvOccurrence::Assumption(0)
        }
    );
}

// --- The three failure kinds, each named, and the precedence among them. ---

#[test]
fn a_missing_value_is_an_artifact_naming_the_node() {
    let mut b = Cb::new();
    let variable = b.var_word_missing(4);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(variable, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::MissingValue
        }
    );
}

#[test]
fn a_value_width_mismatch_is_an_artifact() {
    let mut b = Cb::new();
    let variable = b.var_word_mis_width(4, 8, 5);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(variable, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::ValueSortMismatch
        }
    );
}

#[test]
fn an_argument_count_mismatch_is_an_artifact() {
    let mut b = Cb::new();
    let x = b.const_word(4, 1);
    let add = b.op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[x],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(add, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 1,
            reason: BvArtifactReason::ArgumentCount
        }
    );
}

#[test]
fn an_argument_sort_mismatch_is_an_artifact() {
    let mut b = Cb::new();
    let x = b.const_word(4, 1);
    let y = b.var_bool(true);
    let add = b.op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[x, y],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(add, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 2,
            reason: BvArtifactReason::ArgumentSort
        }
    );
}

#[test]
fn a_forward_argument_is_an_artifact() {
    let mut b = Cb::new();
    // node 0 references itself (a later-or-self argument).
    b.nodes.push(BvNode::op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[0, 0],
        BvPayload::None,
    ));
    b.values.push(None);
    let problem = BvProblem::new(b.nodes, b.values, vec![BvRoot::new(0, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::ForwardArgument
        }
    );
}

#[test]
fn an_out_of_range_argument_is_an_artifact() {
    let mut b = Cb::new();
    b.const_word(4, 1);
    b.nodes.push(BvNode::op(
        BvKind::BvAdd,
        BvSort::BitVec { width: 4 },
        &[99, 0],
        BvPayload::None,
    ));
    b.values.push(None);
    let problem = BvProblem::new(b.nodes, b.values, vec![BvRoot::new(1, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 1,
            reason: BvArtifactReason::OutOfRangeArgument
        }
    );
}

#[test]
fn a_select_index_outside_the_word_is_an_artifact() {
    let mut b = Cb::new();
    let x = b.const_word(4, 15);
    let select = b.select(x, 5);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(select, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 1,
            reason: BvArtifactReason::SelectIndexOutOfRange
        }
    );
}

#[test]
fn a_result_sort_mismatch_is_an_artifact() {
    let mut b = Cb::new();
    let x = b.const_word(4, 1);
    let y = b.const_word(4, 2);
    let add = b.op(BvKind::BvAdd, BvSort::Boolean, &[x, y], BvPayload::None);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(add, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 2,
            reason: BvArtifactReason::ResultSortMismatch
        }
    );
}

#[test]
fn a_root_out_of_range_is_an_artifact() {
    let mut b = Cb::new();
    b.const_word(4, 1);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(99, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 99,
            reason: BvArtifactReason::RootOutOfRange
        }
    );
}

#[test]
fn no_kind_is_left_unbuilt_a_carried_kind_now_evaluates() {
    // BvNot on a word used to stay incomplete; it is built now, so the table evaluates to an
    // outcome. BvNot(5) at width 4 is 10, and 10 <= 10 is true.
    let mut b = Cb::new();
    b.const_word(4, 5);
    let not = b.op(
        BvKind::BvNot,
        BvSort::BitVec { width: 4 },
        &[0],
        BvPayload::None,
    );
    let root = b.pred(BvKind::BvUle, &[0, not]);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    assert_eq!(eval_max(&problem), BvEvalResult::Satisfied);
}

#[test]
fn an_exhausted_bound_is_incomplete_with_nothing_partial() {
    let mut b = Cb::new();
    b.const_word(4, 1);
    b.const_word(4, 2);
    let add = b.add(4, 0, 1);
    b.const_word(4, 3);
    let root = b.pred(BvKind::Equal, &[add, 3]);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    let outcome = evaluate(&problem, &control(), 2);
    assert_eq!(
        outcome,
        BvEvalResult::Incomplete {
            node: 2,
            reason: BvIncompleteReason::Bound {
                bound: 2,
                operation: BvKind::BvAdd
            }
        }
    );
}

#[test]
fn a_stopped_control_reports_stopped_never_a_budget() {
    let mut b = Cb::new();
    b.const_word(4, 1);
    b.const_word(4, 2);
    let add = b.add(4, 0, 1);
    b.const_word(4, 3);
    let root = b.pred(BvKind::Equal, &[add, 3]);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(root, 0)], vec![]);
    // budget 0 would exhaust at node 0, but the stopped control reports Stopped first.
    let outcome = evaluate(&problem, &stopped_control(), 0);
    assert_eq!(outcome, BvEvalResult::Stopped(StopReason::Cancelled));
}

#[test]
fn a_malformed_node_wins_over_a_later_fault() {
    let mut b = Cb::new();
    let variable = b.var_word_missing(4);
    let not = b.op(
        BvKind::BvNot,
        BvSort::BitVec { width: 4 },
        &[variable],
        BvPayload::None,
    );
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(not, 0)], vec![]);
    assert_eq!(
        eval_max(&problem),
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::MissingValue
        }
    );
}

#[test]
fn a_malformed_node_wins_over_an_exhausted_bound() {
    let mut b = Cb::new();
    let variable = b.var_word_missing(4);
    let add = b.add(4, variable, variable);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(add, 0)], vec![]);
    let outcome = evaluate(&problem, &control(), 0);
    assert_eq!(
        outcome,
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::MissingValue
        }
    );
}

#[test]
fn a_malformed_node_wins_over_a_stop() {
    let mut b = Cb::new();
    let variable = b.var_word_missing(4);
    let add = b.add(4, variable, variable);
    let (nodes, values) = b.into_parts();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(add, 0)], vec![]);
    let outcome = evaluate(&problem, &stopped_control(), usize::MAX);
    assert_eq!(
        outcome,
        BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::MissingValue
        }
    );
}

// --- Deep cases: no recursion on depth; shared terms cost their node count, not their tree size. ---

#[test]
fn a_deep_addition_chain_runs_on_a_small_stack() {
    let width = 16u32;
    let steps = 100_000usize;
    let mut nodes: Vec<BvNode> = Vec::with_capacity(steps + 4);
    let mut values: Vec<Option<Value>> = Vec::with_capacity(steps + 4);
    nodes.push(BvNode::constant(width, &Word::from_u64(width, 0)));
    values.push(None);
    nodes.push(BvNode::constant(width, &Word::from_u64(width, 1)));
    values.push(None);
    let increment = 1u32;
    let mut running = 0u32;
    for _ in 0..steps {
        nodes.push(BvNode::op(
            BvKind::BvAdd,
            BvSort::BitVec { width },
            &[running, increment],
            BvPayload::None,
        ));
        values.push(None);
        running = nodes.len() as u32 - 1;
    }
    // running = steps = 100000; 100000 mod 2^16 = 34464.
    nodes.push(BvNode::constant(width, &Word::from_u64(width, 34_464)));
    values.push(None);
    let expected = nodes.len() as u32 - 1;
    nodes.push(BvNode::op(
        BvKind::Equal,
        BvSort::Boolean,
        &[running, expected],
        BvPayload::None,
    ));
    values.push(None);
    let assertion = nodes.len() as u32 - 1;
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);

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
        "the 100,000-deep chain must evaluate on a 256 KiB stack (no recursion on depth)"
    );
}

#[test]
fn a_shared_term_is_evaluated_by_nodes_not_by_tree_size() {
    let width = 44u32;
    let levels = 40usize;
    let mut nodes: Vec<BvNode> = Vec::with_capacity(levels + 3);
    let mut values: Vec<Option<Value>> = Vec::with_capacity(levels + 3);
    nodes.push(BvNode::constant(width, &Word::from_u64(width, 5)));
    values.push(None);
    let mut current = 0u32;
    for _ in 0..levels {
        nodes.push(BvNode::op(
            BvKind::BvAdd,
            BvSort::BitVec { width },
            &[current, current],
            BvPayload::None,
        ));
        values.push(None);
        current = nodes.len() as u32 - 1;
    }
    // current = 5 * 2^40; the unshared tree form has 2^41 - 1 nodes.
    nodes.push(BvNode::constant(width, &Word::from_u64(width, 5u64 << 40)));
    values.push(None);
    let expected = nodes.len() as u32 - 1;
    nodes.push(BvNode::op(
        BvKind::Equal,
        BvSort::Boolean,
        &[current, expected],
        BvPayload::None,
    ));
    values.push(None);
    let assertion = nodes.len() as u32 - 1;
    let budget = nodes.len();
    let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);
    // The budget is the table size (levels + 3), far below the tree size: it must not exhaust.
    let outcome = evaluate(&problem, &control(), budget);
    assert!(
        matches!(outcome, BvEvalResult::Satisfied),
        "a shared term of 2^41 tree nodes must evaluate within its node table: {outcome:?}"
    );
}

#[cfg(test)]
#[path = "bv_eval_bitlist_tests.rs"]
mod bitlist_tests;
#[cfg(test)]
#[path = "bv_eval_boundary_tests.rs"]
mod boundary_tests;
#[cfg(test)]
#[path = "bv_eval_byhand_tests.rs"]
mod byhand_tests;
#[cfg(test)]
#[path = "bv_eval_crossing_tests.rs"]
mod crossing_tests;
#[cfg(test)]
#[path = "bv_eval_formula_tests.rs"]
mod formula_tests;
#[cfg(test)]
#[path = "bv_eval_shift_div_table_tests.rs"]
mod shift_div_table_tests;
#[cfg(test)]
#[path = "bv_eval_stop_depth_tests.rs"]
mod stop_depth_tests;
#[cfg(test)]
#[path = "bv_eval_table_tests.rs"]
mod table_tests;
#[cfg(test)]
#[path = "bv_eval_wide_table_tests.rs"]
mod wide_table_tests;
#[cfg(test)]
#[path = "bv_eval_wide_tests.rs"]
mod wide_tests;
