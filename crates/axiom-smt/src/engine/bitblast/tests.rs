use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::aig::{Aig, AigBudget, AigLit, LoweredAig, NodeKind};
use crate::engine::bitblast::{
    add, add_signed_overflow, add_unsigned_overflow, bvsge, bvsgt, bvsle, bvslt, bvuge, bvugt,
    bvule, bvult, const_word, distinct, div_signed_overflow, equal, full_multiply, input_word,
    mul_signed_overflow, mul_unsigned_overflow, multiply, neg_overflow, negate, sign_extend,
    signed_digits, sparser_negation, sub, sub_signed_overflow, sub_unsigned_overflow, zero_extend,
    Word, WordError,
};
use crate::engine::lit::LBool;

use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::NoTheory;
use crate::query::CheckLimits;

/// One edge-producing operation: the width-mismatch check runs on all of these.
type EdgeOp = fn(&mut Aig, &Word, &Word) -> Result<AigLit, WordError>;

fn lower_all(aig: &Aig, roots: &[AigLit]) -> LoweredAig {
    aig.lower(
        roots,
        &AigBudget {
            max_vars: 1 << 30,
            max_clauses: 1 << 30,
            max_work: 1 << 30,
        },
        &CheckControl::new(&CheckLimits::default()),
    )
    .expect("ample budget")
}

fn solve_lowered(lowered: &LoweredAig) -> (SolveResult, Solver<NoTheory>) {
    let mut solver = Solver::new(NoTheory);
    for _ in 0..lowered.num_vars() {
        solver.new_var();
    }
    for clause in lowered.clauses() {
        solver.add_clause(clause);
    }
    let result = solver.solve(&[], &mut || false);
    (result, solver)
}

// The independent integer reference: unsigned values, signed by the top bit,
// no function of the module under test.

fn mod_mask(width: u32) -> u64 {
    if width < 64 {
        (1u64 << width) - 1
    } else {
        u64::MAX
    }
}

fn ref_add(x: u64, y: u64, width: u32) -> (u64, bool) {
    let full = x + y;
    (full & mod_mask(width), full > mod_mask(width))
}

fn ref_sub(x: u64, y: u64, width: u32) -> (u64, bool) {
    (x.wrapping_sub(y) & mod_mask(width), y > x)
}

fn ref_negate(x: u64, width: u32) -> u64 {
    x.wrapping_neg() & mod_mask(width)
}

fn signed(x: u64, width: u32) -> i64 {
    if width < 64 && x >= 1 << (width - 1) {
        x as i64 - (1i64 << width)
    } else {
        x as i64
    }
}

fn ref_add_signed_overflow(x: u64, y: u64, width: u32) -> bool {
    let (sum, _) = ref_add(x, y, width);
    let (sx, sy, sr) = (signed(x, width), signed(y, width), signed(sum, width));
    (sx >= 0 && sy >= 0 && sr < 0) || (sx < 0 && sy < 0 && sr >= 0)
}

fn ref_sub_signed_overflow(x: u64, y: u64, width: u32) -> bool {
    let (diff, _) = ref_sub(x, y, width);
    let (sx, sy, sr) = (signed(x, width), signed(y, width), signed(diff, width));
    (sx >= 0 && sy < 0 && sr < 0) || (sx < 0 && sy >= 0 && sr >= 0)
}

fn ref_neg_overflow(x: u64, width: u32) -> bool {
    x == 1 << (width - 1)
}

fn ref_mul(x: u64, y: u64, width: u32) -> u64 {
    (x * y) & mod_mask(width)
}

fn ref_full_mul(x: u64, y: u64) -> u64 {
    x * y
}

fn ref_mul_unsigned_overflow(x: u64, y: u64, width: u32) -> bool {
    x * y > mod_mask(width)
}

fn ref_mul_signed_overflow(x: u64, y: u64, width: u32) -> bool {
    let p = signed(x, width) * signed(y, width);
    let min = -(1i64 << (width - 1));
    let max = (1i64 << (width - 1)) - 1;
    p < min || p > max
}

fn ref_div_signed_overflow(x: u64, y: u64, width: u32) -> bool {
    x == 1 << (width - 1) && y == mod_mask(width)
}

// The independent evaluator of the graph: an edge's value from node kinds and
// the assignment of the input nodes.

fn node_value(
    aig: &Aig,
    node: u32,
    assign: &HashMap<u32, bool>,
    values: &mut Vec<bool>,
    done: &mut Vec<bool>,
) -> bool {
    if done[node as usize] {
        return values[node as usize];
    }
    let value = match aig.node_kind(node) {
        NodeKind::False => false,
        NodeKind::Input => assign[&node],
        NodeKind::And(a, b) => {
            lit_value(aig, a, assign, values, done) && lit_value(aig, b, assign, values, done)
        }
    };
    values[node as usize] = value;
    done[node as usize] = true;
    value
}

pub(crate) fn lit_value(
    aig: &Aig,
    lit: AigLit,
    assign: &HashMap<u32, bool>,
    values: &mut Vec<bool>,
    done: &mut Vec<bool>,
) -> bool {
    node_value(aig, lit.node(), assign, values, done) ^ lit.negated()
}

pub(crate) fn memo(aig: &Aig) -> (Vec<bool>, Vec<bool>) {
    let n = aig.node_count() as usize;
    (vec![false; n], vec![false; n])
}

/// The value of a constant-free circuit edge with no input assignment.
fn const_edge(aig: &Aig, lit: AigLit) -> bool {
    let (mut values, mut done) = memo(aig);
    lit_value(aig, lit, &HashMap::new(), &mut values, &mut done)
}

pub(crate) fn assign_word(assign: &mut HashMap<u32, bool>, word: &Word, value: u64) {
    for i in 0..word.width() as u64 {
        let bit = if i < 64 { (value >> i) & 1 == 1 } else { false };
        assign.insert(word.bit(i as usize).node(), bit);
    }
}

pub(crate) fn word_value(aig: &Aig, word: &Word, assign: &HashMap<u32, bool>) -> u64 {
    let (mut values, mut done) = memo(aig);
    let mut value = 0u64;
    for i in 0..word.width() as u64 {
        if lit_value(aig, word.bit(i as usize), assign, &mut values, &mut done) {
            value |= 1 << i;
        }
    }
    value
}

// Exhaustive checks at widths 1 to 4 against the integer reference.

#[test]
fn arithmetic_circuit_styles_match_independent_small_word_oracles() {
    use crate::engine::aig::CircuitStyle;
    for style in [CircuitStyle::Compact, CircuitStyle::Expanded] {
        for width in 1..=4 {
            let control = CheckControl::new(&CheckLimits::default());
            let mut aig = Aig::controlled_with_style(&control, style);
            let a = input_word(&mut aig, width).unwrap();
            let b = input_word(&mut aig, width).unwrap();
            let product = multiply(&mut aig, &a, &b).unwrap();
            let unsigned = bvule(&mut aig, &a, &b).unwrap();
            let signed_le = bvsle(&mut aig, &a, &b).unwrap();
            for x in 0..1u64 << width {
                for y in 0..1u64 << width {
                    let mut assign = HashMap::new();
                    assign_word(&mut assign, &a, x);
                    assign_word(&mut assign, &b, y);
                    assert_eq!(word_value(&aig, &product, &assign), ref_mul(x, y, width));
                    assert_eq!(const_or(&aig, unsigned, &assign), x <= y);
                    assert_eq!(
                        const_or(&aig, signed_le, &assign),
                        signed(x, width) <= signed(y, width)
                    );
                }
            }
        }
    }
}

#[test]
fn add_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let sum = add(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                let (want, _) = ref_add(xa, xb, width);
                assert_eq!(
                    word_value(&aig, &sum, &assign),
                    want,
                    "width {width}: {xa} + {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn sub_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let diff = sub(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                let (want, _) = ref_sub(xa, xb, width);
                assert_eq!(
                    word_value(&aig, &diff, &assign),
                    want,
                    "width {width}: {xa} - {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn negate_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let negated = negate(&mut aig, &a).unwrap();
        for xa in 0..1u64 << width {
            let mut assign = HashMap::new();
            assign_word(&mut assign, &a, xa);
            assert_eq!(
                word_value(&aig, &negated, &assign),
                ref_negate(xa, width),
                "width {width}: -{xa}"
            );
            cases += 1;
        }
    }
    assert_eq!(cases, 30, "widths 1..4: 2 + 4 + 8 + 16 values");
}

#[test]
fn equal_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let same = equal(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                assert_eq!(
                    const_or(&aig, same, &assign),
                    xa == xb,
                    "width {width}: {xa} == {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

fn const_or(aig: &Aig, lit: AigLit, assign: &HashMap<u32, bool>) -> bool {
    let (mut values, mut done) = memo(aig);
    lit_value(aig, lit, assign, &mut values, &mut done)
}

#[test]
fn distinct_matches_the_reference_at_widths_one_and_two() {
    let mut cases = 0usize;
    for width in 1..=2u32 {
        let mut aig = Aig::new();
        let w0 = input_word(&mut aig, width).expect("the width is one");
        let w1 = input_word(&mut aig, width).expect("the width is one");
        let w2 = input_word(&mut aig, width).expect("the width is one");
        let all_different =
            distinct(&mut aig, &[w0.clone(), w1.clone(), w2.clone()]).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                for xc in 0..1u64 << width {
                    let mut assign = HashMap::new();
                    assign_word(&mut assign, &w0, xa);
                    assign_word(&mut assign, &w1, xb);
                    assign_word(&mut assign, &w2, xc);
                    let want = xa != xb && xa != xc && xb != xc;
                    assert_eq!(
                        const_or(&aig, all_different, &assign),
                        want,
                        "width {width}: {xa}, {xb}, {xc}"
                    );
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 72, "width 1: 8 triples; width 2: 64");
}

fn check_comparator(
    width: u32,
    op: fn(&mut Aig, &Word, &Word) -> Result<AigLit, WordError>,
    reference: impl Fn(u64, u64, u32) -> bool,
    label: &str,
) -> usize {
    let mut aig = Aig::new();
    let a = input_word(&mut aig, width).expect("the width is one");
    let b = input_word(&mut aig, width).expect("the width is one");
    let result = op(&mut aig, &a, &b).expect("matching widths");
    let mut cases = 0usize;
    for xa in 0..1u64 << width {
        for xb in 0..1u64 << width {
            let mut assign = HashMap::new();
            assign_word(&mut assign, &a, xa);
            assign_word(&mut assign, &b, xb);
            assert_eq!(
                const_or(&aig, result, &assign),
                reference(xa, xb, width),
                "{label} width {width}: {xa}, {xb}"
            );
            cases += 1;
        }
    }
    cases
}

#[test]
fn the_eight_comparisons_match_the_reference_at_every_width() {
    let ref_ult = |x: u64, y: u64, _w: u32| x < y;
    let ref_uule = |x: u64, y: u64, _w: u32| x <= y;
    let ref_ugt = |x: u64, y: u64, _w: u32| x > y;
    let ref_uge = |x: u64, y: u64, _w: u32| x >= y;
    let ref_slt = |x: u64, y: u64, w: u32| signed(x, w) < signed(y, w);
    let ref_sle = |x: u64, y: u64, w: u32| signed(x, w) <= signed(y, w);
    let ref_sgt = |x: u64, y: u64, w: u32| signed(x, w) > signed(y, w);
    let ref_sge = |x: u64, y: u64, w: u32| signed(x, w) >= signed(y, w);
    let mut cases = 0usize;
    for width in 1..=4u32 {
        cases += check_comparator(width, bvult, ref_ult, "bvult");
        cases += check_comparator(width, bvule, ref_uule, "bvule");
        cases += check_comparator(width, bvugt, ref_ugt, "bvugt");
        cases += check_comparator(width, bvuge, ref_uge, "bvuge");
        cases += check_comparator(width, bvslt, ref_slt, "bvslt");
        cases += check_comparator(width, bvsle, ref_sle, "bvsle");
        cases += check_comparator(width, bvsgt, ref_sgt, "bvsgt");
        cases += check_comparator(width, bvsge, ref_sge, "bvsge");
    }
    assert_eq!(cases, 2720, "eight comparators over 340 pairs each");
}

#[test]
fn wide_borrow_predicates_match_integer_boundaries() {
    use rug::Integer;

    let width: u32 = 256;
    let modulus: Integer = Integer::from(1) << width;
    let minimum: Integer = -(Integer::from(1) << (width - 1));
    let maximum: Integer = (Integer::from(1) << (width - 1)) - 1u32;
    let inputs: [Integer; 8] = [
        Integer::from(0),
        Integer::from(1),
        (Integer::from(1) << 64u32) - 1u32,
        Integer::from(1) << 64u32,
        Integer::from(1) << 128u32,
        maximum.clone(),
        Integer::from(1) << 255u32,
        modulus.clone() - 1u32,
    ];
    let mut aig = Aig::new();
    let a = input_word(&mut aig, width).unwrap();
    let b = input_word(&mut aig, width).unwrap();
    let results = [
        bvult(&mut aig, &a, &b).unwrap(),
        bvule(&mut aig, &a, &b).unwrap(),
        bvugt(&mut aig, &a, &b).unwrap(),
        bvuge(&mut aig, &a, &b).unwrap(),
        bvslt(&mut aig, &a, &b).unwrap(),
        bvsle(&mut aig, &a, &b).unwrap(),
        bvsgt(&mut aig, &a, &b).unwrap(),
        bvsge(&mut aig, &a, &b).unwrap(),
        sub_unsigned_overflow(&mut aig, &a, &b).unwrap(),
        sub_signed_overflow(&mut aig, &a, &b).unwrap(),
    ];
    let signed = |value: &Integer| {
        if value.get_bit(width - 1) {
            value.clone() - &modulus
        } else {
            value.clone()
        }
    };
    for x in &inputs {
        for y in &inputs {
            let mut assignment = HashMap::new();
            for bit in 0..width {
                assignment.insert(a.bit(bit as usize).node(), x.get_bit(bit));
                assignment.insert(b.bit(bit as usize).node(), y.get_bit(bit));
            }
            let sx = signed(x);
            let sy = signed(y);
            let difference = sx.clone() - &sy;
            let expected = [
                x < y,
                x <= y,
                x > y,
                x >= y,
                sx < sy,
                sx <= sy,
                sx > sy,
                sx >= sy,
                x < y,
                difference < minimum || difference > maximum,
            ];
            let (mut values, mut done) = memo(&aig);
            for (index, (&result, expected)) in results.iter().zip(expected).enumerate() {
                assert_eq!(
                    lit_value(&aig, result, &assignment, &mut values, &mut done),
                    expected,
                    "predicate {index}: {x}, {y}"
                );
            }
        }
    }
}

#[test]
fn borrow_only_predicates_keep_independent_checks_and_reject_mutations() {
    use crate::certify::bitblast::{check_bit_blast, BitRoot, WireLit};
    use crate::certify::bitblast_compare::CircuitChecker;
    use crate::certify::bitblast_ops::{BvOp, BvOpRecord, BvResult};
    use crate::engine::bv_compose::bridge;

    let control = CheckControl::new(&CheckLimits::default());
    for width in [1, 4, 65, 256] {
        for (operation, build) in [
            (BvOp::Ult, bvult as EdgeOp),
            (BvOp::Slt, bvslt as EdgeOp),
            (BvOp::SubUOv, sub_unsigned_overflow as EdgeOp),
        ] {
            let mut aig = Aig::new();
            let a = input_word(&mut aig, width).unwrap();
            let b = input_word(&mut aig, width).unwrap();
            let result = build(&mut aig, &a, &b).unwrap();
            let lowered = lower_all(&aig, &[result]);
            let payload = bridge(&aig, &lowered);
            let accepted = check_bit_blast(&payload).unwrap();
            let bit = |edge: AigLit| {
                BitRoot::Wire(WireLit {
                    wire: payload
                        .identities
                        .iter()
                        .position(|&node| node == edge.node())
                        .unwrap() as u32,
                    negated: edge.negated(),
                })
            };
            let record = BvOpRecord {
                op: operation,
                width,
                operands: vec![
                    (0..width).map(|index| bit(a.bit(index as usize))).collect(),
                    (0..width).map(|index| bit(b.bit(index as usize))).collect(),
                ],
                result: BvResult::Predicate(bit(result)),
                ident: 0u32,
            };
            let mut checker = CircuitChecker::new(&accepted);
            let receipt = checker.check(&record, 16_000_000, &control).unwrap();
            assert!(receipt.matches(&accepted, &record));
            let mut changed = record.clone();
            changed.result = BvResult::Predicate(bit(result.negate()));
            assert!(checker.check(&changed, 16_000_000, &control).is_err());
            changed = record.clone();
            changed.operands.swap(0, 1);
            assert!(checker.check(&changed, 16_000_000, &control).is_err());
            assert!(checker.check(&record, 16_000_000, &control).is_ok());
        }
    }
}

#[test]
fn borrow_predicates_avoid_constructing_unobserved_difference_gates() {
    for width in [8, 65, 256] {
        let mut full = Aig::new();
        let a = input_word(&mut full, width).unwrap();
        let b = input_word(&mut full, width).unwrap();
        let old = super::sub_borrow(&mut full, &a, &b, AigLit::FALSE)
            .unwrap()
            .1;
        let mut pruned = Aig::new();
        let a = input_word(&mut pruned, width).unwrap();
        let b = input_word(&mut pruned, width).unwrap();
        let result = bvult(&mut pruned, &a, &b).unwrap();
        let before = lower_all(&full, &[old]);
        let after = lower_all(&pruned, &[result]);
        println!(
            "width={width} full_nodes={} borrow_nodes={} vars={} clauses={}",
            full.node_count(),
            pruned.node_count(),
            after.num_vars(),
            after.clauses().len()
        );
        assert!(pruned.node_count() < full.node_count());
        assert_eq!(after.num_vars(), before.num_vars());
        assert_eq!(after.clauses(), before.clauses());
    }
}

#[test]
fn the_addition_overflows_match_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let unsigned = add_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
        let signedov = add_signed_overflow(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                let (_, want) = ref_add(xa, xb, width);
                assert_eq!(
                    const_or(&aig, unsigned, &assign),
                    want,
                    "unsigned width {width}: {xa} + {xb}"
                );
                assert_eq!(
                    const_or(&aig, signedov, &assign),
                    ref_add_signed_overflow(xa, xb, width),
                    "signed width {width}: {xa} + {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn the_subtraction_overflows_match_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let unsigned = sub_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
        let signedov = sub_signed_overflow(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                let (_, want) = ref_sub(xa, xb, width);
                assert_eq!(
                    const_or(&aig, unsigned, &assign),
                    want,
                    "unsigned width {width}: {xa} - {xb}"
                );
                assert_eq!(
                    const_or(&aig, signedov, &assign),
                    ref_sub_signed_overflow(xa, xb, width),
                    "signed width {width}: {xa} - {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn negation_overflow_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let over = neg_overflow(&mut aig, &a);
        for xa in 0..1u64 << width {
            let mut assign = HashMap::new();
            assign_word(&mut assign, &a, xa);
            assert_eq!(
                const_or(&aig, over, &assign),
                ref_neg_overflow(xa, width),
                "width {width}: {xa}"
            );
            cases += 1;
        }
    }
    assert_eq!(cases, 30, "widths 1..4: 2 + 4 + 8 + 16 values");
}

#[test]
fn multiply_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let product = multiply(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                assert_eq!(
                    word_value(&aig, &product, &assign),
                    ref_mul(xa, xb, width),
                    "width {width}: {xa} * {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn constant_products_match_the_reference_on_either_side_at_every_width() {
    let (mut digits, mut dense) = (0usize, 0usize);
    for width in 1..=8u32 {
        for constant in 0..1u64 << width {
            for constant_first in [false, true] {
                let mut aig = Aig::new();
                let x = input_word(&mut aig, width).expect("the width is one");
                let c = const_word(constant, width).expect("the width is one");
                let product = if constant_first {
                    multiply(&mut aig, &c, &x)
                } else {
                    multiply(&mut aig, &x, &c)
                }
                .expect("matching widths");
                for value in 0..1u64 << width {
                    let mut assign = HashMap::new();
                    assign_word(&mut assign, &x, value);
                    assert_eq!(
                        word_value(&aig, &product, &assign),
                        ref_mul(value, constant, width),
                        "width {width}: {value} * {constant}"
                    );
                }
            }
            let word = const_word(constant, width).expect("the width is one");
            if signed_digits(&word).expect("small word").is_some() {
                digits += 1;
            } else if sparser_negation(&word).expect("small word").is_some() {
                dense += 1;
            }
        }
    }
    // Both constant recipes run on a share of these constants: 60 = 64 - 4 at width 8 takes
    // signed digits, and -2 at width 4 the sparser negation.
    assert!(digits > 0 && dense > 0, "{digits} {dense}");
}

#[test]
fn full_multiply_gives_the_exact_twice_width_product_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let product = full_multiply(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                assert_eq!(product.width(), width * 2, "width {width}");
                assert_eq!(
                    word_value(&aig, &product, &assign),
                    ref_full_mul(xa, xb),
                    "width {width}: {xa} * {xb} exactly"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn the_multiplication_overflows_match_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let unsigned = mul_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
        let signedov = mul_signed_overflow(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                assert_eq!(
                    const_or(&aig, unsigned, &assign),
                    ref_mul_unsigned_overflow(xa, xb, width),
                    "unsigned width {width}: {xa} * {xb}"
                );
                assert_eq!(
                    const_or(&aig, signedov, &assign),
                    ref_mul_signed_overflow(xa, xb, width),
                    "signed width {width}: {xa} * {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn signed_division_overflow_matches_the_reference_at_every_width() {
    let mut cases = 0usize;
    for width in 1..=4u32 {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is one");
        let b = input_word(&mut aig, width).expect("the width is one");
        let over = div_signed_overflow(&mut aig, &a, &b).expect("matching widths");
        for xa in 0..1u64 << width {
            for xb in 0..1u64 << width {
                let mut assign = HashMap::new();
                assign_word(&mut assign, &a, xa);
                assign_word(&mut assign, &b, xb);
                assert_eq!(
                    const_or(&aig, over, &assign),
                    ref_div_signed_overflow(xa, xb, width),
                    "width {width}: {xa} / {xb}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 340, "widths 1..4: 4 + 16 + 64 + 256 pairs");
}

#[test]
fn extend_matches_the_reference_at_every_width() {
    let aig = Aig::new();
    let mut cases = 0usize;
    for width in 1..=4u32 {
        for k in [0u32, width] {
            for xa in 0..1u64 << width {
                let a = const_word(xa, width).expect("the width is at least one");
                let zeroed = zero_extend(&a, k).expect("the width fits");
                let sign_ext = sign_extend(&a, k).expect("the width fits");
                assert_eq!(zeroed.width(), width + k, "zero width {width} k {k}");
                assert_eq!(sign_ext.width(), width + k, "sign width {width} k {k}");
                assert_eq!(
                    word_value(&aig, &zeroed, &HashMap::new()),
                    xa,
                    "zero value width {width} k {k}: {xa}"
                );
                let sign = if xa >= 1 << (width - 1) { 1u64 } else { 0 };
                let high = if sign == 1 {
                    ((1u64 << k) - 1) << width
                } else {
                    0
                };
                assert_eq!(
                    word_value(&aig, &sign_ext, &HashMap::new()),
                    xa | high,
                    "sign value width {width} k {k}: {xa}"
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 60, "widths 1..4: 2 * (2 + 4 + 8 + 16) values");
}

// The real SAT engine: at every input assignment the inputs are pinned by
// unit roots; requiring the result to equal the reference value is
// satisfiable, requiring it to differ is unsatisfiable.

fn pin(word: &Word, value: u64) -> Vec<AigLit> {
    (0..word.width() as u64)
        .map(|i| {
            let bit = word.bit(i as usize);
            if i < 64 && (value >> i) & 1 == 1 {
                bit
            } else {
                bit.negate()
            }
        })
        .collect()
}

fn pin_edge(lit: AigLit, value: bool) -> AigLit {
    if value {
        lit
    } else {
        lit.negate()
    }
}

/// Every assignment: the reference value solves, no differing bit solves.
fn sat_check_word_op(
    width: u32,
    build: impl Fn(&mut Aig) -> (Word, Word, Word),
    reference: impl Fn(u64, u64, u32) -> u64,
) -> (usize, usize) {
    let mut aig = Aig::new();
    let (a, b, result) = build(&mut aig);
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for xa in 0..1u64 << width {
        for xb in 0..1u64 << width {
            let want = reference(xa, xb, width);
            let mut roots = pin(&a, xa);
            roots.extend(pin(&b, xb));
            roots.extend(pin(&result, want));
            assert_eq!(
                solve_lowered(&lower_all(&aig, &roots)).0,
                SolveResult::Sat,
                "width {width}: {xa} vs {xb} must equal the reference"
            );
            sat += 1;
            for i in 0..width as u64 {
                let bit = result.bit(i as usize);
                let differing = if i < 64 && (want >> i) & 1 == 1 {
                    bit.negate()
                } else {
                    bit
                };
                let mut diff_roots = pin(&a, xa);
                diff_roots.extend(pin(&b, xb));
                diff_roots.push(differing);
                assert_eq!(
                    solve_lowered(&lower_all(&aig, &diff_roots)).0,
                    SolveResult::Unsat,
                    "width {width}: {xa} vs {xb} bit {i} must not differ"
                );
                unsat += 1;
            }
        }
    }
    (sat, unsat)
}

/// Every assignment: the reference value solves, its negation does not.
fn sat_check_edge_op(
    width: u32,
    build: impl Fn(&mut Aig) -> (Word, Word, AigLit),
    reference: impl Fn(u64, u64, u32) -> bool,
) -> (usize, usize) {
    let mut aig = Aig::new();
    let (a, b, result) = build(&mut aig);
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for xa in 0..1u64 << width {
        for xb in 0..1u64 << width {
            let want = reference(xa, xb, width);
            let mut roots = pin(&a, xa);
            roots.extend(pin(&b, xb));
            roots.push(pin_edge(result, want));
            assert_eq!(
                solve_lowered(&lower_all(&aig, &roots)).0,
                SolveResult::Sat,
                "width {width}: {xa} vs {xb} must equal the reference"
            );
            sat += 1;
            let mut diff_roots = pin(&a, xa);
            diff_roots.extend(pin(&b, xb));
            diff_roots.push(pin_edge(result, !want));
            assert_eq!(
                solve_lowered(&lower_all(&aig, &diff_roots)).0,
                SolveResult::Unsat,
                "width {width}: {xa} vs {xb} must not differ"
            );
            unsat += 1;
        }
    }
    (sat, unsat)
}

fn sat_check_unary_word_op(
    width: u32,
    build: impl Fn(&mut Aig) -> (Word, Word),
    reference: impl Fn(u64, u32) -> u64,
) -> (usize, usize) {
    let mut aig = Aig::new();
    let (a, result) = build(&mut aig);
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for xa in 0..1u64 << width {
        let want = reference(xa, width);
        let mut roots = pin(&a, xa);
        roots.extend(pin(&result, want));
        assert_eq!(
            solve_lowered(&lower_all(&aig, &roots)).0,
            SolveResult::Sat,
            "width {width}: {xa} must equal the reference"
        );
        sat += 1;
        for i in 0..width as u64 {
            let bit = result.bit(i as usize);
            let differing = if i < 64 && (want >> i) & 1 == 1 {
                bit.negate()
            } else {
                bit
            };
            let mut diff_roots = pin(&a, xa);
            diff_roots.push(differing);
            assert_eq!(
                solve_lowered(&lower_all(&aig, &diff_roots)).0,
                SolveResult::Unsat,
                "width {width}: {xa} bit {i} must not differ"
            );
            unsat += 1;
        }
    }
    (sat, unsat)
}

fn sat_check_unary_edge_op(
    width: u32,
    build: impl Fn(&mut Aig) -> (Word, AigLit),
    reference: impl Fn(u64, u32) -> bool,
) -> (usize, usize) {
    let mut aig = Aig::new();
    let (a, result) = build(&mut aig);
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for xa in 0..1u64 << width {
        let want = reference(xa, width);
        let mut roots = pin(&a, xa);
        roots.push(pin_edge(result, want));
        assert_eq!(
            solve_lowered(&lower_all(&aig, &roots)).0,
            SolveResult::Sat,
            "width {width}: {xa} must equal the reference"
        );
        sat += 1;
        let mut diff_roots = pin(&a, xa);
        diff_roots.push(pin_edge(result, !want));
        assert_eq!(
            solve_lowered(&lower_all(&aig, &diff_roots)).0,
            SolveResult::Unsat,
            "width {width}: {xa} must not differ"
        );
        unsat += 1;
    }
    (sat, unsat)
}

fn sat_check_distinct(width: u32) -> (usize, usize) {
    let mut aig = Aig::new();
    let w0 = input_word(&mut aig, width).expect("the width is one");
    let w1 = input_word(&mut aig, width).expect("the width is one");
    let w2 = input_word(&mut aig, width).expect("the width is one");
    let all_different =
        distinct(&mut aig, &[w0.clone(), w1.clone(), w2.clone()]).expect("matching widths");
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for xa in 0..1u64 << width {
        for xb in 0..1u64 << width {
            for xc in 0..1u64 << width {
                let want = xa != xb && xa != xc && xb != xc;
                let mut roots = pin(&w0, xa);
                roots.extend(pin(&w1, xb));
                roots.extend(pin(&w2, xc));
                roots.push(pin_edge(all_different, want));
                assert_eq!(
                    solve_lowered(&lower_all(&aig, &roots)).0,
                    SolveResult::Sat,
                    "width {width}: {xa}, {xb}, {xc} must equal the reference"
                );
                sat += 1;
                let mut diff_roots = pin(&w0, xa);
                diff_roots.extend(pin(&w1, xb));
                diff_roots.extend(pin(&w2, xc));
                diff_roots.push(pin_edge(all_different, !want));
                assert_eq!(
                    solve_lowered(&lower_all(&aig, &diff_roots)).0,
                    SolveResult::Unsat,
                    "width {width}: {xa}, {xb}, {xc} must not differ"
                );
                unsat += 1;
            }
        }
    }
    (sat, unsat)
}

#[test]
fn the_sat_engine_pins_every_operation_at_width_three() {
    let mut sat = 0usize;
    let mut unsat = 0usize;
    for (s, u) in [
        sat_check_word_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), add(g, &a, &b).expect("w"))
            },
            |x, y, w| ref_add(x, y, w).0,
        ),
        sat_check_word_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), sub(g, &a, &b).expect("w"))
            },
            |x, y, w| ref_sub(x, y, w).0,
        ),
        sat_check_unary_word_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                (a.clone(), negate(g, &a).unwrap())
            },
            ref_negate,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), equal(g, &a, &b).expect("w"))
            },
            |x, y, _| x == y,
        ),
        sat_check_distinct(3),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvult(g, &a, &b).expect("w"))
            },
            |x, y, _| x < y,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvule(g, &a, &b).expect("w"))
            },
            |x, y, _| x <= y,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvugt(g, &a, &b).expect("w"))
            },
            |x, y, _| x > y,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvuge(g, &a, &b).expect("w"))
            },
            |x, y, _| x >= y,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvslt(g, &a, &b).expect("w"))
            },
            |x, y, w| signed(x, w) < signed(y, w),
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvsle(g, &a, &b).expect("w"))
            },
            |x, y, w| signed(x, w) <= signed(y, w),
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvsgt(g, &a, &b).expect("w"))
            },
            |x, y, w| signed(x, w) > signed(y, w),
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (a.clone(), b.clone(), bvsge(g, &a, &b).expect("w"))
            },
            |x, y, w| signed(x, w) >= signed(y, w),
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (
                    a.clone(),
                    b.clone(),
                    add_unsigned_overflow(g, &a, &b).expect("w"),
                )
            },
            |x, y, w| ref_add(x, y, w).1,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (
                    a.clone(),
                    b.clone(),
                    add_signed_overflow(g, &a, &b).expect("w"),
                )
            },
            ref_add_signed_overflow,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (
                    a.clone(),
                    b.clone(),
                    sub_unsigned_overflow(g, &a, &b).expect("w"),
                )
            },
            |x, y, w| ref_sub(x, y, w).1,
        ),
        sat_check_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                let b = input_word(g, 3).expect("w");
                (
                    a.clone(),
                    b.clone(),
                    sub_signed_overflow(g, &a, &b).expect("w"),
                )
            },
            ref_sub_signed_overflow,
        ),
        sat_check_unary_edge_op(
            3,
            |g| {
                let a = input_word(g, 3).expect("w");
                (a.clone(), neg_overflow(g, &a))
            },
            ref_neg_overflow,
        ),
    ] {
        sat += s;
        unsat += u;
    }
    assert_eq!(sat, 1488, "one equal-to-reference solve per assignment");
    assert_eq!(
        unsat, 1760,
        "one differ-from-reference solve per bit or edge"
    );
}

#[test]
fn the_sat_engine_pins_add_and_signed_less_at_width_four() {
    let (sat, unsat) = sat_check_word_op(
        4,
        |g| {
            let a = input_word(g, 4).expect("w");
            let b = input_word(g, 4).expect("w");
            (a.clone(), b.clone(), add(g, &a, &b).expect("w"))
        },
        |x, y, w| ref_add(x, y, w).0,
    );
    assert_eq!(sat, 256);
    assert_eq!(unsat, 1024);
    let (sat, unsat) = sat_check_edge_op(
        4,
        |g| {
            let a = input_word(g, 4).expect("w");
            let b = input_word(g, 4).expect("w");
            (a.clone(), b.clone(), bvslt(g, &a, &b).expect("w"))
        },
        |x, y, w| signed(x, w) < signed(y, w),
    );
    assert_eq!(sat, 256);
    assert_eq!(unsat, 256);
}

#[test]
fn the_sat_engine_pins_multiply_and_the_overflow_predicates_at_width_three() {
    let (sat, unsat) = sat_check_word_op(
        3,
        |g| {
            let a = input_word(g, 3).expect("the width is one");
            let b = input_word(g, 3).expect("the width is one");
            (
                a.clone(),
                b.clone(),
                multiply(g, &a, &b).expect("matching widths"),
            )
        },
        ref_mul,
    );
    assert_eq!(
        sat, 64,
        "width 3: 8 x 8 pinned products equal the reference"
    );
    assert_eq!(unsat, 192, "each of the three bits is forced to differ");
    let (sat, unsat) = sat_check_edge_op(
        3,
        |g| {
            let a = input_word(g, 3).expect("the width is one");
            let b = input_word(g, 3).expect("the width is one");
            (
                a.clone(),
                b.clone(),
                mul_unsigned_overflow(g, &a, &b).expect("matching widths"),
            )
        },
        ref_mul_unsigned_overflow,
    );
    assert_eq!(sat, 64, "width 3: unsigned overflow equals the reference");
    assert_eq!(unsat, 64, "the negated predicate is unsatisfiable");
    let (sat, unsat) = sat_check_edge_op(
        3,
        |g| {
            let a = input_word(g, 3).expect("the width is one");
            let b = input_word(g, 3).expect("the width is one");
            (
                a.clone(),
                b.clone(),
                mul_signed_overflow(g, &a, &b).expect("matching widths"),
            )
        },
        ref_mul_signed_overflow,
    );
    assert_eq!(sat, 64, "width 3: signed overflow equals the reference");
    assert_eq!(unsat, 64, "the negated predicate is unsatisfiable");
    let (sat, unsat) = sat_check_edge_op(
        3,
        |g| {
            let a = input_word(g, 3).expect("the width is one");
            let b = input_word(g, 3).expect("the width is one");
            (
                a.clone(),
                b.clone(),
                div_signed_overflow(g, &a, &b).expect("matching widths"),
            )
        },
        ref_div_signed_overflow,
    );
    assert_eq!(
        sat, 64,
        "width 3: signed division overflow equals the reference"
    );
    assert_eq!(unsat, 64, "the negated predicate is unsatisfiable");
}

#[test]
fn the_engine_searches_unpinned_multiplication_constraints() {
    // x * y = 15, x > 1, y > 1 (unsigned), no unsigned overflow: satisfiable.
    let mut aig = Aig::new();
    let x = input_word(&mut aig, 4).expect("the width is one");
    let y = input_word(&mut aig, 4).expect("the width is one");
    let one = const_word(1, 4).expect("the width is one");
    let product = multiply(&mut aig, &x, &y).expect("matching widths");
    let over = mul_unsigned_overflow(&mut aig, &x, &y).expect("matching widths");
    let x_big = bvugt(&mut aig, &x, &one).expect("matching widths");
    let y_big = bvugt(&mut aig, &y, &one).expect("matching widths");
    let mut roots = vec![];
    for i in 0..4u32 {
        roots.push(product.bit(i as usize)); // 15 = 1111: every bit is true
    }
    roots.push(over.negate());
    roots.push(x_big);
    roots.push(y_big);
    let lowered = lower_all(&aig, &roots);
    let (result, solver) = solve_lowered(&lowered);
    assert_eq!(
        result,
        SolveResult::Sat,
        "x * y = 15 with x, y > 1 and no overflow is satisfiable"
    );
    let read = |word: &Word| -> u64 {
        let mut value = 0u64;
        for i in 0..4u32 {
            let lit = lowered
                .lit_of(word.bit(i as usize))
                .expect("the input bit is in the cone");
            if solver.model_value(lit) == LBool::True {
                value |= 1u64 << i;
            }
        }
        value
    };
    let xv = read(&x);
    let yv = read(&y);
    assert_eq!(xv * yv, 15, "the model's x and y multiply to 15");
    assert!(
        xv > 1 && yv > 1,
        "the model's x and y are both greater than 1"
    );

    // x * x = 2, no unsigned overflow: unsatisfiable (2 is not a square).
    let mut aig = Aig::new();
    let z = input_word(&mut aig, 4).expect("the width is one");
    let square = multiply(&mut aig, &z, &z).expect("matching widths");
    let over = mul_unsigned_overflow(&mut aig, &z, &z).expect("matching widths");
    let roots = vec![
        square.bit(0).negate(), // 2 = 0010
        square.bit(1),
        square.bit(2).negate(),
        square.bit(3).negate(),
        over.negate(),
    ];
    let (result, _) = solve_lowered(&lower_all(&aig, &roots));
    assert_eq!(
        result,
        SolveResult::Unsat,
        "x * x = 2 with no overflow is unsatisfiable"
    );
}

#[test]
fn the_one_bit_table() {
    let mut aig = Aig::new();
    let a = input_word(&mut aig, 1).expect("the width is one");
    let b = input_word(&mut aig, 1).expect("the width is one");
    let sum = add(&mut aig, &a, &b).expect("matching widths");
    let auo = add_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
    let aso = add_signed_overflow(&mut aig, &a, &b).expect("matching widths");
    let neo = neg_overflow(&mut aig, &a);
    let suo = sub_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
    let sso = sub_signed_overflow(&mut aig, &a, &b).expect("matching widths");
    let ult = bvult(&mut aig, &a, &b).expect("matching widths");
    let ule = bvule(&mut aig, &a, &b).expect("matching widths");
    let slt = bvslt(&mut aig, &a, &b).expect("matching widths");
    let sle = bvsle(&mut aig, &a, &b).expect("matching widths");
    let mut rows = 0usize;
    for aval in [false, true] {
        for bval in [false, true] {
            let mut assign = HashMap::new();
            assign.insert(a.bit(0).node(), aval);
            assign.insert(b.bit(0).node(), bval);
            assert_eq!(const_or(&aig, sum.bit(0), &assign), aval ^ bval, "the sum");
            assert_eq!(
                const_or(&aig, auo, &assign),
                aval && bval,
                "unsigned addition overflow"
            );
            assert_eq!(
                const_or(&aig, aso, &assign),
                aval && bval,
                "signed addition overflow"
            );
            assert_eq!(const_or(&aig, neo, &assign), aval, "negation overflow");
            assert_eq!(
                const_or(&aig, suo, &assign),
                !aval && bval,
                "unsigned subtraction overflow"
            );
            assert_eq!(
                const_or(&aig, sso, &assign),
                !aval && bval,
                "signed subtraction overflow"
            );
            assert_eq!(const_or(&aig, ult, &assign), !aval && bval, "unsigned less");
            assert_eq!(const_or(&aig, slt, &assign), aval && !bval, "signed less");
            assert_eq!(
                const_or(&aig, ule, &assign),
                !aval || bval,
                "unsigned less-or-equal"
            );
            assert_eq!(
                const_or(&aig, sle, &assign),
                aval || !bval,
                "signed less-or-equal"
            );
            rows += 10;
        }
    }
    assert_eq!(rows, 40, "ten predicates over the four one-bit assignments");

    // At any width: 1 + 1 at width 1 is 0 with both addition overflows true;
    // unsigned 1 < 0 is false, signed -1 < 0 is true.
    let mut g = Aig::new();
    let one = const_word(1, 1).expect("the width is one");
    let zero = const_word(0, 1).expect("the width is one");
    let s = add(&mut g, &one, &one).expect("matching widths");
    assert!(!const_edge(&g, s.bit(0)), "1 + 1 at width 1 is 0");
    let auo = add_unsigned_overflow(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, auo), "the unsigned addition overflows");
    let aso = add_signed_overflow(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, aso), "the signed addition overflows");
    let ult = bvult(&mut g, &one, &zero).expect("matching widths");
    assert!(!const_edge(&g, ult), "unsigned 1 < 0 is false");
    let slt = bvslt(&mut g, &one, &zero).expect("matching widths");
    assert!(const_edge(&g, slt), "signed -1 < 0 is true");
}

#[test]
fn const_words_reduce_modulo_the_width() {
    let w = const_word(5, 2).expect("the width is one");
    assert_eq!(
        w.bit(0),
        AigLit::TRUE,
        "5 mod 4 is 1, least significant bit"
    );
    assert_eq!(
        w.bit(1),
        AigLit::FALSE,
        "5 mod 4 is 1, most significant bit"
    );
    let w = const_word(u64::MAX, 4).expect("the width is one");
    for i in 0..4usize {
        assert_eq!(w.bit(i), AigLit::TRUE, "every bit set");
    }
    let w = const_word(256, 8).expect("the width is one");
    for i in 0..8usize {
        assert_eq!(w.bit(i), AigLit::FALSE, "256 mod 256 is 0");
    }
    let aig = Aig::new();
    let w = const_word(17, 5).expect("the width is one");
    assert_eq!(
        word_value(&aig, &w, &HashMap::new()),
        17,
        "no gate is needed for a constant"
    );
}

#[test]
fn rebuilding_the_same_operation_adds_no_nodes() {
    let mut aig = Aig::new();
    let a = input_word(&mut aig, 4).expect("the width is one");
    let b = input_word(&mut aig, 4).expect("the width is one");
    add(&mut aig, &a, &b).expect("matching widths");
    let after_first_add = aig.node_count();
    add(&mut aig, &a, &b).expect("matching widths");
    assert_eq!(
        aig.node_count(),
        after_first_add,
        "the second adder shares every gate"
    );
    // The overflow predicate recomputes the same carry chain.
    add_unsigned_overflow(&mut aig, &a, &b).expect("matching widths");
    assert_eq!(
        aig.node_count(),
        after_first_add,
        "the overflow shares the carry chain"
    );
    bvslt(&mut aig, &a, &b).expect("matching widths");
    let after_first_slt = aig.node_count();
    bvslt(&mut aig, &a, &b).expect("matching widths");
    assert_eq!(
        aig.node_count(),
        after_first_slt,
        "the second comparator shares every gate"
    );
}

#[test]
fn a_width_mismatch_refuses_before_building_a_gate() {
    let mut aig = Aig::new();
    let two = input_word(&mut aig, 2).expect("the width is one");
    let three = input_word(&mut aig, 3).expect("the width is one");
    let count = aig.node_count();
    let mismatch = WordError::WidthMismatch { left: 2, right: 3 };
    assert_eq!(add(&mut aig, &two, &three), Err(mismatch));
    assert_eq!(sub(&mut aig, &two, &three), Err(mismatch));
    let edge_ops: [EdgeOp; 12] = [
        bvult,
        bvule,
        bvugt,
        bvuge,
        bvslt,
        bvsle,
        bvsgt,
        bvsge,
        add_unsigned_overflow,
        add_signed_overflow,
        sub_unsigned_overflow,
        sub_signed_overflow,
    ];
    for op in edge_ops {
        assert!(
            matches!(
                op(&mut aig, &two, &three),
                Err(WordError::WidthMismatch { .. })
            ),
            "the mismatch is refused"
        );
    }
    assert_eq!(
        distinct(&mut aig, &[two.clone(), three.clone()]),
        Err(mismatch)
    );
    assert_eq!(aig.node_count(), count, "no gate was built");
}

#[test]
fn a_zero_width_is_refused() {
    assert_eq!(Word::new(Vec::new()), Err(WordError::Empty));
    assert_eq!(const_word(5, 0), Err(WordError::Empty));
    let mut aig = Aig::new();
    assert_eq!(input_word(&mut aig, 0), Err(WordError::Empty));
    assert_eq!(aig.node_count(), 1, "no input was allocated");
}

#[test]
fn the_gate_counts_at_width_four_do_not_grow() {
    fn gates_of(build: impl FnOnce(&mut Aig) -> u32) -> u32 {
        let mut aig = Aig::new();
        let inputs = build(&mut aig);
        aig.node_count() - inputs
    }
    let add_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        add(g, &a, &b).expect("matching widths");
        8
    });
    let sub_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        sub(g, &a, &b).expect("matching widths");
        8
    });
    let equal_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        equal(g, &a, &b).expect("matching widths");
        8
    });
    let negate_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        negate(g, &a).expect("a width of four");
        4
    });
    let distinct_gates = gates_of(|g| {
        let w0 = input_word(g, 4).expect("the width is one");
        let w1 = input_word(g, 4).expect("the width is one");
        let w2 = input_word(g, 4).expect("the width is one");
        distinct(g, &[w0.clone(), w1.clone(), w2.clone()]).expect("matching widths");
        12
    });
    let ult_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        bvult(g, &a, &b).expect("matching widths");
        8
    });
    let slt_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        bvslt(g, &a, &b).expect("matching widths");
        8
    });
    let auo_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        add_unsigned_overflow(g, &a, &b).expect("matching widths");
        8
    });
    let aso_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        add_signed_overflow(g, &a, &b).expect("matching widths");
        8
    });
    let neo_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        neg_overflow(g, &a);
        4
    });
    let mul_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        multiply(g, &a, &b).expect("matching widths");
        8
    });
    let umulo_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        mul_unsigned_overflow(g, &a, &b).expect("matching widths");
        8
    });
    let smulo_gates = gates_of(|g| {
        let a = input_word(g, 4).expect("the width is one");
        let b = input_word(g, 4).expect("the width is one");
        mul_signed_overflow(g, &a, &b).expect("matching widths");
        8
    });
    // Upper bounds: a smaller circuit passes and growth fails.
    assert!(add_gates <= 39, "{add_gates}");
    assert!(sub_gates <= 37, "{sub_gates}");
    assert!(equal_gates <= 16, "{equal_gates}");
    assert!(negate_gates <= 16, "{negate_gates}");
    assert!(distinct_gates <= 48, "{distinct_gates}");
    assert!(ult_gates <= 17, "{ult_gates}");
    assert!(slt_gates <= 23, "{slt_gates}");
    assert!(auo_gates <= 39, "{auo_gates}");
    assert!(aso_gates <= 44, "{aso_gates}");
    assert!(neo_gates <= 4, "{neo_gates}");
    assert!(mul_gates <= 59, "{mul_gates}");
    assert!(umulo_gates <= 127, "{umulo_gates}");
    assert!(smulo_gates <= 584, "{smulo_gates}");
}

// One test per production decision line: each builds the smallest circuit in
// which its alteration is visible and asserts the value the correct code
// produces.

#[test]
fn caught_adder_dropping_the_carry() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let sum = add(&mut g, &one, &one).expect("matching widths");
    assert!(!const_edge(&g, sum.bit(0)), "1 + 1 mod 4 is even");
    assert!(const_edge(&g, sum.bit(1)), "the carry into bit one");
}

#[test]
fn caught_substarting_with_a_borrow() {
    let mut g = Aig::new();
    let zero = const_word(0, 2).expect("the width is one");
    let diff = sub(&mut g, &zero, &zero).expect("matching widths");
    assert_eq!(word_value(&g, &diff, &HashMap::new()), 0, "0 - 0 is 0");
}

#[test]
fn caught_comparator_with_swapped_operands() {
    let mut g = Aig::new();
    let zero = const_word(0, 2).expect("the width is one");
    let one = const_word(1, 2).expect("the width is one");
    let less = bvult(&mut g, &zero, &one).expect("matching widths");
    assert!(const_edge(&g, less), "0 < 1 unsigned");
}

#[test]
fn caught_signed_comparator_ignoring_the_sign_bit() {
    let mut g = Aig::new();
    let neg = const_word(2, 2).expect("the width is one");
    let pos = const_word(1, 2).expect("the width is one");
    let less = bvslt(&mut g, &neg, &pos).expect("matching widths");
    assert!(const_edge(&g, less), "signed -1 < 1");
}

#[test]
fn caught_less_or_equal_collapse_to_less() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let ule = bvule(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, ule), "unsigned 1 <= 1");
    let sle = bvsle(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, sle), "signed 1 <= 1");
}

#[test]
fn caught_negation_overflow() {
    let mut g = Aig::new();
    let min = const_word(2, 2).expect("the width is one");
    let not_min = const_word(3, 2).expect("the width is one");
    let min_over = neg_overflow(&mut g, &min);
    assert!(
        const_edge(&g, min_over),
        "the minimum signed value overflows negation"
    );
    let other = neg_overflow(&mut g, &not_min);
    assert!(!const_edge(&g, other), "the next value does not");
}

#[test]
fn caught_unsigned_addition_overflow() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let zero = const_word(0, 2).expect("the width is one");
    let two = const_word(2, 2).expect("the width is one");
    let over = add_unsigned_overflow(&mut g, &two, &two).expect("matching widths");
    assert!(const_edge(&g, over), "2 + 2 overflows unsigned width 2");
    let none = add_unsigned_overflow(&mut g, &one, &zero).expect("matching widths");
    assert!(!const_edge(&g, none), "1 + 0 does not");
}

#[test]
fn caught_signed_addition_overflow() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let zero = const_word(0, 2).expect("the width is one");
    let over = add_signed_overflow(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, over), "1 + 1 overflows signed width 2");
    let none = add_signed_overflow(&mut g, &one, &zero).expect("matching widths");
    assert!(!const_edge(&g, none), "1 + 0 does not");
}

#[test]
fn caught_unsigned_subtraction_overflow() {
    let mut g = Aig::new();
    let zero = const_word(0, 2).expect("the width is one");
    let one = const_word(1, 2).expect("the width is one");
    let over = sub_unsigned_overflow(&mut g, &zero, &one).expect("matching widths");
    assert!(const_edge(&g, over), "0 - 1 overflows unsigned");
    let none = sub_unsigned_overflow(&mut g, &one, &zero).expect("matching widths");
    assert!(!const_edge(&g, none), "1 - 0 does not");
}

#[test]
fn caught_signed_subtraction_overflow() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let neg = const_word(2, 2).expect("the width is one");
    let zero = const_word(0, 2).expect("the width is one");
    let over = sub_signed_overflow(&mut g, &one, &neg).expect("matching widths");
    assert!(const_edge(&g, over), "1 - (-1) overflows signed width 2");
    let none = sub_signed_overflow(&mut g, &one, &zero).expect("matching widths");
    assert!(!const_edge(&g, none), "1 - 0 does not");
}

#[test]
fn caught_equality_skipping_one_bit() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let three = const_word(3, 2).expect("the width is one");
    let ne = equal(&mut g, &one, &three).expect("matching widths");
    assert!(!const_edge(&g, ne), "01 != 11");
    let eq = equal(&mut g, &one, &one).expect("matching widths");
    assert!(const_edge(&g, eq), "01 == 01");
}

#[test]
fn caught_distinct_skipping_one_pair() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let zero = const_word(0, 2).expect("the width is one");
    let d = distinct(&mut g, &[one.clone(), one.clone(), zero.clone()]).expect("matching widths");
    assert!(!const_edge(&g, d), "two equal words");
}

#[test]
fn caught_constant_word_with_swapped_bits() {
    let w = const_word(1, 2).expect("the width is one");
    assert_eq!(w.bit(0), AigLit::TRUE, "least significant bit");
    assert_eq!(w.bit(1), AigLit::FALSE, "most significant bit");
    let w = const_word(2, 2).expect("the width is one");
    assert_eq!(w.bit(0), AigLit::FALSE, "least significant bit");
    assert_eq!(w.bit(1), AigLit::TRUE, "most significant bit");
}

#[test]
fn caught_multiplier_with_unshifted_partial_product() {
    let mut g = Aig::new();
    let two = const_word(2, 2).expect("the width is one");
    let product = multiply(&mut g, &two, &two).expect("matching widths");
    assert_eq!(
        word_value(&g, &product, &HashMap::new()),
        0,
        "2 * 2 mod 4 is 0: the second partial product is shifted"
    );
}

#[test]
fn caught_multiplier_dropping_the_last_partial_product() {
    let mut g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let two = const_word(2, 2).expect("the width is one");
    let product = multiply(&mut g, &one, &two).expect("matching widths");
    assert_eq!(
        word_value(&g, &product, &HashMap::new()),
        2,
        "1 * 2 mod 4 is 2: the top partial product is included"
    );
}

#[test]
fn caught_multiplication_overflow_reading_the_wrong_bits() {
    let mut g = Aig::new();
    let two = const_word(2, 2).expect("the width is one");
    let over = mul_unsigned_overflow(&mut g, &two, &two).expect("matching widths");
    assert!(
        const_edge(&g, over),
        "2 * 2 = 4 sets the high half, not the low half"
    );
}

#[test]
fn caught_signed_multiplication_overflow_with_zero_extended_operands() {
    let mut g = Aig::new();
    let neg_one = const_word(3, 2).expect("the width is one");
    let over = mul_signed_overflow(&mut g, &neg_one, &neg_one).expect("matching widths");
    assert!(
        !const_edge(&g, over),
        "signed -1 * -1 = 1 fits in width 2: the operands are sign-extended"
    );
}

#[test]
fn caught_signed_multiplication_overflow_omitting_a_high_bit() {
    let mut g = Aig::new();
    let three = const_word(3, 3).expect("the width is one");
    let over = mul_signed_overflow(&mut g, &three, &three).expect("matching widths");
    assert!(
        const_edge(&g, over),
        "signed 3 * 3 = 9 overflows width 3: every high bit is compared to the sign"
    );
}

#[test]
fn caught_division_overflow_testing_the_wrong_constant() {
    let mut g = Aig::new();
    let min = const_word(2, 2).expect("the width is one");
    let neg_one = const_word(3, 2).expect("the width is one");
    let over = div_signed_overflow(&mut g, &min, &neg_one).expect("matching widths");
    assert!(
        const_edge(&g, over),
        "-2 / -1 is the only signed division overflow"
    );
    let other = div_signed_overflow(&mut g, &min, &min).expect("matching widths");
    assert!(!const_edge(&g, other), "-2 / -2 is not");
}

#[test]
fn caught_sign_extension_copying_the_wrong_bit() {
    let g = Aig::new();
    let one = const_word(1, 2).expect("the width is one");
    let extended = sign_extend(&one, 2).expect("the width fits");
    assert_eq!(
        word_value(&g, &extended, &HashMap::new()),
        1,
        "sign-extending 01 by two bits is 0001, not 1101"
    );
}

#[test]
fn caught_zero_extension_width_off_by_one() {
    let g = Aig::new();
    let one = const_word(1, 1).expect("the width is one");
    let extended = zero_extend(&one, 1).expect("the width fits");
    assert_eq!(
        extended.width(),
        2,
        "a 1-bit word zero-extended by 1 is 2 bits"
    );
    assert_eq!(
        word_value(&g, &extended, &HashMap::new()),
        1,
        "the value is preserved"
    );
}

#[path = "reference_tests.rs"]
mod reference_tests;
