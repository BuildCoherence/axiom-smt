//! The kernel, run over every row of the wide table: each row is a single operator
//! applied to its operands, and the kernel's answer must agree with the evaluator's
//! expected value. Every row is additionally confirmed by both reference solvers
//! (their columns must read ok), so a disagreement would be a finding on both sides.

use super::super::*;
use super::{control, Cb};
use rug::Integer;

const WIDE: &str = include_str!("../../tests/fixtures/bv/wide-vectors.tsv");

const EXPECTED_ROWS: usize = 38018;

/// A decimal operand (possibly wider than 64 bits) as a constant node.
fn const_dec(builder: &mut Cb, width: u32, value: &str) -> u32 {
    let integer: Integer = value.parse().expect("a decimal operand");
    builder.const_word_int(width, integer)
}

/// The operators that yield a word (their expected column is a decimal); the rest
/// yield a Boolean (expected true / false), and bvselect yields a one-bit word.
fn is_word_operator(operator: &str) -> bool {
    matches!(operator, "bvneg" | "bvadd" | "bvsub" | "bvmul")
}

/// Map a table operator to the kernel kind and its declared result sort.
fn map_operator(operator: &str, width: u32) -> (BvKind, BvSort) {
    let word = BvSort::BitVec { width };
    match operator {
        "bvneg" => (BvKind::BvNeg, word),
        "bvadd" => (BvKind::BvAdd, word),
        "bvsub" => (BvKind::BvSub, word),
        "bvmul" => (BvKind::BvMul, word),
        "bvnego" => (BvKind::BvNegO, BvSort::Boolean),
        "bvuaddo" => (BvKind::BvUAddO, BvSort::Boolean),
        "bvsaddo" => (BvKind::BvSAddO, BvSort::Boolean),
        "bvusubo" => (BvKind::BvUSubO, BvSort::Boolean),
        "bvssubo" => (BvKind::BvSSubO, BvSort::Boolean),
        "bvumulo" => (BvKind::BvUMulO, BvSort::Boolean),
        "bvsmulo" => (BvKind::BvSMulO, BvSort::Boolean),
        "bvsdivo" => (BvKind::BvSDivO, BvSort::Boolean),
        "bvult" => (BvKind::BvUlt, BvSort::Boolean),
        "bvule" => (BvKind::BvUle, BvSort::Boolean),
        "bvugt" => (BvKind::BvUgt, BvSort::Boolean),
        "bvuge" => (BvKind::BvUge, BvSort::Boolean),
        "bvslt" => (BvKind::BvSlt, BvSort::Boolean),
        "bvsle" => (BvKind::BvSle, BvSort::Boolean),
        "bvsgt" => (BvKind::BvSgt, BvSort::Boolean),
        "bvsge" => (BvKind::BvSge, BvSort::Boolean),
        "bvequal" => (BvKind::Equal, BvSort::Boolean),
        "bvdistinct" => (BvKind::Distinct, BvSort::Boolean),
        other => panic!("operator {other} is not in the admitted signature"),
    }
}

#[test]
fn the_wide_table_agrees_with_the_kernel() {
    let mut rows = 0usize;
    let mut agreed = 0usize;
    let mut cvc5_ok = 0usize;
    let mut z3_ok = 0usize;
    let mut disagreements = 0usize;
    let mut unverified = 0usize;
    let mut failing: Vec<String> = Vec::new();
    for line in WIDE.lines() {
        if line.is_empty() || line.starts_with('#') || line.starts_with("operator\t") {
            continue;
        }
        rows += 1;
        let fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(fields.len(), 6, "a row has six columns: {line:?}");
        let (operator, width, operands, expected) = (fields[0], fields[1], fields[2], fields[3]);
        let (cvc5, z3) = (fields[4], fields[5]);
        if cvc5 == "ok" {
            cvc5_ok += 1;
        } else {
            unverified += 1;
            if cvc5 != "disagree" {
                failing.push(format!("cvc5 column is {cvc5:?} on: {line}"));
            }
        }
        if z3 == "ok" {
            z3_ok += 1;
        } else {
            unverified += 1;
            if z3 != "disagree" {
                failing.push(format!("z3 column is {z3:?} on: {line}"));
            }
        }
        let width: u32 = width.parse().expect("width");
        let operand_strings: Vec<&str> = operands.split(',').collect();

        let mut builder = Cb::new();
        let assertion = if operator == "bvselect" {
            let word = const_dec(&mut builder, width, operand_strings[0]);
            let index: u32 = operand_strings[1].parse().expect("select index");
            let select_node = builder.op(
                BvKind::BvSelect,
                BvSort::BitVec { width: 1 },
                &[word],
                BvPayload::SelectIndex(index),
            );
            let bit = u64::from(expected == "true");
            let bit_node = builder.const_word(1, bit);
            builder.op(
                BvKind::Equal,
                BvSort::Boolean,
                &[select_node, bit_node],
                BvPayload::None,
            )
        } else {
            let (kind, result_sort) = map_operator(operator, width);
            let args: Vec<u32> = operand_strings
                .iter()
                .map(|s| const_dec(&mut builder, width, s))
                .collect();
            let op_node = builder.op(kind, result_sort, &args, BvPayload::None);
            if is_word_operator(operator) {
                let expected_value: Integer = expected.parse().expect("expected decimal");
                let expected_node = builder.const_word_int(width, expected_value);
                builder.op(
                    BvKind::Equal,
                    BvSort::Boolean,
                    &[op_node, expected_node],
                    BvPayload::None,
                )
            } else {
                op_node
            }
        };
        let (nodes, values) = builder.into_parts();
        let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);
        let result = evaluate(&problem, &control(), usize::MAX);
        let ok = if is_word_operator(operator) || operator == "bvselect" {
            matches!(result, BvEvalResult::Satisfied)
        } else {
            match expected {
                "true" => matches!(result, BvEvalResult::Satisfied),
                _ => matches!(result, BvEvalResult::False { .. }),
            }
        };
        if ok {
            agreed += 1;
        } else {
            disagreements += 1;
            failing.push(line.to_string());
        }
    }
    assert!(
        failing.is_empty(),
        "{} wide-row problems: {failing:?}",
        failing.len()
    );
    assert_eq!(
        rows, EXPECTED_ROWS,
        "expected {EXPECTED_ROWS} wide rows, read {rows}"
    );
    assert_eq!(
        agreed, EXPECTED_ROWS,
        "the kernel disagrees on {disagreements} wide rows"
    );
    assert_eq!(cvc5_ok, EXPECTED_ROWS, "cvc5 confirmed {cvc5_ok} rows");
    assert_eq!(z3_ok, EXPECTED_ROWS, "z3 confirmed {z3_ok} rows");
    assert_eq!(unverified, 0, "no row may be left unverified");
}
