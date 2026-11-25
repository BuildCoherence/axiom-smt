//! The kernel, run over every row of the existing reference table as a one-operator problem.
//! Each row is a single operator applied to its operands; the kernel's answer must agree with
//! the solver-confirmed `expected` column. The table's cvc5 and z3 columns must both read ok.

use super::super::*;
use super::{control, Cb};

const TABLE: &str = include_str!("../../tests/fixtures/bv/reference-vectors.tsv");

/// The operators that yield a word (their expected column is a decimal); the rest yield a
/// Boolean (their expected column is true or false).
fn is_word_op(operator: &str) -> bool {
    matches!(operator, "bvneg" | "bvadd" | "bvsub" | "bvmul")
}

/// Map a table operator to the kernel kind and the result sort it declares.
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
fn the_reference_table_agrees_with_the_kernel() {
    let mut agreed = 0usize;
    let mut data_rows = 0usize;
    let mut disagreements: Vec<String> = Vec::new();
    for line in TABLE.lines() {
        if line.is_empty() || line.starts_with('#') || line.starts_with("operator\t") {
            continue;
        }
        data_rows += 1;
        let fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(fields.len(), 6, "a row has six columns: {line:?}");
        let (operator, width, operands, expected) = (fields[0], fields[1], fields[2], fields[3]);
        assert_eq!(fields[4], "ok", "cvc5 column must be ok: {line:?}");
        assert_eq!(fields[5], "ok", "z3 column must be ok: {line:?}");
        let width: u32 = width.parse().expect("width");

        let mut builder = Cb::new();
        let args: Vec<u32> = operands
            .split(',')
            .map(|operand| builder.const_word(width, operand.parse::<u64>().expect("operand")))
            .collect();
        let (kind, result_sort) = map_operator(operator, width);
        let op_node = builder.op(kind, result_sort, &args, BvPayload::None);
        let assertion = if is_word_op(operator) {
            let expected_value: u64 = expected.parse().expect("expected decimal");
            let expected_node = builder.const_word(width, expected_value);
            builder.op(
                BvKind::Equal,
                BvSort::Boolean,
                &[op_node, expected_node],
                BvPayload::None,
            )
        } else {
            op_node
        };
        let (nodes, values) = builder.into_parts();
        let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);
        let result = evaluate(&problem, &control(), usize::MAX);
        let ok = if is_word_op(operator) {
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
            disagreements.push(line.to_string());
        }
    }
    assert!(
        disagreements.is_empty(),
        "the kernel disagrees with the solver-confirmed reference on {} rows: {disagreements:?}",
        disagreements.len()
    );
    assert_eq!(
        agreed, 6860,
        "expected 6860 agreed rows, evaluated {agreed} of {data_rows}"
    );
}
