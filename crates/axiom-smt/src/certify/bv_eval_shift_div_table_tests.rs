//! The kernel, run over every row of the shift and division reference table as a
//! one-operator problem. Each row is one of the eight shift/division operators applied to
//! its two operands; the kernel's answer must equal the solver-confirmed `expected` column.
//! The table's cvc5 and z3 columns must both read ok, and the visited rows must match the
//! header's count.

use super::super::*;
use super::{control, Cb};
use std::collections::BTreeMap;

const TABLE: &str = include_str!("../../tests/fixtures/bv/shift-division-vectors.tsv");

/// Map a table operator to the kernel kind. Every operator in this table yields a word.
fn map_operator(operator: &str) -> BvKind {
    match operator {
        "bvshl" => BvKind::BvShl,
        "bvlshr" => BvKind::Bvlshr,
        "bvashr" => BvKind::BvAshr,
        "bvudiv" => BvKind::BvUdiv,
        "bvurem" => BvKind::BvUrem,
        "bvsdiv" => BvKind::BvSdiv,
        "bvsrem" => BvKind::BvSrem,
        "bvsmod" => BvKind::BvSmod,
        other => panic!("operator {other} is not in the admitted signature"),
    }
}

fn decimal(s: &str) -> Integer {
    s.parse().expect("a decimal operand or expected value")
}

#[test]
fn the_shift_division_table_agrees_with_the_kernel() {
    let mut header_rows: Option<usize> = None;
    let mut rows = 0usize;
    let mut per_op: BTreeMap<&str, usize> = BTreeMap::new();
    let mut disagreements: Vec<String> = Vec::new();
    for line in TABLE.lines() {
        if let Some(rest) = line.strip_prefix('#') {
            if let Some(count) = rest.strip_prefix(" rows: ") {
                header_rows = Some(count.trim().parse().expect("the header row count"));
            }
            continue;
        }
        if line.is_empty() || line.starts_with("operator\t") {
            continue;
        }
        rows += 1;
        let fields: Vec<&str> = line.split('\t').collect();
        assert_eq!(fields.len(), 6, "a row has six columns: {line:?}");
        let (operator, width, operands, expected) = (fields[0], fields[1], fields[2], fields[3]);
        assert_eq!(fields[4], "ok", "the cvc5 column must be ok: {line:?}");
        assert_eq!(fields[5], "ok", "the z3 column must be ok: {line:?}");
        let width: u32 = width.parse().expect("the width");
        *per_op.entry(operator).or_insert(0) += 1;

        let mut builder = Cb::new();
        let args: Vec<u32> = operands
            .split(',')
            .map(|operand| builder.const_word_int(width, decimal(operand)))
            .collect();
        let op_node = builder.op(
            map_operator(operator),
            BvSort::BitVec { width },
            &args,
            BvPayload::None,
        );
        let expected_node = builder.const_word_int(width, decimal(expected));
        let assertion = builder.op(
            BvKind::Equal,
            BvSort::Boolean,
            &[op_node, expected_node],
            BvPayload::None,
        );
        let (nodes, values) = builder.into_parts();
        let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);
        let result = evaluate(&problem, &control(), usize::MAX);
        if !matches!(result, BvEvalResult::Satisfied) {
            disagreements.push(line.to_string());
        }
    }
    assert_eq!(
        header_rows,
        Some(18912),
        "the header must pin the table's row count"
    );
    assert_eq!(
        rows, 18912,
        "every row of the table is visited exactly once"
    );
    assert_eq!(
        per_op.len(),
        8,
        "all eight shift and division operators appear in the table"
    );
    for (operator, visited) in &per_op {
        assert!(*visited > 0, "operator {operator} was visited");
    }
    assert!(
        disagreements.is_empty(),
        "the kernel disagrees with the two-solver-confirmed table on {} rows: {disagreements:?}",
        disagreements.len()
    );
}
