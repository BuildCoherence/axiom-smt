//! The kernel, run over every row of the two-solver wide reference table as a one-operator
//! problem. Each row is one operator applied to its operands at widths 8 to 100; the kernel's
//! answer must equal the solver-confirmed `expected` column. The table's cvc5 and z3 columns
//! must both read ok, the visited rows must match the header's count, and all 35 operators
//! must appear.

use super::super::*;
use super::{control, Cb};
use std::collections::BTreeMap;

const TABLE: &str = include_str!("../../tests/fixtures/bv/wide-reference-vectors.tsv");

/// The operators whose result is a word; every other operator of the table yields a Boolean.
fn is_word_op(operator: &str) -> bool {
    matches!(
        operator,
        "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvneg"
            | "bvnot"
            | "bvand"
            | "bvor"
            | "bvxor"
            | "bvnand"
            | "bvnor"
            | "bvxnor"
            | "bvcomp"
            | "concat"
            | "extract"
            | "zero_extend"
            | "sign_extend"
            | "repeat"
            | "rotate_left"
            | "rotate_right"
    )
}

/// Map a plain (index-free) table operator to its kernel kind.
fn plain_kind(operator: &str) -> BvKind {
    match operator {
        "bvadd" => BvKind::BvAdd,
        "bvsub" => BvKind::BvSub,
        "bvmul" => BvKind::BvMul,
        "bvneg" => BvKind::BvNeg,
        "bvnot" => BvKind::BvNot,
        "bvand" => BvKind::BvAnd,
        "bvor" => BvKind::BvOr,
        "bvxor" => BvKind::BvXor,
        "bvnand" => BvKind::BvNand,
        "bvnor" => BvKind::BvNor,
        "bvxnor" => BvKind::BvXnor,
        "bvcomp" => BvKind::BvComp,
        "bvult" => BvKind::BvUlt,
        "bvule" => BvKind::BvUle,
        "bvugt" => BvKind::BvUgt,
        "bvuge" => BvKind::BvUge,
        "bvslt" => BvKind::BvSlt,
        "bvsle" => BvKind::BvSle,
        "bvsgt" => BvKind::BvSgt,
        "bvsge" => BvKind::BvSge,
        "bvuaddo" => BvKind::BvUAddO,
        "bvsaddo" => BvKind::BvSAddO,
        "bvusubo" => BvKind::BvUSubO,
        "bvssubo" => BvKind::BvSSubO,
        "bvumulo" => BvKind::BvUMulO,
        "bvsmulo" => BvKind::BvSMulO,
        "bvsdivo" => BvKind::BvSDivO,
        "bvnego" => BvKind::BvNegO,
        other => panic!("operator {other} is not in the admitted signature"),
    }
}

/// Split an operator name with an index clause, `name[i]` or `name[i,j]`.
fn split_clause(operator: &str) -> (&str, Option<&str>) {
    match operator.find('[') {
        Some(open) => (
            &operator[..open],
            Some(
                operator[open + 1..]
                    .strip_suffix(']')
                    .expect("a closing bracket"),
            ),
        ),
        None => (operator, None),
    }
}

#[test]
fn the_wide_reference_table_agrees_with_the_kernel() {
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
        let (operator, width_field, operands, expected) =
            (fields[0], fields[1], fields[2], fields[3]);
        assert_eq!(fields[4], "ok", "the cvc5 column must be ok: {line:?}");
        assert_eq!(fields[5], "ok", "the z3 column must be ok: {line:?}");
        *per_op.entry(split_clause(operator).0).or_insert(0) += 1;

        let widths: Vec<u32> = width_field
            .split(',')
            .map(|w| w.parse().expect("a width"))
            .collect();
        let operand_values: Vec<Integer> = operands
            .split(',')
            .map(|v| v.parse().expect("a decimal operand"))
            .collect();

        let mut b = Cb::new();
        let args: Vec<u32> = operand_values
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let w = if widths.len() == operand_values.len() && widths.len() > 1 {
                    widths[i]
                } else {
                    widths[0]
                };
                b.const_word_int(w, v.clone())
            })
            .collect();
        let (name, clause) = split_clause(operator);
        let word = |w: u32| BvSort::BitVec { width: w };
        let (kind, payload, result_sort) = match (name, clause) {
            ("concat", None) => (BvKind::Concat, BvPayload::None, word(widths[0] + widths[1])),
            ("extract", Some(clause)) => {
                let (high_s, low_s) = clause.split_once(',').expect("two indices");
                let (high, low) = (high_s.parse().expect("high"), low_s.parse().expect("low"));
                (
                    BvKind::Extract,
                    BvPayload::Extract { high, low },
                    word(high - low + 1),
                )
            }
            ("zero_extend", Some(clause)) => (
                BvKind::ZeroExtend,
                BvPayload::ExtendAmount(clause.parse().expect("amount")),
                word(widths[0] + clause.parse::<u32>().expect("amount")),
            ),
            ("sign_extend", Some(clause)) => (
                BvKind::SignExtend,
                BvPayload::ExtendAmount(clause.parse().expect("amount")),
                word(widths[0] + clause.parse::<u32>().expect("amount")),
            ),
            ("repeat", Some(clause)) => (
                BvKind::Repeat,
                BvPayload::RepeatCount(clause.parse().expect("count")),
                word(widths[0] * clause.parse::<u32>().expect("count")),
            ),
            ("rotate_left", Some(clause)) => (
                BvKind::RotateLeft,
                BvPayload::RotateAmount(clause.parse().expect("amount")),
                word(widths[0]),
            ),
            ("rotate_right", Some(clause)) => (
                BvKind::RotateRight,
                BvPayload::RotateAmount(clause.parse().expect("amount")),
                word(widths[0]),
            ),
            (plain, None) => (
                plain_kind(plain),
                BvPayload::None,
                if plain == "bvcomp" {
                    word(1)
                } else if is_word_op(plain) {
                    word(widths[0])
                } else {
                    BvSort::Boolean
                },
            ),
            other => panic!("operator {other:?} carries an index clause"),
        };
        let op_node = b.op(kind, result_sort, &args, payload);

        let is_word = is_word_op(name);
        let assertion = if is_word {
            let expected_value: Integer = expected.parse().expect("expected decimal");
            let expected_node =
                b.const_word_int(result_sort.width().expect("a word result"), expected_value);
            b.op(
                BvKind::Equal,
                BvSort::Boolean,
                &[op_node, expected_node],
                BvPayload::None,
            )
        } else {
            op_node
        };
        let (nodes, values) = b.into_parts();
        let problem = BvProblem::new(nodes, values, vec![BvRoot::new(assertion, 0)], vec![]);
        let result = evaluate(&problem, &control(), usize::MAX);
        let ok = if is_word {
            matches!(result, BvEvalResult::Satisfied)
        } else {
            match expected {
                "true" => matches!(result, BvEvalResult::Satisfied),
                _ => matches!(result, BvEvalResult::False { .. }),
            }
        };
        if !ok {
            disagreements.push(line.to_string());
        }
    }
    assert_eq!(
        header_rows,
        Some(16867),
        "the header must pin the table's row count"
    );
    assert_eq!(
        rows, 16867,
        "every row of the table is visited exactly once"
    );
    assert_eq!(per_op.len(), 35, "all 35 operators of the table appear");
    assert!(
        disagreements.is_empty(),
        "the kernel disagrees with the two-solver-confirmed table on {} rows: {disagreements:?}",
        disagreements.len()
    );
}
