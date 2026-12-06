//! Every row of the bounded bit-vector reference table, each confirmed by two
//! independent SMT solvers, is built as a word circuit and checked against the
//! graph evaluator under that row's operands.

use std::collections::HashMap;

use super::{assign_word, lit_value, memo, word_value};
use crate::engine::aig::{Aig, AigLit};
use crate::engine::bitblast::{
    add, add_signed_overflow, add_unsigned_overflow, bvsge, bvsgt, bvsle, bvslt, bvuge, bvugt,
    bvule, bvult, distinct, div_signed_overflow, equal, input_word, mul_signed_overflow,
    mul_unsigned_overflow, multiply, neg_overflow, negate, sub, sub_signed_overflow,
    sub_unsigned_overflow, Word,
};

/// One table row: the operator, its width, the operand values, the expected
/// answer, and the two solvers' confirmation.
#[derive(Debug)]
struct Row {
    op: String,
    width: u32,
    operands: Vec<u64>,
    expected: String,
    cvc5: String,
    z3: String,
}

/// The table's answer: a word for the value operators, an edge for the
/// predicates and comparisons.
enum Res {
    Word(Word),
    Edge(AigLit),
}

/// The operators the table may name.
const OPERATORS: [&str; 22] = [
    "bvneg",
    "bvadd",
    "bvsub",
    "bvmul",
    "bvnego",
    "bvuaddo",
    "bvsaddo",
    "bvusubo",
    "bvssubo",
    "bvumulo",
    "bvsmulo",
    "bvsdivo",
    "bvult",
    "bvule",
    "bvugt",
    "bvuge",
    "bvslt",
    "bvsle",
    "bvsgt",
    "bvsge",
    "bvequal",
    "bvdistinct",
];

fn one_input(aig: &mut Aig, width: u32) -> Word {
    input_word(aig, width).expect("the width is at least one")
}

fn two_inputs(aig: &mut Aig, width: u32) -> (Word, Word) {
    (
        input_word(aig, width).expect("the width is at least one"),
        input_word(aig, width).expect("the width is at least one"),
    )
}

/// The circuit for one operator at one width: its input words and the result,
/// or `None` for an operator the table may not name.
fn build_circuit(op: &str, width: u32) -> Option<(Aig<'static>, Vec<Word>, Res)> {
    let mut aig = Aig::new();
    let (inputs, result) = match op {
        "bvneg" => {
            let x = one_input(&mut aig, width);
            let r = negate(&mut aig, &x).unwrap();
            (vec![x], Res::Word(r))
        }
        "bvnego" => {
            let x = one_input(&mut aig, width);
            let r = neg_overflow(&mut aig, &x);
            (vec![x], Res::Edge(r))
        }
        "bvadd" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = add(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Word(r))
        }
        "bvsub" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = sub(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Word(r))
        }
        "bvmul" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = multiply(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Word(r))
        }
        "bvuaddo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = add_unsigned_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsaddo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = add_signed_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvusubo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = sub_unsigned_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvssubo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = sub_signed_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvumulo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = mul_unsigned_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsmulo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = mul_signed_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsdivo" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = div_signed_overflow(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvult" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvult(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvule" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvule(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvugt" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvugt(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvuge" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvuge(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvslt" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvslt(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsle" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvsle(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsgt" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvsgt(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvsge" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = bvsge(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvequal" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = equal(&mut aig, &x, &y).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        "bvdistinct" => {
            let (x, y) = two_inputs(&mut aig, width);
            let r = distinct(&mut aig, &[x.clone(), y.clone()]).expect("matching widths");
            (vec![x, y], Res::Edge(r))
        }
        _ => return None,
    };
    Some((aig, inputs, result))
}

/// The column-name row that separates the header from the data.
const COLUMN_ROW: &str = "operator\twidth\toperands\texpected\tcvc5\tz3";

/// Parse the table: the `#` header lines carry the row count, then the column
/// name row, then the data rows. A different column row, a field count other
/// than six, a field that is not unsigned, or a row count other than the
/// header's is refused.
fn parse_table(text: &str) -> Result<(u32, Vec<Row>), String> {
    let mut expected_count: Option<u32> = None;
    let mut rows = Vec::new();
    let mut past_headers = false;
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        if let Some(body) = line.strip_prefix('#') {
            if let Some(value) = body.strip_prefix(" rows:") {
                expected_count = Some(
                    value
                        .trim()
                        .parse()
                        .map_err(|e| format!("'# rows:' value {value:?}: {e}"))?,
                );
            }
            continue;
        }
        if !past_headers {
            if line != COLUMN_ROW {
                return Err(format!("the column row is {line:?}, not {COLUMN_ROW:?}"));
            }
            past_headers = true;
            continue;
        }
        let field: Vec<&str> = line.split('\t').collect();
        if field.len() != 6 {
            return Err(format!("row has {} fields, not 6: {line:?}", field.len()));
        }
        let width_field = field[1];
        let width: u32 = width_field
            .parse()
            .map_err(|e| format!("width field {width_field:?}: {e}"))?;
        let operands: Vec<u64> = field[2]
            .split(',')
            .map(|s| s.parse().map_err(|e| format!("operand field {s:?}: {e}")))
            .collect::<Result<_, String>>()?;
        rows.push(Row {
            op: field[0].to_string(),
            width,
            operands,
            expected: field[3].to_string(),
            cvc5: field[4].to_string(),
            z3: field[5].to_string(),
        });
    }
    if !past_headers {
        return Err("no column row after the header lines".to_string());
    }
    let expected_count =
        expected_count.ok_or_else(|| "the '# rows:' header is missing".to_string())?;
    if rows.len() != expected_count as usize {
        return Err(format!(
            "the table has {} rows, the header claims {expected_count}",
            rows.len()
        ));
    }
    Ok((expected_count, rows))
}

fn operands_str(ops: &[u64]) -> String {
    ops.iter()
        .map(|o| o.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

#[test]
fn every_row_of_the_reference_table_agrees() {
    let dir = std::env!("CARGO_MANIFEST_DIR");
    let path = std::path::Path::new(dir).join("tests/fixtures/bv/reference-vectors.tsv");
    let text = std::fs::read_to_string(&path).expect("the reference table is in the tree");
    let (expected_count, rows) = parse_table(&text).expect("the reference table is well formed");
    assert_eq!(
        rows.len(),
        expected_count as usize,
        "the row count matches the header"
    );
    for row in &rows {
        assert_eq!(
            row.cvc5,
            "ok",
            "cvc5 confirms row {} width {} {}",
            row.op,
            row.width,
            operands_str(&row.operands)
        );
        assert_eq!(
            row.z3,
            "ok",
            "z3 confirms row {} width {} {}",
            row.op,
            row.width,
            operands_str(&row.operands)
        );
        let (aig, inputs, result) = build_circuit(&row.op, row.width).unwrap_or_else(|| {
            panic!(
                "row operator {} (width {}, operands {}) is not mapped",
                row.op,
                row.width,
                operands_str(&row.operands)
            )
        });
        let mut assign = HashMap::new();
        for (i, word) in inputs.iter().enumerate() {
            assign_word(&mut assign, word, row.operands[i]);
        }
        match &result {
            Res::Word(w) => {
                let want = row
                    .expected
                    .parse::<u64>()
                    .expect("a decimal expected value");
                assert_eq!(
                    word_value(&aig, w, &assign),
                    want,
                    "row {} width {} operands {} expected {}: the circuit differs",
                    row.op,
                    row.width,
                    operands_str(&row.operands),
                    row.expected
                );
            }
            Res::Edge(e) => {
                let want = row.expected == "true";
                let (mut values, mut done) = memo(&aig);
                assert_eq!(
                    lit_value(&aig, *e, &assign, &mut values, &mut done),
                    want,
                    "row {} width {} operands {} expected {}: the circuit differs",
                    row.op,
                    row.width,
                    operands_str(&row.operands),
                    row.expected
                );
            }
        }
    }
}

#[test]
fn a_reference_table_with_the_wrong_column_row_is_refused() {
    let text = "# rows: 1\noperator\twidth\tWRONG\texpected\tcvc5\tz3\nbvneg\t1\t0\t0\tok\tok\n";
    let err = parse_table(text).expect_err("the wrong column row is refused");
    assert!(
        err.contains("column row"),
        "the refusal names the column row: {err}"
    );
}

#[test]
fn caught_table_test_accepting_an_unmapped_operator() {
    for op in OPERATORS {
        assert!(build_circuit(op, 2).is_some(), "{op} is mapped");
    }
    assert!(
        build_circuit("bvunknown", 2).is_none(),
        "an operator the table may not name is refused"
    );
}

#[test]
fn caught_table_test_not_checking_the_row_count() {
    let text = "# rows: 5\noperator\twidth\toperands\texpected\tcvc5\tz3\nbvneg\t1\t0\t0\tok\tok\nbvneg\t1\t1\t1\tok\tok\n";
    let err = parse_table(text).expect_err("the row count must match the header's claimed count");
    assert!(
        err.contains("rows"),
        "the refusal names the row count: {err}"
    );
}
