//! Every division row of the two-solver reference table, evaluated on the
//! circuits and checked against the table's expected column; both solver
//! columns must be ok. The shift rows of the same fixture belong to the shift
//! unit and are skipped here.

use std::collections::HashMap;

use super::{bvsdiv, bvsmod, bvsrem, bvudiv, bvurem};
use crate::engine::aig::Aig;
use crate::engine::bitblast::tests::{lit_value, memo};
use crate::engine::bitblast::{input_word, Word};

const FIXTURE: &str = include_str!("../../../tests/fixtures/bv/shift-division-vectors.tsv");

fn is_division(op: &str) -> bool {
    matches!(op, "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod")
}

#[derive(Debug)]
struct Row {
    op: String,
    width: u32,
    ops: Vec<String>,
    expected: String,
    cvc5: String,
    z3: String,
}

fn parse_rows() -> Vec<Row> {
    let mut rows = Vec::new();
    for line in FIXTURE.split('\n') {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        assert_eq!(f.len(), 6, "row {line:?} has the wrong field count");
        if f[0] == "operator" || !is_division(f[0]) {
            continue;
        }
        rows.push(Row {
            op: f[0].to_owned(),
            width: f[1].parse().unwrap(),
            ops: f[2].split(',').map(|s| s.to_owned()).collect(),
            expected: f[3].to_owned(),
            cvc5: f[4].to_owned(),
            z3: f[5].to_owned(),
        });
    }
    rows
}

// The operand's bit vector, least significant bit first; decimal division by
// two, index arithmetic only, sharing no code with the circuits.
fn decimal_bits(value: &str, width: u32) -> Vec<bool> {
    let mut digits: Vec<u32> = value.bytes().map(|b| (b - b'0') as u32).collect();
    let mut bits = Vec::with_capacity(width as usize);
    for _ in 0..width {
        let mut carry = 0u32;
        for d in digits.iter_mut() {
            let cur = carry * 10 + *d;
            *d = cur / 2;
            carry = cur % 2;
        }
        bits.push(carry == 1);
    }
    bits
}

fn operand(aig: &mut Aig, value: &str, width: u32) -> (Word, HashMap<u32, bool>) {
    let word = input_word(aig, width).unwrap();
    let bits = decimal_bits(value, width);
    let mut assign = HashMap::new();
    for (i, value) in bits.into_iter().enumerate() {
        assign.insert(word.bit(i).node(), value);
    }
    (word, assign)
}

fn word_bits(aig: &Aig, word: &Word, assign: &HashMap<u32, bool>) -> Vec<bool> {
    let (mut values, mut done) = memo(aig);
    (0..word.width())
        .map(|i| lit_value(aig, word.bit(i as usize), assign, &mut values, &mut done))
        .collect()
}

fn check_row(row: &Row) {
    assert!(row.cvc5 == "ok", "cvc5 column not ok on row {row:?}");
    assert!(row.z3 == "ok", "z3 column not ok on row {row:?}");

    let mut aig = Aig::new();
    let (a, assign_a) = operand(&mut aig, &row.ops[0], row.width);
    let (b, assign_b) = operand(&mut aig, &row.ops[1], row.width);
    let mut assign = assign_a;
    for (k, v) in assign_b {
        assign.insert(k, v);
    }
    let r = match row.op.as_str() {
        "bvudiv" => bvudiv(&mut aig, &a, &b).unwrap(),
        "bvurem" => bvurem(&mut aig, &a, &b).unwrap(),
        "bvsdiv" => bvsdiv(&mut aig, &a, &b).unwrap(),
        "bvsrem" => bvsrem(&mut aig, &a, &b).unwrap(),
        "bvsmod" => bvsmod(&mut aig, &a, &b).unwrap(),
        other => panic!("unknown op {other}"),
    };
    assert_eq!(r.width(), row.width, "result width on {row:?}");
    let got = word_bits(&aig, &r, &assign);
    let want = decimal_bits(&row.expected, row.width);
    assert_eq!(got, want, "circuit disagrees with the table on {row:?}");
}

#[test]
fn the_division_table_matches_the_circuits_on_every_row() {
    let rows = parse_rows();
    assert_eq!(rows.len(), 11820, "the division row count is pinned");
    let mut visited = 0usize;
    for row in &rows {
        check_row(row);
        visited += 1;
    }
    assert_eq!(visited, rows.len(), "every division row was visited");
}
