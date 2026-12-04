//! Every row of the bounded shape and bitwise reference table, evaluated on
//! the circuits and checked against the table's expected column; the wide
//! rows are also checked against an in-test bit definition and require both
//! solver columns to be recorded as ok.

use std::collections::HashMap;

use super::tests::{lit_value, memo};
use super::*;
use crate::engine::aig::Aig;

const FIXTURE: &str = include_str!("../../../tests/fixtures/bv/shape-vectors.tsv");
const WIDE: u32 = 31;

#[derive(Debug)]
struct Row {
    op: String,
    width: u32,
    params: Vec<u32>,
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
        assert_eq!(f.len(), 7, "row {line:?} has the wrong field count");
        if f[0] == "operator" {
            continue;
        }
        rows.push(Row {
            op: f[0].to_owned(),
            width: f[1].parse().unwrap(),
            params: f[2]
                .split(',')
                .filter(|s| !s.is_empty())
                .map(|s| s.parse().unwrap())
                .collect(),
            ops: f[3].split(',').map(|s| s.to_owned()).collect(),
            expected: f[4].to_owned(),
            cvc5: f[5].to_owned(),
            z3: f[6].to_owned(),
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

// The wide-row reference: a definition over bit vectors, index arithmetic
// only, sharing no code with the circuits.

fn reference(op: &str, w: u32, params: &[u32], a: &[bool], b: Option<&[bool]>) -> Vec<bool> {
    let w = w as usize;
    match op {
        "bvnot" => a.iter().map(|x| !x).collect(),
        "bvand" => a.iter().zip(b.unwrap()).map(|(x, y)| *x && *y).collect(),
        "bvor" => a.iter().zip(b.unwrap()).map(|(x, y)| *x || *y).collect(),
        "bvxor" => a.iter().zip(b.unwrap()).map(|(x, y)| *x != *y).collect(),
        "bvnand" => a.iter().zip(b.unwrap()).map(|(x, y)| !(*x && *y)).collect(),
        "bvnor" => a.iter().zip(b.unwrap()).map(|(x, y)| !(*x || *y)).collect(),
        "bvxnor" => a.iter().zip(b.unwrap()).map(|(x, y)| *x == *y).collect(),
        "bvcomp" => vec![a.iter().zip(b.unwrap()).all(|(x, y)| x == y)],
        "concat" => {
            let mut r = b.unwrap().to_vec();
            r.extend_from_slice(a);
            r
        }
        "extract" => {
            let (i, j) = (params[0] as usize, params[1] as usize);
            a[j..=i].to_vec()
        }
        "repeat" => {
            let n = params[0] as usize;
            (0..n).flat_map(|_| a.iter().copied()).collect()
        }
        "zext" => {
            let n = params[0] as usize;
            let mut r = a.to_vec();
            r.extend(std::iter::repeat_n(false, n));
            r
        }
        "sext" => {
            let n = params[0] as usize;
            let top = *a.last().unwrap();
            let mut r = a.to_vec();
            r.extend(std::iter::repeat_n(top, n));
            r
        }
        "rotl" => {
            let n = (params[0] as usize) % w;
            (0..w).map(|i| a[(i + w - n) % w]).collect()
        }
        "rotr" => {
            let n = (params[0] as usize) % w;
            (0..w).map(|i| a[(i + n) % w]).collect()
        }
        other => panic!("no wide word reference for {other}"),
    }
}

fn result_width(op: &str, w: u32, params: &[u32]) -> u32 {
    match op {
        "bvnot" | "bvand" | "bvor" | "bvxor" | "bvnand" | "bvnor" | "bvxnor" | "rotl" | "rotr" => w,
        "bvcomp" => 1,
        "concat" => w + params[0],
        "extract" => params[0] - params[1] + 1,
        "repeat" => w * params[0],
        "zext" | "sext" => w + params[0],
        other => panic!("unknown op {other}"),
    }
}

fn check_row(row: &Row) {
    assert!(row.cvc5 == "ok", "cvc5 column not ok on row {row:?}");
    assert!(row.z3 == "ok", "z3 column not ok on row {row:?}");

    let mut aig = Aig::new();
    let (a, assign_a) = operand(&mut aig, &row.ops[0], row.width);
    let pair: Option<(Word, HashMap<u32, bool>)> = if row.ops.len() == 2 {
        let bw = if row.op == "concat" {
            row.params[0]
        } else {
            row.width
        };
        Some(operand(&mut aig, &row.ops[1], bw))
    } else {
        None
    };
    let b = pair.as_ref().map(|p| &p.0);
    let mut assign = assign_a;
    if let Some((_, assign_b)) = &pair {
        for (k, v) in assign_b {
            assign.insert(*k, *v);
        }
    }
    let abits = decimal_bits(&row.ops[0], row.width);
    let bbits = if b.is_some() {
        Some(decimal_bits(
            &row.ops[1],
            if row.op == "concat" {
                row.params[0]
            } else {
                row.width
            },
        ))
    } else {
        None
    };
    let wide = row.width >= WIDE;
    let rw = result_width(&row.op, row.width, &row.params);

    let r = match row.op.as_str() {
        "bvnot" => not(&a).unwrap(),
        "bvand" => bitwise_and(&mut aig, &a, b.unwrap()).unwrap(),
        "bvor" => bitwise_or(&mut aig, &a, b.unwrap()).unwrap(),
        "bvxor" => bitwise_xor(&mut aig, &a, b.unwrap()).unwrap(),
        "bvnand" => bitwise_nand(&mut aig, &a, b.unwrap()).unwrap(),
        "bvnor" => bitwise_nor(&mut aig, &a, b.unwrap()).unwrap(),
        "bvxnor" => bitwise_xnor(&mut aig, &a, b.unwrap()).unwrap(),
        "bvcomp" => comp(&mut aig, &a, b.unwrap()).unwrap(),
        "concat" => concat(&a, b.unwrap()).unwrap(),
        "extract" => extract(&a, row.params[0], row.params[1]).unwrap(),
        "repeat" => repeat(&a, row.params[0]).unwrap(),
        "zext" => zero_extend(&a, row.params[0]).unwrap(),
        "sext" => sign_extend(&a, row.params[0]).unwrap(),
        "rotl" => rotate_left(&a, row.params[0]).unwrap(),
        "rotr" => rotate_right(&a, row.params[0]).unwrap(),
        other => panic!("unknown op {other}"),
    };
    assert_eq!(r.width(), rw, "result width on {row:?}");
    let got = word_bits(&aig, &r, &assign);
    let want = decimal_bits(&row.expected, rw);
    assert_eq!(got, want, "circuit disagrees with the table on {row:?}");
    if wide {
        let ref_ = reference(&row.op, row.width, &row.params, &abits, bbits.as_deref());
        assert_eq!(
            got, ref_,
            "circuit disagrees with the wide reference on {row:?}"
        );
    }
}

#[test]
fn the_table_matches_the_circuits_on_every_row() {
    let rows = parse_rows();
    assert_eq!(rows.len(), 4638, "the table's row count is pinned");
    let mut visited = 0usize;
    for row in &rows {
        check_row(row);
        visited += 1;
    }
    assert_eq!(visited, rows.len(), "every table row was visited");
}
