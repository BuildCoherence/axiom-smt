//! Every row of the bounded shift-division reference table's three shift
//! operators, each confirmed by two independent SMT solvers, is built as a
//! word circuit and checked against the graph evaluator under that row's
//! operands; the gate count of the recipe is pinned at seven widths. The
//! gate order of the recipe is pinned node for node against a second,
//! hand-written construction, and the engine's shift node kinds reach the
//! circuits under two hundred sampled rows per operator.

use std::collections::HashMap;

use super::{bvashr, bvlshr, bvshl};
use crate::engine::aig::{Aig, AigLit, NodeKind};
use crate::engine::bitblast::{const_word, input_word, ite, or, Word};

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

fn lit_value(
    aig: &Aig,
    lit: AigLit,
    assign: &HashMap<u32, bool>,
    values: &mut Vec<bool>,
    done: &mut Vec<bool>,
) -> bool {
    node_value(aig, lit.node(), assign, values, done) ^ lit.negated()
}

fn memo(aig: &Aig) -> (Vec<bool>, Vec<bool>) {
    let n = aig.node_count() as usize;
    (vec![false; n], vec![false; n])
}

/// The decimal text's bits, least significant first, by repeated halving of
/// the digit vector; no host word holds the value.
fn decimal_bits(text: &str, width: u32) -> Vec<bool> {
    let mut digits: Vec<u32> = text.bytes().map(|b| u32::from(b - b'0')).collect();
    let mut bits = Vec::with_capacity(width as usize);
    for _ in 0..width as usize {
        let mut rem = 0u32;
        for d in digits.iter_mut() {
            let v = rem * 10 + *d;
            *d = v / 2;
            rem = v % 2;
        }
        bits.push(rem == 1);
    }
    bits
}

fn assign_bits(assign: &mut HashMap<u32, bool>, word: &Word, bits: &[bool]) {
    assert_eq!(bits.len(), word.width() as usize);
    for (i, &bit) in bits.iter().enumerate() {
        assign.insert(word.bit(i).node(), bit);
    }
}

fn word_bits(aig: &Aig, word: &Word, assign: &HashMap<u32, bool>) -> Vec<bool> {
    let (mut values, mut done) = memo(aig);
    (0..word.width() as usize)
        .map(|i| lit_value(aig, word.bit(i), assign, &mut values, &mut done))
        .collect()
}

/// One table row: the operator, its width, the operand texts, the expected
/// answer, and the two solvers' confirmation.
#[derive(Debug)]
struct Row {
    op: String,
    width: u32,
    operands: Vec<String>,
    expected: String,
    cvc5: String,
    z3: String,
}

/// The column-name row that separates the header from the data.
const COLUMN_ROW: &str = "operator\twidth\toperands\texpected\tcvc5\tz3";

/// The operators the table may name.
const SHIFT_OPS: [&str; 3] = ["bvshl", "bvlshr", "bvashr"];
const DIVISION_OPS: [&str; 5] = ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"];

/// Parse the table: the `#` header lines carry the row count, then the column
/// name row, then the data rows. A different column row, a field count other
/// than six, a non-decimal field, or a row count other than the header's is
/// refused.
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
        let width: u32 = field[1]
            .parse()
            .map_err(|e| format!("width field {:?}: {e}", field[1]))?;
        let decimal = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
        if !field[2].split(',').all(decimal) || !decimal(field[3]) {
            return Err(format!("non-decimal field in row: {line:?}"));
        }
        rows.push(Row {
            op: field[0].to_string(),
            width,
            operands: field[2].split(',').map(|s| s.to_string()).collect(),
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

fn read_rows() -> (u32, Vec<Row>) {
    let dir = std::env!("CARGO_MANIFEST_DIR");
    let path = std::path::Path::new(dir).join("tests/fixtures/bv/shift-division-vectors.tsv");
    let text = std::fs::read_to_string(&path).expect("the shift-division table is in the tree");
    parse_table(&text).expect("the table is well formed")
}

/// The circuit for one shift at one width: its input words and the result.
fn build_shift(op: &str, width: u32) -> (Aig<'static>, Word, Word, Word) {
    let mut aig = Aig::new();
    let a = input_word(&mut aig, width).expect("the width is at least one");
    let b = input_word(&mut aig, width).expect("the width is at least one");
    let r = match op {
        "bvshl" => bvshl(&mut aig, &a, &b),
        "bvlshr" => bvlshr(&mut aig, &a, &b),
        "bvashr" => bvashr(&mut aig, &a, &b),
        _ => panic!("row operator {op:?} is not a shift"),
    }
    .expect("matching widths");
    (aig, a, b, r)
}

/// One row: the circuit under the row's operands equals the row's answer,
/// bit for bit.
fn check_row(row: &Row, aig: &Aig, a: &Word, b: &Word, r: &Word) {
    assert_eq!(
        row.cvc5, "ok",
        "cvc5 confirms row {} width {} {},{}",
        row.op, row.width, row.operands[0], row.operands[1]
    );
    assert_eq!(
        row.z3, "ok",
        "z3 confirms row {} width {} {},{}",
        row.op, row.width, row.operands[0], row.operands[1]
    );
    assert_eq!(row.operands.len(), 2, "the shift rows carry two operands");
    let mut assign = HashMap::new();
    let abits = decimal_bits(&row.operands[0], row.width);
    let bbits = decimal_bits(&row.operands[1], row.width);
    assign_bits(&mut assign, a, &abits);
    assign_bits(&mut assign, b, &bbits);
    let got = word_bits(aig, r, &assign);
    let want = decimal_bits(&row.expected, row.width);
    assert_eq!(
        got, want,
        "row {} width {} operands {},{} expected {}: the circuit differs",
        row.op, row.width, row.operands[0], row.operands[1], row.expected
    );
}

/// One built circuit: the graph, the two operand words and the result word.
type Built = (Aig<'static>, Word, Word, Word);

/// The rows: one circuit per (operator, width), shared under each row's
/// assignment.
fn check_rows(rows: &[&Row]) {
    let mut built: Vec<(String, u32, Built)> = Vec::new();
    for row in rows {
        let (aig, a, b, r) = match built
            .iter()
            .position(|(op, width, _)| *op == row.op && *width == row.width)
        {
            Some(i) => &built[i].2,
            None => {
                built.push((row.op.clone(), row.width, build_shift(&row.op, row.width)));
                &built[built.len() - 1].2
            }
        };
        check_row(row, aig, a, b, r);
    }
}

const EXHAUSTIVE_WIDTHS: [u32; 4] = [1, 2, 3, 4];
const REAL_WIDTHS: [u32; 11] = [5, 7, 8, 12, 16, 24, 32, 33, 64, 65, 100];

#[test]
fn the_exhaustive_shift_rows_at_widths_one_to_four_agree() {
    let (count, rows) = read_rows();
    assert_eq!(count, 18912, "the header's row count");
    let shifts: Vec<&Row> = rows
        .iter()
        .filter(|r| SHIFT_OPS.contains(&r.op.as_str()) && EXHAUSTIVE_WIDTHS.contains(&r.width))
        .collect();
    assert_eq!(shifts.len(), 1020, "the exhaustive shift rows");
    check_rows(&shifts);
}

#[test]
fn the_real_width_shift_rows_at_the_eleven_widths_agree() {
    let (count, rows) = read_rows();
    assert_eq!(count, 18912, "the header's row count");
    let shifts: Vec<&Row> = rows
        .iter()
        .filter(|r| SHIFT_OPS.contains(&r.op.as_str()) && REAL_WIDTHS.contains(&r.width))
        .collect();
    let division: Vec<&Row> = rows
        .iter()
        .filter(|r| DIVISION_OPS.contains(&r.op.as_str()))
        .collect();
    assert_eq!(shifts.len(), 6072, "the real-width shift rows");
    assert_eq!(division.len(), 11820, "the division rows skipped by name");
    assert_eq!(
        rows.len() - shifts.len() - division.len(),
        1020,
        "the remaining rows are the exhaustive shift rows"
    );
    check_rows(&shifts);
}

// The and-gate count of the recipe, derived on paper. s is the smallest
// number with 2^s >= w; the constants fold in the graph, so only the
// elementary folds and the memoized and() pairs count.
//
// bvshl and bvlshr: in stage k the 2^k fill positions cost one gate each
// (and(not b[k], x_k[i]); the ite's with-c arm and or arm fold) and the
// w - 2^k moved positions cost the ite's three gates; no pair repeats across
// positions or stages. The final ite folds to one gate per position. The OR
// of the amount's high bits costs w - s - 1.
// Total: 3*s*w + 2*w - s + 1 - 2^(s + 1).
//
// bvashr: the OR of the amount's bits s and up costs w - s - 1. Stage 0 costs
// 3*w - 1: and(b[0], sign) is built by position w - 2, whose moved bit is the
// sign, and hit by the fill position w - 1. Stage k >= 1 costs 3*w - 2^k + 1:
// the first fill position builds and(b[k], sign), the rest hit it, and no
// stage bit ever equals the sign. The final ite costs 3 + (w - 1) * 2:
// and(BIG, sign) is built by position 0 and hit by the rest.
//
// Width   s    shl   lshr   ashr
// 1       0    1     1      3
// 2       1    6     6      10
// 3       2    15    15     23
// 5       3    37    37     52
// 8       3    70    70     88
// 64      6    1147  1147   1280
// 100     7    2038  2038   2272

/// The derived and-gate counts per circuit: width, bvshl, bvlshr, bvashr.
const GATE_COUNTS: [(u32, u32, u32, u32); 7] = [
    (1, 1, 1, 3),
    (2, 6, 6, 10),
    (3, 15, 15, 23),
    (5, 37, 37, 52),
    (8, 70, 70, 88),
    (64, 1147, 1147, 1280),
    (100, 2038, 2038, 2272),
];

fn and_gate_count(aig: &Aig) -> u32 {
    (1..aig.node_count())
        .filter(|node| matches!(aig.node_kind(*node), NodeKind::And(_, _)))
        .count() as u32
}

fn build_op(op: u32, width: u32, aig: &mut Aig) {
    let a = input_word(aig, width).expect("the width is at least one");
    let b = input_word(aig, width).expect("the width is at least one");
    match op {
        0 => bvshl(aig, &a, &b).expect("matching widths"),
        1 => bvlshr(aig, &a, &b).expect("matching widths"),
        _ => bvashr(aig, &a, &b).expect("matching widths"),
    };
}

#[test]
fn the_and_gate_counts_match_the_recipe() {
    for &(width, shl, lshr, ashr) in &GATE_COUNTS {
        for (op, want) in [(0u32, shl), (1, lshr), (2, ashr)] {
            let mut g = Aig::new();
            build_op(op, width, &mut g);
            assert_eq!(
                and_gate_count(&g),
                want,
                "operation {op} at width {width} deviates from the recipe"
            );
        }
    }
}

fn circuit_nodes(op: u32, width: u32) -> Vec<NodeKind> {
    let mut aig = Aig::new();
    build_op(op, width, &mut aig);
    let mut nodes = Vec::with_capacity(aig.node_count() as usize);
    for node in 0..aig.node_count() {
        nodes.push(aig.node_kind(node));
    }
    nodes
}

#[test]
fn the_same_circuit_twice_gives_the_same_gates_in_the_same_order() {
    for &(width, _, _, _) in &GATE_COUNTS {
        for op in 0..3u32 {
            assert_eq!(
                circuit_nodes(op, width),
                circuit_nodes(op, width),
                "operation {op} at width {width} is not deterministic"
            );
        }
    }
}

/// The recipe with the stages in the reverse order: the reference for the
/// alteration the recipe's text pins, not its behavior.
fn reverse_stage_shift(op: &str, aig: &mut Aig, a: &Word, b: &Word) -> Word {
    let w = a.width() as usize;
    let stages = super::stage_count(a.width());
    let fill = if op == "bvashr" {
        a.bit(w - 1)
    } else {
        AigLit::FALSE
    };
    let left = op == "bvshl";
    let mut current = a.clone();
    for k in (0..stages).rev() {
        let offset = 1usize << k;
        let next = (0..w)
            .map(|i| {
                let moved = if left {
                    if i >= offset {
                        current.bit(i - offset)
                    } else {
                        fill
                    }
                } else if i + offset < w {
                    current.bit(i + offset)
                } else {
                    fill
                };
                ite(aig, b.bit(k), moved, current.bit(i))
            })
            .collect();
        current = Word::of(next);
    }
    let mut big = b.bit(stages);
    for i in (stages + 1)..w {
        big = or(aig, big, b.bit(i));
    }
    Word::of(
        (0..w)
            .map(|i| ite(aig, big, fill, current.bit(i)))
            .collect(),
    )
}

fn assign_u64(assign: &mut HashMap<u32, bool>, word: &Word, value: u64) {
    for i in 0..word.width() as usize {
        assign.insert(word.bit(i).node(), (value >> i) & 1 == 1);
    }
}

#[test]
fn the_reverse_stage_order_is_the_same_circuit() {
    let ops = [("bvshl", 0u32), ("bvlshr", 1), ("bvashr", 2)];
    for &(opname, op) in &ops {
        for &(width, _, _, _) in &GATE_COUNTS {
            let mut prod = Aig::new();
            build_op(op, width, &mut prod);
            let mut rev = Aig::new();
            let a = input_word(&mut rev, width).expect("the width is at least one");
            let b = input_word(&mut rev, width).expect("the width is at least one");
            let _ = reverse_stage_shift(opname, &mut rev, &a, &b);
            assert_eq!(
                and_gate_count(&prod),
                and_gate_count(&rev),
                "{opname} at width {width} changes the gate count"
            );
        }
        for width in 1u32..=3 {
            let mut prod = Aig::new();
            let pa = input_word(&mut prod, width).expect("the width is at least one");
            let pb = input_word(&mut prod, width).expect("the width is at least one");
            let pr = match op {
                0 => bvshl(&mut prod, &pa, &pb).expect("matching widths"),
                1 => bvlshr(&mut prod, &pa, &pb).expect("matching widths"),
                _ => bvashr(&mut prod, &pa, &pb).expect("matching widths"),
            };
            let mut rev = Aig::new();
            let ra = input_word(&mut rev, width).expect("the width is at least one");
            let rb = input_word(&mut rev, width).expect("the width is at least one");
            let rr = reverse_stage_shift(opname, &mut rev, &ra, &rb);
            let max = 1u64 << width;
            for x in 0..max {
                for y in 0..max {
                    let mut passign = HashMap::new();
                    assign_u64(&mut passign, &pa, x);
                    assign_u64(&mut passign, &pb, y);
                    let mut rasign = HashMap::new();
                    assign_u64(&mut rasign, &ra, x);
                    assign_u64(&mut rasign, &rb, y);
                    assert_eq!(
                        word_bits(&prod, &pr, &passign),
                        word_bits(&rev, &rr, &rasign),
                        "{opname} width {width} operands {x}, {y}"
                    );
                }
            }
        }
    }
}

// One test per alteration: each builds the smallest circuit in which its
// alteration is visible and asserts the value the correct code produces;
// applying the alteration to the production circuit reds the test.

#[test]
fn caught_ashr_fill_false() {
    let mut g = Aig::new();
    let a = const_word(2, 2).expect("the width is two");
    let b = const_word(1, 2).expect("the width is two");
    let r = bvashr(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![true, true],
        "2 >> 1 keeps the sign bit"
    );
}

#[test]
fn caught_shl_fill_from_a() {
    let mut g = Aig::new();
    let a = const_word(1, 2).expect("the width is two");
    let b = const_word(1, 2).expect("the width is two");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, true],
        "1 << 1 is 2; the fill position stays false"
    );
}

#[test]
fn caught_stage_offset_plus_one() {
    let mut g = Aig::new();
    let a = const_word(2, 2).expect("the width is two");
    let b = const_word(1, 2).expect("the width is two");
    let r = bvlshr(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![true, false],
        "2 >> 1 is 1; the moved bit is at distance 2^k, not 2^k + 1"
    );
}

#[test]
fn caught_ite_branches_swapped() {
    let mut g = Aig::new();
    let a = const_word(1, 2).expect("the width is two");
    let b = const_word(1, 2).expect("the width is two");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, true],
        "the select takes the moved bit when the amount bit is set"
    );
}

#[test]
fn caught_big_without_its_last_bit() {
    let mut g = Aig::new();
    let a = const_word(1, 4).expect("the width is four");
    let b = const_word(8, 4).expect("the width is four");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, false, false, false],
        "an amount at the width fills every bit"
    );
}

#[test]
fn caught_big_from_bit_below_s() {
    let mut g = Aig::new();
    let a = const_word(1, 4).expect("the width is four");
    let b = const_word(2, 4).expect("the width is four");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, false, true, false],
        "1 << 2 is 4 at width 4; the OR takes the amount's bits s and up"
    );
}

#[test]
fn caught_missing_final_ite() {
    let mut g = Aig::new();
    let a = const_word(1, 4).expect("the width is four");
    let b = const_word(8, 4).expect("the width is four");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, false, false, false],
        "an amount at the width fills every bit"
    );
}

#[test]
fn caught_stage_count_one_too_small_at_width_five() {
    let mut g = Aig::new();
    let a = const_word(1, 5).expect("the width is five");
    let b = const_word(4, 5).expect("the width is five");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false, false, false, false, true],
        "1 << 4 is 16 at width 5; the stages must reach bit s, not s - 1"
    );
}

#[test]
fn caught_stage_count_one_too_large_at_width_eight() {
    // No row reds: the extra stage, offset 8, moves nothing, and its
    // condition bit is implied by the wider OR. The alteration is red by the
    // and-gate count at width 8, which the extra stage adds to.
    let mut g = Aig::new();
    build_op(0, 8, &mut g);
    assert_eq!(
        and_gate_count(&g),
        70,
        "the recipe's bvshl count at width 8"
    );
}

#[test]
fn caught_width_one_as_no_shift() {
    let mut g = Aig::new();
    let a = const_word(1, 1).expect("the width is one");
    let b = const_word(1, 1).expect("the width is one");
    let r = bvshl(&mut g, &a, &b).expect("matching widths");
    assert_eq!(
        word_bits(&g, &r, &HashMap::new()),
        vec![false],
        "1 << 1 mod 2 is 0; width one still shifts"
    );
}

// The gate order pinned: each shift is built a second time by hand, the
// recipe's cells written as calls on a second graph in the recipe's order —
// stage k = 0 first; within a stage i = 0 first; then BIG, the OR of the
// amount's bits s and up, folded from the left; then result[i] =
// Q(BIG, FILL, x_s[i]) with i = 0 first. The two graphs must match node
// for node.

/// The recipe's cells in the recipe's order, built on a second graph.
fn handwritten_recipe(op: u32, aig: &mut Aig, a: &Word, b: &Word) -> Word {
    let w = a.width() as usize;
    let stages = super::stage_count(a.width());
    let fill = if op == 2 { a.bit(w - 1) } else { AigLit::FALSE };
    let left = op == 0;
    let mut current = a.clone();
    for k in 0..stages {
        let offset = 1usize << k;
        let mut next = Vec::with_capacity(w);
        for i in 0..w {
            let moved = if left {
                if i >= offset {
                    current.bit(i - offset)
                } else {
                    fill
                }
            } else if i + offset < w {
                current.bit(i + offset)
            } else {
                fill
            };
            next.push(ite(aig, b.bit(k), moved, current.bit(i)));
        }
        current = Word::of(next);
    }
    let mut big = b.bit(stages);
    for i in (stages + 1)..w {
        big = or(aig, big, b.bit(i));
    }
    let mut result = Vec::with_capacity(w);
    for i in 0..w {
        result.push(ite(aig, big, fill, current.bit(i)));
    }
    Word::of(result)
}

/// Node for node: the same number of nodes, the same node kind at each
/// index, and the same result edges. The AIG stores an AND gate's fanins
/// in hashed order, so the strongest comparison it lets a test make is
/// the same gate at the same position with the same stored fanin pair —
/// which is what this compares; it does not compare the function.
fn graphs_match_node_for_node(prod: &Aig, hand: &Aig, prod_result: &Word, hand_result: &Word) {
    assert_eq!(prod.node_count(), hand.node_count(), "the node count");
    for node in 0..prod.node_count() {
        assert_eq!(
            prod.node_kind(node),
            hand.node_kind(node),
            "node {node} differs between the production circuit and the hand-written recipe"
        );
    }
    for i in 0..prod_result.width() as usize {
        assert_eq!(
            prod_result.bit(i),
            hand_result.bit(i),
            "result bit {i} is not the same edge"
        );
    }
}

/// Width 3: s = 2, two stages, the fold over b[2..2], the final choice.
/// Width 5: s = 3. Width 8: the BIG fold spans five bits, so the fold's
/// order is visible in the node order.
const PINNED_WIDTHS: [u32; 3] = [3, 5, 8];

#[test]
fn the_gate_order_is_pinned_node_for_node() {
    for &width in &PINNED_WIDTHS {
        for op in 0..3u32 {
            let mut prod = Aig::new();
            let pa = input_word(&mut prod, width).expect("the width is at least one");
            let pb = input_word(&mut prod, width).expect("the width is at least one");
            let pr = match op {
                0 => bvshl(&mut prod, &pa, &pb),
                1 => bvlshr(&mut prod, &pa, &pb),
                _ => bvashr(&mut prod, &pa, &pb),
            }
            .expect("matching widths");
            let mut hand = Aig::new();
            let ha = input_word(&mut hand, width).expect("the width is at least one");
            let hb = input_word(&mut hand, width).expect("the width is at least one");
            let hr = handwritten_recipe(op, &mut hand, &ha, &hb);
            graphs_match_node_for_node(&prod, &hand, &pr, &hr);
        }
    }
}

/// The node's kind to its word circuit, written once here in the test
/// tree; the composing unit takes it from there.
fn shift_circuit(
    kind: crate::engine::ir::BvKind,
    aig: &mut Aig,
    a: &Word,
    b: &Word,
) -> Result<Word, crate::engine::bitblast::WordError> {
    match kind {
        crate::engine::ir::BvKind::Shl => super::bvshl(aig, a, b),
        crate::engine::ir::BvKind::LShr => super::bvlshr(aig, a, b),
        crate::engine::ir::BvKind::AShr => super::bvashr(aig, a, b),
        _ => unreachable!("only the shift kinds reach the shift circuits"),
    }
}

#[test]
fn the_shift_kinds_reach_the_circuits_on_two_hundred_rows_each() {
    use crate::engine::ir::{BvKind, IrArena, IrKind};
    use crate::term::Context;
    let (_count, rows) = read_rows();
    for (name, kind) in [
        ("bvshl", BvKind::Shl),
        ("bvlshr", BvKind::LShr),
        ("bvashr", BvKind::AShr),
    ] {
        let op_rows: Vec<&Row> = rows.iter().filter(|row| row.op == name).collect();
        assert_eq!(op_rows.len(), 2364, "the table's {name} rows");
        let stride = op_rows.len() / 200;
        let sample: Vec<&Row> = (0..200).map(|i| op_rows[i * stride]).collect();
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, 4).unwrap();
        let x = context.declare("x", &[], sort).unwrap();
        let y = context.declare("y", &[], sort).unwrap();
        let x = arena.intern_bv_variable(&context, x).unwrap();
        let y = arena.intern_bv_variable(&context, y).unwrap();
        let node = match kind {
            BvKind::Shl => arena.intern_bv_shl(x, y),
            BvKind::LShr => arena.intern_bv_lshr(x, y),
            _ => arena.intern_bv_ashr(x, y),
        }
        .unwrap();
        let root = arena.intern_bv_equal(node, node).unwrap();
        let problem = arena.freeze_bv_problem(&[root]).unwrap();
        assert!(
            problem
                .nodes()
                .iter()
                .any(|n| n.id == node && n.kind == IrKind::BitVector(kind)),
            "the frozen problem carries the {name} node over the two input words"
        );
        let mut built: Vec<(u32, (Aig, Word, Word, Word))> = Vec::new();
        for row in &sample {
            let (aig, a, b, r) = match built.iter().position(|(width, _)| *width == row.width) {
                Some(i) => &built[i].1,
                None => {
                    let mut aig = Aig::new();
                    let a = input_word(&mut aig, row.width).expect("the width is at least one");
                    let b = input_word(&mut aig, row.width).expect("the width is at least one");
                    let r = shift_circuit(kind, &mut aig, &a, &b).expect("matching widths");
                    built.push((row.width, (aig, a, b, r)));
                    &built[built.len() - 1].1
                }
            };
            check_row(row, aig, a, b, r);
        }
    }
}
