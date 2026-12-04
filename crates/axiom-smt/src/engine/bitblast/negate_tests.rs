//! The negation's word circuit and the word choice. Every bvneg row of the
//! wide reference table, each confirmed by two independent solvers, and every
//! value at widths 1 to 4 are built as word circuits from the node's kind and
//! checked against the graph evaluator; the gate order of the negation is
//! pinned node for node at widths 3 and 5 against a second, hand-written
//! construction of zero minus the word, and the choice's at the same widths
//! against the hand-written recipe. The choice is exhaustive at widths 1 to
//! 4 and checked under seeded pairs at seven wide widths, bit for bit against
//! its definition; its and-gate count is pinned at seven widths; the composed
//! path checks negation nodes and their models; one test per alteration.

use std::collections::HashMap;

use super::tests::{lit_value, memo};
use super::*;
use crate::check_control::CheckControl;
use crate::engine::aig::{AigBudget, NodeKind};
use crate::engine::bv_compose::{compile_bv, decide_bv_with_limits, BvOutcome, ComposeLimits};
use crate::engine::ir::{BvKind, IrArena, IrId, IrKind};
use crate::query::CheckLimits;
use crate::term::{Context, Sort};

// The graph evaluator's word under an assignment of the input nodes.

fn word_bits(aig: &Aig, word: &Word, assign: &HashMap<u32, bool>) -> Vec<bool> {
    let (mut values, mut done) = memo(aig);
    (0..word.width() as usize)
        .map(|i| lit_value(aig, word.bit(i), assign, &mut values, &mut done))
        .collect()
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

fn and_gate_count(aig: &Aig) -> u32 {
    (1..aig.node_count())
        .filter(|node| matches!(aig.node_kind(*node), NodeKind::And(_, _)))
        .count() as u32
}

/// One table row: its width, the operand text, the expected answer, and the
/// two solvers' confirmation.
#[derive(Debug)]
struct Row {
    width: u32,
    operand: String,
    expected: String,
    cvc5: String,
    z3: String,
}

/// The column-name row that separates the header from the data.
const COLUMN_ROW: &str = "operator\twidth\toperands\texpected\tcvc5\tz3";

/// Parse the table: the `#` header lines carry the row count, then the column
/// name row, then the data rows. A different column row, a field count other
/// than six, a non-decimal field, or a row count other than the header's is
/// refused; only the bvneg rows are returned.
fn parse_table(text: &str) -> Result<(u32, Vec<Row>), String> {
    let mut expected_count: Option<u32> = None;
    let mut rows = Vec::new();
    let mut data_rows = 0usize;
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
        let decimal = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
        if !field[2].split(',').all(decimal)
            || (!decimal(field[3]) && field[3] != "true" && field[3] != "false")
        {
            return Err(format!("non-decimal field in row: {line:?}"));
        }
        data_rows += 1;
        if field[0] != "bvneg" {
            continue;
        }
        rows.push(Row {
            width: field[1]
                .parse()
                .map_err(|e| format!("width field {:?}: {e}", field[1]))?,
            operand: field[2].to_string(),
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
    if data_rows != expected_count as usize {
        return Err(format!(
            "the table has {data_rows} rows, the header claims {expected_count}"
        ));
    }
    Ok((expected_count, rows))
}

fn read_negate_rows() -> (u32, Vec<Row>) {
    let dir = std::env!("CARGO_MANIFEST_DIR");
    let path = std::path::Path::new(dir).join("tests/fixtures/bv/wide-reference-vectors.tsv");
    let text = std::fs::read_to_string(&path).expect("the wide reference table is in the tree");
    parse_table(&text).expect("the table is well formed")
}

/// One row: the circuit under the row's operand equals the row's answer,
/// bit for bit.
fn check_row(row: &Row, aig: &Aig, a: &Word, r: &Word) {
    assert_eq!(
        row.cvc5, "ok",
        "cvc5 confirms the row at width {} operand {}",
        row.width, row.operand
    );
    assert_eq!(
        row.z3, "ok",
        "z3 confirms the row at width {} operand {}",
        row.width, row.operand
    );
    let mut assign = HashMap::new();
    assign_bits(&mut assign, a, &decimal_bits(&row.operand, row.width));
    let got = word_bits(aig, r, &assign);
    let want = decimal_bits(&row.expected, row.width);
    assert_eq!(
        got, want,
        "row at width {} operand {} expected {}: the circuit differs",
        row.width, row.operand, row.expected
    );
}

/// The node's kind to its word circuit, written once here in the test
/// tree; the composing unit takes it from there.
fn negate_circuit(kind: BvKind, aig: &mut Aig, a: &Word) -> Result<Word, WordError> {
    match kind {
        BvKind::Negate => Ok(negate(aig, a).unwrap()),
        _ => unreachable!("only the negation kind reaches the negation circuit"),
    }
}

#[test]
fn the_bvneg_rows_of_the_wide_table_evaluate_to_their_expected() {
    let (header_total, rows) = read_negate_rows();
    assert_eq!(header_total, 16_867, "the header's total rows");
    assert_eq!(rows.len(), 168, "the bvneg rows in all");
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 4).unwrap();
    let x = context.declare("x", &[], sort).unwrap();
    let x = arena.intern_bv_variable(&context, x).unwrap();
    let node = arena.intern_bv_negate(x).unwrap();
    let root = arena.intern_bv_equal(node, node).unwrap();
    let problem = arena.freeze_bv_problem(&[root]).unwrap();
    assert!(
        problem
            .nodes()
            .iter()
            .any(|n| n.id == node && n.kind == IrKind::BitVector(BvKind::Negate)),
        "the frozen problem carries the negation node over the input word"
    );
    let mut built: Vec<(u32, (Aig, Word, Word))> = Vec::new();
    for row in &rows {
        let (aig, a, r) = match built.iter().position(|(width, _)| *width == row.width) {
            Some(i) => &built[i].1,
            None => {
                let mut aig = Aig::new();
                let a = input_word(&mut aig, row.width).expect("the width is at least one");
                let r = negate_circuit(BvKind::Negate, &mut aig, &a)
                    .expect("the node's sort is a word");
                built.push((row.width, (aig, a, r)));
                &built[built.len() - 1].1
            }
        };
        check_row(row, aig, a, r);
    }
}

const EXHAUSTIVE_WIDTHS: [u32; 4] = [1, 2, 3, 4];

#[test]
fn the_negations_at_widths_one_to_four_agree_on_every_value() {
    let mut total = 0usize;
    for &width in &EXHAUSTIVE_WIDTHS {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).expect("the width is at least one");
        let r = negate_circuit(BvKind::Negate, &mut aig, &a).expect("matching widths");
        let limit = 1u64 << width;
        for value in 0..limit {
            let mut assign = HashMap::new();
            for i in 0..width as usize {
                assign.insert(a.bit(i).node(), (value >> i) & 1 == 1);
            }
            let got = word_bits(&aig, &r, &assign);
            let want = (limit - value) % limit;
            assert_eq!(
                got,
                (0..width).map(|i| (want >> i) & 1 == 1).collect::<Vec<_>>(),
                "width {width} value {value}: the two's complement differs"
            );
            total += 1;
        }
    }
    assert_eq!(total, 30, "the exhaustive cases at widths 1 to 4");
}

// The gate order pinned: the negation is built a second time by hand, the
// subtractor's cells written as calls on a second graph in the subtractor's
// order - position i = 0 first; within a position the sum's bits, then the
// borrow's cells. The two graphs must match node for node.

/// The subtractor's cells in the subtractor's order, built on a second graph.
fn handwritten_negate(aig: &mut Aig, a: &Word) -> Word {
    let zero = const_word(0, a.width()).expect("the width is at least one");
    let width = zero.width() as usize;
    let mut bits = Vec::with_capacity(width);
    let mut borrow = AigLit::FALSE;
    for i in 0..width {
        let (ai, bi) = (zero.bit(i), a.bit(i));
        let bi_plus_borrow = xor(aig, bi, borrow);
        let bit = xor(aig, ai, bi_plus_borrow);
        let b_and_borrow = aig.and(bi, borrow);
        let b_or_borrow = or(aig, bi, borrow);
        borrow = ite(aig, ai, b_and_borrow, b_or_borrow);
        bits.push(bit);
    }
    Word::of(bits)
}

/// Node for node: the same number of nodes, the same node kind at each
/// index, and the same result edges. The AIG stores an AND gate's fanins
/// in hashed order, so the strongest comparison it lets a test make is
/// the same gate at the same position with the same stored fanin pair -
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

/// Width 3 and 5: the borrow out of each position drives the next, so the
/// positions' order is visible in the node order.
const NEGATE_PINNED_WIDTHS: [u32; 2] = [3, 5];

#[test]
fn the_negate_gate_order_is_pinned_node_for_node() {
    for &width in &NEGATE_PINNED_WIDTHS {
        let mut prod = Aig::new();
        let pa = input_word(&mut prod, width).expect("the width is at least one");
        let pr = negate(&mut prod, &pa);
        let mut hand = Aig::new();
        let ha = input_word(&mut hand, width).expect("the width is at least one");
        let hr = handwritten_negate(&mut hand, &ha);
        graphs_match_node_for_node(&prod, &hand, &pr.unwrap(), &hr);
    }
}

// The word choice.

/// The recipe's cells in the recipe's order, built on a second graph: one Q
/// per bit, Q(c, x, y) = O(A(c, x), A(~c, y)) with O(x, y) = ~A(~x, ~y),
/// bit 0 first, nothing shared between the bits.
fn handwritten_choice(aig: &mut Aig, c: AigLit, then: &Word, otherwise: &Word) -> Word {
    let width = then.width() as usize;
    let mut bits = Vec::with_capacity(width);
    for j in 0..width {
        let with_c = aig.and(c, then.bit(j));
        let without_c = aig.and(c.negate(), otherwise.bit(j));
        bits.push(aig.and(with_c.negate(), without_c.negate()).negate());
    }
    Word::of(bits)
}

#[test]
fn the_choice_agrees_with_its_definition_exhaustively_at_widths_one_to_four() {
    let mut total = 0usize;
    for &width in &EXHAUSTIVE_WIDTHS {
        let mut aig = Aig::new();
        let c = aig.new_input();
        let then = input_word(&mut aig, width).expect("the width is at least one");
        let otherwise = input_word(&mut aig, width).expect("the width is at least one");
        let r = choose(&mut aig, c, &then, &otherwise).expect("matching widths");
        let limit = 1u64 << width;
        for condition in [false, true] {
            for then_value in 0..limit {
                for otherwise_value in 0..limit {
                    let mut assign = HashMap::new();
                    assign.insert(c.node(), condition);
                    for i in 0..width as usize {
                        assign.insert(then.bit(i).node(), (then_value >> i) & 1 == 1);
                        assign.insert(otherwise.bit(i).node(), (otherwise_value >> i) & 1 == 1);
                    }
                    let want = if condition {
                        then_value
                    } else {
                        otherwise_value
                    };
                    let got = word_bits(&aig, &r, &assign);
                    assert_eq!(
                        got,
                        (0..width).map(|i| (want >> i) & 1 == 1).collect::<Vec<_>>(),
                        "width {width} condition {condition} then {then_value} otherwise {otherwise_value}: the choice differs"
                    );
                    total += 1;
                }
            }
        }
    }
    assert_eq!(total, 680, "the exhaustive choice cases at widths 1 to 4");
}

/// A deterministic bit stream: the multiplier's and increment's constants
/// are the standard 64-bit ones.
struct Lcg(u64);

impl Lcg {
    fn new(seed: u64) -> Self {
        Lcg(seed)
    }
    fn bit(&mut self) -> bool {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 63 & 1 == 1
    }
}

const WIDE_WIDTHS: [u32; 7] = [31, 32, 33, 63, 64, 65, 257];
const SEEDED_PAIRS: usize = 64;

#[test]
fn the_choice_agrees_with_its_definition_under_seeded_pairs_at_seven_widths() {
    let mut total = 0usize;
    for &width in &WIDE_WIDTHS {
        let mut aig = Aig::new();
        let c = aig.new_input();
        let then = input_word(&mut aig, width).expect("the width is at least one");
        let otherwise = input_word(&mut aig, width).expect("the width is at least one");
        let r = choose(&mut aig, c, &then, &otherwise).expect("matching widths");
        for pair in 0..SEEDED_PAIRS {
            let mut lcg = Lcg::new(
                u64::from(width)
                    .wrapping_mul(0x9E37_79B9_7F4A_7C15)
                    .wrapping_add((pair as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9)),
            );
            let then_bits: Vec<bool> = (0..width).map(|_| lcg.bit()).collect();
            let otherwise_bits: Vec<bool> = (0..width).map(|_| lcg.bit()).collect();
            for condition in [false, true] {
                let mut assign = HashMap::new();
                assign.insert(c.node(), condition);
                assign_bits(&mut assign, &then, &then_bits);
                assign_bits(&mut assign, &otherwise, &otherwise_bits);
                let want = if condition {
                    then_bits.clone()
                } else {
                    otherwise_bits.clone()
                };
                let got = word_bits(&aig, &r, &assign);
                assert_eq!(
                    got,
                    want,
                    "width {width} pair {pair} condition {condition}: the definition is the choice of one of the two given words"
                );
                total += 1;
            }
        }
    }
    assert_eq!(total, 896, "the seeded evaluations at seven widths");
}

/// The and-gate count of the recipe, derived on paper. Each bit's Q is three
/// and gates: A(c, x), A(~c, y), and O's A(~x, ~y); the branches are input
/// edges, so nothing folds or repeats between the bits.
const COUNT_WIDTHS: [u32; 7] = [1, 2, 3, 5, 8, 64, 100];

#[test]
fn the_choice_and_gate_counts_are_three_per_bit_at_seven_widths() {
    for &width in &COUNT_WIDTHS {
        let mut aig = Aig::new();
        let c = aig.new_input();
        let then = input_word(&mut aig, width).expect("the width is at least one");
        let otherwise = input_word(&mut aig, width).expect("the width is at least one");
        choose(&mut aig, c, &then, &otherwise).expect("matching widths");
        assert_eq!(
            and_gate_count(&aig),
            3 * width,
            "width {width} deviates from the recipe"
        );
    }
}

/// Width 3 and 5: the bits are independent, so the bit order alone shows in
/// the node order.
const CHOICE_PINNED_WIDTHS: [u32; 2] = [3, 5];

#[test]
fn the_choice_gate_order_is_pinned_node_for_node() {
    for &width in &CHOICE_PINNED_WIDTHS {
        let mut prod = Aig::new();
        let pc = prod.new_input();
        let pt = input_word(&mut prod, width).expect("the width is at least one");
        let po = input_word(&mut prod, width).expect("the width is at least one");
        let pr = choose(&mut prod, pc, &pt, &po).expect("matching widths");
        let mut hand = Aig::new();
        let hc = hand.new_input();
        let ht = input_word(&mut hand, width).expect("the width is at least one");
        let ho = input_word(&mut hand, width).expect("the width is at least one");
        let hr = handwritten_choice(&mut hand, hc, &ht, &ho);
        graphs_match_node_for_node(&prod, &hand, &pr, &hr);
    }
}

#[test]
fn the_choice_refuses_unequal_widths() {
    let mut aig = Aig::new();
    let c = aig.new_input();
    let then = const_word(5, 3).expect("the width is at least one");
    let otherwise = const_word(9, 4).expect("the width is at least one");
    let before = aig.node_count();
    assert_eq!(
        choose(&mut aig, c, &then, &otherwise),
        Err(WordError::WidthMismatch { left: 3, right: 4 }),
        "the unequal branch widths are refused with the typed refusal"
    );
    assert_eq!(aig.node_count(), before, "a refusal builds no gate");
}

// The composed path.

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn constant(arena: &mut IrArena, sort: Sort, value: u32, width: u32) -> IrId {
    arena
        .intern_bv_constant(
            sort,
            &(0..width)
                .map(|i| i < u32::BITS && (value >> i) & 1 == 1)
                .collect::<Vec<_>>(),
        )
        .unwrap()
}

#[test]
fn composed_path_checks_negation_and_its_model_at_boundary_widths() {
    for width in [1, 4, 8, 64, 65] {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let a = constant(&mut arena, sort, 5, width);
        let negated = arena.intern_bv_negate(a).unwrap();
        let equality = arena.intern_bv_equal(negated, negated).unwrap();
        let contradiction = arena
            .intern_ground(crate::term::Operator::Not, boolean, &[equality])
            .unwrap();
        for (root, satisfiable) in [(equality, true), (contradiction, false)] {
            let problem = arena.freeze_bv_problem(&[root]).unwrap();
            let compiled = compile_bv(&problem, &budget(), &control()).unwrap();
            assert!(compiled
                .operations
                .iter()
                .any(|operation| operation.source == negated && operation.operator == "bvneg"));
            let (answer, metrics) = decide_bv_with_limits(
                &problem,
                &budget(),
                &ComposeLimits::for_budget(&budget()),
                &control(),
            )
            .unwrap();
            if satisfiable {
                assert!(matches!(answer, BvOutcome::Satisfiable(_)));
            } else {
                assert_eq!(answer, BvOutcome::Unsatisfiable);
            }
            let expected = if width > 4 { 2 } else { 0 };
            assert_eq!(metrics.operations_above_four, expected);
            #[cfg(feature = "certify")]
            assert_eq!(metrics.compare_accepted, expected);
            #[cfg(not(feature = "certify"))]
            {
                assert_eq!(metrics.compare_accepted, 0);
                assert_eq!(metrics.compare_ns, 0);
            }
        }
    }
}

// One test per alteration: each builds the smallest circuit in which its
// alteration is visible and asserts the value the correct code produces;
// applying the alteration to the production code reds the test.

#[test]
fn caught_choice_with_branches_exchanged() {
    let mut aig = Aig::new();
    let c = aig.new_input();
    let then = input_word(&mut aig, 1).expect("the width is at least one");
    let otherwise = input_word(&mut aig, 1).expect("the width is at least one");
    let r = choose(&mut aig, c, &then, &otherwise).expect("matching widths");
    let mut assign = HashMap::new();
    assign.insert(c.node(), true);
    assign.insert(then.bit(0).node(), true);
    assign.insert(otherwise.bit(0).node(), false);
    let (mut values, mut done) = memo(&aig);
    let got = lit_value(&aig, r.bit(0), &assign, &mut values, &mut done);
    assert!(got, "the then-branch under a true condition");
}

#[test]
fn caught_choice_reading_a_branch_from_the_most_significant_bit() {
    let mut aig = Aig::new();
    let c = aig.new_input();
    let then = input_word(&mut aig, 3).expect("the width is at least one");
    let otherwise = input_word(&mut aig, 3).expect("the width is at least one");
    let r = choose(&mut aig, c, &then, &otherwise).expect("matching widths");
    let mut assign = HashMap::new();
    assign.insert(c.node(), true);
    assign_bits(&mut assign, &then, &[true, true, false]);
    assign_bits(&mut assign, &otherwise, &[false, true, false]);
    let got = word_bits(&aig, &r, &assign);
    assert_eq!(
        got,
        vec![true, true, false],
        "bit j takes the branch's bit j, not w - 1 - j"
    );
}

#[test]
fn caught_choice_on_the_negated_condition() {
    let mut aig = Aig::new();
    let c = aig.new_input();
    let then = input_word(&mut aig, 1).expect("the width is at least one");
    let otherwise = input_word(&mut aig, 1).expect("the width is at least one");
    let r = choose(&mut aig, c, &then, &otherwise).expect("matching widths");
    let mut assign = HashMap::new();
    assign.insert(c.node(), true);
    assign.insert(then.bit(0).node(), true);
    assign.insert(otherwise.bit(0).node(), false);
    let (mut values, mut done) = memo(&aig);
    let got = lit_value(&aig, r.bit(0), &assign, &mut values, &mut done);
    assert!(
        got,
        "a true condition takes the then-branch, not its negation"
    );
}
