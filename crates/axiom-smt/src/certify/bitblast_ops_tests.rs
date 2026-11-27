//! Synthetic-payload tests for the operation check: structure and rejection,
//! the two-solver reference table, and one red target per decision line. No
//! engine type is used; the payload is built by hand.

use std::env;

use crate::certify::bitblast::{
    check_bit_blast, AcceptedBitBlast, BitBlast, BitRoot, BitWire, WireLit,
};
use crate::certify::SatLiteral;

use super::{check_bv_op, BvOp, BvOpError, BvOpRecord, BvResult, BV_WIDTH_BOUND};

fn wl(wire: u32, negated: bool) -> WireLit {
    WireLit { wire, negated }
}

fn pos(variable: u32) -> SatLiteral {
    SatLiteral {
        variable,
        positive: true,
    }
}

fn neg(variable: u32) -> SatLiteral {
    SatLiteral {
        variable,
        positive: false,
    }
}

/// A valid payload: three inputs (wires 0..3) and one gate (wire 3 is wire 0
/// AND wire 1). Wire 2 is a spare input the gate does not use.
fn payload_a() -> BitBlast<u32> {
    BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::Input,
            BitWire::And(wl(0, false), wl(1, false)),
        ],
        identities: vec![10, 11, 12, 13],
        var_of: vec![0, 1, 2, 3],
        roots: vec![BitRoot::Wire(wl(3, false))],
        clauses: vec![
            vec![neg(3), pos(0)],
            vec![neg(3), pos(1)],
            vec![pos(3), neg(0), neg(1)],
            vec![pos(3)],
        ]
        .into(),
        num_vars: 4,
    }
}

fn accept_a() -> AcceptedBitBlast<u32> {
    check_bit_blast(&payload_a()).expect("the honest payload is accepted")
}

fn record(op: BvOp, width: u32, operands: Vec<Vec<WireLit>>, result: BvResult) -> BvOpRecord<u32> {
    BvOpRecord {
        op,
        width,
        operands,
        result,
        ident: 0,
    }
}

// Structure and shape rejections.

#[test]
fn zero_width_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        0,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::WidthEmpty)
    ));
}

#[test]
fn width_above_the_bound_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        BV_WIDTH_BOUND + 1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    let err = match check_bv_op(&token, &rec) {
        Err(e) => e,
        Ok(_) => panic!("expected a width refusal"),
    };
    assert_eq!(
        err,
        BvOpError::WidthTooLarge {
            width: BV_WIDTH_BOUND + 1
        }
    );
}

#[test]
fn operand_count_mismatch_is_rejected() {
    let token = accept_a();
    // Add takes two operands, not three.
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)], vec![wl(2, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::ArityMismatch {
            expected: 2,
            got: 3
        })
    ));
}

#[test]
fn operand_length_mismatch_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        2,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(3, false), wl(3, true)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::OperandLength {
            operand: 0,
            expected: 2,
            got: 1
        })
    ));
}

#[test]
fn operand_out_of_wires_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(9, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::OperandOutOfWires {
            operand: 1,
            bit: 0,
            target: 9
        })
    ));
}

#[test]
fn result_shape_mismatch_is_rejected() {
    let token = accept_a();
    // Add is a word operation; a predicate result is the wrong shape.
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::ResultShape {
            expected_word: true,
            got_word: false
        })
    ));
}

#[test]
fn result_length_mismatch_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        2,
        vec![
            vec![wl(0, false), wl(1, false)],
            vec![wl(2, false), wl(3, false)],
        ],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::ResultLength {
            expected: 2,
            got: 1
        })
    ));
}

#[test]
fn result_out_of_wires_is_rejected() {
    let token = accept_a();
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(9, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::ResultOutOfWires { bit: 0, target: 9 })
    ));
}

#[test]
fn input_outside_the_operands_is_rejected() {
    let token = accept_a();
    // The result gate (wire 3) depends on wires 0 and 1, but operand one is
    // the spare input wire 2, so wire 1 is not covered.
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(2, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::InputOutsideOperands { wire: 1 })
    ));
}

// Semantic: an honest operation is accepted, a wrong one is not.

#[test]
fn honest_unary_predicate_is_accepted() {
    let token = accept_a();
    // At width one, negation overflow is the operand bit itself.
    let rec = record(
        BvOp::NegOv,
        1,
        vec![vec![wl(0, false)]],
        BvResult::Predicate(wl(0, false)),
    );
    assert!(check_bv_op(&token, &rec).is_ok());
}

#[test]
fn honest_binary_predicate_is_accepted() {
    let token = accept_a();
    // At width one, unsigned addition overflow is the AND of the operands.
    let rec = record(
        BvOp::AddUOv,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(check_bv_op(&token, &rec).is_ok());
}

#[test]
fn a_word_result_wrong_in_one_bit_is_rejected() {
    let token = accept_a();
    // Claims width-one add but the result bit is just the first operand.
    let rec = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(0, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::WordMismatch {
            operands,
            operand_count: 2,
            bit: 0
        }) if operands == vec![0, 1]
    ));
}

#[test]
fn a_predicate_result_wrong_is_rejected() {
    let token = accept_a();
    // Claims unsigned less-than but the result is the AND of the operands.
    let rec = record(
        BvOp::Ult,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::PredicateMismatch {
            operands,
            operand_count: 2,
        }) if operands == vec![0, 1]
    ));
}

// The exhaustive table reaches every assignment: this mismatch is at the last
// one, so a checker that skips the final assignment would accept it.
#[test]
fn the_table_covers_every_assignment() {
    let token = accept_a();
    // The result is the second operand, which equals unsigned less-than on
    // every width-one assignment but the last (1, 1).
    let rec = record(
        BvOp::Ult,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(1, false)),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::PredicateMismatch {
            operands,
            operand_count: 2,
        }) if operands == vec![1, 1]
    ));
}

// The token is bound to the payload and the record.

#[test]
fn the_token_rebinds_the_payload_and_the_record() {
    let token = accept_a();
    let honest = record(
        BvOp::NegOv,
        1,
        vec![vec![wl(0, false)]],
        BvResult::Predicate(wl(0, false)),
    );
    let accepted = check_bv_op(&token, &honest).expect("honest record accepted");

    let altered = record(
        BvOp::AddUOv,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(
        !accepted.matches(&token, &altered),
        "a different record says no"
    );

    let other_payload = BitBlast {
        identities: vec![99, 11, 12, 13],
        ..payload_a()
    };
    let other_token = check_bit_blast(&other_payload).expect("honest payload accepted");
    assert!(
        !accepted.matches(&other_token, &honest),
        "a different payload says no"
    );
    assert!(
        accepted.matches(&token, &honest),
        "the accepted pair says yes"
    );
}

// The module's own meaning against the two-solver reference table.

fn op_from_name(name: &str) -> Option<BvOp> {
    Some(match name {
        "bvneg" => BvOp::Neg,
        "bvnego" => BvOp::NegOv,
        "bvadd" => BvOp::Add,
        "bvsub" => BvOp::Sub,
        "bvmul" => BvOp::Mul,
        "bvuaddo" => BvOp::AddUOv,
        "bvsaddo" => BvOp::AddSOv,
        "bvusubo" => BvOp::SubUOv,
        "bvssubo" => BvOp::SubSOv,
        "bvumulo" => BvOp::MulUOv,
        "bvsmulo" => BvOp::MulSOv,
        "bvsdivo" => BvOp::DivSOv,
        "bvult" => BvOp::Ult,
        "bvule" => BvOp::Ule,
        "bvugt" => BvOp::Ugt,
        "bvuge" => BvOp::Uge,
        "bvslt" => BvOp::Slt,
        "bvsle" => BvOp::Sle,
        "bvsgt" => BvOp::Sgt,
        "bvsge" => BvOp::Sge,
        "bvequal" => BvOp::Equal,
        "bvdistinct" => BvOp::Distinct,
        _ => return None,
    })
}

#[test]
fn the_meaning_matches_the_two_solver_table() {
    let path = format!(
        "{}/tests/fixtures/bv/reference-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("the reference table is present");

    let mut rows = 0usize;
    let mut seen = [false; 22];
    let mut seen_ops = 0usize;
    let mut at_data = false;
    for (i, line) in text.lines().enumerate() {
        if line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if !at_data {
            assert_eq!(
                fields.as_slice(),
                &["operator", "width", "operands", "expected", "cvc5", "z3"],
                "the column-name row is required"
            );
            at_data = true;
            continue;
        }
        assert_eq!(fields.len(), 6, "row {} has six columns", i);
        let op = op_from_name(fields[0]).unwrap_or_else(|| {
            panic!(
                "row {}: operator {} is not one of the twenty-two",
                i, fields[0]
            )
        });
        let width: u32 = fields[1].parse().expect("a width");
        let operands: Vec<u64> = fields[2].split(',').map(|s| s.parse().unwrap()).collect();
        let expected: u64 = if fields[3] == "true" {
            1
        } else if fields[3] == "false" {
            0
        } else {
            fields[3].parse().expect("an expected value")
        };
        assert_eq!(fields[4], "ok", "cvc5 confirmed row {}", i);
        assert_eq!(fields[5], "ok", "z3 confirmed row {}", i);
        let got = super::meaning(op, width, &operands);
        assert_eq!(
            got, expected,
            "row {}: {} at width {} operands {:?} means {} but the table says {}",
            i, fields[0], width, operands, got, expected
        );
        rows += 1;
        let index = op as usize;
        if !seen[index] {
            seen[index] = true;
            seen_ops += 1;
        }
    }
    assert_eq!(rows, 6860, "the table has 6860 data rows");
    assert_eq!(seen_ops, 22, "all twenty-two operators appear");
}

// The width-one meanings of the multiply and divide operators: the one-bit
// value one is the negative one, so the one-bit product, the signed
// multiplication overflow, and the signed division overflow are all the AND
// of the two operand bits, which the payload's gate computes.

#[test]
fn honest_multiply_at_width_one_is_accepted() {
    let token = accept_a();
    let rec = record(
        BvOp::Mul,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    assert!(check_bv_op(&token, &rec).is_ok());
}

#[test]
fn honest_signed_multiply_overflow_at_width_one_is_accepted() {
    let token = accept_a();
    let rec = record(
        BvOp::MulSOv,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(check_bv_op(&token, &rec).is_ok());
}

#[test]
fn honest_signed_divide_overflow_at_width_one_is_accepted() {
    let token = accept_a();
    let rec = record(
        BvOp::DivSOv,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(check_bv_op(&token, &rec).is_ok());
}

#[test]
fn unsigned_multiply_overflow_at_width_one_is_always_false() {
    let token = accept_a();
    // The one-bit product always fits, so the AND of the operands is not
    // unsigned multiplication overflow.
    let rec = record(
        BvOp::MulUOv,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Predicate(wl(3, false)),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::PredicateMismatch {
            operands,
            operand_count: 2,
        }) if operands == vec![1, 1]
    ));
}

#[test]
fn a_width_one_product_of_one_operand_is_rejected() {
    let token = accept_a();
    // The product is the AND of the operands, not the first operand alone.
    let rec = record(
        BvOp::Mul,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(0, false)]),
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::WordMismatch {
            operands,
            operand_count: 2,
            bit: 0
        }) if operands == vec![1, 0]
    ));
}

use super::{BvOpKind, BvOperation, BV_OPERAND_WIRE_BOUND};

type RootRecord = BvOpRecord<u32, BitRoot, BvOperation>;

#[derive(Default)]
struct Gates {
    wires: Vec<BitWire>,
}

fn inverted(bit: BitRoot) -> BitRoot {
    match bit {
        BitRoot::True => BitRoot::False,
        BitRoot::False => BitRoot::True,
        BitRoot::Wire(mut lit) => {
            lit.negated ^= true;
            BitRoot::Wire(lit)
        }
    }
}

impl Gates {
    fn input(&mut self) -> BitRoot {
        let wire = self.wires.len() as u32;
        self.wires.push(BitWire::Input);
        BitRoot::Wire(wl(wire, false))
    }

    fn and(&mut self, a: BitRoot, b: BitRoot) -> BitRoot {
        match (a, b) {
            (BitRoot::False, _) | (_, BitRoot::False) => BitRoot::False,
            (BitRoot::True, b) => b,
            (a, BitRoot::True) => a,
            (BitRoot::Wire(a), BitRoot::Wire(b)) if a.wire == b.wire => {
                if a.negated == b.negated {
                    BitRoot::Wire(a)
                } else {
                    BitRoot::False
                }
            }
            (BitRoot::Wire(a), BitRoot::Wire(b)) => {
                let wire = self.wires.len() as u32;
                self.wires.push(BitWire::And(a, b));
                BitRoot::Wire(wl(wire, false))
            }
        }
    }

    fn or(&mut self, a: BitRoot, b: BitRoot) -> BitRoot {
        inverted(self.and(inverted(a), inverted(b)))
    }

    fn xor(&mut self, a: BitRoot, b: BitRoot) -> BitRoot {
        let left = self.and(a, inverted(b));
        let right = self.and(inverted(a), b);
        self.or(left, right)
    }

    fn table(&mut self, vars: &[BitRoot], values: &[bool]) -> BitRoot {
        assert_eq!(values.len(), 1usize << vars.len());
        let mut result = BitRoot::False;
        for (assignment, &value) in values.iter().enumerate() {
            if !value {
                continue;
            }
            let mut row = BitRoot::True;
            for (bit, &var) in vars.iter().enumerate() {
                row = self.and(
                    row,
                    if (assignment >> bit) & 1 == 1 {
                        var
                    } else {
                        inverted(var)
                    },
                );
            }
            result = self.or(result, row);
        }
        result
    }

    fn accepted(&self) -> AcceptedBitBlast<u32> {
        let n = self.wires.len() as u32;
        let mut clauses = Vec::new();
        for (wire, kind) in self.wires.iter().enumerate() {
            if let BitWire::And(a, b) = kind {
                let signed = |lit: WireLit| SatLiteral {
                    variable: lit.wire,
                    positive: !lit.negated,
                };
                let flip = |mut lit: SatLiteral| {
                    lit.positive ^= true;
                    lit
                };
                clauses.push(vec![neg(wire as u32), signed(*a)]);
                clauses.push(vec![neg(wire as u32), signed(*b)]);
                clauses.push(vec![pos(wire as u32), flip(signed(*a)), flip(signed(*b))]);
            }
        }
        check_bit_blast(&BitBlast {
            wires: self.wires.clone(),
            identities: (0..n).collect(),
            var_of: (0..n).collect(),
            roots: Vec::new(),
            clauses: clauses.into(),
            num_vars: n,
        })
        .expect("valid hand-built gate payload")
    }
}

fn roots_record(
    kind: BvOpKind,
    width: u32,
    operands: Vec<Vec<BitRoot>>,
    result: BvResult<BitRoot>,
    bit_index: Option<u32>,
) -> RootRecord {
    BvOpRecord {
        op: BvOperation { kind, bit_index },
        width,
        operands,
        result,
        ident: 0,
    }
}

fn predicate_table(kind: BvOpKind, arity: usize, expected: &[bool]) {
    let mut gates = Gates::default();
    let vars = (0..arity).map(|_| gates.input()).collect::<Vec<_>>();
    let result = gates.table(&vars, expected);
    let rec = roots_record(
        kind,
        1,
        vars.iter().map(|&v| vec![v]).collect(),
        BvResult::Predicate(result),
        None,
    );
    assert_eq!(
        check_bv_op(&gates.accepted(), &rec)
            .expect("truth table")
            .assignments,
        1 << arity
    );
}

#[test]
fn not_truth_table() {
    predicate_table(BvOpKind::Not, 1, &[true, false]);
}

#[test]
fn and_truth_tables_through_four_operands() {
    predicate_table(BvOpKind::And, 2, &[false, false, false, true]);
    predicate_table(
        BvOpKind::And,
        3,
        &[false, false, false, false, false, false, false, true],
    );
    predicate_table(
        BvOpKind::And,
        4,
        &[
            false, false, false, false, false, false, false, false, false, false, false, false,
            false, false, false, true,
        ],
    );
}

#[test]
fn or_truth_tables_through_four_operands() {
    predicate_table(BvOpKind::Or, 2, &[false, true, true, true]);
    predicate_table(
        BvOpKind::Or,
        3,
        &[false, true, true, true, true, true, true, true],
    );
    predicate_table(
        BvOpKind::Or,
        4,
        &[
            false, true, true, true, true, true, true, true, true, true, true, true, true, true,
            true, true,
        ],
    );
}

#[test]
fn xor_truth_table() {
    predicate_table(BvOpKind::Xor, 2, &[false, true, true, false]);
}

#[test]
fn implication_truth_table() {
    predicate_table(BvOpKind::Implies, 2, &[true, false, true, true]);
}

#[test]
fn ite_truth_tables_for_both_branch_sorts() {
    predicate_table(
        BvOpKind::Ite,
        3,
        &[false, false, false, true, true, false, true, true],
    );
    for width in 1..=4 {
        let mut gates = Gates::default();
        let c = gates.input();
        let a = (0..width).map(|_| gates.input()).collect::<Vec<_>>();
        let b = (0..width).map(|_| gates.input()).collect::<Vec<_>>();
        let result = a
            .iter()
            .zip(&b)
            .map(|(&a, &b)| {
                let yes = gates.and(c, a);
                let no = gates.and(inverted(c), b);
                gates.or(yes, no)
            })
            .collect();
        let rec = roots_record(
            BvOpKind::Ite,
            width,
            vec![vec![c], a, b],
            BvResult::Word(result),
            None,
        );
        assert_eq!(
            check_bv_op(&gates.accepted(), &rec)
                .expect("word conditional")
                .assignments,
            1 << (1 + 2 * width)
        );
    }
}

#[test]
fn selected_bit_truth_tables_at_every_index() {
    let tables: &[&[&[bool]]] = &[
        &[&[false, true]],
        &[&[false, true, false, true], &[false, false, true, true]],
        &[
            &[false, true, false, true, false, true, false, true],
            &[false, false, true, true, false, false, true, true],
            &[false, false, false, false, true, true, true, true],
        ],
        &[
            &[
                false, true, false, true, false, true, false, true, false, true, false, true,
                false, true, false, true,
            ],
            &[
                false, false, true, true, false, false, true, true, false, false, true, true,
                false, false, true, true,
            ],
            &[
                false, false, false, false, true, true, true, true, false, false, false, false,
                true, true, true, true,
            ],
            &[
                false, false, false, false, false, false, false, false, true, true, true, true,
                true, true, true, true,
            ],
        ],
    ];
    for (w, indices) in tables.iter().enumerate() {
        let width = w as u32 + 1;
        for (index, expected) in indices.iter().enumerate() {
            let mut gates = Gates::default();
            let bits = (0..width).map(|_| gates.input()).collect::<Vec<_>>();
            let result = gates.table(&bits, expected);
            let rec = roots_record(
                BvOpKind::Bit,
                width,
                vec![bits],
                BvResult::Predicate(result),
                Some(index as u32),
            );
            assert_eq!(
                check_bv_op(&gates.accepted(), &rec)
                    .expect("selected bit")
                    .assignments,
                1 << width
            );
        }
    }
}

#[test]
fn constants_and_signed_literals_are_checked() {
    let mut gates = Gates::default();
    let a = gates.input();
    let token = gates.accepted();
    for bit in [a, inverted(a)] {
        let add = roots_record(
            BvOpKind::Bv(BvOp::Add),
            1,
            vec![vec![bit], vec![BitRoot::True]],
            BvResult::Word(vec![inverted(bit)]),
            None,
        );
        assert_eq!(
            check_bv_op(&token, &add)
                .expect("constant addition")
                .assignments,
            2
        );
        let sub = roots_record(
            BvOpKind::Bv(BvOp::Sub),
            1,
            vec![vec![bit], vec![bit]],
            BvResult::Word(vec![BitRoot::False]),
            None,
        );
        assert!(check_bv_op(&token, &sub).is_ok());
        let wrong = RootRecord {
            result: BvResult::Word(vec![BitRoot::True]),
            ..sub
        };
        assert!(matches!(
            check_bv_op(&token, &wrong),
            Err(BvOpError::WordMismatch { .. })
        ));
    }
    let rec = roots_record(
        BvOpKind::Not,
        1,
        vec![vec![BitRoot::False]],
        BvResult::Predicate(BitRoot::True),
        None,
    );
    assert_eq!(
        check_bv_op(&Gates::default().accepted(), &rec)
            .expect("all constants")
            .assignments,
        1
    );
}

#[test]
fn diagonal_operations_enumerate_one_variable_per_wire() {
    for width in 1..=4 {
        for op in [
            BvOp::Add,
            BvOp::Sub,
            BvOp::Mul,
            BvOp::Equal,
            BvOp::Ult,
            BvOp::Distinct,
        ] {
            let mut gates = Gates::default();
            let word = (0..width).map(|_| gates.input()).collect::<Vec<_>>();
            let values = (0..1u64 << width)
                .map(|a| super::meaning(op, width, &[a, a]))
                .collect::<Vec<_>>();
            let bits = (0..if op.word_result() { width } else { 1 })
                .map(|i| {
                    gates.table(
                        &word,
                        &values.iter().map(|v| (v >> i) & 1 == 1).collect::<Vec<_>>(),
                    )
                })
                .collect::<Vec<_>>();
            let result = if op.word_result() {
                BvResult::Word(bits)
            } else {
                BvResult::Predicate(bits[0])
            };
            let rec = roots_record(
                BvOpKind::Bv(op),
                width,
                vec![word.clone(), word],
                result,
                None,
            );
            assert_eq!(
                check_bv_op(&gates.accepted(), &rec)
                    .expect("diagonal")
                    .assignments,
                1 << width
            );
        }
    }
}

#[test]
fn compound_operand_is_a_four_wire_cut() {
    let mut gates = Gates::default();
    let a = (0..4).map(|_| gates.input()).collect::<Vec<_>>();
    let b = (0..4).map(|_| gates.input()).collect::<Vec<_>>();
    let mut carry = BitRoot::False;
    let mut sum = Vec::new();
    for (&a, &b) in a.iter().zip(&b) {
        let pair = gates.xor(a, b);
        sum.push(gates.xor(pair, carry));
        let both = gates.and(a, b);
        let carried = gates.and(pair, carry);
        carry = gates.or(both, carried);
    }
    let result = (0..4)
        .map(|bit| {
            gates.table(
                &sum,
                &(0..16u64)
                    .map(|value| (value.wrapping_neg() >> bit) & 1 == 1)
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    let rec = roots_record(
        BvOpKind::Bv(BvOp::Neg),
        4,
        vec![sum],
        BvResult::Word(result),
        None,
    );
    let token = gates.accepted();
    assert_eq!(
        token
            .payload()
            .wires
            .iter()
            .filter(|&&w| w == BitWire::Input)
            .count(),
        8
    );
    assert_eq!(
        check_bv_op(&token, &rec)
            .expect("compound operand")
            .assignments,
        16
    );
}

#[test]
fn foreign_primary_input_below_a_result_gate_is_refused() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let operand = gates.and(a, b);
    let result = gates.and(inverted(a), b);
    let rec = roots_record(
        BvOpKind::Bv(BvOp::Neg),
        1,
        vec![vec![operand]],
        BvResult::Word(vec![result]),
        None,
    );
    assert!(matches!(
        check_bv_op(&gates.accepted(), &rec),
        Err(BvOpError::InputOutsideOperands { wire: 1 })
    ));
}

#[test]
fn operand_wire_bound_accepts_sixteen_and_refuses_seventeen() {
    for count in [16, 17] {
        let mut gates = Gates::default();
        let vars = (0..count).map(|_| gates.input()).collect::<Vec<_>>();
        let result = vars.iter().fold(BitRoot::True, |acc, &v| gates.and(acc, v));
        let rec = roots_record(
            BvOpKind::And,
            1,
            vars.iter().map(|&v| vec![v]).collect(),
            BvResult::Predicate(result),
            None,
        );
        let checked = check_bv_op(&gates.accepted(), &rec);
        if count == 16 {
            assert_eq!(checked.expect("bounded conjunction").assignments, 65_536);
        } else {
            assert!(matches!(
                checked,
                Err(BvOpError::TooManyOperandWires { count: 17 })
            ));
        }
    }
    assert_eq!(BV_OPERAND_WIRE_BOUND, 16);
    assert_eq!(
        super::assignment_count(64),
        Err(BvOpError::TooManyOperandWires { count: 64 })
    );
}

#[test]
fn deep_result_chain_uses_an_explicit_worklist() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let mut result = a;
    for _ in 0..100_000 {
        result = gates.and(result, b);
    }
    let rec = roots_record(
        BvOpKind::And,
        1,
        vec![vec![a], vec![b]],
        BvResult::Predicate(result),
        None,
    );
    assert_eq!(gates.wires.len(), 100_002);
    assert_eq!(
        check_bv_op(&gates.accepted(), &rec)
            .expect("deep chain")
            .assignments,
        4
    );
}

#[test]
fn worklist_evaluates_forward_shared_fanins() {
    let gates = Gates {
        wires: vec![
            BitWire::And(wl(1, false), wl(2, false)),
            BitWire::And(wl(2, false), wl(3, false)),
            BitWire::Input,
            BitWire::Input,
        ],
    };
    let rec = roots_record(
        BvOpKind::Bv(BvOp::Mul),
        1,
        vec![
            vec![BitRoot::Wire(wl(2, false))],
            vec![BitRoot::Wire(wl(3, false))],
        ],
        BvResult::Word(vec![BitRoot::Wire(wl(0, false))]),
        None,
    );
    assert!(check_bv_op(&gates.accepted(), &rec).is_ok());
}

#[test]
fn connective_shapes_and_index_parameters_are_refused() {
    let token = Gates::default().accepted();
    let mut rec = roots_record(
        BvOpKind::Not,
        2,
        vec![vec![BitRoot::False; 2]],
        BvResult::Predicate(BitRoot::True),
        None,
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::BooleanWidth { width: 2 })
    ));
    rec.width = 1;
    rec.operands[0].pop();
    rec.op.bit_index = Some(0);
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::BitIndex { .. })
    ));
    rec.op.kind = BvOpKind::Bit;
    for index in [None, Some(1), Some(u32::MAX)] {
        rec.op.bit_index = index;
        assert!(matches!(
            check_bv_op(&token, &rec),
            Err(BvOpError::BitIndex { .. })
        ));
    }
    let mut rec = roots_record(
        BvOpKind::Ite,
        2,
        vec![
            vec![BitRoot::True; 2],
            vec![BitRoot::True; 2],
            vec![BitRoot::False; 2],
        ],
        BvResult::Word(vec![BitRoot::True; 2]),
        None,
    );
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::OperandLength {
            operand: 0,
            expected: 1,
            got: 2
        })
    ));
    rec.operands[0].pop();
    rec.result = BvResult::Predicate(BitRoot::True);
    assert!(matches!(
        check_bv_op(&token, &rec),
        Err(BvOpError::ResultShape { .. })
    ));
    for kind in [
        BvOpKind::And,
        BvOpKind::Or,
        BvOpKind::Xor,
        BvOpKind::Implies,
    ] {
        let arity = if matches!(kind, BvOpKind::And | BvOpKind::Or) {
            1
        } else {
            3
        };
        let rec = roots_record(
            kind,
            1,
            vec![vec![BitRoot::True]; arity],
            BvResult::Predicate(BitRoot::True),
            None,
        );
        assert!(matches!(
            check_bv_op(&token, &rec),
            Err(BvOpError::ArityMismatch { .. })
        ));
    }
}

/// The width-two values written out from the SMT-LIB definition, not
/// derived from the checker's own meaning table: a circuit built here
/// against a wrong table would fail the named-assignment check, while one
/// built from the table stays green with any meaning.
/// Binary rows are indexed by `a | b << 2`; `a` is operand zero.
fn standard(op: BvOp, width: u32, operands: &[u64]) -> u64 {
    assert_eq!(width, 2, "the tables are written at width two");
    let a = operands[0] as usize;
    let b = operands.get(1).copied().unwrap_or(0) as usize;
    let table = match op {
        BvOp::Neg => [0, 3, 2, 1][a],
        BvOp::NegOv => [0, 0, 1, 0][a],
        BvOp::Add => [0, 1, 2, 3, 1, 2, 3, 0, 2, 3, 0, 1, 3, 0, 1, 2][a | b << 2],
        BvOp::Sub => [0, 1, 2, 3, 3, 0, 1, 2, 2, 3, 0, 1, 1, 2, 3, 0][a | b << 2],
        BvOp::Mul => [0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 0, 2, 0, 3, 2, 1][a | b << 2],
        BvOp::AddUOv => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1][a | b << 2],
        BvOp::AddSOv => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0][a | b << 2],
        BvOp::SubUOv => [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0][a | b << 2],
        BvOp::SubSOv => [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0][a | b << 2],
        BvOp::MulUOv => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1][a | b << 2],
        BvOp::MulSOv => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0][a | b << 2],
        BvOp::DivSOv => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0][a | b << 2],
        BvOp::Ult => [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0][a | b << 2],
        BvOp::Ule => [1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1][a | b << 2],
        BvOp::Ugt => [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0][a | b << 2],
        BvOp::Uge => [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1][a | b << 2],
        BvOp::Slt => [0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0][a | b << 2],
        BvOp::Sle => [1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1][a | b << 2],
        BvOp::Sgt => [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0][a | b << 2],
        BvOp::Sge => [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1][a | b << 2],
        BvOp::Equal => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1][a | b << 2],
        BvOp::Distinct => [0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0][a | b << 2],
        other => panic!("no width-two table written out for {other:?}"),
    };
    table
}

fn wrong_on_one_assignment(kind: BvOpKind) {
    let boolean = matches!(
        kind,
        BvOpKind::Not | BvOpKind::And | BvOpKind::Or | BvOpKind::Xor | BvOpKind::Implies
    );
    let width = if boolean { 1 } else { 2 };
    let arity = kind.operand_arity().0;
    let mut gates = Gates::default();
    let operands = (0..arity)
        .map(|i| {
            (0..if kind == BvOpKind::Ite && i == 0 {
                1
            } else {
                width
            })
                .map(|_| gates.input())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let vars = operands.iter().flatten().copied().collect::<Vec<_>>();
    let cases = 1usize << vars.len();
    let read = |assignment: usize| {
        let mut shift = 0;
        operands
            .iter()
            .map(|word| {
                let value = (assignment >> shift) as u64 & ((1 << word.len()) - 1);
                shift += word.len();
                value
            })
            .collect::<Vec<_>>()
    };
    let values = (0..cases)
        .map(|assignment| {
            let v = read(assignment);
            match kind {
                BvOpKind::Not => [1, 0][v[0] as usize],
                BvOpKind::And => [0, 0, 0, 1][assignment],
                BvOpKind::Or => [0, 1, 1, 1][assignment],
                BvOpKind::Xor => [0, 1, 1, 0][assignment],
                BvOpKind::Implies => [1, 0, 1, 1][assignment],
                BvOpKind::Ite => v[if v[0] == 1 { 1 } else { 2 }],
                BvOpKind::Bit => (v[0] >> 1) & 1,
                BvOpKind::Bv(op) => standard(op, width, &v),
            }
        })
        .collect::<Vec<_>>();
    let word_result = kind.word_result() || kind == BvOpKind::Ite;
    let bits = (0..if word_result { width } else { 1 })
        .map(|i| {
            let table = values
                .iter()
                .enumerate()
                .map(|(a, &v)| ((v >> i) & 1 == 1) ^ (a == cases - 1 && i == 0))
                .collect::<Vec<_>>();
            gates.table(&vars, &table)
        })
        .collect::<Vec<_>>();
    let result = if word_result {
        BvResult::Word(bits)
    } else {
        BvResult::Predicate(bits[0])
    };
    let expected_operands = read(cases - 1);
    let rec = roots_record(
        kind,
        width,
        operands,
        result,
        (kind == BvOpKind::Bit).then_some(1),
    );
    match check_bv_op(&gates.accepted(), &rec) {
        Err(BvOpError::WordMismatch {
            operands, bit: 0, ..
        })
        | Err(BvOpError::PredicateMismatch { operands, .. }) => {
            assert_eq!(operands, expected_operands)
        }
        _ => panic!("the sole wrong assignment must be named for {kind:?}"),
    }
}

macro_rules! negative_operations {
    ($($name:ident => $kind:expr),* $(,)?) => { $(
        #[test]
        fn $name() { wrong_on_one_assignment($kind); }
    )* };
}

negative_operations! {
    one_assignment_wrong_neg => BvOpKind::Bv(BvOp::Neg),
    one_assignment_wrong_neg_overflow => BvOpKind::Bv(BvOp::NegOv),
    one_assignment_wrong_add => BvOpKind::Bv(BvOp::Add),
    one_assignment_wrong_sub => BvOpKind::Bv(BvOp::Sub),
    one_assignment_wrong_mul => BvOpKind::Bv(BvOp::Mul),
    one_assignment_wrong_add_unsigned_overflow => BvOpKind::Bv(BvOp::AddUOv),
    one_assignment_wrong_add_signed_overflow => BvOpKind::Bv(BvOp::AddSOv),
    one_assignment_wrong_sub_unsigned_overflow => BvOpKind::Bv(BvOp::SubUOv),
    one_assignment_wrong_sub_signed_overflow => BvOpKind::Bv(BvOp::SubSOv),
    one_assignment_wrong_mul_unsigned_overflow => BvOpKind::Bv(BvOp::MulUOv),
    one_assignment_wrong_mul_signed_overflow => BvOpKind::Bv(BvOp::MulSOv),
    one_assignment_wrong_div_signed_overflow => BvOpKind::Bv(BvOp::DivSOv),
    one_assignment_wrong_ult => BvOpKind::Bv(BvOp::Ult),
    one_assignment_wrong_ule => BvOpKind::Bv(BvOp::Ule),
    one_assignment_wrong_ugt => BvOpKind::Bv(BvOp::Ugt),
    one_assignment_wrong_uge => BvOpKind::Bv(BvOp::Uge),
    one_assignment_wrong_slt => BvOpKind::Bv(BvOp::Slt),
    one_assignment_wrong_sle => BvOpKind::Bv(BvOp::Sle),
    one_assignment_wrong_sgt => BvOpKind::Bv(BvOp::Sgt),
    one_assignment_wrong_sge => BvOpKind::Bv(BvOp::Sge),
    one_assignment_wrong_equal => BvOpKind::Bv(BvOp::Equal),
    one_assignment_wrong_distinct => BvOpKind::Bv(BvOp::Distinct),
    one_assignment_wrong_not => BvOpKind::Not,
    one_assignment_wrong_and => BvOpKind::And,
    one_assignment_wrong_or => BvOpKind::Or,
    one_assignment_wrong_xor => BvOpKind::Xor,
    one_assignment_wrong_implies => BvOpKind::Implies,
    one_assignment_wrong_ite => BvOpKind::Ite,
    one_assignment_wrong_selected_bit => BvOpKind::Bit,
}

#[test]
fn gate_cut_with_a_foreign_primary_input_stays_independent() {
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let gate = gates.and(x, y);
    let rec = roots_record(
        BvOpKind::Bv(BvOp::Mul),
        1,
        vec![vec![x], vec![gate]],
        BvResult::Word(vec![gate]),
        None,
    );
    let (independent, dependent) = super::classify_cut(&gates.wires, &[true, false, true]);
    assert_eq!(independent, vec![0, 2]);
    assert!(dependent.is_empty());
    assert!(
        matches!(check_bv_op(&gates.accepted(), &rec), Err(BvOpError::WordMismatch { operands, bit: 0, .. }) if operands == vec![0, 1])
    );
}

#[test]
fn dependent_chain_is_evaluated_in_either_arena_order() {
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let d1 = gates.and(x, y);
    let d2 = gates.and(d1, x);
    let d3 = gates.and(d2, y);
    let operands = vec![vec![x], vec![y], vec![d1], vec![d2], vec![d3]];
    let rec = roots_record(
        BvOpKind::And,
        1,
        operands.clone(),
        BvResult::Predicate(d3),
        None,
    );
    let token = check_bv_op(&gates.accepted(), &rec).expect("dependent chain");
    assert_eq!(token.independent_wires, vec![0, 1]);
    assert_eq!(token.dependent_wires, vec![2, 3, 4]);
    assert_eq!(token.assignments, 4);
    let n = gates.wires.len() as u32;
    let reverse = |mut lit: WireLit| {
        lit.wire = n - 1 - lit.wire;
        lit
    };
    let reversed = Gates {
        wires: gates
            .wires
            .iter()
            .rev()
            .map(|&wire| match wire {
                BitWire::Input => BitWire::Input,
                BitWire::And(a, b) => BitWire::And(reverse(a), reverse(b)),
            })
            .collect(),
    };
    let operands = operands
        .iter()
        .map(|word| {
            word.iter()
                .map(|&bit| match bit {
                    BitRoot::Wire(lit) => BitRoot::Wire(reverse(lit)),
                    constant => constant,
                })
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let rec = roots_record(
        BvOpKind::And,
        1,
        operands.clone(),
        BvResult::Predicate(operands[4][0]),
        None,
    );
    let token = check_bv_op(&reversed.accepted(), &rec).expect("reverse-index dependent chain");
    assert_eq!(token.independent_wires, vec![3, 4]);
    assert_eq!(token.dependent_wires, vec![0, 1, 2]);
    assert_eq!(token.assignments, 4);
}

#[test]
fn dependent_values_are_cleared_between_assignments() {
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let d = gates.xor(x, y);
    let rec = roots_record(
        BvOpKind::Ite,
        1,
        vec![vec![x], vec![d], vec![y]],
        BvResult::Predicate(d),
        None,
    );
    let token = check_bv_op(&gates.accepted(), &rec)
        .expect("restored dependent value changes across assignments");
    assert_eq!(token.independent_wires, vec![0, 1]);
    let BitRoot::Wire(lit) = d else {
        unreachable!()
    };
    assert_eq!(token.dependent_wires, vec![lit.wire]);
    assert_eq!(token.assignments, 4);
}

#[test]
fn cut_bound_counts_dependent_wires() {
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let mut values = vec![x, y];
    let mut last = gates.and(x, y);
    values.push(last);
    for i in 0..14 {
        last = gates.and(last, if i % 2 == 0 { x } else { y });
        values.push(last);
    }
    assert_eq!(values.len(), 17);
    let rec = roots_record(
        BvOpKind::And,
        1,
        values.iter().map(|&v| vec![v]).collect(),
        BvResult::Predicate(last),
        None,
    );
    assert!(matches!(
        check_bv_op(&gates.accepted(), &rec),
        Err(BvOpError::TooManyOperandWires { count: 17 })
    ));
}

#[test]
fn many_operand_positions_share_one_cut_wire() {
    let mut gates = Gates::default();
    let x = gates.input();
    let rec = roots_record(
        BvOpKind::And,
        1,
        vec![vec![x]; 17],
        BvResult::Predicate(x),
        None,
    );
    let token =
        check_bv_op(&gates.accepted(), &rec).expect("positions sharing a wire add no variables");
    assert_eq!(token.independent_wires, vec![0]);
    assert!(token.dependent_wires.is_empty());
    assert_eq!(token.assignments, 2);
}

use super::{check_bv_op_with, AcceptedBvOp, CutScratch};

fn verdict<I, B, O>(
    result: Result<AcceptedBvOp<I, B, O>, BvOpError>,
) -> Result<(Vec<u32>, Vec<u32>, u64), BvOpError> {
    result.map(|token| {
        (
            token.independent_wires,
            token.dependent_wires,
            token.assignments,
        )
    })
}

#[test]
fn one_scratch_across_records_and_payloads_matches_fresh_checks() {
    let small = accept_a();
    let outside = record(
        BvOp::Add,
        1,
        vec![vec![wl(0, false)], vec![wl(2, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    let honest_and = record(
        BvOp::And,
        1,
        vec![vec![wl(0, false)], vec![wl(1, false)]],
        BvResult::Word(vec![wl(3, false)]),
    );
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let d1 = gates.and(x, y);
    let d2 = gates.and(d1, x);
    let d3 = gates.and(d2, y);
    let spare = gates.input();
    let large = gates.accepted();
    let chain = roots_record(
        BvOpKind::And,
        1,
        vec![vec![x], vec![y], vec![d1], vec![d2], vec![d3]],
        BvResult::Predicate(d3),
        None,
    );
    let wrong_chain = roots_record(
        BvOpKind::Or,
        1,
        vec![vec![x], vec![y], vec![d1], vec![d2], vec![d3]],
        BvResult::Predicate(d3),
        None,
    );
    let cut_gate = roots_record(
        BvOpKind::Bv(BvOp::Mul),
        1,
        vec![vec![x], vec![d1]],
        BvResult::Word(vec![d1]),
        None,
    );
    let spare_operand = roots_record(
        BvOpKind::And,
        1,
        vec![vec![spare], vec![d1]],
        BvResult::Predicate(d1),
        None,
    );
    let mut scratch = CutScratch::default();
    for _ in 0..2 {
        assert_eq!(
            verdict(check_bv_op_with(&small, &outside, &mut scratch)),
            verdict(check_bv_op(&small, &outside))
        );
        assert_eq!(
            verdict(check_bv_op_with(&large, &chain, &mut scratch)),
            Ok((vec![0, 1], vec![2, 3, 4], 4))
        );
        assert_eq!(
            verdict(check_bv_op_with(&large, &wrong_chain, &mut scratch)),
            verdict(check_bv_op(&large, &wrong_chain))
        );
        assert_eq!(
            verdict(check_bv_op_with(&large, &cut_gate, &mut scratch)),
            verdict(check_bv_op(&large, &cut_gate))
        );
        assert_eq!(
            verdict(check_bv_op_with(&large, &spare_operand, &mut scratch)),
            verdict(check_bv_op(&large, &spare_operand))
        );
        assert_eq!(
            verdict(check_bv_op_with(&small, &honest_and, &mut scratch)),
            Ok((vec![0, 1], Vec::new(), 4))
        );
    }
}

#[test]
fn a_refusal_leaves_no_marks_for_the_next_record() {
    let mut gates = Gates::default();
    let x = gates.input();
    let y = gates.input();
    let gate = gates.and(x, y);
    let payload = gates.accepted();
    let mut scratch = CutScratch::default();
    // The refused record cuts the gate first, so a stale mark would hide input y below it.
    let refused = roots_record(
        BvOpKind::Bv(BvOp::Add),
        1,
        vec![vec![gate], vec![BitRoot::Wire(wl(99, false))]],
        BvResult::Word(vec![gate]),
        None,
    );
    assert!(matches!(
        check_bv_op_with(&payload, &refused, &mut scratch),
        Err(BvOpError::OperandOutOfWires {
            operand: 1,
            bit: 0,
            target: 99
        })
    ));
    let uncovered = roots_record(
        BvOpKind::Bv(BvOp::Add),
        1,
        vec![vec![x], vec![x]],
        BvResult::Word(vec![gate]),
        None,
    );
    assert!(matches!(
        check_bv_op_with(&payload, &uncovered, &mut scratch),
        Err(BvOpError::InputOutsideOperands { wire: 1 })
    ));
}
