use crate::certify::bitblast::{
    check_bit_blast, AcceptedBitBlast, BitBlast, BitRoot, BitWire, WireLit,
};
use crate::certify::bitblast_ops::{
    check_bv_op, BvOp, BvOpKind, BvOpRecord, BvOperation, BvResult,
};
use crate::certify::bitblast_reference::{Node, RefLit, Reference};
use crate::certify::SatLiteral;

use super::{check_bv_op_circuit, CompareError};

type Record = BvOpRecord<u32, BitRoot, BvOperation>;

fn minus_one_product(width: usize, constant_first: bool) -> (Gates, Record) {
    let mut gates = Gates::default();
    let input: Vec<_> = (0..width).map(|_| gates.input()).collect();
    let reference = Reference::build(BvOp::Neg.into(), width, &[width]).unwrap();
    let results = gates.lower(&reference, std::slice::from_ref(&input));
    let constant = vec![BitRoot::True; width];
    let operands = if constant_first {
        vec![constant, input]
    } else {
        vec![input, constant]
    };
    (
        gates,
        record(BvOpKind::Bv(BvOp::Mul), width, operands, results),
    )
}

#[test]
fn minus_one_product_accepts_independent_negation_and_binds_original_record() {
    for width in [1, 4, 5, 8, 33, 65] {
        for constant_first in [false, true] {
            let (gates, record) = minus_one_product(width, constant_first);
            let payload = gates.accepted();
            let accepted = check_bv_op_circuit(&payload, &record).unwrap();
            assert!(accepted.matches(&payload, &record));
            let mut changed = record.clone();
            changed.op = BvOp::Neg.into();
            assert!(!accepted.matches(&payload, &changed));
            changed = record.clone();
            changed.ident += 1;
            assert!(!accepted.matches(&payload, &changed));
        }
    }
}

#[test]
fn minus_one_product_rejects_a_planted_result_bit_fault() {
    for width in [5, 33, 65] {
        for constant_first in [false, true] {
            let (gates, mut record) = minus_one_product(width, constant_first);
            let BvResult::Word(bits) = &mut record.result else {
                unreachable!();
            };
            bits[width / 2] = invert(bits[width / 2]);
            wrong(&gates, &record);
        }
    }
}

#[test]
fn minus_one_product_rejects_a_planted_constant_operand_fault() {
    for width in [5, 33, 65] {
        for constant_first in [false, true] {
            let (gates, mut record) = minus_one_product(width, constant_first);
            let constant = usize::from(!constant_first);
            record.operands[constant][width / 2] = BitRoot::False;
            wrong(&gates, &record);
        }
    }
}

#[test]
fn minus_one_product_still_accepts_the_generic_multiplication_recipe() {
    for width in [5, 8] {
        for constant_first in [false, true] {
            let mut gates = Gates::default();
            let input: Vec<_> = (0..width).map(|_| gates.input()).collect();
            let constant = vec![BitRoot::True; width];
            let operands = if constant_first {
                vec![constant, input]
            } else {
                vec![input, constant]
            };
            let reference = Reference::build(BvOp::Mul.into(), width, &[width, width]).unwrap();
            let results = gates.lower(&reference, &operands);
            let record = record(BvOpKind::Bv(BvOp::Mul), width, operands, results);
            assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
        }
    }
}

/// A product by -2: its negation, 2, is the sparser factor.
fn dense_constant_product(width: usize, constant_first: bool) -> (Gates, Record) {
    let mut gates = Gates::default();
    let input: Vec<_> = (0..width).map(|_| gates.input()).collect();
    let factor: Vec<_> = (0..width).map(|bit| bit == 1).collect();
    let reference = Reference::negated_constant_product(
        &factor,
        constant_first,
        &mut crate::certify::bitblast_work::Work::new(
            &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
            16_000_000,
        )
        .unwrap(),
    )
    .unwrap();
    let results = gates.lower(&reference, std::slice::from_ref(&input));
    let constant: Vec<_> = (0..width)
        .map(|bit| {
            if bit == 0 {
                BitRoot::False
            } else {
                BitRoot::True
            }
        })
        .collect();
    let operands = if constant_first {
        vec![constant, input]
    } else {
        vec![input, constant]
    };
    (
        gates,
        record(BvOpKind::Bv(BvOp::Mul), width, operands, results),
    )
}

#[test]
fn dense_constant_product_accepts_the_negated_sparser_product_and_rejects_faults() {
    for width in [4, 5, 8, 33, 65] {
        for constant_first in [false, true] {
            let (gates, record) = dense_constant_product(width, constant_first);
            let payload = gates.accepted();
            let accepted = check_bv_op_circuit(&payload, &record).unwrap();
            assert!(accepted.matches(&payload, &record));
            let mut faulty = record.clone();
            let BvResult::Word(bits) = &mut faulty.result else {
                unreachable!();
            };
            bits[width / 2] = invert(bits[width / 2]);
            wrong(&gates, &faulty);
            let mut faulty = record.clone();
            let constant = usize::from(!constant_first);
            faulty.operands[constant][width - 1] = BitRoot::False;
            wrong(&gates, &faulty);
        }
    }
}

/// A product by 65599 = 2^16 + 2^6 - 1, the sdbm hash multiplier: seven set bits, three signed
/// digits.
fn signed_digit_product(width: usize, constant_first: bool) -> (Gates, Record) {
    let mut gates = Gates::default();
    let input: Vec<_> = (0..width).map(|_| gates.input()).collect();
    let reference = Reference::signed_digit_product(
        width,
        &[(true, 0), (false, 6), (false, 16)],
        &mut crate::certify::bitblast_work::Work::new(
            &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
            16_000_000,
        )
        .unwrap(),
    )
    .unwrap();
    let results = gates.lower(&reference, std::slice::from_ref(&input));
    let constant: Vec<_> = (0..width)
        .map(|bit| {
            if bit < 64 && (65599u64 >> bit) & 1 == 1 {
                BitRoot::True
            } else {
                BitRoot::False
            }
        })
        .collect();
    let operands = if constant_first {
        vec![constant, input]
    } else {
        vec![input, constant]
    };
    (
        gates,
        record(BvOpKind::Bv(BvOp::Mul), width, operands, results),
    )
}

#[test]
fn signed_digit_product_accepts_the_shifted_copies_and_rejects_faults() {
    for width in [17, 32, 65] {
        for constant_first in [false, true] {
            let (gates, record) = signed_digit_product(width, constant_first);
            let payload = gates.accepted();
            let accepted = check_bv_op_circuit(&payload, &record).unwrap();
            assert!(accepted.matches(&payload, &record));
            let mut faulty = record.clone();
            let BvResult::Word(bits) = &mut faulty.result else {
                unreachable!();
            };
            bits[width / 2] = invert(bits[width / 2]);
            wrong(&gates, &faulty);
            // Each set bit of the constant, cleared: 65598, 65591 and 63.
            let constant = usize::from(!constant_first);
            for bit in [0, 3, 16] {
                let mut faulty = record.clone();
                faulty.operands[constant][bit] = BitRoot::False;
                wrong(&gates, &faulty);
            }
        }
    }
}

#[test]
fn less_equal_circuits_bind_signedness_operand_order_and_complement() {
    for width in [1, 4, 32, 65] {
        for kind in [BvOp::Ule, BvOp::Sle] {
            let (gates, record) = fixture(kind, width);
            let payload = gates.accepted();
            let accepted = check_bv_op_circuit(&payload, &record).unwrap();
            assert!(accepted.matches(&payload, &record));
            let mut changed = record.clone();
            let BvResult::Predicate(bit) = &mut changed.result else {
                unreachable!();
            };
            *bit = invert(*bit);
            wrong(&gates, &changed);
            changed = record.clone();
            changed.operands.swap(0, 1);
            wrong(&gates, &changed);
            if width > 1 {
                changed = record.clone();
                changed.op = if kind == BvOp::Ule {
                    BvOp::Sle
                } else {
                    BvOp::Ule
                }
                .into();
                wrong(&gates, &changed);
            }
        }
    }
}

fn idx(value: u32) -> usize {
    usize::try_from(value).expect("fixture index fits usize")
}

fn wire(value: usize) -> u32 {
    u32::try_from(value).expect("fixture wire count fits u32")
}

fn invert(value: BitRoot) -> BitRoot {
    match value {
        BitRoot::True => BitRoot::False,
        BitRoot::False => BitRoot::True,
        BitRoot::Wire(lit) => BitRoot::Wire(WireLit {
            negated: !lit.negated,
            ..lit
        }),
    }
}

fn signed(value: BitRoot, negative: bool) -> BitRoot {
    if negative {
        invert(value)
    } else {
        value
    }
}

#[derive(Default)]
struct Gates {
    wires: Vec<BitWire>,
}

impl Gates {
    fn input(&mut self) -> BitRoot {
        let value = BitRoot::Wire(WireLit {
            wire: wire(self.wires.len()),
            negated: false,
        });
        self.wires.push(BitWire::Input);
        value
    }

    fn raw_and(&mut self, left: BitRoot, right: BitRoot) -> BitRoot {
        let (BitRoot::Wire(a), BitRoot::Wire(b)) = (left, right) else {
            panic!("raw gate requires physical wires");
        };
        assert_ne!(a.wire, b.wire);
        let result = BitRoot::Wire(WireLit {
            wire: wire(self.wires.len()),
            negated: false,
        });
        self.wires.push(BitWire::And(a, b));
        result
    }

    fn and(&mut self, left: BitRoot, right: BitRoot) -> BitRoot {
        match (left, right) {
            (BitRoot::False, _) | (_, BitRoot::False) => BitRoot::False,
            (BitRoot::True, value) | (value, BitRoot::True) => value,
            (BitRoot::Wire(a), BitRoot::Wire(b)) if a.wire == b.wire => {
                if a.negated == b.negated {
                    left
                } else {
                    BitRoot::False
                }
            }
            _ => self.raw_and(left, right),
        }
    }

    fn or(&mut self, left: BitRoot, right: BitRoot) -> BitRoot {
        invert(self.and(invert(left), invert(right)))
    }

    fn xor(&mut self, left: BitRoot, right: BitRoot) -> BitRoot {
        let first = self.and(left, invert(right));
        let second = self.and(invert(left), right);
        self.or(first, second)
    }

    fn lower(&mut self, reference: &Reference, operands: &[Vec<BitRoot>]) -> Vec<BitRoot> {
        let mut values = Vec::new();
        for node in &reference.nodes {
            let value = match *node {
                Node::Constant(value) => {
                    if value {
                        BitRoot::True
                    } else {
                        BitRoot::False
                    }
                }
                Node::Operand { operand, bit } => operands[operand][bit],
                Node::And(a, b) => {
                    let left = signed(values[a.node], a.negated);
                    let right = signed(values[b.node], b.negated);
                    self.and(left, right)
                }
            };
            values.push(value);
        }
        reference
            .results
            .iter()
            .map(|&RefLit { node, negated }| signed(values[node], negated))
            .collect()
    }

    fn accepted(&self) -> AcceptedBitBlast<u32> {
        let count = wire(self.wires.len());
        let mut clauses = Vec::new();
        for (index, &kind) in self.wires.iter().enumerate() {
            if let BitWire::And(a, b) = kind {
                let z = wire(index);
                let lit = |value: WireLit, reverse: bool| SatLiteral {
                    variable: value.wire,
                    positive: value.negated == reverse,
                };
                clauses.push(vec![
                    SatLiteral {
                        variable: z,
                        positive: false,
                    },
                    lit(a, false),
                ]);
                clauses.push(vec![
                    SatLiteral {
                        variable: z,
                        positive: false,
                    },
                    lit(b, false),
                ]);
                clauses.push(vec![
                    SatLiteral {
                        variable: z,
                        positive: true,
                    },
                    lit(a, true),
                    lit(b, true),
                ]);
            }
        }
        check_bit_blast(&BitBlast {
            wires: self.wires.clone(),
            identities: (0..count).collect(),
            var_of: (0..count).collect(),
            roots: Vec::new(),
            clauses: clauses.into(),
            num_vars: count,
        })
        .expect("synthetic payload satisfies the clause check")
    }
}

fn record(kind: BvOpKind, width: usize, operands: Vec<Vec<BitRoot>>, bits: Vec<BitRoot>) -> Record {
    let result = if kind.word_result() {
        BvResult::Word(bits)
    } else {
        assert_eq!(bits.len(), 1);
        BvResult::Predicate(bits[0])
    };
    BvOpRecord {
        op: BvOperation {
            kind,
            bit_index: None,
        },
        width: wire(width),
        operands,
        result,
        ident: 19,
    }
}

fn fixture(kind: BvOp, width: usize) -> (Gates, Record) {
    let mut gates = Gates::default();
    let arity = if matches!(kind, BvOp::Neg | BvOp::NegOv) {
        1
    } else {
        2
    };
    let operands: Vec<Vec<_>> = (0..arity)
        .map(|_| (0..width).map(|_| gates.input()).collect())
        .collect();
    let operation = kind.into();
    let reference =
        Reference::build(operation, width, &vec![width; arity]).expect("built fixture kind");
    let results = gates.lower(&reference, &operands);
    (gates, record(BvOpKind::Bv(kind), width, operands, results))
}

fn results(record: &Record) -> Vec<BitRoot> {
    match &record.result {
        BvResult::Word(bits) => bits.clone(),
        BvResult::Predicate(bit) => vec![*bit],
    }
}

fn wrong(gates: &Gates, record: &Record) {
    let verdict = check_bv_op_circuit(&gates.accepted(), record);
    println!("wrong circuit accepted={}", verdict.is_ok());
    assert!(verdict.is_err(), "wrong circuit must be refused");
}

fn constant_truth_record(result: BitRoot) -> Record {
    record(BvOpKind::Not, 1, vec![vec![BitRoot::False]], vec![result])
}

fn duplicate_inputs(gates: &mut Gates) -> (BitRoot, BitRoot, BitRoot) {
    let a = gates.input();
    let b = gates.input();
    let first = gates.raw_and(a, b);
    let second = gates.raw_and(b, a);
    (a, first, second)
}

#[test]
fn input_sign_flip_is_refused() {
    let (mut gates, record) = fixture(BvOp::Add, 3);
    let gate = gates
        .wires
        .iter_mut()
        .find(|gate| matches!(gate, BitWire::And(_, _)))
        .unwrap();
    if let BitWire::And(left, _) = gate {
        left.negated = !left.negated;
    }
    wrong(&gates, &record);
}

#[test]
fn two_gate_definitions_exchanged_are_refused() {
    let (mut gates, record) = fixture(BvOp::Add, 3);
    let pure: Vec<_> = gates
        .wires
        .iter()
        .enumerate()
        .filter_map(|(index, gate)| match gate {
            BitWire::And(a, b)
                if matches!(gates.wires[idx(a.wire)], BitWire::Input)
                    && matches!(gates.wires[idx(b.wire)], BitWire::Input) =>
            {
                Some(index)
            }
            _ => None,
        })
        .collect();
    gates.wires.swap(pure[0], pure[2]);
    wrong(&gates, &record);
}

#[test]
fn duplicate_gate_definition_is_accepted() {
    let (mut gates, mut record) = fixture(BvOp::Add, 3);
    let mut bits = results(&record);
    let BitRoot::Wire(result) = bits[0] else {
        panic!("nonconstant result");
    };
    let duplicate = wire(gates.wires.len());
    gates.wires.push(gates.wires[idx(result.wire)]);
    bits[0] = BitRoot::Wire(WireLit {
        wire: duplicate,
        ..result
    });
    record.result = BvResult::Word(bits);
    assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
}

#[test]
fn majority_carry_is_semantic_but_is_refused() {
    let mut gates = Gates::default();
    let operands: Vec<Vec<_>> = (0..2)
        .map(|_| (0..3).map(|_| gates.input()).collect())
        .collect();
    let mut carry = BitRoot::False;
    let mut bits = Vec::new();
    for (&a, &b) in operands[0].iter().zip(&operands[1]) {
        let differing = gates.xor(a, b);
        bits.push(gates.xor(differing, carry));
        let ab = gates.and(a, b);
        let ac = gates.and(a, carry);
        let bc = gates.and(b, carry);
        let either = gates.or(ab, ac);
        carry = gates.or(either, bc);
    }
    let record = record(BvOpKind::Bv(BvOp::Add), 3, operands, bits);
    assert!(check_bv_op(&gates.accepted(), &record).is_ok());
    wrong(&gates, &record);
}

#[test]
fn addition_record_over_subtraction_is_refused() {
    let (gates, mut record) = fixture(BvOp::Sub, 3);
    record.op = BvOp::Add.into();
    wrong(&gates, &record);
}

#[test]
fn subtraction_operands_exchanged_are_refused() {
    let (gates, mut record) = fixture(BvOp::Sub, 3);
    record.operands.swap(0, 1);
    wrong(&gates, &record);
}

#[test]
fn reversed_result_bits_are_refused() {
    let (gates, mut record) = fixture(BvOp::Add, 4);
    let mut bits = results(&record);
    bits.reverse();
    record.result = BvResult::Word(bits);
    wrong(&gates, &record);
}

#[test]
fn neighbouring_result_bit_is_refused() {
    let (gates, mut record) = fixture(BvOp::Add, 4);
    let mut bits = results(&record);
    bits[2] = bits[1];
    record.result = BvResult::Word(bits);
    wrong(&gates, &record);
}

#[test]
fn signed_record_over_unsigned_comparison_is_refused() {
    let (gates, mut record) = fixture(BvOp::Ult, 3);
    record.op = BvOp::Slt.into();
    wrong(&gates, &record);
}

#[test]
fn foreign_input_dependency_is_refused_without_cut_walk() {
    let (mut gates, mut record) = fixture(BvOp::Add, 3);
    let foreign = gates.input();
    let mut bits = results(&record);
    bits[1] = gates.xor(bits[1], foreign);
    record.result = BvResult::Word(bits);
    wrong(&gates, &record);
}

#[test]
fn reversed_payload_order_is_accepted() {
    let (mut gates, mut record) = fixture(BvOp::Add, 4);
    let last = gates.wires.len() - 1;
    let remap_lit = |lit: WireLit| WireLit {
        wire: wire(last - idx(lit.wire)),
        ..lit
    };
    let remap_root = |root: BitRoot| match root {
        BitRoot::Wire(lit) => BitRoot::Wire(remap_lit(lit)),
        constant => constant,
    };
    gates.wires.reverse();
    for gate in &mut gates.wires {
        if let BitWire::And(a, b) = gate {
            *a = remap_lit(*a);
            *b = remap_lit(*b);
        }
    }
    for operand in &mut record.operands {
        for bit in operand {
            *bit = remap_root(*bit);
        }
    }
    record.result = BvResult::Word(results(&record).into_iter().map(remap_root).collect());
    assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
}

#[test]
fn false_absorbing_reduction_rejects_wrong_truth() {
    let mut gates = Gates::default();
    let (a, first, second) = duplicate_inputs(&mut gates);
    let false_wire = gates.raw_and(first, invert(second));
    let wrong_result = gates.raw_and(false_wire, a);
    wrong(&gates, &constant_truth_record(wrong_result));
}

#[test]
fn true_identity_reduction_rejects_wrong_truth() {
    let mut gates = Gates::default();
    let (a, first, second) = duplicate_inputs(&mut gates);
    let false_wire = gates.raw_and(first, invert(second));
    let wrong_result = gates.raw_and(invert(false_wire), a);
    wrong(&gates, &constant_truth_record(wrong_result));
}

#[test]
fn equal_input_reduction_rejects_wrong_truth() {
    let mut gates = Gates::default();
    let (_, first, second) = duplicate_inputs(&mut gates);
    let wrong_result = gates.raw_and(first, second);
    wrong(&gates, &constant_truth_record(wrong_result));
}

#[test]
fn complementary_input_reduction_rejects_wrong_truth() {
    let mut gates = Gates::default();
    let (_, first, second) = duplicate_inputs(&mut gates);
    let wrong_result = gates.raw_and(first, invert(second));
    wrong(&gates, &constant_truth_record(wrong_result));
}

#[test]
fn pair_key_polarity_rejects_wrong_circuit() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let wrong_result = gates.and(a, invert(b));
    let record = record(BvOpKind::And, 1, vec![vec![a], vec![b]], vec![wrong_result]);
    wrong(&gates, &record);
}

#[test]
fn unordered_pair_key_accepts_reversed_fanins() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let result = gates.and(b, a);
    let record = record(BvOpKind::And, 1, vec![vec![a], vec![b]], vec![result]);
    assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
}

fn constant_equality_fixture(high_bit: BitRoot) -> (Gates, Record) {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let c = gates.input();
    let d = gates.input();
    let record = record(
        BvOpKind::Bv(BvOp::Equal),
        3,
        vec![vec![a, b, BitRoot::False], vec![c, d, high_bit]],
        vec![BitRoot::False],
    );
    (gates, record)
}

#[test]
fn constant_operands_with_absent_dead_gates_are_accepted() {
    let (gates, record) = constant_equality_fixture(BitRoot::True);
    let payload = gates.accepted();
    let table = crate::certify::bitblast_canonical::CanonicalTable::new(&payload);
    let reference = Reference::build(record.op, 3, &[3, 3]).expect("built equality");
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut work = crate::certify::bitblast_work::Work::new(&control, 16_000_000).unwrap();
    let intermediates =
        super::realise_controlled(&table, &reference, &record.operands, &mut work).unwrap();
    assert!(intermediates.iter().any(|value| matches!(value, crate::certify::bitblast_canonical::CanonicalBit::Wire { wire, .. } if *wire >= table.wires.len())));
    assert!(check_bv_op_circuit(&payload, &record).is_ok());
}

#[test]
fn absent_needed_gate_is_refused() {
    let (gates, record) = constant_equality_fixture(BitRoot::False);
    assert!(matches!(
        check_bv_op_circuit(&gates.accepted(), &record),
        Err(CompareError::MissingReferencePair { .. })
    ));
}

#[test]
fn missing_pair_is_not_false() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let record = record(
        BvOpKind::And,
        1,
        vec![vec![a], vec![b]],
        vec![BitRoot::False],
    );
    wrong(&gates, &record);
}

#[test]
fn missing_pair_is_not_true() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let record = record(
        BvOpKind::And,
        1,
        vec![vec![a], vec![b]],
        vec![BitRoot::True],
    );
    wrong(&gates, &record);
}

#[test]
fn missing_input_with_true_is_not_ignored() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let record = record(
        BvOpKind::And,
        1,
        vec![vec![a], vec![b], vec![BitRoot::True]],
        vec![BitRoot::True],
    );
    wrong(&gates, &record);
}

#[test]
fn result_sign_flip_is_refused() {
    let (gates, mut record) = fixture(BvOp::Equal, 4);
    record.result = BvResult::Predicate(invert(results(&record)[0]));
    wrong(&gates, &record);
}

#[test]
fn accepted_token_binds_record_and_payload() {
    let (gates, record) = fixture(BvOp::Add, 3);
    let payload = gates.accepted();
    let token = check_bv_op_circuit(&payload, &record).expect("honest fixture");
    assert!(token.matches(&payload, &record));
    let mut changed_record = record.clone();
    changed_record.ident += 1;
    assert!(!token.matches(&payload, &changed_record));
    let mut changed_gates = gates;
    changed_gates.input();
    assert!(!token.matches(&changed_gates.accepted(), &record));
}

#[test]
fn operation_shape_guards_are_preserved() {
    use crate::certify::bitblast_ops::BvOpError;
    let (gates, base) = fixture(BvOp::Add, 3);
    let payload = gates.accepted();
    let mut bad = base.clone();
    bad.width = 0;
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::WidthEmpty))
    ));
    bad = base.clone();
    bad.operands.pop();
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::ArityMismatch { .. }))
    ));
    bad = base.clone();
    bad.operands[0].pop();
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::OperandLength { .. }))
    ));
    bad = base.clone();
    bad.result = BvResult::Predicate(BitRoot::False);
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::ResultShape { .. }))
    ));
    bad = base.clone();
    if let BvResult::Word(bits) = &mut bad.result {
        bits.pop();
    }
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::ResultLength { .. }))
    ));
    let out_of_range = BitRoot::Wire(WireLit {
        wire: wire(gates.wires.len()),
        negated: false,
    });
    bad = base.clone();
    bad.operands[0][0] = out_of_range;
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::OperandOutOfWires { .. }))
    ));
    bad = base.clone();
    if let BvResult::Word(bits) = &mut bad.result {
        bits[0] = out_of_range;
    }
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::ResultOutOfWires { .. }))
    ));
    bad = base.clone();
    bad.op.bit_index = Some(0);
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::BitIndex { .. }))
    ));
    bad = base.clone();
    bad.op.kind = BvOpKind::And;
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::BooleanWidth { .. }))
    ));
    bad = base.clone();
    bad.operands.truncate(1);
    bad.op.kind = BvOpKind::Bit;
    bad.result = BvResult::Predicate(BitRoot::False);
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::BitIndex { .. }))
    ));
    bad.op.bit_index = Some(3);
    assert!(matches!(
        check_bv_op_circuit(&payload, &bad),
        Err(CompareError::Shape(BvOpError::BitIndex { .. }))
    ));
}

#[path = "bitblast_compare_missing_tests.rs"]
mod missing_tests;

#[test]
fn shorter_reference_result_is_refused_before_comparison() {
    let (gates, record) = fixture(BvOp::Add, 3);
    let payload = gates.accepted();
    let mut reference = Reference::build(record.op, 3, &[3, 3]).unwrap();
    reference.results.pop();
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut work = crate::certify::bitblast_work::Work::new(&control, 16_000_000).unwrap();
    let result_bits = super::shape(payload.payload().wires.len(), &record, &mut work).unwrap();
    assert!(matches!(
        super::compare_reference(&payload, &record, &result_bits, &reference, &mut work),
        Err(CompareError::ResultCountMismatch {
            reference: 2,
            recorded: 3
        })
    ));
    reference.results.extend([reference.results[0]; 2]);
    assert!(matches!(
        super::compare_reference(&payload, &record, &result_bits, &reference, &mut work),
        Err(CompareError::ResultCountMismatch {
            reference: 4,
            recorded: 3
        })
    ));
}

#[test]
fn compare_budget_and_external_stop_are_typed_refusals() {
    use crate::certify::bitblast_work::WorkError;
    use crate::check_control::{CheckControl, StopReason};
    use crate::query::{CancellationToken, CheckLimits};
    let (gates, record) = fixture(BvOp::Mul, 8);
    let payload = gates.accepted();
    let control = CheckControl::new(&CheckLimits::default());
    for max_work in [0, 1, 64, 256] {
        assert!(
            matches!(super::check_bv_op_circuit_controlled(&payload,&record,max_work,&control),
            Err(CompareError::Work(WorkError::BudgetExceeded {limit})) if limit==max_work)
        );
    }
    let token = CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        super::check_bv_op_circuit_controlled(&payload, &record, 16_000_000, &cancelled),
        Err(CompareError::Work(WorkError::Stopped(
            StopReason::Cancelled
        )))
    ));
    let expired = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        super::check_bv_op_circuit_controlled(&payload, &record, 16_000_000, &expired),
        Err(CompareError::Work(WorkError::Stopped(StopReason::TimedOut)))
    ));
    let polls = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = polls.clone();
    let during_build = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(4)),
            ..CheckLimits::default()
        },
        move || {
            let n = observed.get();
            observed.set(n + 1);
            std::time::Duration::from_secs(n)
        },
    );
    assert!(matches!(
        super::check_bv_op_circuit_controlled(&payload, &record, 16_000_000, &during_build),
        Err(CompareError::Work(WorkError::Stopped(StopReason::TimedOut)))
    ));
    assert_eq!(polls.get(), 5);
}

#[test]
fn all_word_and_core_kinds_build_and_compare() {
    let word_kinds = [
        BvOp::Neg,
        BvOp::NegOv,
        BvOp::Add,
        BvOp::Sub,
        BvOp::Mul,
        BvOp::AddUOv,
        BvOp::AddSOv,
        BvOp::SubUOv,
        BvOp::SubSOv,
        BvOp::MulUOv,
        BvOp::MulSOv,
        BvOp::DivSOv,
        BvOp::Ult,
        BvOp::Ule,
        BvOp::Ugt,
        BvOp::Uge,
        BvOp::Slt,
        BvOp::Sle,
        BvOp::Sgt,
        BvOp::Sge,
        BvOp::Equal,
        BvOp::Distinct,
        BvOp::Shl,
        BvOp::Lshr,
        BvOp::Ashr,
        BvOp::Udiv,
        BvOp::Urem,
        BvOp::Sdiv,
        BvOp::Srem,
        BvOp::Smod,
    ];
    let mut built = 0;
    for (index, &kind) in word_kinds.iter().enumerate() {
        assert!(!word_kinds[..index].contains(&kind));
        let (gates, record) = fixture(kind, 3);
        let payload = gates.accepted();
        assert!(check_bv_op_circuit(&payload, &record)
            .unwrap()
            .matches(&payload, &record));
        built += 1;
    }
    for kind in [
        BvOpKind::Not,
        BvOpKind::And,
        BvOpKind::Or,
        BvOpKind::Xor,
        BvOpKind::Implies,
        BvOpKind::Ite,
        BvOpKind::Bit,
    ] {
        let mut gates = Gates::default();
        let (arity, _) = kind.operand_arity();
        let width = if kind == BvOpKind::Bit { 3 } else { 1 };
        let operands: Vec<Vec<_>> = (0..arity)
            .map(|_| (0..width).map(|_| gates.input()).collect())
            .collect();
        let op = BvOperation {
            kind,
            bit_index: (kind == BvOpKind::Bit).then_some(1),
        };
        let reference = Reference::build(op, width, &vec![width; arity]).unwrap();
        let bits = gates.lower(&reference, &operands);
        let mut record = record(kind, width, operands, bits);
        record.op = op;
        let payload = gates.accepted();
        assert!(check_bv_op_circuit(&payload, &record)
            .unwrap()
            .matches(&payload, &record));
        built += 1;
    }
    for (kind, _) in crate::certify::bitblast_ops::SHAPE_WORD_KINDS {
        assert!(!word_kinds.contains(&kind));
        let parameter = match kind {
            BvOp::Extract => crate::certify::bitblast_ops::BvParameter::Extract { high: 2, low: 1 },
            BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => crate::certify::bitblast_ops::BvParameter::Count(1),
            _ => crate::certify::bitblast_ops::BvParameter::None,
        };
        let (gates, record) =
            shape::fixture(kind, 3, if kind == BvOp::Concat { 2 } else { 3 }, parameter);
        let payload = gates.accepted();
        assert!(check_bv_op_circuit(&payload, &record)
            .unwrap()
            .matches(&payload, &record));
        built += 1;
    }
    assert_eq!(built, 52);
    println!("reference kinds built={built} of=52 not_built=0");
}

#[test]
fn division_shapes_and_the_enumeration_bound_stay_guarded() {
    use crate::certify::bitblast_ops::BvOpError;
    let mut refused = 0;
    for kind in [BvOp::Udiv, BvOp::Urem, BvOp::Sdiv, BvOp::Srem, BvOp::Smod] {
        let (gates, record) = fixture(kind, 3);
        let payload = gates.accepted();
        let mut wrong = record.clone();
        wrong.width = 0;
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::WidthEmpty))
        ));
        refused += 1;
        wrong = record.clone();
        wrong.operands.pop();
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::ArityMismatch {
                expected: 2,
                got: 1
            }))
        ));
        refused += 1;
        wrong = record.clone();
        wrong.operands[1].pop();
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::OperandLength { .. }))
        ));
        refused += 1;
        wrong = record.clone();
        wrong.result = BvResult::Predicate(results(&record)[0]);
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::ResultShape {
                expected_word: true,
                got_word: false
            }))
        ));
        refused += 1;
        wrong = record.clone();
        if let BvResult::Word(bits) = &mut wrong.result {
            bits.pop();
        }
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::ResultLength {
                expected: 3,
                got: 2
            }))
        ));
        refused += 1;
        wrong = record.clone();
        wrong.op.bit_index = Some(0);
        assert!(matches!(
            check_bv_op_circuit(&payload, &wrong),
            Err(CompareError::Shape(BvOpError::BitIndex { .. }))
        ));
        refused += 1;
        let (wide_gates, wide_record) = fixture(kind, 5);
        let wide_payload = wide_gates.accepted();
        assert!(matches!(
            check_bv_op(&wide_payload, &wide_record),
            Err(BvOpError::WidthTooLarge { width: 5 })
        ));
        assert!(check_bv_op_circuit(&wide_payload, &wide_record)
            .unwrap()
            .matches(&wide_payload, &wide_record));
        refused += 1;
    }
    assert_eq!(refused, 35);
    println!("division shape_and_bound refusals={refused} expected=35");
}

#[path = "bitblast_compare_shape_tests.rs"]
mod shape;
