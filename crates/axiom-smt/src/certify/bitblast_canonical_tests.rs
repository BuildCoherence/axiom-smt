use crate::certify::bitblast::{
    check_bit_blast, AcceptedBitBlast, BitBlast, BitRoot, BitWire, WireLit,
};
use crate::certify::SatLiteral;

use super::{reduce_and, CanonicalBit, CanonicalTable};

fn wl(wire: u32, negated: bool) -> WireLit {
    WireLit { wire, negated }
}

fn root(wire: u32, negated: bool) -> BitRoot {
    BitRoot::Wire(wl(wire, negated))
}

fn accepted(wires: Vec<BitWire>) -> AcceptedBitBlast<u32> {
    let count = u32::try_from(wires.len()).expect("fixture count fits u32");
    let mut clauses = Vec::new();
    for (index, &kind) in wires.iter().enumerate() {
        if let BitWire::And(a, b) = kind {
            let gate = u32::try_from(index).expect("fixture index fits u32");
            let lit = |value: WireLit, flip: bool| SatLiteral {
                variable: value.wire,
                positive: value.negated == flip,
            };
            clauses.extend([
                vec![
                    SatLiteral {
                        variable: gate,
                        positive: false,
                    },
                    lit(a, false),
                ],
                vec![
                    SatLiteral {
                        variable: gate,
                        positive: false,
                    },
                    lit(b, false),
                ],
                vec![
                    SatLiteral {
                        variable: gate,
                        positive: true,
                    },
                    lit(a, true),
                    lit(b, true),
                ],
            ]);
        }
    }
    check_bit_blast(&BitBlast {
        wires,
        identities: (0..count).collect(),
        var_of: (0..count).collect(),
        roots: Vec::new(),
        clauses: clauses.into(),
        num_vars: count,
    })
    .expect("synthetic payload satisfies the clause check")
}

#[test]
fn duplicate_unordered_pairs_share_one_canonical_wire() {
    let payload = accepted(vec![
        BitWire::Input,
        BitWire::Input,
        BitWire::And(wl(0, false), wl(1, true)),
        BitWire::And(wl(1, true), wl(0, false)),
    ]);
    let table = CanonicalTable::new(&payload);
    assert_eq!(table.root(root(2, false)), table.root(root(3, false)));
    assert_eq!(table.pairs.len(), 1);
    assert_ne!(table.root(root(2, false)), table.root(root(3, true)));
}

#[test]
fn forward_references_are_canonicalized_before_their_users() {
    let payload = accepted(vec![
        BitWire::And(wl(3, false), wl(4, true)),
        BitWire::And(wl(4, true), wl(3, false)),
        BitWire::And(wl(0, false), wl(1, false)),
        BitWire::Input,
        BitWire::Input,
    ]);
    let table = CanonicalTable::new(&payload);
    assert_eq!(table.wires[0], table.wires[1]);
    assert_eq!(table.wires[2], table.wires[0]);
    assert_eq!(table.pairs.len(), 1);
}

#[test]
fn canonical_aliases_trigger_each_identity() {
    let payload = accepted(vec![
        BitWire::Input,
        BitWire::Input,
        BitWire::And(wl(0, false), wl(1, false)),
        BitWire::And(wl(1, false), wl(0, false)),
        BitWire::And(wl(2, false), wl(3, true)),
        BitWire::And(wl(2, false), wl(3, false)),
        BitWire::And(wl(4, false), wl(0, false)),
        BitWire::And(wl(4, true), wl(0, false)),
        BitWire::And(wl(0, false), wl(4, true)),
    ]);
    let table = CanonicalTable::new(&payload);
    assert_eq!(table.wires[4], CanonicalBit::Constant(false));
    assert_eq!(table.wires[5], table.wires[2]);
    assert_eq!(table.wires[6], CanonicalBit::Constant(false));
    assert_eq!(table.wires[7], table.wires[0]);
    assert_eq!(table.wires[8], table.wires[0]);
}

#[test]
fn canonicalization_has_no_recursion_depth_limit() {
    let depth = 20_000u32;
    let mut wires = vec![BitWire::Input, BitWire::Input];
    let mut previous = 0;
    for _ in 0..depth {
        wires.push(BitWire::And(wl(previous, false), wl(1, false)));
        previous = u32::try_from(wires.len() - 1).expect("fixture count fits u32");
    }
    let payload = accepted(wires);
    let table = CanonicalTable::new(&payload);
    assert_eq!(table.pairs.len(), 1);
    assert_eq!(table.wires.last(), table.wires.get(2));
}

#[test]
fn two_level_signed_aliases_reduce_to_the_existing_canonical_edge() {
    for left_negative in [false, true] {
        for right_negative in [false, true] {
            let payload = accepted(vec![
                BitWire::Input,
                BitWire::Input,
                BitWire::And(wl(0, left_negative), wl(1, right_negative)),
                BitWire::And(wl(2, false), wl(0, left_negative)),
                BitWire::And(wl(0, !left_negative), wl(2, false)),
                BitWire::And(wl(2, true), wl(1, !right_negative)),
                BitWire::And(wl(1, !right_negative), wl(2, true)),
            ]);
            let table = CanonicalTable::new(&payload);
            assert_eq!(table.wires[3], table.wires[2]);
            assert_eq!(table.wires[4], CanonicalBit::Constant(false));
            assert_eq!(table.wires[5], table.root(root(1, !right_negative)));
            assert_eq!(table.wires[6], table.wires[5]);
            assert_eq!(table.pairs.len(), 1);
        }
    }
}

#[test]
fn wide_two_level_word_records_reject_planted_result_and_operand_faults() {
    use crate::certify::bitblast_compare::check_bv_op_circuit;
    use crate::certify::bitblast_ops::{BvOp, BvOpRecord, BvOperation, BvResult};

    for width in [5usize, 33, 65] {
        let mut wires = Vec::new();
        let mut x = Vec::new();
        let mut gates = Vec::new();
        for _ in 0..width {
            let first = u32::try_from(wires.len()).unwrap();
            wires.extend([
                BitWire::Input,
                BitWire::Input,
                BitWire::And(wl(first, false), wl(first + 1, false)),
            ]);
            x.push(root(first, false));
            gates.push(root(first + 2, false));
        }
        let payload = accepted(wires);
        let invert = |bit| match bit {
            BitRoot::True => BitRoot::False,
            BitRoot::False => BitRoot::True,
            BitRoot::Wire(lit) => root(lit.wire, !lit.negated),
        };
        for (negated_gate, negated_x) in [(false, false), (false, true), (true, true)] {
            let operands = vec![
                gates
                    .iter()
                    .map(|&bit| if negated_gate { invert(bit) } else { bit })
                    .collect(),
                x.iter()
                    .map(|&bit| if negated_x { invert(bit) } else { bit })
                    .collect(),
            ];
            let results = if negated_gate {
                x.iter().map(|&bit| invert(bit)).collect()
            } else if negated_x {
                vec![BitRoot::False; width]
            } else {
                gates.clone()
            };
            let record: BvOpRecord<u32, BitRoot, BvOperation> = BvOpRecord {
                ident: 17,
                op: BvOp::And.into(),
                width: u32::try_from(width).unwrap(),
                operands,
                result: BvResult::Word(results),
            };
            assert!(check_bv_op_circuit(&payload, &record).is_ok());
            let mut changed = record.clone();
            let BvResult::Word(bits) = &mut changed.result else {
                unreachable!();
            };
            bits[width / 2] = invert(bits[width / 2]);
            assert!(check_bv_op_circuit(&payload, &changed).is_err());
            let mut changed = record.clone();
            changed.operands[1][width / 2] = invert(changed.operands[1][width / 2]);
            assert!(check_bv_op_circuit(&payload, &changed).is_err());
        }
    }
}

#[test]
fn only_the_five_permitted_rules_reduce_and() {
    let a = CanonicalBit::Wire {
        wire: 9,
        negated: false,
    };
    let b = CanonicalBit::Wire {
        wire: 4,
        negated: true,
    };
    let falsity = CanonicalBit::Constant(false);
    let truth = CanonicalBit::Constant(true);
    assert_eq!(reduce_and(falsity, a), Ok(falsity));
    assert_eq!(reduce_and(a, falsity), Ok(falsity));
    assert_eq!(reduce_and(truth, a), Ok(a));
    assert_eq!(reduce_and(a, truth), Ok(a));
    assert_eq!(reduce_and(a, a), Ok(a));
    assert_eq!(reduce_and(a, a.negate()), Ok(falsity));
    assert_eq!(reduce_and(a, b), Err((b, a)));
    assert_eq!(reduce_and(b, a), Err((b, a)));
}

#[test]
fn pair_keys_preserve_both_input_signs() {
    let payload = accepted(vec![
        BitWire::Input,
        BitWire::Input,
        BitWire::And(wl(0, false), wl(1, false)),
        BitWire::And(wl(0, true), wl(1, false)),
        BitWire::And(wl(0, false), wl(1, true)),
        BitWire::And(wl(0, true), wl(1, true)),
    ]);
    let table = CanonicalTable::new(&payload);
    assert_eq!(table.pairs.len(), 4);
    for a in 2..6 {
        for b in a + 1..6 {
            assert_ne!(table.wires[a], table.wires[b]);
        }
    }
}
