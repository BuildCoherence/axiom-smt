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
    assert_eq!(
        table.pairs.len(),
        usize::try_from(depth).expect("depth fits usize")
    );
    assert_eq!(
        table.wires.last(),
        Some(&CanonicalBit::Wire {
            wire: usize::try_from(previous).expect("fixture index fits usize"),
            negated: false,
        })
    );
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
