use super::*;
use crate::certify::bitblast::{check_bit_blast, BitWire, WireLit};

#[test]
fn virtual_intermediates_replay_absorption_contradiction_and_subsumption() {
    let payload = check_bit_blast(&BitBlast {
        wires: vec![BitWire::Input, BitWire::Input],
        identities: vec![0u32, 1],
        var_of: vec![0, 1],
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: 2,
    })
    .unwrap();
    let table = CanonicalTable::new(&payload);
    let lit = |node, negated| RefLit { node, negated };
    let reference = Reference {
        nodes: vec![
            Node::Operand { operand: 0, bit: 0 },
            Node::Operand { operand: 0, bit: 1 },
            Node::And(lit(0, false), lit(1, false)),
            Node::And(lit(2, false), lit(0, false)),
            Node::And(lit(0, true), lit(2, false)),
            Node::And(lit(2, true), lit(0, true)),
        ],
        results: vec![lit(3, false), lit(4, false), lit(5, false)],
    };
    let operands = vec![vec![
        BitRoot::Wire(WireLit {
            wire: 0,
            negated: false,
        }),
        BitRoot::Wire(WireLit {
            wire: 1,
            negated: false,
        }),
    ]];
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 1000).unwrap();
    let values = realise_controlled(&table, &reference, &operands, &mut work).unwrap();
    assert!(matches!(
        values[2],
        CanonicalBit::Wire {
            wire: 2,
            negated: false
        }
    ));
    assert_eq!(values[3], values[2]);
    assert_eq!(values[4], CanonicalBit::Constant(false));
    assert_eq!(values[5], values[0].negate());
}
