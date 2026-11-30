use super::{idx, record, results, wire, Gates, Record};
use crate::certify::bitblast::{BitRoot, BitWire, WireLit};
use crate::certify::bitblast_canonical::{CanonicalBit, CanonicalTable};
use crate::certify::bitblast_compare::{check_bv_op_circuit, CompareError};
use crate::certify::bitblast_ops::{BvOp, BvOpKind, BvResult};
use crate::certify::bitblast_reference::{Node, RefLit, Reference};

fn prune(gates: Gates, record: Record) -> (Gates, Record) {
    let mut reachable = vec![false; gates.wires.len()];
    let mut pending: Vec<_> = record
        .operands
        .iter()
        .flatten()
        .copied()
        .chain(results(&record))
        .filter_map(|root| {
            if let BitRoot::Wire(lit) = root {
                Some(idx(lit.wire))
            } else {
                None
            }
        })
        .collect();
    while let Some(node) = pending.pop() {
        if reachable[node] {
            continue;
        }
        reachable[node] = true;
        if let BitWire::And(a, b) = gates.wires[node] {
            pending.extend([idx(a.wire), idx(b.wire)]);
        }
    }
    let mut mapping = vec![None; gates.wires.len()];
    let mut count = 0;
    for (node, &keep) in reachable.iter().enumerate() {
        if keep {
            mapping[node] = Some(count);
            count += 1;
        }
    }
    let remap = |lit: WireLit| WireLit {
        wire: wire(mapping[idx(lit.wire)].expect("reachable wire retained")),
        ..lit
    };
    let remap_root = |root: BitRoot| match root {
        BitRoot::Wire(lit) => BitRoot::Wire(remap(lit)),
        constant => constant,
    };
    let wires = gates
        .wires
        .into_iter()
        .enumerate()
        .filter(|(node, _)| reachable[*node])
        .map(|(_, gate)| match gate {
            BitWire::And(a, b) => BitWire::And(remap(a), remap(b)),
            input => input,
        })
        .collect();
    let operands = record
        .operands
        .iter()
        .map(|word| word.iter().copied().map(remap_root).collect())
        .collect();
    let result = BvResult::Word(results(&record).into_iter().map(remap_root).collect());
    (
        Gates { wires },
        Record {
            operands,
            result,
            ..record
        },
    )
}

fn constant_subtraction() -> (Gates, Record) {
    let mut gates = Gates::default();
    let a0 = gates.input();
    let a2 = gates.input();
    let b0 = gates.input();
    let b1 = gates.input();
    let b2 = gates.input();
    let operands = vec![vec![a0, BitRoot::False, a2], vec![b0, b1, b2]];
    let reference = Reference::build(BvOp::Sub.into(), 3, &[3, 3]).expect("built subtraction");
    let bits = gates.lower(&reference, &operands);
    prune(gates, record(BvOpKind::Bv(BvOp::Sub), 3, operands, bits))
}

#[test]
fn pruned_constant_subtraction_accepts_despite_missing_dead_pair() {
    let (gates, record) = constant_subtraction();
    let payload = gates.accepted();
    let table = CanonicalTable::new(&payload);
    let reference = Reference::build(record.op, 3, &[3, 3]).expect("built subtraction");
    let intermediates = super::super::realise(&table, &reference, &record);
    assert!(contains_virtual(&intermediates, &table));
    assert!(check_bv_op_circuit(&payload, &record).is_ok());
}

#[test]
fn one_needed_gate_removed_from_pruned_constant_subtraction_is_refused() {
    let (mut gates, mut record) = constant_subtraction();
    assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
    let mut bits = results(&record);
    let BitRoot::Wire(removed) = bits[2] else {
        panic!("nonconstant high result bit");
    };
    let dropped = idx(removed.wire);
    assert!(matches!(gates.wires[dropped], BitWire::And(_, _)));
    for (node, gate) in gates.wires.iter().enumerate() {
        if node == dropped {
            continue;
        }
        if let BitWire::And(a, b) = gate {
            assert_ne!(a.wire, removed.wire);
            assert_ne!(b.wire, removed.wire);
        }
    }
    let remap = |lit: WireLit| {
        assert_ne!(lit.wire, removed.wire);
        WireLit {
            wire: if lit.wire > removed.wire {
                lit.wire - 1
            } else {
                lit.wire
            },
            ..lit
        }
    };
    let remap_root = |root: BitRoot| match root {
        BitRoot::Wire(lit) => BitRoot::Wire(remap(lit)),
        constant => constant,
    };
    let old_count = gates.wires.len();
    gates.wires.remove(dropped);
    assert_eq!(gates.wires.len() + 1, old_count);
    for gate in &mut gates.wires {
        if let BitWire::And(a, b) = gate {
            *a = remap(*a);
            *b = remap(*b);
        }
    }
    bits[2] = record.operands[0][0];
    record.result = BvResult::Word(bits.into_iter().map(remap_root).collect());
    for operand in &mut record.operands {
        for bit in operand {
            *bit = remap_root(*bit);
        }
    }
    assert!(matches!(
        check_bv_op_circuit(&gates.accepted(), &record),
        Err(CompareError::MissingReferencePair { .. })
    ));
}

#[test]
fn constant_zero_addition_still_accepts_without_any_gates() {
    let mut gates = Gates::default();
    let bits: Vec<_> = (0..4).map(|_| gates.input()).collect();
    let record = record(
        BvOpKind::Bv(BvOp::Add),
        4,
        vec![vec![BitRoot::False; 4], bits.clone()],
        bits,
    );
    assert!(check_bv_op_circuit(&gates.accepted(), &record).is_ok());
}

fn seeded_comparison() -> (Gates, Record) {
    let mut gates = Gates::default();
    let inputs: Vec<_> = (0..10).map(|_| gates.input()).collect();
    let operands = vec![
        vec![BitRoot::False, BitRoot::False, BitRoot::False],
        vec![
            super::invert(inputs[0]),
            super::invert(inputs[5]),
            super::invert(inputs[9]),
        ],
    ];
    let record = record(BvOpKind::Bv(BvOp::Ule), 3, operands, vec![BitRoot::True]);
    (gates, record)
}

fn complementary_comparison_reference() -> Reference {
    let mut reference = Reference::build(BvOp::Ult.into(), 3, &[3, 3]).unwrap();
    let equality = Reference::build(BvOp::Equal.into(), 3, &[3, 3]).unwrap();
    let offset = reference.nodes.len();
    let remap = |lit: RefLit| RefLit {
        node: lit.node + offset,
        ..lit
    };
    reference
        .nodes
        .extend(equality.nodes.into_iter().map(|node| match node {
            Node::And(left, right) => Node::And(remap(left), remap(right)),
            other => other,
        }));
    let less = reference.results[0];
    let same = remap(equality.results[0]);
    let result = RefLit {
        node: reference.nodes.len(),
        negated: true,
    };
    reference
        .nodes
        .push(Node::And(less.negate(), same.negate()));
    reference.results = vec![result];
    reference
}

fn contains_virtual(values: &[CanonicalBit], table: &CanonicalTable) -> bool {
    values
        .iter()
        .any(|value| matches!(value, CanonicalBit::Wire { wire, .. } if *wire >= table.wires.len()))
}

#[test]
fn seeded_0137_complementary_dead_branches_are_accepted() {
    let (gates, record) = seeded_comparison();
    let payload = gates.accepted();
    assert!(super::check_bv_op(&payload, &record).is_ok());
    let table = CanonicalTable::new(&payload);
    let reference = complementary_comparison_reference();
    let values = super::super::realise(&table, &reference, &record);
    assert!(contains_virtual(&values, &table));
    assert_eq!(
        values[reference.results[0].node].negate(),
        CanonicalBit::Constant(true)
    );
    assert!(check_bv_op_circuit(&payload, &record).is_ok());
}

#[test]
fn virtual_result_cannot_escape_as_a_payload_result() {
    let mut gates = Gates::default();
    let a = gates.input();
    let b = gates.input();
    let record = record(
        BvOpKind::And,
        1,
        vec![vec![a], vec![b]],
        vec![BitRoot::True],
    );
    let verdict = check_bv_op_circuit(&gates.accepted(), &record);
    println!("wrong circuit accepted={}", verdict.is_ok());
    assert!(matches!(
        verdict,
        Err(CompareError::MissingReferencePair { .. })
    ));
}

#[test]
fn extension_reuses_identity_of_an_absent_pair() {
    let (gates, record) = seeded_comparison();
    let verdict = check_bv_op_circuit(&gates.accepted(), &record);
    println!("expected circuit accepted={}", verdict.is_ok());
    assert!(verdict.is_ok());
}

#[test]
fn virtual_wires_do_not_enter_the_payload_table() {
    let (gates, record) = seeded_comparison();
    let payload = gates.accepted();
    let table = CanonicalTable::new(&payload);
    let original_wires = table.wires.clone();
    let original_pairs = table.pairs.clone();
    let reference = complementary_comparison_reference();
    let values = super::super::realise(&table, &reference, &record);
    assert!(contains_virtual(&values, &table));
    assert_eq!(table.wires, original_wires);
    assert_eq!(table.pairs, original_pairs);
    for &value in table.pairs.values() {
        assert!(matches!(value, CanonicalBit::Wire { wire, .. } if wire < table.wires.len()));
    }
    assert!(check_bv_op_circuit(&payload, &record).is_ok());
}

#[test]
fn equal_inputs_use_wire_identity_despite_distinct_reference_origins() {
    let mut gates = Gates::default();
    let a = gates.input();
    let record = record(BvOpKind::And, 1, vec![vec![a], vec![a]], vec![a]);
    let verdict = check_bv_op_circuit(&gates.accepted(), &record);
    println!("expected circuit accepted={}", verdict.is_ok());
    assert!(verdict.is_ok());
}
