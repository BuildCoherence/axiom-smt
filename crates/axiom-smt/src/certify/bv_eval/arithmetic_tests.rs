use super::*;
use crate::certify::bitblast::{check_bit_blast, BitRoot, BitWire, WireLit};
use crate::certify::bitblast_compare::CircuitChecker;
use crate::certify::bitblast_ops::{check_bv_op, BvOp, BvOpRecord, BvResult};
use crate::engine::aig::AigBudget;
use crate::engine::aig::{Aig, AigLit};
use crate::engine::bitblast::{self as circuits, Word as CircuitWord};
use crate::query::CheckLimits;
use std::collections::{BTreeMap, HashMap};

fn kind(name: &str) -> BvKind {
    match name {
        "bvmul" => BvKind::BvMul,
        "bvudiv" => BvKind::BvUdiv,
        "bvurem" => BvKind::BvUrem,
        "bvsdiv" => BvKind::BvSdiv,
        "bvsrem" => BvKind::BvSrem,
        _ => panic!("unsupported arithmetic vector"),
    }
}

fn number(width: u32, value: &str) -> Word {
    Word::try_from_int(width, Integer::from_str_radix(value, 10).unwrap()).unwrap()
}

fn bits(word: &Word) -> Vec<bool> {
    let value = as_value(word);
    (0..word.width()).map(|bit| value.get_bit(bit)).collect()
}

fn circuit(kind: BvKind, left: &Word, right: &Word) -> Vec<bool> {
    let word = |value| {
        CircuitWord::new(
            bits(value)
                .into_iter()
                .map(|set| if set { AigLit::TRUE } else { AigLit::FALSE })
                .collect(),
        )
        .unwrap()
    };
    let mut aig = Aig::new();
    let left = word(left);
    let right = word(right);
    let result = match kind {
        BvKind::BvMul => circuits::multiply(&mut aig, &left, &right),
        BvKind::BvUdiv => circuits::bvudiv(&mut aig, &left, &right),
        BvKind::BvUrem => circuits::bvurem(&mut aig, &left, &right),
        BvKind::BvSdiv => circuits::bvsdiv(&mut aig, &left, &right),
        BvKind::BvSrem => circuits::bvsrem(&mut aig, &left, &right),
        _ => panic!("unsupported arithmetic circuit"),
    }
    .unwrap();
    aig.check().unwrap();
    (0..result.width())
        .map(|bit| match result.bit(bit as usize) {
            AigLit::TRUE => true,
            AigLit::FALSE => false,
            other => panic!("constant operation retained an input: {other:?}"),
        })
        .collect()
}

#[test]
fn arithmetic_evaluator_matches_fixed_reference_values_and_exact_circuits() {
    let mut count = 0;
    let mut groups = BTreeMap::<(String, u32), Vec<(Word, Word, Word)>>::new();
    for row in include_str!("../uf_bv/arithmetic_vectors.tsv")
        .lines()
        .skip(1)
    {
        let fields: Vec<_> = row.split('\t').collect();
        let width = fields[1].parse().unwrap();
        let kind = kind(fields[0]);
        let left = number(width, fields[2]);
        let right = number(width, fields[3]);
        let expected = number(width, fields[4]);
        assert_eq!(
            evaluate_arithmetic(kind, &left, &right),
            Some(expected.clone()),
            "{row}"
        );
        groups
            .entry((fields[0].to_owned(), width))
            .or_default()
            .push((left, right, expected));
        count += 1;
    }
    assert_eq!(count, 4420);
    for ((name, width), vectors) in groups {
        check_accepted_circuit(&name, width, &vectors);
    }
}

fn check_accepted_circuit(name: &str, width: u32, vectors: &[(Word, Word, Word)]) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut aig = Aig::new();
    let left = circuits::input_word(&mut aig, width).unwrap();
    let right = circuits::input_word(&mut aig, width).unwrap();
    let (op, result) = match name {
        "bvmul" => (BvOp::Mul, circuits::multiply(&mut aig, &left, &right)),
        "bvudiv" => (BvOp::Udiv, circuits::bvudiv(&mut aig, &left, &right)),
        "bvurem" => (BvOp::Urem, circuits::bvurem(&mut aig, &left, &right)),
        "bvsdiv" => (BvOp::Sdiv, circuits::bvsdiv(&mut aig, &left, &right)),
        "bvsrem" => (BvOp::Srem, circuits::bvsrem(&mut aig, &left, &right)),
        _ => unreachable!(),
    };
    let result = result.unwrap();
    let edges: Vec<_> = [&left, &right, &result]
        .into_iter()
        .flat_map(|word| (0..width).map(|bit| word.bit(bit as usize)))
        .collect();
    let mut lowered = aig.lower(&edges, &AigBudget::CONTROLLED, &control).unwrap();
    lowered.retain_root_prefix(0).unwrap();
    let payload = crate::engine::bv_compose::bridge(&aig, &lowered);
    let accepted = check_bit_blast(&payload).unwrap();
    let index: HashMap<_, _> = payload
        .identities
        .iter()
        .enumerate()
        .map(|(index, &identity)| (identity, index as u32))
        .collect();
    let root = |edge: AigLit| match edge {
        AigLit::TRUE => BitRoot::True,
        AigLit::FALSE => BitRoot::False,
        edge => BitRoot::Wire(WireLit {
            wire: index[&edge.node()],
            negated: edge.negated(),
        }),
    };
    let word = |word: &CircuitWord| {
        (0..word.width())
            .map(|bit| root(word.bit(bit as usize)))
            .collect::<Vec<_>>()
    };
    let record = BvOpRecord {
        ident: 0u32,
        op,
        width,
        operands: vec![word(&left), word(&right)],
        result: BvResult::Word(word(&result)),
    };
    if width <= 4 {
        assert!(check_bv_op(&accepted, &record)
            .unwrap()
            .matches(&accepted, &record));
    } else {
        assert!(CircuitChecker::new(&accepted)
            .check(&record, usize::MAX, &control)
            .unwrap()
            .matches(&accepted, &record));
    }
    for chunk in vectors.chunks(u64::BITS as usize) {
        let mut values = vec![0u64; payload.wires.len()];
        for (side, roots) in record.operands.iter().enumerate() {
            for (bit, root) in roots.iter().enumerate() {
                let BitRoot::Wire(root) = root else {
                    panic!("the operation has symbolic input bits");
                };
                assert!(!root.negated);
                for (lane, (left, right, _)) in chunk.iter().enumerate() {
                    let operand = if side == 0 { left } else { right };
                    if as_value(operand).get_bit(bit as u32) {
                        values[root.wire as usize] |= 1u64 << lane;
                    }
                }
            }
        }
        for (index, wire) in payload.wires.iter().enumerate() {
            if let BitWire::And(left, right) = wire {
                let signed = |lit: WireLit| {
                    if lit.negated {
                        !values[lit.wire as usize]
                    } else {
                        values[lit.wire as usize]
                    }
                };
                values[index] = signed(*left) & signed(*right);
            }
        }
        let BvResult::Word(result) = &record.result else {
            unreachable!()
        };
        for (bit, root) in result.iter().enumerate() {
            let value = match root {
                BitRoot::True => u64::MAX,
                BitRoot::False => 0,
                BitRoot::Wire(lit) => {
                    if lit.negated {
                        !values[lit.wire as usize]
                    } else {
                        values[lit.wire as usize]
                    }
                }
            };
            for (lane, (_, _, expected)) in chunk.iter().enumerate() {
                assert_eq!(
                    (value >> lane) & 1 != 0,
                    as_value(expected).get_bit(bit as u32),
                    "operator={name} width={width} lane={lane} bit={bit}"
                );
            }
        }
    }
}

#[test]
fn arithmetic_evaluator_matches_circuits_at_every_width_through_256() {
    for width in 1u32..=256 {
        let modulus: Integer = Integer::from(1) << width;
        let half: Integer = Integer::from(1) << (width - 1);
        let all: Integer = modulus.clone() - 1;
        let left = Word::try_from_int(width, if width % 2 == 0 { half } else { all }).unwrap();
        let right =
            Word::try_from_int(width, (Integer::from(width) * 17u32).modulo(&modulus)).unwrap();
        for kind in [
            BvKind::BvMul,
            BvKind::BvUdiv,
            BvKind::BvUrem,
            BvKind::BvSdiv,
            BvKind::BvSrem,
        ] {
            let evaluated = evaluate_arithmetic(kind, &left, &right).unwrap();
            assert_eq!(
                bits(&evaluated),
                circuit(kind, &left, &right),
                "width={width} kind={kind:?} left={left:?} right={right:?}"
            );
        }
    }
}

#[test]
fn arithmetic_evaluator_refuses_invalid_words_widths_and_operators() {
    let valid = Word::from_u64(4, 1);
    let malformed = [
        Word::Narrow { width: 0, bits: 0 },
        Word::Narrow { width: 4, bits: 16 },
        Word::Narrow { width: 64, bits: 0 },
        Word::Wide {
            width: 63,
            value: Integer::from(0),
        },
        Word::Wide {
            width: 64,
            value: Integer::from(-1),
        },
        Word::Wide {
            width: 64,
            value: Integer::from(1) << 64,
        },
    ];
    for bad in malformed {
        assert_eq!(evaluate_arithmetic(BvKind::BvMul, &bad, &valid), None);
        assert_eq!(evaluate_arithmetic(BvKind::BvMul, &valid, &bad), None);
    }
    assert_eq!(
        evaluate_arithmetic(BvKind::BvMul, &valid, &Word::from_u64(5, 1)),
        None
    );
    assert_eq!(evaluate_arithmetic(BvKind::BvSmod, &valid, &valid), None);
}
