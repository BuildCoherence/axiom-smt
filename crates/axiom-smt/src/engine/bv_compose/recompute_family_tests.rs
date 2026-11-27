use super::*;
use crate::certify::bitblast::{AcceptedBitBlast, BitRoot};
use crate::certify::bitblast_compare::CompareError;
use crate::certify::bitblast_ops::check_bv_op;
use crate::certify::bitblast_reference::reference_size;
use std::time::Instant;

fn results(record: &Record) -> Vec<BitRoot> {
    match &record.result {
        BvResult::Word(bits) => bits.clone(),
        BvResult::Predicate(bit) => vec![*bit],
    }
}

fn evaluate_payload(payload: &AcceptedBitBlast<u32>, record: &Record, words: &[u64]) -> Vec<bool> {
    let mut memo = vec![None; payload.payload().wires.len()];
    for (operand, word) in record.operands.iter().enumerate() {
        for (bit, &root) in word.iter().enumerate() {
            let BitRoot::Wire(lit) = root else {
                continue;
            };
            memo[usize::try_from(lit.wire).unwrap()] =
                Some(((words[operand] >> bit) & 1 == 1) ^ lit.negated);
        }
    }
    let mut work = Vec::new();
    fn root_value(
        payload: &BitBlast<u32>,
        root: BitRoot,
        memo: &mut [Option<bool>],
        work: &mut Vec<(usize, bool)>,
    ) -> bool {
        match root {
            BitRoot::True => true,
            BitRoot::False => false,
            BitRoot::Wire(lit) => {
                let start = usize::try_from(lit.wire).unwrap();
                work.push((start, false));
                while let Some((wire, ready)) = work.pop() {
                    if memo[wire].is_some() {
                        continue;
                    }
                    match payload.wires[wire] {
                        BitWire::Input => panic!("unassigned test input"),
                        BitWire::And(a, b) => {
                            let ai = usize::try_from(a.wire).unwrap();
                            let bi = usize::try_from(b.wire).unwrap();
                            if ready {
                                memo[wire] = Some(
                                    (memo[ai].unwrap() ^ a.negated)
                                        && (memo[bi].unwrap() ^ b.negated),
                                );
                            } else {
                                work.extend([(wire, true), (ai, false), (bi, false)]);
                            }
                        }
                    }
                }
                memo[start].unwrap() ^ lit.negated
            }
        }
    }
    results(record)
        .iter()
        .map(|&root| root_value(payload.payload(), root, &mut memo, &mut work))
        .collect()
}

fn semantic_witness(payload: &AcceptedBitBlast<u32>, record: &Record) -> Option<(u64, u64)> {
    let width = record.width;
    assert!(width <= 8);
    for a in 0..1u64 << width {
        for b in 0..1u64 << width {
            let expected =
                crate::certify::bitblast_ops::bounded_meaning(record.op.kind, width, &[a, b]);
            let expected_bits = (0..results(record).len())
                .map(|i| (expected >> i) & 1 != 0)
                .collect::<Vec<_>>();
            if evaluate_payload(payload, record, &[a, b]) != expected_bits {
                return Some((a, b));
            }
        }
    }
    None
}

#[test]
fn planted_shift_recipes_are_refused_with_semantic_classification() {
    let versions = [
        (ShiftVersion::FalseFill, BvOp::Ashr, 5, true),
        (ShiftVersion::Offset, BvOp::Shl, 5, true),
        (ShiftVersion::ReverseStages, BvOp::Shl, 5, false),
        (ShiftVersion::SwappedBranches, BvOp::Shl, 5, true),
        (ShiftVersion::DropBigLast, BvOp::Shl, 5, true),
        (ShiftVersion::RightBig, BvOp::Shl, 8, false),
        (ShiftVersion::NoFinal, BvOp::Shl, 5, true),
        (ShiftVersion::SmallStages, BvOp::Shl, 5, true),
        (ShiftVersion::ExtraStage, BvOp::Shl, 8, false),
    ];
    let mut count = 0;
    for (version, kind, width, wrong_function) in versions {
        let mut aig = Aig::new();
        let operands = symbolic(&mut aig, width);
        let outputs = shift_recipe(&mut aig, kind, &operands[0], &operands[1], version);
        let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
        let verdict = compare_circuit(&payload, &record);
        assert!(verdict.is_err(), "{version:?} should refuse");
        let witness = semantic_witness(&payload, &record);
        assert_eq!(witness.is_some(), wrong_function, "{version:?}");
        println!("shift planted {version:?} width={width} refused=true function_changes={wrong_function} witness={witness:?}");
        count += 1;
    }
    println!("shifts D planted={count} expected={count}");
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ProductVersion {
    Offset,
    DropLast,
    Majority,
    ShortExtension,
    Swapped,
}

fn majority_add(aig: &mut Aig, a: &Word, b: &Word) -> Word {
    let mut carry = AigLit::FALSE;
    let mut result = Vec::new();
    for i in 0..usize::try_from(a.width()).unwrap() {
        let ai = a.bit(i);
        let bi = b.bit(i);
        let different = x(aig, ai, bi);
        result.push(x(aig, different, carry));
        let ab = aig.and(ai, bi);
        let ac = aig.and(ai, carry);
        let bc = aig.and(bi, carry);
        let either = o(aig, ab, ac);
        carry = o(aig, either, bc);
    }
    Word::new(result).unwrap()
}

fn product_recipe(aig: &mut Aig, a: &Word, b: &Word, version: ProductVersion) -> Word {
    let width = usize::try_from(a.width()).unwrap();
    let doubled = 2 * width;
    let mut acc = Word::new(vec![AigLit::FALSE; doubled]).unwrap();
    let rows = width - usize::from(version == ProductVersion::DropLast);
    for i in 0..rows {
        let mut partial = vec![AigLit::FALSE; doubled];
        for k in 0..width {
            let target = i + k + usize::from(version == ProductVersion::Offset && i == 1);
            partial[target] = aig.and(b.bit(i), a.bit(k));
        }
        let row = Word::new(partial).unwrap();
        acc = if version == ProductVersion::Majority && i == 1 {
            majority_add(aig, &acc, &row)
        } else {
            circuits::add(aig, &acc, &row).unwrap()
        };
    }
    acc
}

#[test]
fn planted_product_recipes_are_refused_with_semantic_classification() {
    let mut count = 0;
    for version in [
        ProductVersion::Offset,
        ProductVersion::DropLast,
        ProductVersion::Majority,
        ProductVersion::ShortExtension,
        ProductVersion::Swapped,
    ] {
        let width = 4;
        let size = usize::try_from(width).unwrap();
        let mut aig = Aig::new();
        let operands = symbolic(&mut aig, width);
        let kind = if version == ProductVersion::ShortExtension {
            BvOp::MulSOv
        } else {
            BvOp::Mul
        };
        let outputs = if version == ProductVersion::ShortExtension {
            let a = circuits::sign_extend(&operands[0], width - 1).unwrap();
            let b = circuits::sign_extend(&operands[1], width - 1).unwrap();
            let product = circuits::full_multiply(&mut aig, &a, &b).unwrap();
            let sign = product.bit(size - 1);
            let mut over = AigLit::FALSE;
            for i in size..2 * size {
                let differs = x(&mut aig, product.bit(i), sign);
                over = o(&mut aig, over, differs);
            }
            vec![over]
        } else if version == ProductVersion::Swapped {
            word_bits(&circuits::multiply(&mut aig, &operands[1], &operands[0]).unwrap())
        } else {
            let product = product_recipe(&mut aig, &operands[0], &operands[1], version);
            (0..size).map(|i| product.bit(i)).collect()
        };
        let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
        let verdict = compare_circuit(&payload, &record);
        assert!(verdict.is_err(), "{version:?} must refuse");
        let witness = semantic_witness(&payload, &record);
        let wrong_function = matches!(
            version,
            ProductVersion::Offset | ProductVersion::DropLast | ProductVersion::ShortExtension
        );
        assert_eq!(witness.is_some(), wrong_function, "{version:?}");
        println!("multiply planted {version:?} refused=true function_changes={wrong_function} witness={witness:?}");
        count += 1;
    }
    let mut aig = Aig::new();
    let operands = symbolic(&mut aig, 1);
    let outputs = word_bits(&circuits::multiply(&mut aig, &operands[1], &operands[0]).unwrap());
    accepted(&aig, BvOp::Mul, 1, &operands, &outputs);
    println!("multiply swapped width=1 accepted=true identical unordered A pair");
    println!("multiply D planted={count} expected={count}");
}

#[test]
fn div_signed_overflow_is_correct_above_64_and_host_constants_refused() {
    for width in [65, 100] {
        let mut aig = Aig::new();
        let operands = symbolic(&mut aig, width);
        let native = circuits::div_signed_overflow(&mut aig, &operands[0], &operands[1]).unwrap();
        let minimum = circuits::const_word(1u64.wrapping_shl(width - 1), width).unwrap();
        let minus_one = circuits::const_word(u64::MAX, width).unwrap();
        let is_min = circuits::equal(&mut aig, &operands[0], &minimum).unwrap();
        let is_minus_one = circuits::equal(&mut aig, &operands[1], &minus_one).unwrap();
        let output = aig.and(is_min, is_minus_one);
        let (payload, record) = record_from_edges(&aig, BvOp::DivSOv, width, &operands, &[output]);
        assert!(matches!(
            compare_circuit(&payload, &record),
            Err(CompareError::MissingReferencePair { .. })
                | Err(CompareError::ResultMismatch { .. })
        ));
        let size = usize::try_from(width).unwrap();
        let mut true_min = vec![AigLit::FALSE; size];
        true_min[size - 1] = AigLit::TRUE;
        let true_min = Word::new(true_min).unwrap();
        let true_ones = Word::new(vec![AigLit::TRUE; size]).unwrap();
        let is_min = circuits::equal(&mut aig, &operands[0], &true_min).unwrap();
        let is_minus_one = circuits::equal(&mut aig, &operands[1], &true_ones).unwrap();
        let correct = aig.and(is_min, is_minus_one);
        assert_eq!(native, correct);
        accepted(&aig, BvOp::DivSOv, width, &operands, &[correct]);
        println!("DivSOv width={width} native_ok=true same_literal_as_correct_circuit=true host_constant_circuit_refused=true meaning_recipe_accepted=true");
    }
}

#[test]
fn report_compare_sizes_and_elapsed_times() {
    for (kind, width) in [
        (BvOp::Mul, 32),
        (BvOp::Mul, 64),
        (BvOp::Mul, 100),
        (BvOp::Ashr, 64),
        (BvOp::Ashr, 100),
    ] {
        let mut aig = Aig::new();
        let operands = symbolic(&mut aig, width);
        let outputs = if kind == BvOp::Mul {
            engine_result(&mut aig, kind, &operands)
        } else {
            shift_recipe(
                &mut aig,
                kind,
                &operands[0],
                &operands[1],
                ShiftVersion::Recipe,
            )
        };
        let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
        let size = usize::try_from(width).unwrap();
        let (nodes, ands) = reference_size(kind.into(), size, &[size; 2]);
        let start = Instant::now();
        let accepted = compare_circuit(&payload, &record).unwrap();
        assert!(accepted.matches(&payload, &record));
        println!("compare timing kind={kind:?} width={width} seconds={:.6} reference_nodes={} A_nodes={ands} payload_wires={}",start.elapsed().as_secs_f64(),nodes,payload.payload().wires.len());
    }
}

type Record = BvOpRecord<u32, BitRoot, BvOperation>;

fn test_budget() -> AigBudget {
    AigBudget {
        max_vars: 1_000_000,
        max_clauses: 3_000_000,
        max_work: 16_000_000,
    }
}

fn record_from_edges(
    aig: &Aig,
    kind: BvOp,
    width: u32,
    operands: &[Word],
    outputs: &[AigLit],
) -> (AcceptedBitBlast<u32>, Record) {
    let mut roots = outputs.to_vec();
    roots.extend(operands.iter().flat_map(word_bits));
    let lowered = aig.lower(&roots, &test_budget(), &control()).unwrap();
    let payload = bridge(aig, &lowered);
    let accepted = check_bit_blast(&payload).unwrap();
    let bits: Vec<_> = outputs
        .iter()
        .map(|&edge| wire_ref(edge, &payload).unwrap())
        .collect();
    let result = if kind.word_result() {
        BvResult::Word(bits)
    } else {
        assert_eq!(bits.len(), 1);
        BvResult::Predicate(bits[0])
    };
    let record = BvOpRecord {
        ident: 0,
        op: kind.into(),
        width,
        operands: operands
            .iter()
            .map(|word| {
                word_bits(word)
                    .into_iter()
                    .map(|edge| wire_ref(edge, &payload).unwrap())
                    .collect()
            })
            .collect(),
        result,
    };
    (accepted, record)
}

fn accepted(aig: &Aig, kind: BvOp, width: u32, operands: &[Word], outputs: &[AigLit]) {
    let (payload, record) = record_from_edges(aig, kind, width, operands, outputs);
    let token = compare_circuit(&payload, &record)
        .unwrap_or_else(|error| panic!("{kind:?} width={width}: {error:?}"));
    assert!(token.matches(&payload, &record));
}

fn symbolic(aig: &mut Aig, width: u32) -> Vec<Word> {
    (0..2)
        .map(|_| circuits::input_word(aig, width).unwrap())
        .collect()
}

fn seeded_pair(width: u32, seed: u64) -> Vec<Word> {
    let mut state = seed;
    (0..2)
        .map(|_| {
            Word::new(
                (0..width)
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        if state & 1 == 1 {
                            AigLit::TRUE
                        } else {
                            AigLit::FALSE
                        }
                    })
                    .collect(),
            )
            .unwrap()
        })
        .collect()
}

#[test]
fn multiply_family_accepts_wide_engine_records() {
    let mut count = 0;
    for width in [8, 16, 32, 33, 64, 65, 100] {
        for kind in [BvOp::Mul, BvOp::MulUOv, BvOp::MulSOv, BvOp::DivSOv] {
            if kind == BvOp::DivSOv && width > 64 {
                continue;
            }
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = engine_result(&mut aig, kind, &operands);
            accepted(&aig, kind, width, &operands, &outputs);
            count += 1;
            for seed in [0x5ed1_u64, 0x739b, 0xab12, 0xef45] {
                let mut aig = Aig::new();
                let operands = seeded_pair(width, seed);
                let outputs = engine_result(&mut aig, kind, &operands);
                accepted(&aig, kind, width, &operands, &outputs);
                count += 1;
            }
        }
    }
    assert_eq!(count, 130);
    println!(
        "multiply C wide accepted={count} of={count}; faulty DivSOv at 65,100 counted separately"
    );
}

fn o(aig: &mut Aig, a: AigLit, b: AigLit) -> AigLit {
    aig.and(a.negate(), b.negate()).negate()
}
fn x(aig: &mut Aig, a: AigLit, b: AigLit) -> AigLit {
    let yes = aig.and(a, b.negate());
    let no = aig.and(a.negate(), b);
    o(aig, yes, no)
}
fn q(aig: &mut Aig, c: AigLit, yes: AigLit, no: AigLit) -> AigLit {
    let first = aig.and(c, yes);
    let second = aig.and(c.negate(), no);
    o(aig, first, second)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ShiftVersion {
    Recipe,
    FalseFill,
    Offset,
    ReverseStages,
    SwappedBranches,
    DropBigLast,
    RightBig,
    NoFinal,
    SmallStages,
    ExtraStage,
}

fn shift_recipe(
    aig: &mut Aig,
    kind: BvOp,
    a: &Word,
    b: &Word,
    version: ShiftVersion,
) -> Vec<AigLit> {
    let width = usize::try_from(a.width()).unwrap();
    let fill = if kind == BvOp::Ashr && version != ShiftVersion::FalseFill {
        a.bit(width - 1)
    } else {
        AigLit::FALSE
    };
    let mut stages = 0;
    let mut power = 1;
    while power < width {
        stages += 1;
        power *= 2;
    }
    if version == ShiftVersion::SmallStages {
        stages -= 1;
    }
    if version == ShiftVersion::ExtraStage {
        stages += 1;
    }
    let mut order: Vec<_> = (0..stages).collect();
    if version == ShiftVersion::ReverseStages {
        order.reverse();
    }
    let mut current = word_bits(a);
    for k in order {
        let offset = (1usize << k) + usize::from(version == ShiftVersion::Offset);
        let mut next = Vec::new();
        for i in 0..width {
            let moved = if kind == BvOp::Shl {
                i.checked_sub(offset).map_or(fill, |j| current[j])
            } else {
                i.checked_add(offset)
                    .filter(|&j| j < width)
                    .map_or(fill, |j| current[j])
            };
            next.push(if version == ShiftVersion::SwappedBranches {
                q(aig, b.bit(k), current[i], moved)
            } else {
                q(aig, b.bit(k), moved, current[i])
            });
        }
        current = next;
    }
    let mut high: Vec<_> = (stages..width).map(|i| b.bit(i)).collect();
    if version == ShiftVersion::DropBigLast {
        high.pop();
    }
    assert!(!high.is_empty());
    let big = if version == ShiftVersion::RightBig {
        let mut big = *high.last().unwrap();
        for &bit in high[..high.len() - 1].iter().rev() {
            big = o(aig, bit, big);
        }
        big
    } else {
        let mut big = high[0];
        for &bit in &high[1..] {
            big = o(aig, big, bit);
        }
        big
    };
    if version == ShiftVersion::NoFinal {
        return current;
    }
    current
        .into_iter()
        .map(|bit| q(aig, big, fill, bit))
        .collect()
}

#[test]
fn shifts_accept_test_circuits_over_engine_cells() {
    let mut records = 0;
    let widths = [1, 2, 3, 5, 8, 16, 33, 64, 65, 100];
    for width in widths {
        for kind in [BvOp::Shl, BvOp::Lshr, BvOp::Ashr] {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = shift_recipe(
                &mut aig,
                kind,
                &operands[0],
                &operands[1],
                ShiftVersion::Recipe,
            );
            accepted(&aig, kind, width, &operands, &outputs);
            records += 1;
            for seed in 1..=8 {
                let mut aig = Aig::new();
                let operands = seeded_pair(width, seed * 0x9e3779);
                let outputs = shift_recipe(
                    &mut aig,
                    kind,
                    &operands[0],
                    &operands[1],
                    ShiftVersion::Recipe,
                );
                accepted(&aig, kind, width, &operands, &outputs);
                records += 1;
            }
        }
    }
    assert_eq!(records, 270);
    println!(
        "shifts C widths={} records accepted={records} of={records} widths={widths:?}",
        widths.len()
    );
}

#[test]
fn shift_test_circuits_pass_bounded_enumeration() {
    for width in 1..=4 {
        for kind in [BvOp::Shl, BvOp::Lshr, BvOp::Ashr] {
            let mut aig = Aig::new();
            let operands = symbolic(&mut aig, width);
            let outputs = shift_recipe(
                &mut aig,
                kind,
                &operands[0],
                &operands[1],
                ShiftVersion::Recipe,
            );
            let (payload, record) = record_from_edges(&aig, kind, width, &operands, &outputs);
            assert!(check_bv_op(&payload, &record).is_ok());
            assert!(compare_circuit(&payload, &record).is_ok());
        }
    }
}

#[path = "recompute_division_tests.rs"]
mod division_tests;

#[path = "recompute_shape_tests.rs"]
mod shape;
