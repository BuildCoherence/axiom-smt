use std::cmp::Ordering;

use super::{Arena, Node, RefLit, Reference};
use crate::certify::bitblast_ops::{operation_meaning, BvOp, BvOpKind, BvOperation};

const BUILT_WORD_KINDS: [BvOp; 18] = [
    BvOp::Neg,
    BvOp::NegOv,
    BvOp::Add,
    BvOp::Sub,
    BvOp::AddUOv,
    BvOp::AddSOv,
    BvOp::SubUOv,
    BvOp::SubSOv,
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
];
const WIDE_WIDTHS: [usize; 14] = [5, 7, 8, 12, 16, 24, 31, 32, 33, 63, 64, 65, 100, 257];
const SEEDED_WORDS: usize = 32;

fn operation(kind: BvOpKind) -> BvOperation {
    BvOperation {
        kind,
        bit_index: None,
    }
}

fn bit_operation(bit: usize) -> BvOperation {
    BvOperation {
        kind: BvOpKind::Bit,
        bit_index: Some(u32::try_from(bit).expect("test bit index fits u32")),
    }
}

fn evaluate(reference: &Reference, operands: &[Vec<bool>]) -> Vec<bool> {
    let mut values = Vec::with_capacity(reference.nodes.len());
    for node in &reference.nodes {
        let value = match *node {
            Node::Operand { operand, bit } => operands[operand][bit],
            Node::Constant(value) => value,
            Node::And(left, right) => literal(&values, left) && literal(&values, right),
        };
        values.push(value);
    }
    reference
        .results
        .iter()
        .map(|&result| literal(&values, result))
        .collect()
}

fn literal(values: &[bool], lit: RefLit) -> bool {
    values[lit.node] ^ lit.negated
}

fn small_word(value: u64, width: usize) -> Vec<bool> {
    (0..width).map(|bit| (value >> bit) & 1 != 0).collect()
}

fn exhaustive(operation: BvOperation, width: usize, lengths: &[usize]) -> usize {
    let reference = Reference::build(operation, width, lengths).expect("supported kind");
    let total_bits: usize = lengths.iter().sum();
    let count = 1u64
        .checked_shl(u32::try_from(total_bits).expect("small assignment fits u32"))
        .expect("small assignment count fits u64");
    for assignment in 0..count {
        let mut offset = 0;
        let mut numbers = Vec::new();
        let operands: Vec<Vec<bool>> = lengths
            .iter()
            .map(|&length| {
                let value = (assignment >> offset) & ((1u64 << length) - 1);
                offset += length;
                numbers.push(value);
                small_word(value, length)
            })
            .collect();
        let expected = match operation.kind {
            BvOpKind::Bit => (numbers[0] >> operation.bit_index.expect("test index supplied")) & 1,
            BvOpKind::Ite => numbers[if numbers[0] == 0 { 2 } else { 1 }],
            kind => operation_meaning(
                kind,
                u32::try_from(width).expect("small width fits u32"),
                &numbers,
            ),
        };
        assert_eq!(
            evaluate(&reference, &operands),
            small_word(expected, reference.results.len()),
            "kind={operation:?}, width={width}, operands={numbers:?}"
        );
    }
    usize::try_from(count).expect("small case count fits usize")
}

#[test]
fn reference_matches_bounded_meaning_for_every_small_assignment() {
    let mut cases = 0;
    for width in 1..=4 {
        for kind in BUILT_WORD_KINDS {
            let arity = if matches!(kind, BvOp::Neg | BvOp::NegOv) {
                1
            } else {
                2
            };
            cases += exhaustive(kind.into(), width, &vec![width; arity]);
        }
        cases += exhaustive(BvOp::Distinct.into(), width, &[width; 3]);
        cases += exhaustive(operation(BvOpKind::Ite), width, &[1, width, width]);
        for bit in 0..width {
            cases += exhaustive(bit_operation(bit), width, &[width]);
        }
    }
    cases += exhaustive(operation(BvOpKind::Not), 1, &[1]);
    for kind in [BvOpKind::Xor, BvOpKind::Implies] {
        cases += exhaustive(operation(kind), 1, &[1; 2]);
    }
    for arity in 2..=4 {
        for kind in [BvOpKind::And, BvOpKind::Or] {
            cases += exhaustive(operation(kind), 1, &vec![1; arity]);
        }
    }
    assert_eq!(cases, 11_024);
    println!("small reference cases: {cases}, equal: {cases}");
}

// The oracle uses bit counts and highest differing positions, not reference cells.
fn schoolbook_sum(a: &[bool], b: &[bool], initial_carry: bool) -> (Vec<bool>, bool) {
    let mut carry = initial_carry;
    let mut result = Vec::with_capacity(a.len());
    for (left, right) in a.iter().zip(b) {
        let count = u8::from(*left) + u8::from(*right) + u8::from(carry);
        result.push(count % 2 == 1);
        carry = count >= 2;
    }
    (result, carry)
}

fn modular_difference(a: &[bool], b: &[bool]) -> Vec<bool> {
    let complemented: Vec<bool> = b.iter().map(|bit| !bit).collect();
    schoolbook_sum(a, &complemented, true).0
}

fn unsigned_order(a: &[bool], b: &[bool]) -> Ordering {
    for (left, right) in a.iter().rev().zip(b.iter().rev()) {
        if left != right {
            return left.cmp(right);
        }
    }
    Ordering::Equal
}

fn signed_order(a: &[bool], b: &[bool]) -> Ordering {
    let sa = a[a.len() - 1];
    let sb = b[b.len() - 1];
    if sa != sb {
        return sb.cmp(&sa);
    }
    unsigned_order(a, b)
}

fn sequence_meaning(operation: BvOperation, width: usize, operands: &[Vec<bool>]) -> Vec<bool> {
    let a = &operands[0];
    let predicate = match operation.kind {
        BvOpKind::Bv(kind) => match kind {
            BvOp::Neg => return modular_difference(&vec![false; width], a),
            BvOp::Add => return schoolbook_sum(a, &operands[1], false).0,
            BvOp::Sub => return modular_difference(a, &operands[1]),
            BvOp::NegOv => a[width - 1] && a[..width - 1].iter().all(|bit| !bit),
            BvOp::Distinct => operands
                .iter()
                .enumerate()
                .all(|(i, word)| operands[i + 1..].iter().all(|other| word != other)),
            BvOp::Equal => *a == operands[1],
            BvOp::Ult | BvOp::SubUOv => unsigned_order(a, &operands[1]).is_lt(),
            BvOp::Ule => !unsigned_order(a, &operands[1]).is_gt(),
            BvOp::Ugt => unsigned_order(a, &operands[1]).is_gt(),
            BvOp::Uge => !unsigned_order(a, &operands[1]).is_lt(),
            BvOp::Slt => signed_order(a, &operands[1]).is_lt(),
            BvOp::Sle => !signed_order(a, &operands[1]).is_gt(),
            BvOp::Sgt => signed_order(a, &operands[1]).is_gt(),
            BvOp::Sge => !signed_order(a, &operands[1]).is_lt(),
            BvOp::AddUOv => schoolbook_sum(a, &operands[1], false).1,
            BvOp::AddSOv => {
                let b = &operands[1];
                let sum = schoolbook_sum(a, b, false).0;
                a[width - 1] == b[width - 1] && a[width - 1] != sum[width - 1]
            }
            BvOp::SubSOv => {
                let b = &operands[1];
                let difference = modular_difference(a, b);
                a[width - 1] != b[width - 1] && a[width - 1] != difference[width - 1]
            }
            _ => panic!("test oracle supports only built kinds"),
        },
        BvOpKind::Not => !a[0],
        BvOpKind::And => operands.iter().all(|word| word[0]),
        BvOpKind::Or => operands.iter().any(|word| word[0]),
        BvOpKind::Xor => a[0] != operands[1][0],
        BvOpKind::Implies => !a[0] || operands[1][0],
        BvOpKind::Ite => return operands[if a[0] { 1 } else { 2 }].clone(),
        BvOpKind::Bit => {
            a[usize::try_from(operation.bit_index.expect("test index supplied"))
                .expect("test index fits usize")]
        }
    };
    vec![predicate]
}

fn boundary_words(width: usize) -> Vec<Vec<bool>> {
    let mut words = Vec::new();
    let mut insert = |word| {
        if !words.contains(&word) {
            words.push(word);
        }
    };
    insert(vec![false; width]);
    let mut one = vec![false; width];
    one[0] = true;
    insert(one);
    insert(vec![true; width]);
    let mut minimum = vec![false; width];
    minimum[width - 1] = true;
    insert(minimum.clone());
    let mut predecessor = vec![true; width];
    predecessor[width - 1] = false;
    insert(predecessor);
    minimum[0] = true;
    insert(minimum);
    for bit in 0..width {
        let mut single = vec![false; width];
        single[bit] = true;
        insert(single);
        let mut previous = vec![false; width];
        previous[..bit].fill(true);
        insert(previous);
    }
    words
}

fn seeded_words(width: usize) -> Vec<Vec<bool>> {
    let mut state = 0x7a4c_95e2_013f_b68du64;
    (0..SEEDED_WORDS)
        .map(|_| {
            (0..width)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state & 1 != 0
                })
                .collect()
        })
        .collect()
}

fn sample_pairs(boundaries: &[Vec<bool>], seeded: &[Vec<bool>]) -> Vec<Vec<Vec<bool>>> {
    let mut pairs = Vec::new();
    for (index, a) in boundaries.iter().enumerate() {
        for b in &boundaries[..6] {
            pairs.push(vec![a.clone(), b.clone()]);
        }
        pairs.push(vec![
            a.clone(),
            boundaries[(index + 1) % boundaries.len()].clone(),
        ]);
    }
    for (index, a) in seeded.iter().enumerate() {
        pairs.push(vec![a.clone(), seeded[(index + 1) % seeded.len()].clone()]);
    }
    pairs
}

fn compare_sample(reference: &Reference, op: BvOperation, width: usize, operands: &[Vec<bool>]) {
    assert_eq!(
        evaluate(reference, operands),
        sequence_meaning(op, width, operands),
        "kind={op:?}, width={width}, operands={operands:?}"
    );
}

#[test]
fn reference_matches_sequence_definitions_on_boundary_and_seeded_wide_operands() {
    let mut cases = 0;
    for width in WIDE_WIDTHS {
        let boundaries = boundary_words(width);
        let seeded = seeded_words(width);
        let pairs = sample_pairs(&boundaries, &seeded);
        for kind in BUILT_WORD_KINDS {
            let op = kind.into();
            if matches!(kind, BvOp::Neg | BvOp::NegOv) {
                let reference = Reference::build(op, width, &[width]).unwrap();
                for a in boundaries.iter().chain(&seeded) {
                    compare_sample(&reference, op, width, std::slice::from_ref(a));
                    cases += 1;
                }
            } else {
                let reference = Reference::build(op, width, &[width; 2]).unwrap();
                for operands in &pairs {
                    compare_sample(&reference, op, width, operands);
                    cases += 1;
                }
            }
        }
        let distinct = Reference::build(BvOp::Distinct.into(), width, &[width; 3]).unwrap();
        for (index, pair) in pairs.iter().enumerate() {
            let mut operands = pair.clone();
            operands.push(seeded[index % seeded.len()].clone());
            compare_sample(&distinct, BvOp::Distinct.into(), width, &operands);
            cases += 1;
        }
        let ite_op = operation(BvOpKind::Ite);
        let ite = Reference::build(ite_op, width, &[1, width, width]).unwrap();
        for pair in &pairs {
            for condition in [false, true] {
                let operands = [vec![condition], pair[0].clone(), pair[1].clone()];
                compare_sample(&ite, ite_op, width, &operands);
                cases += 1;
            }
        }
        for bit in 0..width {
            let op = bit_operation(bit);
            let reference = Reference::build(op, width, &[width]).unwrap();
            for a in boundaries.iter().chain(&seeded) {
                compare_sample(&reference, op, width, std::slice::from_ref(a));
                cases += 1;
            }
        }
    }
    println!("wide reference sampling cases: {cases}, equal: {cases}, widths: {WIDE_WIDTHS:?}");
}

#[test]
fn reference_nodes_are_topological_and_all_reachable_from_results() {
    for width in [1, 4, 257] {
        for kind in BUILT_WORD_KINDS {
            let arity = if matches!(kind, BvOp::Neg | BvOp::NegOv) {
                1
            } else {
                2
            };
            let reference = Reference::build(kind.into(), width, &vec![width; arity]).unwrap();
            let mut seen = vec![false; reference.nodes.len()];
            let mut work: Vec<usize> = reference.results.iter().map(|lit| lit.node).collect();
            while let Some(index) = work.pop() {
                if seen[index] {
                    continue;
                }
                seen[index] = true;
                if let Node::And(left, right) = reference.nodes[index] {
                    assert!(left.node < index && right.node < index);
                    work.extend([left.node, right.node]);
                }
            }
            assert!(seen.iter().all(|reached| *reached));
        }
    }
}

#[test]
fn local_folding_uses_boolean_identities_and_unordered_pairs() {
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut work = crate::certify::bitblast_work::Work::new(&control, 16_000_000).unwrap();
    let mut arena = Arena::new(&mut work).unwrap();
    let a = arena.push(Node::Operand { operand: 0, bit: 0 }).unwrap();
    let b = arena.push(Node::Operand { operand: 1, bit: 0 }).unwrap();
    assert_eq!(arena.and(a, arena.falsity()).unwrap(), arena.falsity());
    assert_eq!(arena.and(a, arena.truth()).unwrap(), a);
    assert_eq!(arena.and(a, a).unwrap(), a);
    assert_eq!(arena.and(a, a.negate()).unwrap(), arena.falsity());
    let pair = arena.and(a, b.negate()).unwrap();
    assert_eq!(arena.and(b.negate(), a).unwrap(), pair);
    let reference = arena.finish(vec![pair]).unwrap();
    for left in [false, true] {
        for right in [false, true] {
            assert_eq!(
                evaluate(&reference, &[vec![left], vec![right]]),
                vec![left && !right]
            );
        }
    }
}

const PRODUCT_KINDS: [BvOp; 4] = [BvOp::Mul, BvOp::MulUOv, BvOp::MulSOv, BvOp::DivSOv];

fn exact_integer(bits: &[bool]) -> rug::Integer {
    let mut value = rug::Integer::from(0);
    for &bit in bits.iter().rev() {
        value <<= 1;
        value += u8::from(bit);
    }
    value
}

fn integer_bits(value: &rug::Integer, width: usize) -> Vec<bool> {
    (0..width)
        .map(|bit| value.get_bit(u32::try_from(bit).unwrap()))
        .collect()
}

fn exact_product_meaning(kind: BvOp, width: usize, words: &[Vec<bool>]) -> Vec<bool> {
    let a = exact_integer(&words[0]);
    let b = exact_integer(&words[1]);
    let modulus = rug::Integer::from(1) << width;
    let minimum: rug::Integer = rug::Integer::from(1) << (width - 1);
    let mask = rug::Integer::from(&modulus - 1);
    let unsigned = rug::Integer::from(&a * &b);
    let sa = if words[0][width - 1] {
        rug::Integer::from(&a - &modulus)
    } else {
        a.clone()
    };
    let sb = if words[1][width - 1] {
        rug::Integer::from(&b - &modulus)
    } else {
        b.clone()
    };
    let signed = rug::Integer::from(&sa * &sb);
    match kind {
        BvOp::Mul => integer_bits(&(unsigned & &mask), width),
        BvOp::MulUOv => vec![unsigned > mask],
        BvOp::MulSOv => vec![signed < -minimum.clone() || signed >= minimum],
        BvOp::DivSOv => vec![a == minimum && b == mask],
        _ => panic!("product oracle kind"),
    }
}

fn arithmetic_boundary_words(width: usize) -> Vec<Vec<bool>> {
    let modulus: rug::Integer = rug::Integer::from(1) << width;
    let minimum: rug::Integer = rug::Integer::from(1) << (width - 1);
    let w = rug::Integer::from(width);
    [
        rug::Integer::from(0),
        rug::Integer::from(1),
        rug::Integer::from(2),
        rug::Integer::from(3),
        rug::Integer::from(&w - 1),
        w.clone(),
        rug::Integer::from(&w + 1),
        rug::Integer::from(&minimum - 1),
        minimum.clone(),
        rug::Integer::from(&minimum + 1),
        rug::Integer::from(&modulus - 2),
        rug::Integer::from(&modulus - 1),
    ]
    .iter()
    .map(|value| integer_bits(value, width))
    .collect()
}

#[test]
fn multiply_family_matches_every_bounded_assignment() {
    let mut cases = 0;
    for width in 1..=4 {
        for kind in PRODUCT_KINDS {
            cases += exhaustive(kind.into(), width, &[width; 2]);
        }
    }
    assert_eq!(cases, 1360);
    println!("multiply A cases={cases} equal={cases}");
}

#[test]
fn modular_reference_omits_high_columns_and_preserves_low_product_bits() {
    use crate::certify::bitblast_work::Work;
    use crate::check_control::CheckControl;
    use crate::query::CheckLimits;

    for width in [1, 4, 8, 33, 65] {
        let control = CheckControl::new(&CheckLimits::default());
        let mut work = Work::new(&control, 16_000_000).unwrap();
        let mut arena = Arena::new(&mut work).unwrap();
        let words: Vec<Vec<_>> = (0..2)
            .map(|operand| {
                (0..width)
                    .map(|bit| arena.push(Node::Operand { operand, bit }).unwrap())
                    .collect()
            })
            .collect();
        let low = arena.multiply_columns(&words[0], &words[1], width).unwrap();
        let low_nodes = arena.nodes.len();
        let full = arena.full_multiply(&words[0], &words[1]).unwrap();
        assert_eq!(low, full[..width]);
        assert!(low_nodes <= arena.nodes.len());
        if width > 1 {
            assert!(low_nodes < arena.nodes.len());
        }
        println!(
            "width={width} modular_nodes={low_nodes} full_nodes={}",
            arena.nodes.len()
        );
    }
}

#[test]
fn multiply_family_matches_exact_integers_at_real_widths() {
    let start = std::time::Instant::now();
    let mut cases = 0;
    for width in WIDE_WIDTHS {
        let boundaries = arithmetic_boundary_words(width);
        let seeded = seeded_words(width);
        for kind in PRODUCT_KINDS {
            let reference = Reference::build(kind.into(), width, &[width; 2]).unwrap();
            for a in &boundaries {
                for b in &boundaries {
                    let operands = [a.clone(), b.clone()];
                    assert_eq!(
                        evaluate(&reference, &operands),
                        exact_product_meaning(kind, width, &operands),
                        "kind={kind:?} width={width} a={} b={}",
                        exact_integer(a),
                        exact_integer(b)
                    );
                    cases += 1;
                }
            }
            for (i, a) in seeded.iter().enumerate() {
                let operands = [a.clone(), seeded[(i + 1) % seeded.len()].clone()];
                assert_eq!(
                    evaluate(&reference, &operands),
                    exact_product_meaning(kind, width, &operands),
                    "kind={kind:?} width={width} seeded={i}"
                );
                cases += 1;
            }
        }
        println!(
            "multiply B width={width} cumulative={cases} elapsed={:.6}",
            start.elapsed().as_secs_f64()
        );
    }
    assert_eq!(cases, 14 * 4 * (144 + SEEDED_WORDS));
    println!("multiply B cases={cases} equal={cases} widths={WIDE_WIDTHS:?}");
}

fn shift_kind(name: &str) -> Option<BvOp> {
    match name {
        "bvshl" => Some(BvOp::Shl),
        "bvlshr" => Some(BvOp::Lshr),
        "bvashr" => Some(BvOp::Ashr),
        _ => None,
    }
}

fn shift_table_cases(small: bool) -> usize {
    let table = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/bv/shift-division-vectors.tsv"
    ));
    assert!(table.lines().any(|line| line == "# rows: 18912"));
    let mut references = std::collections::BTreeMap::new();
    let mut cases = 0;
    let mut widths = std::collections::BTreeSet::new();
    for line in table
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("operator"))
    {
        let fields: Vec<_> = line.split('\t').collect();
        let Some(kind) = shift_kind(fields[0]) else {
            continue;
        };
        let width: usize = fields[1].parse().unwrap();
        if (width <= 4) != small {
            continue;
        }
        assert_eq!(fields[4..], ["ok", "ok"]);
        let numbers: Vec<_> = fields[2]
            .split(',')
            .map(|text| rug::Integer::from_str_radix(text, 10).unwrap())
            .collect();
        let expected = rug::Integer::from_str_radix(fields[3], 10).unwrap();
        let operands: Vec<_> = numbers
            .iter()
            .map(|value| integer_bits(value, width))
            .collect();
        let reference = references
            .entry((fields[0], width))
            .or_insert_with(|| Reference::build(kind.into(), width, &[width; 2]).unwrap());
        assert_eq!(
            evaluate(reference, &operands),
            integer_bits(&expected, width),
            "{line}"
        );
        if small {
            let bounded: Vec<_> = numbers
                .iter()
                .map(|value| value.to_u64().unwrap())
                .collect();
            assert_eq!(
                operation_meaning(BvOpKind::Bv(kind), u32::try_from(width).unwrap(), &bounded),
                expected.to_u64().unwrap()
            );
        }
        cases += 1;
        widths.insert(width);
    }
    println!(
        "shifts {} rows={cases} equal={cases} widths={widths:?} total-header=18912",
        if small { "A" } else { "B" }
    );
    assert_eq!(widths.len(), if small { 4 } else { 11 });
    cases
}

#[test]
fn shifts_match_all_exhaustive_table_rows_and_bounded_meaning() {
    assert_eq!(shift_table_cases(true), 1020);
}

#[test]
fn shifts_match_all_real_width_table_rows_as_arbitrary_decimal_bits() {
    assert_eq!(shift_table_cases(false), 6072);
}

#[path = "bitblast_reference_division_tests.rs"]
mod division_tests;

#[path = "bitblast_reference_shape_tests.rs"]
mod shape;
