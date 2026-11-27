use super::{evaluate, exact_integer, integer_bits, small_word, Reference};
use crate::certify::bitblast_ops::{
    parameterized_meaning, BvOp, BvOpKind, BvParameter, BvParameterizedOperation, SHAPE_WORD_KINDS,
};
use std::collections::BTreeMap;
use std::path::Path;

fn operation(kind: BvOp, parameter: BvParameter) -> BvParameterizedOperation {
    BvParameterizedOperation {
        kind: BvOpKind::Bv(kind),
        parameter,
    }
}

fn configurations(kind: BvOp, width: u32) -> Vec<(BvParameter, Vec<usize>)> {
    let w = usize::try_from(width).unwrap();
    match kind {
        BvOp::Concat => (1..=4 - width)
            .map(|second| (BvParameter::None, vec![w, usize::try_from(second).unwrap()]))
            .collect(),
        BvOp::Extract => (0..width)
            .flat_map(|high| {
                (0..=high).map(move |low| (BvParameter::Extract { high, low }, vec![w]))
            })
            .collect(),
        BvOp::Repeat => (1..=4 / width)
            .map(|n| (BvParameter::Count(n), vec![w]))
            .collect(),
        BvOp::ZeroExtend | BvOp::SignExtend => (0..=4 - width)
            .map(|n| (BvParameter::Count(n), vec![w]))
            .collect(),
        BvOp::RotateLeft | BvOp::RotateRight => {
            let mut counts: Vec<_> = (0..width).collect();
            let mut boundaries = vec![0, 1, width - 1, width, width + 1, u32::MAX];
            boundaries.sort_unstable();
            boundaries.dedup();
            counts.extend(boundaries);
            counts
                .into_iter()
                .map(|n| (BvParameter::Count(n), vec![w]))
                .collect()
        }
        BvOp::Not => vec![(BvParameter::None, vec![w])],
        _ => vec![(BvParameter::None, vec![w, w])],
    }
}

#[test]
fn shape_references_match_every_bounded_assignment_and_admitted_parameter_class() {
    let expected = [
        30, 340, 340, 340, 340, 340, 340, 340, 68, 222, 40, 52, 52, 270, 270,
    ];
    let mut total = 0;
    for ((kind, name), expected) in SHAPE_WORD_KINDS.into_iter().zip(expected) {
        let mut cases = 0;
        for width in 1..=4 {
            for (parameter, lengths) in configurations(kind, width) {
                let op = operation(kind, parameter);
                let reference =
                    Reference::build_parameterized(op, usize::try_from(width).unwrap(), &lengths)
                        .unwrap();
                let bits: usize = lengths.iter().sum();
                for assignment in 0..1u64 << bits {
                    let mut offset = 0;
                    let numbers: Vec<_> = lengths
                        .iter()
                        .map(|&length| {
                            let value = (assignment >> offset) & ((1u64 << length) - 1);
                            offset += length;
                            value
                        })
                        .collect();
                    let operands: Vec<_> = numbers
                        .iter()
                        .zip(&lengths)
                        .map(|(&value, &length)| small_word(value, length))
                        .collect();
                    let expected = parameterized_meaning(op, width, &lengths, &numbers);
                    assert_eq!(
                        evaluate(&reference, &operands),
                        small_word(expected, reference.results.len()),
                        "{name} width={width} parameter={parameter:?} operands={numbers:?}"
                    );
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, expected, "{name}");
        total += cases;
        println!("shape A operator={name} equal={cases} expected={expected}");
    }
    assert_eq!(total, 3384);
    println!("shape A total={total} equal={total} kinds=15");
}

fn named_kind(name: &str) -> Option<BvOp> {
    let name = match name {
        "zext" => "zero_extend",
        "sext" => "sign_extend",
        "rotl" => "rotate_left",
        "rotr" => "rotate_right",
        other => other,
    };
    SHAPE_WORD_KINDS
        .iter()
        .find_map(|&(kind, candidate)| (candidate == name).then_some(kind))
}

fn parameter(kind: BvOp, text: &str) -> BvParameter {
    if kind == BvOp::Extract {
        let fields: Vec<_> = text.split(',').map(|n| n.parse::<u64>().unwrap()).collect();
        BvParameter::extract(fields[0], fields[1]).unwrap()
    } else if matches!(
        kind,
        BvOp::Repeat | BvOp::ZeroExtend | BvOp::SignExtend | BvOp::RotateLeft | BvOp::RotateRight
    ) {
        BvParameter::count(text.parse().unwrap()).unwrap()
    } else {
        BvParameter::None
    }
}

fn table_rows(file: &str, shape: bool, expected: [usize; 15], expected_total: usize) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/bv")
        .join(file);
    let contents = std::fs::read_to_string(path).unwrap();
    let mut counts = BTreeMap::new();
    let mut cache: BTreeMap<(String, u32, Vec<usize>), Reference> = BTreeMap::new();
    let mut all_rows = 0;
    for line in contents
        .lines()
        .filter(|line| !line.starts_with('#') && !line.starts_with("operator"))
    {
        let columns: Vec<_> = line.split('\t').collect();
        all_rows += 1;
        let (name, indexed) = columns[0]
            .split_once('[')
            .map_or((columns[0], ""), |(name, rest)| {
                (name, rest.trim_end_matches(']'))
            });
        let Some(kind) = named_kind(name) else {
            continue;
        };
        let widths: Vec<u32> = columns[1].split(',').map(|n| n.parse().unwrap()).collect();
        let width = widths[0];
        let text = if shape { columns[2] } else { indexed };
        let mut lengths = vec![usize::try_from(width).unwrap()];
        if kind == BvOp::Concat {
            let second = if shape {
                columns[2].parse::<u32>().unwrap()
            } else {
                widths[1]
            };
            lengths.push(usize::try_from(second).unwrap());
        } else if !matches!(
            kind,
            BvOp::Not
                | BvOp::Extract
                | BvOp::Repeat
                | BvOp::ZeroExtend
                | BvOp::SignExtend
                | BvOp::RotateLeft
                | BvOp::RotateRight
        ) {
            lengths.push(lengths[0]);
        }
        let parameter = parameter(kind, text);
        let operands_column = if shape { 3 } else { 2 };
        let values: Vec<_> = columns[operands_column]
            .split(',')
            .map(|value| rug::Integer::from_str_radix(value, 10).unwrap())
            .collect();
        assert_eq!(values.len(), lengths.len());
        let operands: Vec<_> = values
            .iter()
            .zip(&lengths)
            .map(|(value, &length)| integer_bits(value, length))
            .collect();
        let key = (format!("{kind:?}:{parameter:?}"), width, lengths.clone());
        let reference = cache.entry(key).or_insert_with(|| {
            Reference::build_parameterized(
                operation(kind, parameter),
                usize::try_from(width).unwrap(),
                &lengths,
            )
            .unwrap()
        });
        let actual = exact_integer(&evaluate(reference, &operands));
        let expected = rug::Integer::from_str_radix(columns[operands_column + 1], 10).unwrap();
        assert_eq!(actual, expected, "{file}: {line}");
        assert_eq!(columns[operands_column + 2], "ok");
        assert_eq!(columns[operands_column + 3], "ok");
        *counts.entry(name.to_owned()).or_insert(0usize) += 1;
    }
    let mut total = 0;
    for ((_, canonical), expected) in SHAPE_WORD_KINDS.into_iter().zip(expected) {
        let name = if shape {
            match canonical {
                "zero_extend" => "zext",
                "sign_extend" => "sext",
                "rotate_left" => "rotl",
                "rotate_right" => "rotr",
                other => other,
            }
        } else {
            canonical
        };
        let count = counts[name];
        assert_eq!(count, expected, "{file}: {name}");
        total += count;
        println!("shape B file={file} operator={canonical} equal={count} expected={expected}");
    }
    assert_eq!(total, expected_total);
    let header = contents
        .lines()
        .find_map(|line| line.strip_prefix("# rows: "))
        .unwrap()
        .parse::<usize>()
        .unwrap();
    assert_eq!(all_rows, header);
    println!("shape B file={file} equal={total} expected={expected_total} all_rows={all_rows}");
}

#[test]
fn shape_references_match_every_shape_table_row() {
    table_rows(
        "shape-vectors.tsv",
        true,
        [
            38, 348, 348, 348, 348, 348, 348, 348, 924, 262, 154, 198, 198, 214, 214,
        ],
        4638,
    );
}

#[test]
fn shape_references_match_every_wide_shape_and_bitwise_table_row() {
    table_rows(
        "wide-reference-vectors.tsv",
        false,
        [
            168, 560, 560, 560, 560, 560, 560, 560, 127, 468, 88, 336, 336, 504, 504,
        ],
        6451,
    );
}

#[test]
fn comp_reuses_the_equal_reference_graph() {
    for width in [1, 2, 3, 4, 33, 100, 1024] {
        let equal = Reference::build(BvOp::Equal.into(), width, &[width, width]).unwrap();
        let comp =
            Reference::build_parameterized(BvOp::Comp.into(), width, &[width, width]).unwrap();
        assert_eq!(equal, comp);
    }
    println!("shape equality_recipe identical=7 expected=7");
}

#[test]
fn projected_edges_reserve_the_budget_before_building_and_charge_every_edge() {
    use crate::certify::bitblast_work::{Work, WorkError};
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut checked = 0;
    for kind in [
        BvOp::Not,
        BvOp::Concat,
        BvOp::Extract,
        BvOp::Repeat,
        BvOp::ZeroExtend,
        BvOp::SignExtend,
        BvOp::RotateLeft,
        BvOp::RotateRight,
    ] {
        let width = 5;
        let parameter = match kind {
            BvOp::Extract => BvParameter::Extract { high: 4, low: 1 },
            BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => BvParameter::Count(2),
            _ => BvParameter::None,
        };
        let op = operation(kind, parameter);
        let result_width = usize::try_from(op.result_width(5, 3).unwrap()).unwrap();
        for limit in [result_width - 1, result_width] {
            let mut work = Work::new(&control, limit).unwrap();
            let mut arena = super::Arena::new(&mut work).unwrap();
            let mut words = Vec::new();
            for (operand, length) in [5, 3].into_iter().enumerate() {
                let mut word = Vec::new();
                for bit in 0..length {
                    word.push(super::RefLit {
                        node: arena.nodes.len(),
                        negated: false,
                    });
                    arena.nodes.push(super::Node::Operand { operand, bit });
                }
                words.push(word);
            }
            let result = arena.shape_operation(op, width, &words);
            assert!(arena.pairs.is_empty());
            if limit < result_width {
                assert_eq!(result, Err(WorkError::BudgetExceeded { limit }));
                assert_eq!(arena.work.spent(), 0);
            } else {
                assert_eq!(result.unwrap().len(), result_width);
                assert_eq!(arena.work.spent(), result_width);
            }
            checked += 1;
        }
    }
    let mut work = Work::new(&control, 1).unwrap();
    let mut arena = super::Arena::new(&mut work).unwrap();
    let false_edge = arena.falsity();
    assert_eq!(arena.and(false_edge, false_edge).unwrap(), false_edge);
    assert_eq!(arena.work.spent(), 1);
    assert_eq!(
        arena.and(false_edge, false_edge),
        Err(WorkError::BudgetExceeded { limit: 1 })
    );
    assert!(arena.pairs.is_empty());
    assert_eq!(checked, 16);
    println!(
        "shape projected_budget checked={checked} expected=16 folded_gate_attempt_charged=true"
    );
}

#[test]
fn projected_result_walk_reserves_its_stack_before_allocation() {
    use crate::certify::bitblast_work::{Work, WorkError};
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    let mut work = Work::new(&control, 999).unwrap();
    let arena = super::Arena::new(&mut work).unwrap();
    let results = vec![arena.falsity(); 1000];
    assert_eq!(
        arena.finish(results),
        Err(WorkError::BudgetExceeded { limit: 999 })
    );
    assert_eq!(work.spent(), 0);
}
