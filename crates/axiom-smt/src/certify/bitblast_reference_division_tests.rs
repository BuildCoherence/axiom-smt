use super::*;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

const DIVISION_KINDS: [BvOp; 5] = [BvOp::Udiv, BvOp::Urem, BvOp::Sdiv, BvOp::Srem, BvOp::Smod];

fn division_kind(name: &str) -> Option<BvOp> {
    match name {
        "bvudiv" => Some(BvOp::Udiv),
        "bvurem" => Some(BvOp::Urem),
        "bvsdiv" => Some(BvOp::Sdiv),
        "bvsrem" => Some(BvOp::Srem),
        "bvsmod" => Some(BvOp::Smod),
        _ => None,
    }
}

#[test]
fn division_matches_every_bounded_assignment() {
    let mut cases = 0;
    for width in 1..=4 {
        for kind in DIVISION_KINDS {
            cases += exhaustive(kind.into(), width, &[width; 2]);
        }
    }
    assert_eq!(cases, 1700);
    println!("division A cases={cases} equal={cases}");
}

#[test]
fn division_matches_all_pinned_rows_and_bounded_meanings() {
    let table = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/bv/shift-division-vectors.tsv"
    ));
    assert!(table.lines().any(|line| line == "# rows: 18912"));
    let mut references = BTreeMap::new();
    let mut counts = BTreeMap::new();
    let mut small = 0;
    let mut wide = 0;
    let mut widths = BTreeSet::new();
    for line in table
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#') && !line.starts_with("operator"))
    {
        let fields: Vec<_> = line.split('\t').collect();
        let Some(kind) = division_kind(fields[0]) else {
            continue;
        };
        let width: usize = fields[1].parse().unwrap();
        assert_eq!(fields[4..], ["ok", "ok"]);
        let numbers: Vec<_> = fields[2]
            .split(',')
            .map(|text| rug::Integer::from_str_radix(text, 10).unwrap())
            .collect();
        assert_eq!(numbers.len(), 2);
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
        if width <= 4 {
            let bounded: Vec<_> = numbers
                .iter()
                .map(|value| value.to_u64().unwrap())
                .collect();
            assert_eq!(
                operation_meaning(BvOpKind::Bv(kind), u32::try_from(width).unwrap(), &bounded),
                expected.to_u64().unwrap(),
                "{line}"
            );
            small += 1;
        } else {
            wide += 1;
        }
        *counts.entry(fields[0]).or_insert(0usize) += 1;
        widths.insert(width);
    }
    assert_eq!(small, 1700);
    assert_eq!(wide, 10120);
    assert_eq!(small + wide, 11820);
    assert_eq!(counts.len(), 5);
    for (name, count) in &counts {
        assert_eq!(*count, 2364, "{name}");
    }
    println!("division table rows={} equal={} small={small} wide={wide} per_operator={counts:?} widths={widths:?}", small + wide, small + wide);
}

fn exact_division_meaning(kind: BvOp, width: usize, words: &[Vec<bool>]) -> Vec<bool> {
    let a = exact_integer(&words[0]);
    let b = exact_integer(&words[1]);
    let modulus: rug::Integer = rug::Integer::from(1) << width;
    let mask = rug::Integer::from(&modulus - 1);
    let value = if matches!(kind, BvOp::Udiv | BvOp::Urem) {
        if b == 0 {
            if kind == BvOp::Udiv {
                mask.clone()
            } else {
                a.clone()
            }
        } else if kind == BvOp::Udiv {
            rug::Integer::from(&a / &b)
        } else {
            rug::Integer::from(&a % &b)
        }
    } else {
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
        if sb == 0 {
            if kind == BvOp::Sdiv {
                if sa < 0 {
                    rug::Integer::from(1)
                } else {
                    mask.clone()
                }
            } else {
                sa
            }
        } else {
            let quotient = rug::Integer::from(&sa / &sb);
            let product = rug::Integer::from(&quotient * &sb);
            let remainder = rug::Integer::from(&sa - &product);
            if kind == BvOp::Sdiv {
                quotient
            } else if kind == BvOp::Smod && remainder != 0 && (remainder < 0) != (sb < 0) {
                rug::Integer::from(&remainder + &sb)
            } else {
                remainder
            }
        }
    };
    integer_bits(&(value & mask), width)
}

#[test]
fn division_matches_exact_integer_boundary_pairs() {
    let mut cases = 0;
    let start = Instant::now();
    for width in WIDE_WIDTHS {
        let width_start = Instant::now();
        let boundaries = arithmetic_boundary_words(width);
        assert_eq!(boundaries.len(), 12);
        for kind in DIVISION_KINDS {
            let reference = Reference::build(kind.into(), width, &[width; 2]).unwrap();
            for a in &boundaries {
                for b in &boundaries {
                    let operands = [a.clone(), b.clone()];
                    assert_eq!(
                        evaluate(&reference, &operands),
                        exact_division_meaning(kind, width, &operands),
                        "kind={kind:?} width={width} a={} b={}",
                        exact_integer(a),
                        exact_integer(b)
                    );
                    cases += 1;
                }
            }
        }
        println!(
            "division boundary width={width} cases=720 seconds={:.6}",
            width_start.elapsed().as_secs_f64()
        );
    }
    assert_eq!(cases, 14 * 5 * 144);
    println!("division exact_integer boundary_cases={cases} equal={cases} widths={WIDE_WIDTHS:?} seconds={:.6}", start.elapsed().as_secs_f64());
}

#[test]
fn division_reference_node_counts_equal_the_formulas() {
    for width in [1, 2, 3, 4, 5, 6, 7, 8, 16, 33, 64, 100] {
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        let mut work = crate::certify::bitblast_work::Work::new(&control, 16_000_000).unwrap();
        let mut arena = Arena::new(&mut work).unwrap();
        let mut words = Vec::new();
        for operand in 0..2 {
            words.push(
                (0..width)
                    .map(|bit| arena.push(Node::Operand { operand, bit }).unwrap())
                    .collect::<Vec<_>>(),
            );
        }
        let (mut quotient, remainder) = arena.division_core(&words[0], &words[1]).unwrap();
        quotient.extend(remainder);
        let core = arena.finish(quotient).unwrap();
        let count = |reference: &Reference| {
            reference
                .nodes
                .iter()
                .filter(|node| matches!(node, Node::And(_, _)))
                .count()
        };
        let counts = DIVISION_KINDS
            .map(|kind| count(&Reference::build(kind.into(), width, &[width; 2]).unwrap()));
        let core_count = count(&core);
        assert_eq!(core_count, 14 * width * width + 8 - 16 * width);
        assert_eq!(counts[0], 14 * width * width + 12 - 25 * width);
        assert_eq!(counts[1], core_count);
        if width >= 3 {
            assert_eq!(counts[2], 14 * width * width - 4 * width - 4);
            assert_eq!(counts[3], 14 * width * width + 5 * width - 11);
            assert_eq!(counts[4], 14 * width * width + 19 * width - 18);
        } else {
            assert_eq!(
                counts,
                if width == 1 {
                    [1, 6, 6, 9, 16]
                } else {
                    [18, 32, 42, 53, 74]
                }
            );
        }
        println!("division nodes width={width} core={core_count} per_kind={counts:?}");
    }
    println!("division E formulas_equal=5 of=5 widths=[8,16,33,64,100] all_formulas_hold_from=3 core_and_quotient_from=1");
}
