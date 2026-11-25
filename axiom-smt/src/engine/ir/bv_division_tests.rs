//! The five division kinds: two words of one width, the result that width, and
//! a typed refusal for every malformed use. The division rows of the standard
//! fixture table intern at the row's width under the node's sort rule.

use std::collections::BTreeMap;

use super::tests::fixture;
use super::*;
use crate::engine::ir::{BvError as Error, IrError};
use crate::term::Operator;

const WIDTHS: [u32; 10] = [1, 2, 4, 31, 32, 33, 63, 64, 65, 257];

const DIVISION_OPERATORS: [&str; 5] = ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"];

const DIVISION_KINDS: [BvKind; 5] = [
    BvKind::Udiv,
    BvKind::Urem,
    BvKind::Sdiv,
    BvKind::Srem,
    BvKind::Smod,
];

const ALL_OPERATORS: [&str; 8] = [
    "bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod",
];

#[test]
fn division_kinds_keep_the_word_width_and_their_kinds() {
    for &width in &WIDTHS {
        let (_context, mut arena, sort, x, y) = fixture(width);
        let nodes = [
            arena.intern_bv_udiv(x, y).unwrap(),
            arena.intern_bv_urem(x, y).unwrap(),
            arena.intern_bv_sdiv(x, y).unwrap(),
            arena.intern_bv_srem(x, y).unwrap(),
            arena.intern_bv_smod(x, y).unwrap(),
        ];
        for (node, kind) in nodes.iter().zip(DIVISION_KINDS.iter()) {
            assert_eq!(arena.bv_width(*node), Ok(NonZeroU32::new(width).unwrap()));
            assert_eq!(arena.view(*node).unwrap().sort, sort);
            assert_eq!(arena.view(*node).unwrap().kind, IrKind::BitVector(*kind));
        }
    }
}

#[test]
fn malformed_division_uses_are_refused() {
    let (mut context, mut arena, sort, x, y) = fixture(2);
    let other_sort = arena.intern_bv_sort(&mut context, 3).unwrap();
    let other = context.declare("other", &[], other_sort).unwrap();
    let other = arena.intern_bv_variable(&context, other).unwrap();
    let boolean = context.bool_sort();
    let bool_node = arena
        .intern_ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    for &kind in &DIVISION_KINDS {
        let mismatch = match kind {
            BvKind::Udiv => arena.intern_bv_udiv(x, other),
            BvKind::Urem => arena.intern_bv_urem(x, other),
            BvKind::Sdiv => arena.intern_bv_sdiv(x, other),
            BvKind::Srem => arena.intern_bv_srem(x, other),
            BvKind::Smod => arena.intern_bv_smod(x, other),
            _ => unreachable!("the division kinds"),
        };
        assert_eq!(
            mismatch,
            Err(Error::WidthMismatch {
                expected: 2,
                actual: 3
            })
        );
        for boolean_first in [true, false] {
            let refused = match kind {
                BvKind::Udiv => {
                    if boolean_first {
                        arena.intern_bv_udiv(bool_node, x)
                    } else {
                        arena.intern_bv_udiv(x, bool_node)
                    }
                }
                BvKind::Urem => {
                    if boolean_first {
                        arena.intern_bv_urem(bool_node, x)
                    } else {
                        arena.intern_bv_urem(x, bool_node)
                    }
                }
                BvKind::Sdiv => {
                    if boolean_first {
                        arena.intern_bv_sdiv(bool_node, x)
                    } else {
                        arena.intern_bv_sdiv(x, bool_node)
                    }
                }
                BvKind::Srem => {
                    if boolean_first {
                        arena.intern_bv_srem(bool_node, x)
                    } else {
                        arena.intern_bv_srem(x, bool_node)
                    }
                }
                BvKind::Smod => {
                    if boolean_first {
                        arena.intern_bv_smod(bool_node, x)
                    } else {
                        arena.intern_bv_smod(x, bool_node)
                    }
                }
                _ => unreachable!("the division kinds"),
            };
            assert_eq!(refused, Err(Error::NotBitVector(boolean)));
        }
        let bad_result = arena
            .intern(IrKind::BitVector(kind), boolean, &[x, y], &[])
            .unwrap();
        assert_eq!(
            arena.check_bv_source(bad_result),
            Err(Error::Ir(IrError::SortMismatch {
                expected: sort,
                actual: boolean
            }))
        );
        let bad_width = arena
            .intern(IrKind::BitVector(kind), other_sort, &[x, y], &[])
            .unwrap();
        assert_eq!(
            arena.check_bv_source(bad_width),
            Err(Error::Ir(IrError::SortMismatch {
                expected: sort,
                actual: other_sort
            }))
        );
        let one_argument = arena
            .intern(IrKind::BitVector(kind), sort, &[x], &[])
            .unwrap();
        assert_eq!(
            arena.check_bv_source(one_argument),
            Err(Error::Ir(IrError::Arity {
                expected: Arity::Exact(2),
                actual: 1
            }))
        );
        let three_arguments = arena
            .intern(IrKind::BitVector(kind), sort, &[x, y, x], &[])
            .unwrap();
        assert_eq!(
            arena.check_bv_source(three_arguments),
            Err(Error::Ir(IrError::Arity {
                expected: Arity::Exact(2),
                actual: 3
            }))
        );
    }
}

#[test]
fn the_division_rows_of_the_standard_intern_at_their_width() {
    let path = format!(
        "{}/tests/fixtures/bv/shift-division-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let table = std::fs::read_to_string(&path).unwrap();
    let mut per_operator = [0usize; 5];
    let mut by_width: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    let mut data_rows = 0usize;
    let mut header_total: Option<usize> = None;
    for line in table.lines() {
        if let Some(comment) = line.strip_prefix('#') {
            if let Some(total) = comment.trim_start().strip_prefix("rows:") {
                header_total = Some(total.trim().parse().unwrap());
            }
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if !ALL_OPERATORS.contains(&fields[0]) {
            continue;
        }
        let width: u32 = fields[1].parse().unwrap();
        data_rows += 1;
        if let Some(slot) = DIVISION_OPERATORS
            .iter()
            .position(|name| *name == fields[0])
        {
            per_operator[slot] += 1;
            by_width.entry(width).or_default().push(slot);
        }
    }
    assert_eq!(header_total, Some(18_912), "the header's total rows");
    assert_eq!(data_rows, 18_912, "the rows counted in the file");
    assert_eq!(per_operator, [2_364; 5], "the rows per division operator");
    assert_eq!(
        by_width.values().map(Vec::len).sum::<usize>(),
        11_820,
        "the division rows in all"
    );
    for (width, slots) in by_width {
        let (_context, mut arena, sort, x, y) = fixture(width);
        let nodes = [
            arena.intern_bv_udiv(x, y).unwrap(),
            arena.intern_bv_urem(x, y).unwrap(),
            arena.intern_bv_sdiv(x, y).unwrap(),
            arena.intern_bv_srem(x, y).unwrap(),
            arena.intern_bv_smod(x, y).unwrap(),
        ];
        for &slot in &slots {
            let node = nodes[slot];
            let view = arena.view(node).unwrap();
            assert_eq!(view.sort, sort, "the row's width at {width}");
            assert_eq!(
                view.kind,
                IrKind::BitVector(DIVISION_KINDS[slot]),
                "at width {width}"
            );
            assert!(view.arguments().eq([x, y]), "the operands at width {width}");
        }
    }
}
