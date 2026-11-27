//! The negation kind: one word, the result that width, and a typed refusal
//! for every malformed use. The bvneg rows of the wide reference table intern
//! at the row's width under the node's sort rule.

use std::collections::BTreeMap;

use super::tests::fixture;
use super::*;
use crate::engine::ir::{BvError as Error, IrError};
use crate::term::Operator;

const WIDTHS: [u32; 10] = [1, 2, 4, 31, 32, 33, 63, 64, 65, 257];

#[test]
fn the_negate_kind_keeps_the_word_width_and_its_kind() {
    for &width in &WIDTHS {
        let (_context, mut arena, sort, x, _y) = fixture(width);
        let node = arena.intern_bv_negate(x).unwrap();
        assert_eq!(
            arena.bv_width(node),
            Ok(NonZeroU32::new(width).unwrap()),
            "at width {width}"
        );
        assert_eq!(
            arena.view(node).unwrap().sort,
            sort,
            "the result is the operand's sort at width {width}"
        );
        assert_eq!(
            arena.view(node).unwrap().kind,
            IrKind::BitVector(BvKind::Negate),
            "at width {width}"
        );
    }
}

#[test]
fn malformed_negate_uses_are_refused() {
    let (mut context, mut arena, sort, x, y) = fixture(2);
    let other_sort = arena.intern_bv_sort(&mut context, 3).unwrap();
    let boolean = context.bool_sort();
    let bool_node = arena
        .intern_ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    let boolean_operand = arena.intern_bv_negate(bool_node);
    assert_eq!(
        boolean_operand,
        Err(Error::NotBitVector(boolean)),
        "a Boolean operand is refused at intern time"
    );
    let bad_result = arena
        .intern(IrKind::BitVector(BvKind::Negate), boolean, &[x], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_result),
        Err(Error::Ir(IrError::SortMismatch {
            expected: sort,
            actual: boolean
        })),
        "a Boolean result sort is refused by the source check"
    );
    let bad_width = arena
        .intern(IrKind::BitVector(BvKind::Negate), other_sort, &[x], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(bad_width),
        Err(Error::Ir(IrError::SortMismatch {
            expected: sort,
            actual: other_sort
        })),
        "a wider result sort is refused by the source check"
    );
    let no_arguments = arena
        .intern(IrKind::BitVector(BvKind::Negate), sort, &[], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(no_arguments),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(1),
            actual: 0
        })),
        "no argument is refused by the source check"
    );
    let two_arguments = arena
        .intern(IrKind::BitVector(BvKind::Negate), sort, &[x, y], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(two_arguments),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(1),
            actual: 2
        })),
        "two arguments are refused by the source check"
    );
    let three_arguments = arena
        .intern(IrKind::BitVector(BvKind::Negate), sort, &[x, y, x], &[])
        .unwrap();
    assert_eq!(
        arena.check_bv_source(three_arguments),
        Err(Error::Ir(IrError::Arity {
            expected: Arity::Exact(1),
            actual: 3
        })),
        "three arguments are refused by the source check"
    );
}

#[test]
fn the_negate_rows_of_the_standard_intern_at_their_width() {
    let path = format!(
        "{}/tests/fixtures/bv/wide-reference-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let table = std::fs::read_to_string(&path).unwrap();
    let mut negate_rows = 0usize;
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
        if fields.len() != 6 || fields[0] == "operator" {
            continue;
        }
        data_rows += 1;
        if fields[0] != "bvneg" {
            continue;
        }
        let width: u32 = fields[1].parse().unwrap();
        negate_rows += 1;
        by_width.entry(width).or_default().push(width as usize);
    }
    assert_eq!(header_total, Some(16_867), "the header's total rows");
    assert_eq!(data_rows, 16_867, "the data rows counted in the file");
    assert_eq!(negate_rows, 168, "the bvneg rows in all");
    for (width, rows) in by_width {
        let (_context, mut arena, sort, x, _y) = fixture(width);
        let node = arena.intern_bv_negate(x).unwrap();
        for &slot in &rows {
            let view = arena.view(node).unwrap();
            assert_eq!(view.sort, sort, "the row's width at {width}, slot {slot}");
            assert_eq!(
                view.kind,
                IrKind::BitVector(BvKind::Negate),
                "at width {width}"
            );
            assert!(view.arguments().eq([x]), "the one operand at width {width}");
        }
    }
}
