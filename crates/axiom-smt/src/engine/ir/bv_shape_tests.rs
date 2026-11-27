//! The bitwise and shape kinds: exact sorts and widths at construction, and a
//! typed refusal for every malformed use.

use super::tests::fixture;
use super::*;

const WIDTHS: [u32; 10] = [1, 2, 4, 31, 32, 33, 63, 64, 65, 257];

#[test]
fn bitwise_kinds_keep_the_word_width_at_every_admitted_width() {
    for &width in &WIDTHS {
        let (_context, mut arena, sort, x, y) = fixture(width);
        let nodes = [
            arena.intern_bv_not(x).unwrap(),
            arena.intern_bv_and(x, y).unwrap(),
            arena.intern_bv_or(x, y).unwrap(),
            arena.intern_bv_xor(x, y).unwrap(),
            arena.intern_bv_nand(x, y).unwrap(),
            arena.intern_bv_nor(x, y).unwrap(),
            arena.intern_bv_xnor(x, y).unwrap(),
        ];
        for &node in &nodes {
            assert_eq!(arena.bv_width(node), Ok(NonZeroU32::new(width).unwrap()));
            assert_eq!(arena.view(node).unwrap().sort, sort);
        }
    }
}

#[test]
fn comp_has_the_one_bit_word_sort() {
    for &width in &WIDTHS {
        let (mut context, mut arena, _sort, x, y) = fixture(width);
        let one = arena.intern_bv_sort(&mut context, 1).unwrap();
        let node = arena.intern_bv_comp(&mut context, x, y).unwrap();
        assert_eq!(arena.view(node).unwrap().sort, one);
        assert_eq!(arena.bv_width(node), Ok(NonZeroU32::new(1).unwrap()));
    }
}

#[test]
fn comp_refuses_the_boolean_result_sort() {
    let (_context, mut arena, _sort, x, y) = fixture(4);
    let node = arena
        .intern(IrKind::BitVector(BvKind::Comp), arena.boolean, &[x, y], &[])
        .unwrap();
    let problem = arena.freeze_bv_problem(&[node]);
    assert_eq!(problem, Err(BvError::NotBitVector(arena.boolean)));
}

#[test]
fn comp_results_are_operands_of_the_word_kinds() {
    let (mut context, mut arena, _sort, x, y) = fixture(4);
    let p = arena.intern_bv_comp(&mut context, x, y).unwrap();
    let q = arena.intern_bv_comp(&mut context, y, x).unwrap();
    let and = arena.intern_bv_and(p, q).unwrap();
    assert_eq!(arena.bv_width(and), Ok(NonZeroU32::new(1).unwrap()));
    let grown = arena.intern_bv_concat(&mut context, p, q).unwrap();
    assert_eq!(arena.bv_width(grown), Ok(NonZeroU32::new(2).unwrap()));
}

#[test]
fn shape_kinds_check_the_result_width_at_construction() {
    let mut exact = 0;
    for &width in &WIDTHS {
        let (mut context, mut arena, _sort, x, _) = fixture(width);
        let other_sort = arena.intern_bv_sort(&mut context, 3).unwrap();
        let other = context.declare("other", &[], other_sort).unwrap();
        let other = arena.intern_bv_variable(&context, other).unwrap();
        let concat = arena.intern_bv_concat(&mut context, x, other).unwrap();
        assert_eq!(
            arena.bv_width(concat),
            Ok(NonZeroU32::new(width + 3).unwrap())
        );
        let extract = arena
            .intern_bv_extract(&mut context, x, width - 1, 0)
            .unwrap();
        assert_eq!(arena.bv_width(extract), Ok(NonZeroU32::new(width).unwrap()));
        let repeat = arena.intern_bv_repeat(&mut context, x, 2).unwrap();
        assert_eq!(
            arena.bv_width(repeat),
            Ok(NonZeroU32::new(width * 2).unwrap())
        );
        let zero = arena.intern_bv_zero_extend(&mut context, x, 7).unwrap();
        assert_eq!(
            arena.bv_width(zero),
            Ok(NonZeroU32::new(width + 7).unwrap())
        );
        let sign = arena.intern_bv_sign_extend(&mut context, x, 7).unwrap();
        assert_eq!(
            arena.bv_width(sign),
            Ok(NonZeroU32::new(width + 7).unwrap())
        );
        let left = arena.intern_bv_rotate_left(x, width + 1).unwrap();
        let right = arena.intern_bv_rotate_right(x, u32::MAX).unwrap();
        assert_eq!(arena.bv_width(left), Ok(NonZeroU32::new(width).unwrap()));
        assert_eq!(arena.bv_width(right), Ok(NonZeroU32::new(width).unwrap()));
        exact += 1;
    }
    assert_eq!(exact, WIDTHS.len());
}

#[test]
fn rotations_keep_the_word_width_for_every_count() {
    let counts = [0u32, 1, 2, 31, 32, 63, 64, 65, 257, 1 << 31, u32::MAX];
    for &width in &[1u32, 2, 65, 257] {
        let (_context, mut arena, sort, x, _) = fixture(width);
        for &count in &counts {
            let left = arena.intern_bv_rotate_left(x, count).unwrap();
            let right = arena.intern_bv_rotate_right(x, count).unwrap();
            assert_eq!(arena.bv_width(left), Ok(NonZeroU32::new(width).unwrap()));
            assert_eq!(arena.view(left).unwrap().sort, sort);
            assert_eq!(arena.bv_width(right), Ok(NonZeroU32::new(width).unwrap()));
            assert_eq!(arena.view(right).unwrap().sort, sort);
        }
    }
}

#[test]
fn malformed_bitwise_uses_are_refused() {
    let (mut context, mut arena, sort, x, _) = fixture(2);
    let other_sort = arena.intern_bv_sort(&mut context, 3).unwrap();
    let other = context.declare("other", &[], other_sort).unwrap();
    let other = arena.intern_bv_variable(&context, other).unwrap();
    let mismatch = [
        arena.intern_bv_and(x, other),
        arena.intern_bv_or(x, other),
        arena.intern_bv_xor(x, other),
        arena.intern_bv_nand(x, other),
        arena.intern_bv_nor(x, other),
        arena.intern_bv_xnor(x, other),
        arena.intern_bv_comp(&mut context, x, other),
    ];
    for result in &mismatch {
        assert_eq!(
            *result,
            Err(BvError::WidthMismatch {
                expected: 2,
                actual: 3
            })
        );
    }
    assert_eq!(arena.bv_width(x), Ok(NonZeroU32::new(2).unwrap()));
    let foreign = context.fresh_sort("word").unwrap();
    let foreign_decl = context.declare("foreign", &[], foreign).unwrap();
    let foreign_node = arena
        .intern_application(foreign_decl, &[], foreign, &[])
        .unwrap();
    for result in [
        arena.intern_bv_not(foreign_node),
        arena.intern_bv_and(foreign_node, x),
        arena.intern_bv_or(foreign_node, x),
        arena.intern_bv_xor(foreign_node, x),
        arena.intern_bv_nand(foreign_node, x),
        arena.intern_bv_nor(foreign_node, x),
        arena.intern_bv_xnor(foreign_node, x),
        arena.intern_bv_comp(&mut context, foreign_node, x),
    ] {
        assert_eq!(result, Err(BvError::NotBitVector(foreign)));
    }
    assert_eq!(arena.bv_sort_width(sort).unwrap().get(), 2);
}

#[test]
fn concat_refuses_overflow_widths_and_sort_mismatches() {
    let (mut context, mut arena, sort, x, _) = fixture(2);
    let sort1 = arena.intern_bv_sort(&mut context, 1).unwrap();
    let low = context.declare("low", &[], sort1).unwrap();
    let low = arena.intern_bv_variable(&context, low).unwrap();
    let wide = arena.intern_bv_concat(&mut context, x, low).unwrap();
    assert_eq!(arena.bv_width(wide), Ok(NonZeroU32::new(3).unwrap()));
    let mut foreign = Context::new();
    let alien = arena.intern_bv_sort(&mut foreign, 2).unwrap();
    let alien_node = arena.intern_bv_constant(alien, &[true]).unwrap();
    assert_eq!(
        arena.intern_bv_concat(&mut context, x, alien_node),
        Err(BvError::Ir(IrError::SortMismatch {
            expected: sort,
            actual: alien
        }))
    );
}

#[test]
fn caught_extract_accepting_upper_equal_to_the_width() {
    let (mut context, mut arena, _sort, x, _) = fixture(2);
    assert_eq!(
        arena.intern_bv_extract(&mut context, x, 2, 0),
        Err(BvError::BitOutOfRange { width: 2, index: 2 })
    );
}

#[test]
fn extract_refuses_out_of_range_and_inverted_bounds() {
    let (mut context, mut arena, _sort, x, _) = fixture(4);
    assert_eq!(
        arena.intern_bv_extract(&mut context, x, 4, 0),
        Err(BvError::BitOutOfRange { width: 4, index: 4 })
    );
    assert_eq!(
        arena.intern_bv_extract(&mut context, x, 5, 0),
        Err(BvError::BitOutOfRange { width: 4, index: 5 })
    );
    assert_eq!(
        arena.intern_bv_extract(&mut context, x, 2, 3),
        Err(BvError::ExtractBounds {
            width: 4,
            upper: 2,
            lower: 3
        })
    );
    let full = arena.intern_bv_extract(&mut context, x, 3, 0).unwrap();
    assert_eq!(arena.bv_width(full), Ok(NonZeroU32::new(4).unwrap()));
    let top = arena.intern_bv_extract(&mut context, x, 3, 3).unwrap();
    assert_eq!(arena.bv_width(top), Ok(NonZeroU32::new(1).unwrap()));
    let bit0 = arena.intern_bv_extract(&mut context, x, 0, 0).unwrap();
    assert_eq!(arena.bv_width(bit0), Ok(NonZeroU32::new(1).unwrap()));
}

#[test]
fn repeat_refuses_zero_count_and_result_width_overflow() {
    let (mut context, mut arena, _sort, x, _) = fixture(2);
    assert_eq!(
        arena.intern_bv_repeat(&mut context, x, 0),
        Err(BvError::ZeroWidth)
    );
    assert_eq!(
        arena.intern_bv_repeat(&mut context, x, u32::MAX),
        Err(BvError::WidthOverflow(2 * u64::from(u32::MAX)))
    );
    let sort1 = arena.intern_bv_sort(&mut context, 1).unwrap();
    let bit = context.declare("bit", &[], sort1).unwrap();
    let bit = arena.intern_bv_variable(&context, bit).unwrap();
    let large = arena.intern_bv_repeat(&mut context, bit, 1 << 31).unwrap();
    assert_eq!(arena.bv_width(large), Ok(NonZeroU32::new(1 << 31).unwrap()));
    let max = arena.intern_bv_repeat(&mut context, bit, u32::MAX).unwrap();
    assert_eq!(arena.bv_width(max), Ok(NonZeroU32::new(u32::MAX).unwrap()));
}

#[test]
fn caught_result_width_wrapped_instead_of_refused() {
    let (mut context, mut arena, _sort, x, _) = fixture(2);
    let wrapped = 2 * u64::from(u32::MAX);
    assert_eq!(
        arena.intern_bv_repeat(&mut context, x, u32::MAX),
        Err(BvError::WidthOverflow(wrapped)),
        "the overflow carries the computed width, not the u32 wrap"
    );
    let (mut context, mut arena, _sort, top, _) = fixture(u32::MAX);
    let sort1 = arena.intern_bv_sort(&mut context, 1).unwrap();
    let low = context.declare("low", &[], sort1).unwrap();
    let low = arena.intern_bv_variable(&context, low).unwrap();
    assert_eq!(
        arena.intern_bv_concat(&mut context, top, low),
        Err(BvError::WidthOverflow(u64::from(u32::MAX) + 1))
    );
    assert_eq!(
        arena.intern_bv_zero_extend(&mut context, top, 1),
        Err(BvError::WidthOverflow(u64::from(u32::MAX) + 1))
    );
    assert_eq!(
        arena.intern_bv_sign_extend(&mut context, top, 1),
        Err(BvError::WidthOverflow(u64::from(u32::MAX) + 1))
    );
}

#[test]
fn extend_refuses_result_width_overflow_and_holds_large_counts() {
    let (mut context, mut arena, _sort, x, _) = fixture(1);
    assert_eq!(
        arena.intern_bv_zero_extend(&mut context, x, u32::MAX),
        Err(BvError::WidthOverflow(u64::from(u32::MAX) + 1))
    );
    assert_eq!(
        arena.intern_bv_sign_extend(&mut context, x, u32::MAX),
        Err(BvError::WidthOverflow(u64::from(u32::MAX) + 1))
    );
    let zero = arena
        .intern_bv_zero_extend(&mut context, x, 1 << 31)
        .unwrap();
    assert_eq!(
        arena.bv_width(zero),
        Ok(NonZeroU32::new(1u32 + (1 << 31)).unwrap())
    );
    let sign = arena
        .intern_bv_sign_extend(&mut context, x, 1 << 31)
        .unwrap();
    assert_eq!(
        arena.bv_width(sign),
        Ok(NonZeroU32::new(1u32 + (1 << 31)).unwrap())
    );
}

#[test]
fn caught_zero_width_accepted() {
    let (mut context, mut arena, _sort, x, _) = fixture(2);
    assert_eq!(
        arena.intern_bv_sort(&mut context, 0),
        Err(BvError::ZeroWidth)
    );
    assert_eq!(
        arena.intern_bv_repeat(&mut context, x, 0),
        Err(BvError::ZeroWidth)
    );
}

#[test]
fn constants_are_exact_at_admitted_widths() {
    let (_context, mut arena, sort, _, _) = fixture(257);
    let mut bits = vec![false; 257];
    bits[256] = true;
    bits[200] = true;
    let c = arena.intern_bv_constant(sort, &bits).unwrap();
    assert_eq!(arena.bv_constant_bits(c), Ok(&bits[..]));
    let short = arena.intern_bv_constant(sort, &bits[..201]).unwrap();
    let short_bits = arena.bv_constant_bits(short).unwrap();
    assert_eq!(short_bits.len(), 257);
    assert!(short_bits[201..].iter().all(|&bit| !bit));
    assert!(short_bits[200]);
    assert_ne!(c, short);
}

#[test]
fn constants_crossing_the_host_word_edge_keep_bit_sixty_four() {
    let (_context, mut arena, sort, _, _) = fixture(65);
    let mut bits = vec![false; 65];
    bits[64] = true;
    let c = arena.intern_bv_constant(sort, &bits).unwrap();
    assert_eq!(arena.bv_constant_bits(c), Ok(&bits[..]));
}

#[test]
fn shape_kinds_refuse_the_boolean_result_sort() {
    let (_context, mut arena, _sort, x, y) = fixture(4);
    let kinds = [
        (BvKind::Concat, vec![x, y]),
        (BvKind::Extract(0, 0), vec![x]),
        (BvKind::Repeat(1), vec![x]),
        (BvKind::ZeroExtend(1), vec![x]),
        (BvKind::SignExtend(1), vec![x]),
    ];
    for (kind, arguments) in kinds {
        let node = arena
            .intern(IrKind::BitVector(kind), arena.boolean, &arguments, &[])
            .unwrap();
        assert_eq!(
            arena.freeze_bv_problem(&[node]),
            Err(BvError::NotBitVector(arena.boolean)),
            "{kind:?}"
        );
    }
}

#[test]
fn a_raw_extract_at_the_width_is_refused_by_the_source_check() {
    let (mut context, mut arena, _sort, x, _) = fixture(3);
    let four = arena.intern_bv_sort(&mut context, 4).unwrap();
    let extract = arena
        .intern(IrKind::BitVector(BvKind::Extract(3, 0)), four, &[x], &[])
        .unwrap();
    let root = arena.intern_bv_equal(extract, extract).unwrap();
    assert_eq!(
        arena.freeze_bv_problem(&[root]),
        Err(BvError::BitOutOfRange { width: 3, index: 3 })
    );
}
