//! The three shift kinds: two words of one width, the result that width, and
//! a typed refusal for every malformed use.

use super::tests::fixture;
use super::*;
use crate::engine::ir::{BvError as Error, IrError};
use crate::term::Operator;

const WIDTHS: [u32; 10] = [1, 2, 4, 31, 32, 33, 63, 64, 65, 257];

#[test]
fn shift_kinds_keep_the_word_width_and_their_kinds() {
    for &width in &WIDTHS {
        let (_context, mut arena, sort, x, y) = fixture(width);
        let shl = arena.intern_bv_shl(x, y).unwrap();
        let lshr = arena.intern_bv_lshr(x, y).unwrap();
        let ashr = arena.intern_bv_ashr(x, y).unwrap();
        for (node, kind) in [
            (shl, BvKind::Shl),
            (lshr, BvKind::LShr),
            (ashr, BvKind::AShr),
        ] {
            assert_eq!(arena.bv_width(node), Ok(NonZeroU32::new(width).unwrap()));
            assert_eq!(arena.view(node).unwrap().sort, sort);
            assert_eq!(arena.view(node).unwrap().kind, IrKind::BitVector(kind));
        }
    }
}

#[test]
fn malformed_shift_uses_are_refused() {
    let (mut context, mut arena, sort, x, y) = fixture(2);
    let other_sort = arena.intern_bv_sort(&mut context, 3).unwrap();
    let other = context.declare("other", &[], other_sort).unwrap();
    let other = arena.intern_bv_variable(&context, other).unwrap();
    let boolean = context.bool_sort();
    let bool_node = arena
        .intern_ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    for kind in [BvKind::Shl, BvKind::LShr, BvKind::AShr] {
        let mismatch = match kind {
            BvKind::Shl => arena.intern_bv_shl(x, other),
            BvKind::LShr => arena.intern_bv_lshr(x, other),
            BvKind::AShr => arena.intern_bv_ashr(x, other),
            _ => unreachable!("the shift kinds"),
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
                BvKind::Shl => {
                    if boolean_first {
                        arena.intern_bv_shl(bool_node, x)
                    } else {
                        arena.intern_bv_shl(x, bool_node)
                    }
                }
                BvKind::LShr => {
                    if boolean_first {
                        arena.intern_bv_lshr(bool_node, x)
                    } else {
                        arena.intern_bv_lshr(x, bool_node)
                    }
                }
                BvKind::AShr => {
                    if boolean_first {
                        arena.intern_bv_ashr(bool_node, x)
                    } else {
                        arena.intern_bv_ashr(x, bool_node)
                    }
                }
                _ => unreachable!("the shift kinds"),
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
