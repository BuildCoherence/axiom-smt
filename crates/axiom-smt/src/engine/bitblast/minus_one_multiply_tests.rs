use super::tests::{lit_value, memo};
use super::*;
use std::collections::HashMap;

#[test]
fn multiplication_by_minus_one_matches_modular_arithmetic_exhaustively() {
    for width in 1..=6 {
        for constant_first in [false, true] {
            let mut aig = Aig::new();
            let input = input_word(&mut aig, width).unwrap();
            let minus_one = Word::of(vec![AigLit::TRUE; width as usize]);
            let result = if constant_first {
                multiply(&mut aig, &minus_one, &input)
            } else {
                multiply(&mut aig, &input, &minus_one)
            }
            .unwrap();
            for value in 0..1u64 << width {
                let assignment: HashMap<_, _> = (0..width as usize)
                    .map(|bit| (input.bit(bit).node(), value >> bit & 1 != 0))
                    .collect();
                let (mut values, mut done) = memo(&aig);
                let mut actual = 0u64;
                for bit in 0..width as usize {
                    if lit_value(&aig, result.bit(bit), &assignment, &mut values, &mut done) {
                        actual |= 1 << bit;
                    }
                }
                assert_eq!(actual, value.wrapping_neg() & ((1 << width) - 1));
            }
        }
    }
}

#[test]
fn wide_minus_one_products_use_the_linear_negation_circuit() {
    for width in [8, 32, 65] {
        let mut aig = Aig::new();
        let input = input_word(&mut aig, width).unwrap();
        let minus_one = Word::of(vec![AigLit::TRUE; width as usize]);
        let left = multiply(&mut aig, &minus_one, &input).unwrap();
        let right = multiply(&mut aig, &input, &minus_one).unwrap();
        let negative = negate(&mut aig, &input).unwrap();
        assert_eq!(left, negative);
        assert_eq!(right, negative);

        let mut generic = Aig::new();
        let input = input_word(&mut generic, width).unwrap();
        multiply_columns(&mut generic, &input, &minus_one, width as usize).unwrap();
        println!(
            "width={width} minus_one_nodes={} generic_nodes={}",
            aig.node_count(),
            generic.node_count()
        );
        assert!(aig.node_count() * 2 < generic.node_count());
    }
}

#[test]
fn minus_one_width_mismatch_builds_no_gates() {
    let mut aig = Aig::new();
    let input = input_word(&mut aig, 7).unwrap();
    let minus_one = Word::of(vec![AigLit::TRUE; 8]);
    let count = aig.node_count();
    assert_eq!(
        multiply(&mut aig, &minus_one, &input),
        Err(WordError::WidthMismatch { left: 8, right: 7 })
    );
    assert_eq!(aig.node_count(), count);
}
