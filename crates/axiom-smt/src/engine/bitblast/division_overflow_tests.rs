//! The signed-division overflow predicate checked on its boundary: the
//! minimum by minus one overflows, and each of its neighbours does not, at
//! widths 64, 65 and 100. Without the repair of the predicate's constants the
//! width-65 and width-100 rows go red.

use std::collections::HashMap;

use crate::engine::aig::Aig;
use crate::engine::bitblast::{div_signed_overflow, input_word};

use crate::engine::bitblast::tests::{lit_value, memo};

const WIDTHS: [u32; 3] = [64, 65, 100];

// Two's complement increment and decrement over a bit list.
fn bit_inc(mut x: Vec<bool>) -> Vec<bool> {
    let mut i = 0;
    while i < x.len() {
        if x[i] {
            x[i] = false;
            i += 1;
        } else {
            x[i] = true;
            break;
        }
    }
    x
}

fn bit_dec(mut x: Vec<bool>) -> Vec<bool> {
    let mut i = 0;
    while i < x.len() {
        if x[i] {
            x[i] = false;
            break;
        } else {
            x[i] = true;
            i += 1;
        }
    }
    x
}

#[test]
fn the_overflow_predicate_matches_the_standard_on_the_boundary() {
    let mut total = 0usize;
    for width in WIDTHS {
        let w = width as usize;
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).unwrap();
        let b = input_word(&mut aig, width).unwrap();
        let pred = div_signed_overflow(&mut aig, &a, &b).unwrap();

        let minus_one = vec![true; w];
        let min = {
            let mut v = vec![false; w];
            v[w - 1] = true;
            v
        };
        let zero = vec![false; w];
        let max = (0..w).map(|i| i < w - 1).collect::<Vec<bool>>();

        let cases: Vec<(Vec<bool>, bool)> = vec![
            (min.clone(), true),                    // min / -1 overflows
            (bit_inc(min.clone()), false),          // (min + 1) / -1 does not
            (bit_dec(bit_dec(min.clone())), false), // (min - 2) / -1 does not
            (zero, false),                          // 0 / -1 does not
            (max, false),                           // max / -1 does not
        ];
        for (abits, expected) in &cases {
            let mut assign = HashMap::new();
            for (i, &bit) in abits.iter().enumerate() {
                assign.insert(a.bit(i).node(), bit);
            }
            for (i, &bit) in minus_one.iter().enumerate() {
                assign.insert(b.bit(i).node(), bit);
            }
            let (mut values, mut done) = memo(&aig);
            let got = lit_value(&aig, pred, &assign, &mut values, &mut done);
            assert_eq!(
                got, *expected,
                "width {width}: the overflow predicate disagrees with the standard"
            );
            total += 1;
        }
    }
    assert_eq!(
        total,
        WIDTHS.len() * 5,
        "every boundary case at every width was visited"
    );
}
