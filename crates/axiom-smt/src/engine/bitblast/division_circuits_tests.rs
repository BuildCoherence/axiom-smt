//! One test per production decision line in the division circuits: each builds
//! the smallest circuit in which its alteration is visible and asserts the
//! value the recipe produces. "The top left out of the quotient bit" is a
//! functional no-op in this divider (the running remainder's top bit is never
//! set), so it is pinned by the width-2 gate test rather than a value here.

use std::collections::HashMap;

use crate::engine::aig::Aig;
use crate::engine::bitblast::tests::{lit_value, memo};
use crate::engine::bitblast::{input_word, Word};

use super::{bvsdiv, bvsmod, bvsrem, bvudiv, bvurem};

fn input(aig: &mut Aig, value: u64, width: u32) -> (Word, HashMap<u32, bool>) {
    let word = input_word(aig, width).unwrap();
    let mut assign = HashMap::new();
    for i in 0..width {
        assign.insert(word.bit(i as usize).node(), (value >> i) & 1 == 1);
    }
    (word, assign)
}

fn eval(aig: &Aig, word: &Word, assign: &HashMap<u32, bool>) -> u64 {
    let (mut values, mut done) = memo(aig);
    let mut v = 0u64;
    for i in 0..word.width() {
        if lit_value(aig, word.bit(i as usize), assign, &mut values, &mut done) {
            v |= 1u64 << i;
        }
    }
    v
}

#[test]
fn caught_borrow_not_negated_in_the_quotient_bit() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 0, 1);
    let (b, a2) = input(&mut aig, 1, 1);
    assign.extend(a2);
    let q = bvudiv(&mut aig, &a, &b).unwrap();
    assert_eq!(eval(&aig, &q, &assign), 0, "0 / 1 is 0, not 1");
}

#[test]
fn caught_dividend_bits_taken_from_the_low_end() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 1, 2);
    assign.extend(a2);
    let q = bvudiv(&mut aig, &a, &b).unwrap();
    assert_eq!(eval(&aig, &q, &assign), 1, "1 / 1 is 1, not 2");
}

#[test]
fn caught_difference_and_shift_exchanged_in_the_remainder_select() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 0, 1);
    let (b, a2) = input(&mut aig, 1, 1);
    assign.extend(a2);
    let r = bvurem(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &r, &assign),
        0,
        "the remainder keeps the shift, not the difference"
    );
}

#[test]
fn caught_remainder_not_updated() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 2, 2);
    assign.extend(a2);
    let r = bvurem(&mut aig, &a, &b).unwrap();
    assert_eq!(eval(&aig, &r, &assign), 1, "1 mod 2 is 1");
}

#[test]
fn caught_quotient_bits_in_reverse() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 1, 2);
    assign.extend(a2);
    let q = bvudiv(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &q, &assign),
        1,
        "the quotient is least significant first"
    );
}

#[test]
fn caught_loop_one_step_short() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 1);
    let (b, a2) = input(&mut aig, 1, 1);
    assign.extend(a2);
    let q = bvudiv(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &q, &assign),
        1,
        "1 / 1 is 1, the top step is not skipped"
    );
}

#[test]
fn caught_zero_divisor_special_case_giving_zero() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 0, 1);
    let (b, a2) = input(&mut aig, 0, 1);
    assign.extend(a2);
    let q = bvudiv(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &q, &assign),
        1,
        "the zero divisor gives all ones, no special case"
    );
}

#[test]
fn caught_sdiv_negating_on_the_dividend_sign_alone() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 3, 2);
    assign.extend(a2);
    let q = bvsdiv(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &q, &assign),
        3,
        "1 / -1 is -1, negated when the signs differ"
    );
}

#[test]
fn caught_srem_taking_the_divisor_sign() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 2, 2);
    assign.extend(a2);
    let r = bvsrem(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &r, &assign),
        1,
        "the remainder takes the dividend's sign"
    );
}

#[test]
fn caught_smod_without_the_nonzero_guard() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 0, 1);
    let (b, a2) = input(&mut aig, 1, 1);
    assign.extend(a2);
    let m = bvsmod(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &m, &assign),
        0,
        "a zero remainder stays zero even when the signs differ"
    );
}

#[test]
fn caught_smod_adjusting_on_the_dividend_sign_alone() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 2, 2);
    assign.extend(a2);
    let m = bvsmod(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &m, &assign),
        3,
        "the adjustment fires when the signs differ and the remainder is nonzero"
    );
}

#[test]
fn caught_smod_subtracting_the_divisor() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 3);
    let (b, a2) = input(&mut aig, 5, 3);
    assign.extend(a2);
    let m = bvsmod(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &m, &assign),
        6,
        "the recipe adds the divisor when it adjusts"
    );
}

#[test]
fn caught_abs_b_not_applied() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 3, 2);
    assign.extend(a2);
    let q = bvsdiv(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &q, &assign),
        3,
        "the magnitudes divide, so the divisor is absolute-valued"
    );
}

#[test]
fn caught_dividend_sign_read_from_the_low_bit() {
    let mut aig = Aig::new();
    let (a, mut assign) = input(&mut aig, 1, 2);
    let (b, a2) = input(&mut aig, 2, 2);
    assign.extend(a2);
    let r = bvsrem(&mut aig, &a, &b).unwrap();
    assert_eq!(
        eval(&aig, &r, &assign),
        1,
        "the sign bit is the top bit, not the low bit"
    );
}
