//! One test per production decision line in the shape and bitwise circuits:
//! each builds the smallest circuit in which its alteration is visible and
//! asserts the value the correct code produces.

use std::collections::HashMap;

use super::tests::{lit_value, memo};
use super::*;
use crate::engine::aig::Aig;

fn const_bits(value: u64, width: u32) -> Word {
    const_word(value, width).unwrap()
}

fn bits_of(aig: &Aig, word: &Word) -> Vec<bool> {
    let (mut values, mut done) = memo(aig);
    let assign = HashMap::new();
    (0..word.width())
        .map(|i| lit_value(aig, word.bit(i as usize), &assign, &mut values, &mut done))
        .collect()
}

fn value_of(bits: &[bool]) -> u64 {
    bits.iter()
        .enumerate()
        .fold(0u64, |acc, (i, b)| acc | ((*b) as u64) << i)
}

fn input(aig: &mut Aig, value: u64, width: u32) -> (Word, HashMap<u32, bool>) {
    let word = input_word(aig, width).unwrap();
    let mut assign = HashMap::new();
    for i in 0..width {
        assign.insert(word.bit(i as usize).node(), (value >> i) & 1 == 1);
    }
    (word, assign)
}

fn merge(a: HashMap<u32, bool>, b: HashMap<u32, bool>) -> HashMap<u32, bool> {
    let mut m = a;
    for (k, v) in b {
        m.insert(k, v);
    }
    m
}

#[test]
fn caught_concat_with_parts_exchanged() {
    let high = const_bits(2, 2); // 0b10
    let low = const_bits(1, 1); // 0b1
    let r = concat(&high, &low).unwrap();
    let aig = Aig::new();
    assert_eq!(r.width(), 3);
    assert_eq!(value_of(&bits_of(&aig, &r)), 5, "0b101: high above low");
}

#[test]
fn caught_extract_off_by_one_at_upper() {
    let w = const_bits(10, 4); // 0b1010
    let r = extract(&w, 3, 1).unwrap();
    let aig = Aig::new();
    assert_eq!(r.width(), 3);
    assert_eq!(value_of(&bits_of(&aig, &r)), 5, "bits 1..=3 of 0b1010");
}

#[test]
fn caught_extract_off_by_one_at_lower() {
    let w = const_bits(10, 4); // 0b1010
    let r = extract(&w, 3, 1).unwrap();
    let aig = Aig::new();
    assert_eq!(value_of(&bits_of(&aig, &r)), 5, "bit 1 is the low end");
    assert_eq!(r.bit(0).node(), w.bit(1).node(), "the low bit is copied");
}

#[test]
fn caught_sign_extend_filling_with_zero() {
    let w = const_bits(3, 2); // 0b11
    let r = sign_extend(&w, 2).unwrap();
    let aig = Aig::new();
    assert_eq!(r.width(), 4);
    assert_eq!(value_of(&bits_of(&aig, &r)), 15, "the top bit is copied");
}

#[test]
fn caught_zero_extend_filling_with_top_bit() {
    let w = const_bits(3, 2); // 0b11
    let r = zero_extend(&w, 2).unwrap();
    let aig = Aig::new();
    assert_eq!(r.width(), 4);
    assert_eq!(value_of(&bits_of(&aig, &r)), 3, "clear bits above the word");
}

#[test]
fn caught_repeat_with_one_fewer_copy() {
    let w = const_bits(2, 2); // 0b10
    let r = repeat(&w, 2).unwrap();
    let aig = Aig::new();
    assert_eq!(r.width(), 4);
    assert_eq!(value_of(&bits_of(&aig, &r)), 10, "0b1010: two copies");
}

#[test]
fn caught_rotate_left_as_right() {
    let w = const_bits(1, 4); // 0b0001
    let r = rotate_left(&w, 1).unwrap();
    let aig = Aig::new();
    assert_eq!(
        value_of(&bits_of(&aig, &r)),
        2,
        "toward the most significant end"
    );
}

#[test]
fn caught_rotation_amount_not_reduced_modulo_the_width() {
    let w = const_bits(9, 4); // 0b1001
    let aig = Aig::new();
    let by_width = rotate_left(&w, 4).unwrap();
    assert_eq!(
        value_of(&bits_of(&aig, &by_width)),
        9,
        "a full turn is the identity"
    );
    let by_width_plus_one = rotate_left(&w, 5).unwrap();
    assert_eq!(
        value_of(&bits_of(&aig, &by_width_plus_one)),
        3,
        "5 mod 4 is one left step"
    );
}

#[test]
fn caught_comp_inverted() {
    let mut aig = Aig::new();
    let (a, assign_a) = input(&mut aig, 3, 2);
    let (b, assign_b) = input(&mut aig, 3, 2);
    let (c, assign_c) = input(&mut aig, 2, 2);
    let same = comp(&mut aig, &a, &b).unwrap();
    let different = comp(&mut aig, &a, &c).unwrap();
    assert_eq!(same.width(), 1, "the result is a word of width one");
    let assign = merge(merge(assign_a, assign_b), assign_c);
    let (mut values, mut done) = memo(&aig);
    assert!(
        lit_value(&aig, same.bit(0), &assign, &mut values, &mut done),
        "equal words compare one"
    );
    assert!(
        !lit_value(&aig, different.bit(0), &assign, &mut values, &mut done),
        "different words compare zero"
    );
}

#[test]
fn comp_results_drive_the_word_circuits() {
    let mut aig = Aig::new();
    let (a, assign_a) = input(&mut aig, 3, 2);
    let (b, assign_b) = input(&mut aig, 3, 2);
    let (c, assign_c) = input(&mut aig, 2, 2);
    let one = comp(&mut aig, &a, &b).unwrap();
    let zero = comp(&mut aig, &a, &c).unwrap();
    let pair = bitwise_and(&mut aig, &one, &zero).unwrap();
    let grown = concat(&one, &zero).unwrap();
    assert_eq!(grown.width(), 2);
    let assign = merge(merge(assign_a, assign_b), assign_c);
    let (mut values, mut done) = memo(&aig);
    let mut bits = |word: &Word| {
        (0..word.width())
            .map(|i| lit_value(&aig, word.bit(i as usize), &assign, &mut values, &mut done))
            .collect::<Vec<_>>()
    };
    assert_eq!(value_of(&bits(&pair)), 0, "one and zero and to zero");
    assert_eq!(value_of(&bits(&grown)), 2, "high one, low zero");
}

#[test]
fn caught_xnor_as_xor() {
    let mut aig = Aig::new();
    let (a, assign_a) = input(&mut aig, 1, 1);
    let (b, assign_b) = input(&mut aig, 1, 1);
    let r = bitwise_xnor(&mut aig, &a, &b).unwrap();
    let assign = merge(assign_a, assign_b);
    let (mut values, mut done) = memo(&aig);
    let got = lit_value(&aig, r.bit(0), &assign, &mut values, &mut done);
    assert!(got, "equal bits xnor true");
}

#[test]
fn caught_nand_as_and() {
    let mut aig = Aig::new();
    let (a, assign_a) = input(&mut aig, 1, 1);
    let (b, assign_b) = input(&mut aig, 1, 1);
    let r = bitwise_nand(&mut aig, &a, &b).unwrap();
    let assign = merge(assign_a, assign_b);
    let (mut values, mut done) = memo(&aig);
    let got = lit_value(&aig, r.bit(0), &assign, &mut values, &mut done);
    assert!(!got, "conjunction of two true bits nands false");
}

#[test]
fn caught_zero_width_accepted_at_the_word() {
    assert!(matches!(Word::new(Vec::new()), Err(WordError::Empty)));
    let aig = Aig::new();
    let one = const_bits(1, 1);
    assert_eq!(one.width(), 1);
    assert!(bits_of(&aig, &one)[0]);
}

#[test]
fn caught_host_word_truncation_at_width_sixty_five() {
    let aig = Aig::new();
    let all = const_bits(u64::MAX, 65);
    assert_eq!(all.width(), 65, "the width is the word's, not the host's");
    let bits = bits_of(&aig, &all);
    assert!(
        bits[..64].iter().all(|&bit| bit),
        "bits 0..64 hold the 64-bit value"
    );
    assert!(!bits[64], "bit 64 holds no host value");
    let one = const_bits(1, 65);
    let bits = bits_of(&aig, &one);
    assert!(bits[0]);
    assert!(!bits[64]);
}
