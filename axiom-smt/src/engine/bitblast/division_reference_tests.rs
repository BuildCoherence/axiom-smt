//! A second plain definition of the division family, sharing no line with the
//! circuits: long division over bit lists plus the sign cases written from the
//! standard. It is checked against the circuits on seeded pairs and on the
//! zero-divisor and minimum-minus-one boundaries at every width.

use std::collections::HashMap;

use crate::engine::aig::Aig;
use crate::engine::bitblast::tests::{lit_value, memo};
use crate::engine::bitblast::{input_word, Word};

use super::{bvsdiv, bvsmod, bvsrem, bvudiv, bvurem};

const WIDTHS: [u32; 8] = [31, 32, 33, 63, 64, 65, 100, 257];
const PAIRS: usize = 300;

// A deterministic xorshift-free LCG; one stream per width.
struct Rng(u64);

impl Rng {
    fn bits(&mut self, width: usize) -> Vec<bool> {
        (0..width)
            .map(|_| {
                self.0 = self
                    .0
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (self.0 & 1) == 1
            })
            .collect()
    }
}

// --- bit-list arithmetic, least significant bit first ---

fn bit_increment(mut bits: Vec<bool>) -> Vec<bool> {
    let mut i = 0;
    while i < bits.len() {
        if bits[i] {
            bits[i] = false;
            i += 1;
        } else {
            bits[i] = true;
            break;
        }
    }
    bits
}

fn bit_negate(x: &[bool]) -> Vec<bool> {
    bit_increment(x.iter().map(|&bit| !bit).collect())
}

fn bit_add(a: &[bool], b: &[bool]) -> Vec<bool> {
    let mut carry = false;
    (0..a.len())
        .map(|i| {
            let sum = a[i] as u32 + b[i] as u32 + carry as u32;
            carry = sum >= 2;
            (sum & 1) == 1
        })
        .collect()
}

fn all_clear(x: &[bool]) -> bool {
    !x.iter().any(|&bit| bit)
}

fn absolute(x: &[bool]) -> Vec<bool> {
    if *x.last().unwrap() {
        bit_negate(x)
    } else {
        x.to_vec()
    }
}

// Long division over bit lists: the restoring shift-and-subtract of the
// unsigned magnitudes, least significant bit first; no host division.
fn unsigned_divmod(a: &[bool], b: &[bool]) -> (Vec<bool>, Vec<bool>) {
    let w = a.len();
    let mut q = vec![false; w];
    let mut r = vec![false; w];
    for i in (0..w).rev() {
        let top = r[w - 1];
        let mut s = vec![false; w];
        s[0] = a[i];
        s[1..w].copy_from_slice(&r[..w - 1]);
        let mut d = Vec::with_capacity(w);
        let mut borrow = false;
        for j in 0..w {
            let bj = b[j];
            let bi_plus = bj ^ borrow;
            let bit = s[j] ^ bi_plus;
            borrow = if s[j] { bj && borrow } else { bj || borrow };
            d.push(bit);
        }
        let q_i = top || !borrow;
        q[i] = q_i;
        for j in 0..w {
            r[j] = if q_i { d[j] } else { s[j] };
        }
    }
    (q, r)
}

// The sign cases written from the standard, over bit lists.
fn reference(op: &str, a: &[bool], b: &[bool]) -> Vec<bool> {
    let sa = *a.last().unwrap();
    let sb = *b.last().unwrap();
    match op {
        "bvudiv" => unsigned_divmod(a, b).0,
        "bvurem" => unsigned_divmod(a, b).1,
        "bvsdiv" => {
            let q = unsigned_divmod(&absolute(a), &absolute(b)).0;
            if sa != sb {
                bit_negate(&q)
            } else {
                q
            }
        }
        "bvsrem" => {
            let r = unsigned_divmod(&absolute(a), &absolute(b)).1;
            if sa {
                bit_negate(&r)
            } else {
                r
            }
        }
        "bvsmod" => {
            let r = unsigned_divmod(&absolute(a), &absolute(b)).1;
            let base = if sa { bit_negate(&r) } else { r };
            if all_clear(&base) {
                base
            } else if sa != sb {
                bit_add(&base, b)
            } else {
                base
            }
        }
        other => panic!("no reference for {other}"),
    }
}

fn assign(word: &Word, bits: &[bool]) -> HashMap<u32, bool> {
    let mut assign = HashMap::new();
    for (i, bit) in bits.iter().enumerate() {
        assign.insert(word.bit(i).node(), *bit);
    }
    assign
}

fn all_words(aig: &Aig, words: &[Word], assign: &HashMap<u32, bool>) -> Vec<Vec<bool>> {
    let (mut values, mut done) = memo(aig);
    words
        .iter()
        .map(|word| {
            (0..word.width())
                .map(|i| lit_value(aig, word.bit(i as usize), assign, &mut values, &mut done))
                .collect()
        })
        .collect()
}

#[test]
fn the_second_plain_definition_matches_the_circuits() {
    let mut visited = 0usize;
    for width in WIDTHS {
        let mut aig = Aig::new();
        let a = input_word(&mut aig, width).unwrap();
        let b = input_word(&mut aig, width).unwrap();
        let (q_u, r_u, q_s, r_s, m_s) = (
            bvudiv(&mut aig, &a, &b).unwrap(),
            bvurem(&mut aig, &a, &b).unwrap(),
            bvsdiv(&mut aig, &a, &b).unwrap(),
            bvsrem(&mut aig, &a, &b).unwrap(),
            bvsmod(&mut aig, &a, &b).unwrap(),
        );
        let words = [q_u, r_u, q_s, r_s, m_s];

        let mut rng = Rng(u64::from(width) ^ 0x9E37_79B9_7F4A_7C15);
        let mut pairs: Vec<(Vec<bool>, Vec<bool>)> = Vec::new();
        for _ in 0..PAIRS {
            pairs.push((rng.bits(width as usize), rng.bits(width as usize)));
        }
        let zero = vec![false; width as usize];
        let min = {
            let mut v = vec![false; width as usize];
            v[width as usize - 1] = true;
            v
        };
        let minus_one = vec![true; width as usize];
        pairs.push((zero.clone(), zero.clone()));
        pairs.push((min, minus_one));

        for (abits, bbits) in &pairs {
            let assign_b = assign(&b, bbits);
            let mut assign = assign(&a, abits);
            assign.extend(assign_b);
            let got = all_words(&aig, &words, &assign);
            for (index, op) in ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"]
                .iter()
                .enumerate()
            {
                let want = reference(op, abits, bbits);
                assert_eq!(
                    got[index], want,
                    "{op} at width {width} on {abits:?} / {bbits:?}"
                );
            }
            visited += 1;
        }
    }
    assert_eq!(
        visited,
        WIDTHS.len() * (PAIRS + 2),
        "every seeded pair and boundary was visited"
    );
}
