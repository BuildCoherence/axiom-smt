//! A second, plain implementation of the unit's bitwise, shape, shift, and division kinds,
//! written over bit lists (a `Vec<bool>` of `w` bits, index 0 the least significant). The
//! kernel's answer is cross-checked against it on every operand pair at widths 1 to 4 and on
//! 500 seeded cases per kind at widths 63, 64, 65, 100, and 257. No operator expression in
//! this file is shared with the kernel.

use super::super::*;
use super::{check_word_int, int_bits, int_from_bits};

type Bits = Vec<bool>;

// --- bit-list utilities ---

fn all_true(width: u32) -> Bits {
    vec![true; width as usize]
}

fn is_zero(bits: &Bits) -> bool {
    !bits.iter().any(|b| *b)
}

fn ge_bits(a: &Bits, b: &Bits) -> bool {
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i];
        }
    }
    true
}

/// Two's complement negation: invert, then add one.
fn neg_bits(a: &Bits) -> Bits {
    let mut r: Bits = a.iter().map(|x| !x).collect();
    let mut carry = true;
    for bit in r.iter_mut() {
        let sum = *bit as u32 + carry as u32;
        *bit = sum & 1 == 1;
        carry = sum > 1;
    }
    r
}

/// Fixed-width addition modulo 2^w.
fn add_bits(a: &Bits, b: &Bits) -> Bits {
    let mut r = Vec::with_capacity(a.len());
    let mut carry = false;
    for i in 0..a.len() {
        let sum = a[i] as u32 + b[i] as u32 + carry as u32;
        r.push(sum & 1 == 1);
        carry = sum > 1;
    }
    r
}

fn sub_bits(a: &mut Bits, b: &Bits) {
    let mut borrow = false;
    for i in 0..a.len() {
        let d = a[i] as u32 + 2 - b[i] as u32 - borrow as u32;
        a[i] = (d & 1) == 1;
        borrow = d <= 1;
    }
}

/// Schoolbook long division: `a = q * b + r`, all `w` bits; `b` must be nonzero.
fn divmod_bits(a: &Bits, b: &Bits) -> (Bits, Bits) {
    let w = a.len();
    let mut r = vec![false; w];
    let mut q = vec![false; w];
    for i in (0..w).rev() {
        for j in (1..w).rev() {
            r[j] = r[j - 1];
        }
        r[0] = a[i];
        if ge_bits(&r, b) {
            sub_bits(&mut r, b);
            q[i] = true;
        }
    }
    (q, r)
}

fn is_neg(a: &Bits) -> bool {
    a[a.len() - 1]
}

fn abs_bits(a: &Bits) -> Bits {
    if is_neg(a) {
        neg_bits(a)
    } else {
        a.clone()
    }
}

/// Compare an exact integer amount with the width as a number of any size.
fn amount_at_least_width(k: &Integer, width: u32) -> bool {
    k.cmp(&Integer::from(width as i64)).is_ge()
}

// --- the plain reference implementations ---

fn ref_not(a: &Bits) -> Bits {
    a.iter().map(|x| !x).collect()
}

fn ref_and(a: &Bits, b: &Bits) -> Bits {
    a.iter().zip(b).map(|(x, y)| *x && *y).collect()
}

fn ref_or(a: &Bits, b: &Bits) -> Bits {
    a.iter().zip(b).map(|(x, y)| *x || *y).collect()
}

fn ref_xor(a: &Bits, b: &Bits) -> Bits {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn ref_comp(a: &Bits, b: &Bits) -> Bits {
    vec![a == b]
}

fn ref_concat(a: &Bits, b: &Bits) -> Bits {
    b.iter().chain(a).cloned().collect()
}

fn ref_extract(a: &Bits, high: u32, low: u32) -> Bits {
    a[low as usize..=high as usize].to_vec()
}

fn ref_zero_extend(a: &Bits, k: u32) -> Bits {
    let mut r = a.clone();
    r.extend(std::iter::repeat_n(false, k as usize));
    r
}

fn ref_sign_extend(a: &Bits, k: u32) -> Bits {
    let top = a[a.len() - 1];
    let mut r = a.clone();
    r.extend(std::iter::repeat_n(top, k as usize));
    r
}

fn ref_repeat(a: &Bits, k: u32) -> Bits {
    (0..k).flat_map(|_| a.clone()).collect()
}

fn ref_rotate_left(a: &Bits, k: u32) -> Bits {
    let w = a.len();
    let s = (k as usize) % w;
    a[w - s..]
        .iter()
        .chain(a[..w - s].iter())
        .cloned()
        .collect()
}

fn ref_rotate_right(a: &Bits, k: u32) -> Bits {
    let w = a.len();
    let s = (k as usize) % w;
    a[s..].iter().chain(a[..s].iter()).cloned().collect()
}

fn ref_shl(a: &Bits, k: &Integer) -> Bits {
    let w = a.len() as u32;
    if amount_at_least_width(k, w) {
        return vec![false; w as usize];
    }
    let s = k.to_u64().expect("k < w <= 257") as usize;
    let mut r = vec![false; w as usize];
    r[s..].copy_from_slice(&a[..a.len() - s]);
    r
}

fn ref_lshr(a: &Bits, k: &Integer) -> Bits {
    let w = a.len() as u32;
    if amount_at_least_width(k, w) {
        return vec![false; w as usize];
    }
    let s = k.to_u64().expect("k < w <= 257") as usize;
    let mut r = vec![false; w as usize];
    r[..a.len() - s].copy_from_slice(&a[s..]);
    r
}

fn ref_ashr(a: &Bits, k: &Integer) -> Bits {
    let w = a.len() as u32;
    let top = a[a.len() - 1];
    if amount_at_least_width(k, w) {
        return vec![top; w as usize];
    }
    let s = k.to_u64().expect("k < w <= 257") as usize;
    let mut r = vec![false; w as usize];
    r[..a.len() - s].copy_from_slice(&a[s..]);
    for i in r.len() - s..r.len() {
        r[i] = top;
    }
    r
}

fn ref_udiv(a: &Bits, b: &Bits) -> Bits {
    if is_zero(b) {
        all_true(a.len() as u32)
    } else {
        divmod_bits(a, b).0
    }
}

fn ref_sdiv(a: &Bits, b: &Bits) -> Bits {
    if is_zero(b) {
        return if is_neg(a) {
            // neg(all ones) is one.
            neg_bits(&all_true(a.len() as u32))
        } else {
            all_true(a.len() as u32)
        };
    }
    let q = divmod_bits(&abs_bits(a), &abs_bits(b)).0;
    if is_neg(a) == is_neg(b) {
        q
    } else {
        neg_bits(&q)
    }
}

fn ref_srem(a: &Bits, b: &Bits) -> Bits {
    let r = if is_zero(b) {
        abs_bits(a)
    } else {
        divmod_bits(&abs_bits(a), &abs_bits(b)).1
    };
    if is_neg(a) {
        neg_bits(&r)
    } else {
        r
    }
}

fn ref_smod(a: &Bits, b: &Bits) -> Bits {
    let u = if is_zero(b) {
        abs_bits(a)
    } else {
        divmod_bits(&abs_bits(a), &abs_bits(b)).1
    };
    if is_zero(&u) {
        return vec![false; a.len()];
    }
    match (is_neg(a), is_neg(b)) {
        (false, false) => u,
        (true, false) => add_bits(&neg_bits(&u), b),
        (false, true) => add_bits(&u, b),
        (true, true) => neg_bits(&u),
    }
}

// --- the kernel cross-check harness ---

fn kernel_word(
    w: u32,
    kind: BvKind,
    payload: BvPayload,
    a: &Integer,
    b: Option<&Integer>,
    result_width: u32,
    expected: &Bits,
) {
    check_word_int(
        |cb| {
            let na = cb.const_word_int(w, a.clone());
            match b {
                None => cb.op(
                    kind,
                    BvSort::BitVec {
                        width: result_width,
                    },
                    &[na],
                    payload,
                ),
                Some(bb) => {
                    let nb = cb.const_word_int(w, bb.clone());
                    cb.op(
                        kind,
                        BvSort::BitVec {
                            width: result_width,
                        },
                        &[na, nb],
                        payload,
                    )
                }
            }
        },
        result_width,
        int_from_bits(expected),
    );
}

fn next_u64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E3779B97F4A7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
    z ^ (z >> 31)
}

/// A uniform value in [0, 2^width) from the seeded stream.
fn wide_value(state: &mut u64, width: u32) -> Integer {
    let mut v = Integer::from(0i64);
    let mut i = 0u32;
    while i < width {
        let take = std::cmp::min(64u32, width - i);
        let chunk = next_u64(state) >> (64 - take);
        v += Integer::from(chunk) << i;
        i += take;
    }
    v
}

const WIDE_WIDTHS: [u32; 5] = [63, 64, 65, 100, 257];
const SEED: u64 = 0x9E3779B97F4A7C15;

#[test]
fn the_bitwise_kinds_match_the_bit_list_reference() {
    let mut count = 0usize;
    for w in 1..=4u32 {
        let top = 1u64 << w;
        for a in 0..top {
            for b in 0..top {
                let av = Integer::from(a);
                let bv = Integer::from(b);
                let ab = int_bits(&av, w);
                let bb = int_bits(&bv, w);
                kernel_word(
                    w,
                    BvKind::BvNot,
                    BvPayload::None,
                    &av,
                    None,
                    w,
                    &ref_not(&ab),
                );
                kernel_word(
                    w,
                    BvKind::BvAnd,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_and(&ab, &bb),
                );
                kernel_word(
                    w,
                    BvKind::BvOr,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_or(&ab, &bb),
                );
                kernel_word(
                    w,
                    BvKind::BvXor,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_xor(&ab, &bb),
                );
                kernel_word(
                    w,
                    BvKind::BvNand,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_not(&ref_and(&ab, &bb)),
                );
                kernel_word(
                    w,
                    BvKind::BvNor,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_not(&ref_or(&ab, &bb)),
                );
                kernel_word(
                    w,
                    BvKind::BvXnor,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    w,
                    &ref_not(&ref_xor(&ab, &bb)),
                );
                kernel_word(
                    w,
                    BvKind::BvComp,
                    BvPayload::None,
                    &av,
                    Some(&bv),
                    1,
                    &ref_comp(&ab, &bb),
                );
                count += 8;
            }
        }
    }
    let mut state = SEED;
    for &w in &WIDE_WIDTHS {
        for _ in 0..500 {
            let a = wide_value(&mut state, w);
            let b = wide_value(&mut state, w);
            let ab = int_bits(&a, w);
            let bb = int_bits(&b, w);
            kernel_word(
                w,
                BvKind::BvNot,
                BvPayload::None,
                &a,
                None,
                w,
                &ref_not(&ab),
            );
            kernel_word(
                w,
                BvKind::BvAnd,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_and(&ab, &bb),
            );
            kernel_word(
                w,
                BvKind::BvOr,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_or(&ab, &bb),
            );
            kernel_word(
                w,
                BvKind::BvXor,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_xor(&ab, &bb),
            );
            kernel_word(
                w,
                BvKind::BvNand,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_not(&ref_and(&ab, &bb)),
            );
            kernel_word(
                w,
                BvKind::BvNor,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_not(&ref_or(&ab, &bb)),
            );
            kernel_word(
                w,
                BvKind::BvXnor,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_not(&ref_xor(&ab, &bb)),
            );
            kernel_word(
                w,
                BvKind::BvComp,
                BvPayload::None,
                &a,
                Some(&b),
                1,
                &ref_comp(&ab, &bb),
            );
            count += 8;
        }
    }
    // widths 1..=4 all pairs: 8 * (4 + 16 + 64 + 256) = 2720; wide: 500 * 5 * 8 = 20000.
    assert_eq!(count, 2720 + 20000, "the cross-check case count");
}

#[test]
fn the_shape_kinds_match_the_bit_list_reference() {
    let mut count = 0usize;
    for wa in 1..=4u32 {
        for wb in 1..=4u32 {
            for a in 0..(1u64 << wa) {
                for b in 0..(1u64 << wb) {
                    let av = Integer::from(a);
                    let bv = Integer::from(b);
                    let ab = int_bits(&av, wa);
                    let bb = int_bits(&bv, wb);
                    check_word_int(
                        |cb| {
                            let na = cb.const_word_int(wa, av.clone());
                            let nb = cb.const_word_int(wb, bv.clone());
                            cb.op(
                                BvKind::Concat,
                                BvSort::BitVec { width: wa + wb },
                                &[na, nb],
                                BvPayload::None,
                            )
                        },
                        wa + wb,
                        int_from_bits(&ref_concat(&ab, &bb)),
                    );
                    count += 1;
                }
            }
        }
    }
    for w in 1..=4u32 {
        for high in (0..w).rev() {
            for low in 0..=high {
                for a in 0..(1u64 << w) {
                    let av = Integer::from(a);
                    let ab = int_bits(&av, w);
                    kernel_word(
                        w,
                        BvKind::Extract,
                        BvPayload::Extract { high, low },
                        &av,
                        None,
                        high - low + 1,
                        &ref_extract(&ab, high, low),
                    );
                    count += 1;
                }
            }
        }
        for k in 1..=4u32 {
            for a in 0..(1u64 << w) {
                let av = Integer::from(a);
                let ab = int_bits(&av, w);
                kernel_word(
                    w,
                    BvKind::ZeroExtend,
                    BvPayload::ExtendAmount(k),
                    &av,
                    None,
                    w + k,
                    &ref_zero_extend(&ab, k),
                );
                kernel_word(
                    w,
                    BvKind::SignExtend,
                    BvPayload::ExtendAmount(k),
                    &av,
                    None,
                    w + k,
                    &ref_sign_extend(&ab, k),
                );
                kernel_word(
                    w,
                    BvKind::Repeat,
                    BvPayload::RepeatCount(k),
                    &av,
                    None,
                    w * k,
                    &ref_repeat(&ab, k),
                );
                count += 3;
            }
        }
        for k in 0..(2 * w) {
            for a in 0..(1u64 << w) {
                let av = Integer::from(a);
                let ab = int_bits(&av, w);
                kernel_word(
                    w,
                    BvKind::RotateLeft,
                    BvPayload::RotateAmount(k),
                    &av,
                    None,
                    w,
                    &ref_rotate_left(&ab, k),
                );
                kernel_word(
                    w,
                    BvKind::RotateRight,
                    BvPayload::RotateAmount(k),
                    &av,
                    None,
                    w,
                    &ref_rotate_right(&ab, k),
                );
                count += 2;
            }
        }
    }
    let mut state = SEED ^ 0x51_7C;
    for &w in &WIDE_WIDTHS {
        for _ in 0..500 {
            let a = wide_value(&mut state, w);
            let ab = int_bits(&a, w);
            let b = wide_value(&mut state, w);
            let bb = int_bits(&b, w);
            check_word_int(
                |cb| {
                    let na = cb.const_word_int(w, a.clone());
                    let nb = cb.const_word_int(w, b.clone());
                    cb.op(
                        BvKind::Concat,
                        BvSort::BitVec { width: 2 * w },
                        &[na, nb],
                        BvPayload::None,
                    )
                },
                2 * w,
                int_from_bits(&ref_concat(&ab, &bb)),
            );
            let high = (next_u64(&mut state) % w as u64) as u32;
            let low = (next_u64(&mut state) % (high as u64 + 1)) as u32;
            kernel_word(
                w,
                BvKind::Extract,
                BvPayload::Extract { high, low },
                &a,
                None,
                high - low + 1,
                &ref_extract(&ab, high, low),
            );
            let k = (1 + next_u64(&mut state) % w as u64) as u32;
            kernel_word(
                w,
                BvKind::ZeroExtend,
                BvPayload::ExtendAmount(k),
                &a,
                None,
                w + k,
                &ref_zero_extend(&ab, k),
            );
            kernel_word(
                w,
                BvKind::SignExtend,
                BvPayload::ExtendAmount(k),
                &a,
                None,
                w + k,
                &ref_sign_extend(&ab, k),
            );
            kernel_word(
                w,
                BvKind::Repeat,
                BvPayload::RepeatCount(k),
                &a,
                None,
                w * k,
                &ref_repeat(&ab, k),
            );
            let rk = (next_u64(&mut state) % (2 * w) as u64) as u32;
            kernel_word(
                w,
                BvKind::RotateLeft,
                BvPayload::RotateAmount(rk),
                &a,
                None,
                w,
                &ref_rotate_left(&ab, rk),
            );
            kernel_word(
                w,
                BvKind::RotateRight,
                BvPayload::RotateAmount(rk),
                &a,
                None,
                w,
                &ref_rotate_right(&ab, rk),
            );
            count += 7;
        }
    }
    // concat pairs 30^2 = 900; extract 222; extend 360; rotate 392; wide 500 * 5 * 7.
    assert_eq!(
        count,
        900 + 222 + 360 + 392 + 17500,
        "the cross-check case count"
    );
}

#[test]
fn the_shift_kinds_match_the_bit_list_reference() {
    let mut count = 0usize;
    for w in 1..=4u32 {
        for a in 0..(1u64 << w) {
            let av = Integer::from(a);
            let ab = int_bits(&av, w);
            for k in 0..(1u64 << w) {
                let kval = Integer::from(k);
                kernel_word(
                    w,
                    BvKind::BvShl,
                    BvPayload::None,
                    &av,
                    Some(&kval),
                    w,
                    &ref_shl(&ab, &kval),
                );
                kernel_word(
                    w,
                    BvKind::Bvlshr,
                    BvPayload::None,
                    &av,
                    Some(&kval),
                    w,
                    &ref_lshr(&ab, &kval),
                );
                kernel_word(
                    w,
                    BvKind::BvAshr,
                    BvPayload::None,
                    &av,
                    Some(&kval),
                    w,
                    &ref_ashr(&ab, &kval),
                );
                count += 3;
            }
            // The amount equal to the width: the "k >= w" rule, not "k modulo w".
            let kval = Integer::from(w);
            kernel_word(
                w,
                BvKind::BvShl,
                BvPayload::None,
                &av,
                Some(&kval),
                w,
                &ref_shl(&ab, &kval),
            );
            kernel_word(
                w,
                BvKind::Bvlshr,
                BvPayload::None,
                &av,
                Some(&kval),
                w,
                &ref_lshr(&ab, &kval),
            );
            kernel_word(
                w,
                BvKind::BvAshr,
                BvPayload::None,
                &av,
                Some(&kval),
                w,
                &ref_ashr(&ab, &kval),
            );
            count += 3;
        }
    }
    let mut state = SEED ^ 0x2A_4C;
    for &w in &WIDE_WIDTHS {
        for _ in 0..500 {
            let a = wide_value(&mut state, w);
            let ab = int_bits(&a, w);
            let kval = wide_value(&mut state, w);
            kernel_word(
                w,
                BvKind::BvShl,
                BvPayload::None,
                &a,
                Some(&kval),
                w,
                &ref_shl(&ab, &kval),
            );
            kernel_word(
                w,
                BvKind::Bvlshr,
                BvPayload::None,
                &a,
                Some(&kval),
                w,
                &ref_lshr(&ab, &kval),
            );
            kernel_word(
                w,
                BvKind::BvAshr,
                BvPayload::None,
                &a,
                Some(&kval),
                w,
                &ref_ashr(&ab, &kval),
            );
            count += 3;
        }
    }
    // widths 1..=4: 3 * (4 + 16 + 64 + 256) + 3 * (2 + 4 + 8 + 16); wide 500 * 5 * 3.
    assert_eq!(count, 3 * 340 + 90 + 7500, "the cross-check case count");
}

#[test]
fn the_division_kinds_match_the_bit_list_reference() {
    let mut count = 0usize;
    for w in 1..=4u32 {
        for a in 0..(1u64 << w) {
            for b in 0..(1u64 << w) {
                let av = Integer::from(a);
                let bv = Integer::from(b);
                let ab = int_bits(&av, w);
                let bb = int_bits(&bv, w);
                let (q, r) = if is_zero(&bb) {
                    (vec![false; w as usize], ab.clone())
                } else {
                    divmod_bits(&ab, &bb)
                };
                let udiv = if is_zero(&bb) { all_true(w) } else { q.clone() };
                let urem = if is_zero(&bb) { ab.clone() } else { r.clone() };
                let (qa, ra) = if is_zero(&bb) {
                    (vec![false; w as usize], abs_bits(&ab))
                } else {
                    divmod_bits(&abs_bits(&ab), &abs_bits(&bb))
                };
                let sdiv = if is_zero(&bb) {
                    if is_neg(&ab) {
                        neg_bits(&all_true(w))
                    } else {
                        all_true(w)
                    }
                } else if is_neg(&ab) == is_neg(&bb) {
                    qa.clone()
                } else {
                    neg_bits(&qa)
                };
                let srem = if is_neg(&ab) {
                    neg_bits(&ra)
                } else {
                    ra.clone()
                };
                let smod = if is_zero(&ra) {
                    vec![false; w as usize]
                } else {
                    match (is_neg(&ab), is_neg(&bb)) {
                        (false, false) => ra.clone(),
                        (true, false) => add_bits(&neg_bits(&ra), &bb),
                        (false, true) => add_bits(&ra, &bb),
                        (true, true) => neg_bits(&ra),
                    }
                };
                kernel_word(w, BvKind::BvUdiv, BvPayload::None, &av, Some(&bv), w, &udiv);
                kernel_word(w, BvKind::BvUrem, BvPayload::None, &av, Some(&bv), w, &urem);
                kernel_word(w, BvKind::BvSdiv, BvPayload::None, &av, Some(&bv), w, &sdiv);
                kernel_word(w, BvKind::BvSrem, BvPayload::None, &av, Some(&bv), w, &srem);
                kernel_word(w, BvKind::BvSmod, BvPayload::None, &av, Some(&bv), w, &smod);
                count += 5;
            }
        }
    }
    let mut state = SEED ^ 0xC0_FFEE;
    for &w in &WIDE_WIDTHS {
        for _ in 0..500 {
            let a = wide_value(&mut state, w);
            let b = wide_value(&mut state, w);
            let ab = int_bits(&a, w);
            let bb = int_bits(&b, w);
            kernel_word(
                w,
                BvKind::BvUdiv,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_udiv(&ab, &bb),
            );
            let urem = if is_zero(&bb) {
                ab.clone()
            } else {
                divmod_bits(&ab, &bb).1
            };
            kernel_word(w, BvKind::BvUrem, BvPayload::None, &a, Some(&b), w, &urem);
            kernel_word(
                w,
                BvKind::BvSdiv,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_sdiv(&ab, &bb),
            );
            kernel_word(
                w,
                BvKind::BvSrem,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_srem(&ab, &bb),
            );
            kernel_word(
                w,
                BvKind::BvSmod,
                BvPayload::None,
                &a,
                Some(&b),
                w,
                &ref_smod(&ab, &bb),
            );
            count += 5;
        }
    }
    // widths 1..=4: 5 * (4 + 16 + 64 + 256); wide 500 * 5 * 5.
    assert_eq!(count, 5 * 340 + 12500, "the cross-check case count");
}
