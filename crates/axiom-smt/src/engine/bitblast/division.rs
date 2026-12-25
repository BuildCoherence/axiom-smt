//! The division family as word circuits over the append-only AIG: the
//! restoring shift-and-subtract divider, built once, and the five SMT division
//! operators over it. Bits are least significant first; the dividend is a and
//! the divisor is b. A zero divisor needs no special case in any operator.

use crate::engine::aig::{Aig, AigLit};

use super::{
    add, check_widths, ite, negate, or, reserve_word_edges, sign, sub_borrow, xor, Word, WordError,
};

/// The restoring divider: the quotient and remainder of the unsigned division
/// of a by b, built over the graph. The running remainder r is below b (or b is
/// 0) before each step; the shifted remainder is 2 to the width times the top
/// bit plus s, and it reaches b exactly when the top bit is set or s does not
/// borrow. With b = 0 every quotient bit is set and the remainder is the
/// dividend, the standard's zero-divisor rule.
fn core(aig: &mut Aig, a: &Word, b: &Word) -> Result<(Word, Word), WordError> {
    let w = a.width() as usize;
    let mut q = reserve_word_edges(w)?;
    q.extend(std::iter::repeat_n(AigLit::FALSE, w));
    let mut r = reserve_word_edges(w)?;
    r.extend(std::iter::repeat_n(AigLit::FALSE, w));
    for i in (0..w).rev() {
        let top = r[w - 1];
        let mut s = reserve_word_edges(w)?;
        s.push(a.bit(i));
        for j in 1..w {
            s.push(r[j - 1]);
        }
        let s_word = Word::of(s);
        let (d, borrow) = sub_borrow(aig, &s_word, b, AigLit::FALSE)?;
        let q_i = or(aig, top, borrow.negate());
        q[i] = q_i;
        for j in 0..w {
            r[j] = ite(aig, q_i, d[j], s_word.bit(j));
        }
    }
    Ok((Word::of(q), Word::of(r)))
}

/// The word's absolute value, selecting the two's-complement negation when its
/// sign bit is set.
fn absolute(aig: &mut Aig, sign_bit: AigLit, word: &Word) -> Result<Word, WordError> {
    let negated = negate(aig, word)?;
    let mut bits = reserve_word_edges(word.width() as usize)?;
    for j in 0..word.width() as usize {
        bits.push(ite(aig, sign_bit, negated.bit(j), word.bit(j)));
    }
    Ok(Word::of(bits))
}

/// The unsigned quotient of a divided by b.
pub(crate) fn bvudiv(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    core(aig, a, b).map(|(q, _)| q)
}

/// The unsigned remainder of a divided by b.
pub(crate) fn bvurem(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    core(aig, a, b).map(|(_, r)| r)
}

/// The signed quotient: the quotient of the magnitudes, negated when the signs
/// differ.
pub(crate) fn bvsdiv(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let sa = sign(a);
    let sb = sign(b);
    let abs_a = absolute(aig, sa, a)?;
    let abs_b = absolute(aig, sb, b)?;
    let (q, _) = core(aig, &abs_a, &abs_b)?;
    let negated = negate(aig, &q)?;
    let diff = xor(aig, sa, sb);
    let mut bits = reserve_word_edges(q.width() as usize)?;
    for j in 0..q.width() as usize {
        bits.push(ite(aig, diff, negated.bit(j), q.bit(j)));
    }
    Ok(Word::of(bits))
}

/// The signed remainder: the remainder of the magnitudes, signed by the
/// dividend.
pub(crate) fn bvsrem(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let sa = sign(a);
    let sb = sign(b);
    let abs_a = absolute(aig, sa, a)?;
    let abs_b = absolute(aig, sb, b)?;
    let (_, r) = core(aig, &abs_a, &abs_b)?;
    let negated = negate(aig, &r)?;
    let mut bits = reserve_word_edges(r.width() as usize)?;
    for j in 0..r.width() as usize {
        bits.push(ite(aig, sa, negated.bit(j), r.bit(j)));
    }
    Ok(Word::of(bits))
}

/// The signed modulus: the bvsrem result, which stays zero, otherwise carries
/// the divisor's sign; when the signs differ and the remainder is nonzero the
/// divisor is added.
pub(crate) fn bvsmod(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let sa = sign(a);
    let sb = sign(b);
    let abs_a = absolute(aig, sa, a)?;
    let abs_b = absolute(aig, sb, b)?;
    let (_, r) = core(aig, &abs_a, &abs_b)?;
    let negated = negate(aig, &r)?;
    let mut base_bits = reserve_word_edges(r.width() as usize)?;
    for j in 0..r.width() as usize {
        base_bits.push(ite(aig, sa, negated.bit(j), r.bit(j)));
    }
    let base = Word::of(base_bits);
    let nz = (0..r.width() as usize).fold(AigLit::FALSE, |acc, j| or(aig, acc, r.bit(j)));
    let diff = xor(aig, sa, sb);
    let adj = aig.and(diff, nz);
    let sum = add(aig, &base, b)?;
    let mut bits = reserve_word_edges(base.width() as usize)?;
    for j in 0..base.width() as usize {
        bits.push(ite(aig, adj, sum.bit(j), base.bit(j)));
    }
    Ok(Word::of(bits))
}

// The circuits have no feature-gated code, so the certified suites alone run these two sweeps.
#[cfg(all(test, feature = "certify"))]
#[path = "division_table_tests.rs"]
mod table_tests;

#[cfg(all(test, feature = "certify"))]
#[path = "division_reference_tests.rs"]
mod reference_tests;

#[cfg(test)]
#[path = "division_gates_tests.rs"]
mod gates_tests;

#[cfg(test)]
#[path = "division_circuits_tests.rs"]
mod circuits_tests;

#[cfg(test)]
#[path = "division_overflow_tests.rs"]
mod overflow_tests;
