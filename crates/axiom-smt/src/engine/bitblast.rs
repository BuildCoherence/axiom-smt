//! Word-level bit-vector circuits over the append-only AIG: addition,
//! subtraction, negation, equality, pairwise distinctness, the eight unsigned
//! and signed comparisons, the overflow predicates of those operations, the
//! bitwise operations, and the shape operations: concatenation, extraction,
//! repetition, extension, and rotation. A word is a non-empty sequence of
//! graph edges, least significant bit first; its length is its width.

use crate::engine::aig::{Aig, AigLit};

pub(crate) mod division;
#[allow(
    unused_imports,
    reason = "The composed path consumes the division circuits next; until then only tests call them."
)]
pub(crate) use division::{bvsdiv, bvsmod, bvsrem, bvudiv, bvurem};

/// One word: a non-empty sequence of graph edges, least significant bit
/// first; its length is its width.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Word {
    bits: Vec<AigLit>,
}

/// A width or word refusal; a refusal builds no gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WordError {
    /// The width is zero.
    Empty,
    /// Two operands of different widths.
    WidthMismatch { left: u32, right: u32 },
    /// The width, after a checked extension, overflows the width's type.
    WidthTooLarge,
    /// An index at or beyond the word's width.
    IndexOutOfRange { width: u32, index: u32 },
    /// The upper index below the lower index.
    InvertedRange { upper: u32, lower: u32 },
    /// An allocation failed before the word was built; a controlled stop, not a refusal.
    AllocationFailed,
}

impl Word {
    /// Checked construction: the width fits the width's type and is at least one.
    pub(crate) fn new(bits: Vec<AigLit>) -> Result<Self, WordError> {
        if bits.is_empty() {
            return Err(WordError::Empty);
        }
        if bits.len() > u32::MAX as usize {
            return Err(WordError::WidthTooLarge);
        }
        Ok(Self::of(bits))
    }

    /// Construction after the caller has checked the width.
    const fn of(bits: Vec<AigLit>) -> Self {
        Word { bits }
    }

    /// The word's width.
    pub(crate) fn width(&self) -> u32 {
        self.bits.len() as u32
    }

    /// The bit `index` from the least significant, `index` below the width.
    pub(crate) fn bit(&self, index: usize) -> AigLit {
        self.bits[index]
    }
}

/// Reserve `width` edges for a freshly built word; fails closed on allocation
/// failure. The enclosing graph check (or the session-level composition)
/// surfaces the stop reason — this never panics.
pub(crate) fn reserve_word_edges(width: usize) -> Result<Vec<AigLit>, WordError> {
    let mut bits = Vec::new();
    bits.try_reserve_exact(width)
        .map_err(|_| WordError::AllocationFailed)?;
    Ok(bits)
}

/// A fresh `width`-bit word's edges, all set to `lit`; fails closed on
/// allocation failure.
fn constant_edges(width: usize, lit: AigLit) -> Result<Vec<AigLit>, WordError> {
    let mut bits = reserve_word_edges(width)?;
    bits.extend(std::iter::repeat_n(lit, width));
    Ok(bits)
}

fn check_widths(a: &Word, b: &Word) -> Result<(), WordError> {
    if a.width() != b.width() {
        return Err(WordError::WidthMismatch {
            left: a.width(),
            right: b.width(),
        });
    }
    Ok(())
}

/// A word of constant edges: `value` in the word's low bits, zero above;
/// the value type holds 64 bits, so a wider width adds zero bits and
/// truncates nothing.
pub(crate) fn const_word(value: u64, width: u32) -> Result<Word, WordError> {
    if width == 0 {
        return Err(WordError::Empty);
    }
    let masked = if width < 64 {
        value & ((1u64 << width) - 1)
    } else {
        value
    };
    let mut bits = reserve_word_edges(width as usize)?;
    for i in 0..width as u64 {
        if i < 64 && (masked >> i) & 1 == 1 {
            bits.push(AigLit::TRUE);
        } else {
            bits.push(AigLit::FALSE);
        }
    }
    Ok(Word::of(bits))
}

/// A word of `width` fresh graph inputs, least significant first.
pub(crate) fn input_word(aig: &mut Aig, width: u32) -> Result<Word, WordError> {
    if width == 0 {
        return Err(WordError::Empty);
    }
    let mut bits = reserve_word_edges(width as usize)?;
    for _ in 0..width {
        bits.push(aig.new_input());
    }
    Ok(Word::of(bits))
}

/// The OR of two edges from the graph's and() and edge negation.
fn or(aig: &mut Aig, a: AigLit, b: AigLit) -> AigLit {
    aig.and(a.negate(), b.negate()).negate()
}

/// The XOR of two edges.
fn xor(aig: &mut Aig, a: AigLit, b: AigLit) -> AigLit {
    let with_b = aig.and(a, b.negate());
    let without_b = aig.and(a.negate(), b);
    or(aig, with_b, without_b)
}

/// The if-then-else of the condition between the branches.
fn ite(aig: &mut Aig, c: AigLit, x: AigLit, y: AigLit) -> AigLit {
    let with_c = aig.and(c, x);
    let without_c = aig.and(c.negate(), y);
    or(aig, with_c, without_c)
}

/// One full adder stage: the sum bit and the carry out.
fn full_adder(aig: &mut Aig, a: AigLit, b: AigLit, cin: AigLit) -> (AigLit, AigLit) {
    let ab = xor(aig, a, b);
    let sum = xor(aig, ab, cin);
    let a_or_b = or(aig, a, b);
    let a_and_b = aig.and(a, b);
    let cout = ite(aig, cin, a_or_b, a_and_b);
    (sum, cout)
}

/// The ripple carry of (a + b + cin), least significant bit first, with the
/// carry out.
fn add_carry(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
    cin: AigLit,
) -> Result<(Vec<AigLit>, AigLit), WordError> {
    let width = a.width() as usize;
    let mut bits = reserve_word_edges(width)?;
    let mut carry = cin;
    for i in 0..width {
        let (sum, cout) = full_adder(aig, a.bit(i), b.bit(i), carry);
        bits.push(sum);
        carry = cout;
    }
    Ok((bits, carry))
}

/// The ripple borrow of (a - b - cin), least significant bit first, with the
/// borrow out.
fn sub_borrow(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
    cin: AigLit,
) -> Result<(Vec<AigLit>, AigLit), WordError> {
    let width = a.width() as usize;
    let mut bits = reserve_word_edges(width)?;
    let mut borrow = cin;
    for i in 0..width {
        let (ai, bi) = (a.bit(i), b.bit(i));
        let bi_plus_borrow = xor(aig, bi, borrow);
        let bit = xor(aig, ai, bi_plus_borrow);
        borrow = borrow_step(aig, ai, bi, borrow);
        bits.push(bit);
    }
    Ok((bits, borrow))
}

fn borrow_step(aig: &mut Aig, a: AigLit, b: AigLit, borrow: AigLit) -> AigLit {
    let b_and_borrow = aig.and(b, borrow);
    let b_or_borrow = or(aig, b, borrow);
    ite(aig, a, b_and_borrow, b_or_borrow)
}

fn borrow_out(aig: &mut Aig, a: &Word, b: &Word) -> AigLit {
    let mut borrow = AigLit::FALSE;
    for bit in 0..a.width() as usize {
        borrow = borrow_step(aig, a.bit(bit), b.bit(bit), borrow);
    }
    borrow
}

/// The word's sign bit.
fn sign(word: &Word) -> AigLit {
    word.bit((word.width() - 1) as usize)
}

/// The sum of the words, modulo 2 to the width's power.
pub(crate) fn add(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    Ok(Word::of(add_carry(aig, a, b, AigLit::FALSE)?.0))
}

/// The difference of the words, modulo 2 to the width's power.
pub(crate) fn sub(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    Ok(Word::of(sub_borrow(aig, a, b, AigLit::FALSE)?.0))
}

/// The two's complement negation of the word, modulo 2 to the width's power.
pub(crate) fn negate(aig: &mut Aig, a: &Word) -> Result<Word, WordError> {
    let zero = const_word(0, a.width())?;
    Ok(Word::of(sub_borrow(aig, &zero, a, AigLit::FALSE)?.0))
}

/// The choice of the branches under the condition: the bit j of the result
/// is the one-bit choice of the condition between the branches' bit j, j = 0
/// first; nothing is shared between the bits, and no special case is made for
/// a constant condition or equal branches - the graph's own folding of
/// constant inputs is all there is.
#[allow(
    dead_code,
    reason = "The word-level choice's first consumer is built in a later unit."
)]
pub(crate) fn choose(
    aig: &mut Aig,
    condition: AigLit,
    then: &Word,
    otherwise: &Word,
) -> Result<Word, WordError> {
    check_widths(then, otherwise)?;
    let width = then.width() as usize;
    let mut bits = reserve_word_edges(width)?;
    for j in 0..width {
        bits.push(ite(aig, condition, then.bit(j), otherwise.bit(j)));
    }
    Ok(Word::of(bits))
}

/// True when the words are bitwise equal.
pub(crate) fn equal(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let width = a.width() as usize;
    let mut any_different = AigLit::FALSE;
    for i in 0..width {
        let different = xor(aig, a.bit(i), b.bit(i));
        any_different = or(aig, any_different, different);
    }
    Ok(any_different.negate())
}

/// True when every pair of the words is different.
pub(crate) fn distinct(aig: &mut Aig, words: &[Word]) -> Result<AigLit, WordError> {
    if words.len() < 2 {
        return Ok(AigLit::TRUE);
    }
    let width = words[0].width();
    for word in &words[1..] {
        if word.width() != width {
            return Err(WordError::WidthMismatch {
                left: width,
                right: word.width(),
            });
        }
    }
    let mut all_different = AigLit::TRUE;
    for i in 0..words.len() {
        for j in (i + 1)..words.len() {
            let pair_different = equal(aig, &words[i], &words[j])?.negate();
            all_different = aig.and(all_different, pair_different);
        }
    }
    Ok(all_different)
}

/// Unsigned less-than: the borrow out of the difference.
pub(crate) fn bvult(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    Ok(borrow_out(aig, a, b))
}

/// Unsigned less-or-equal.
pub(crate) fn bvule(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvult(aig, b, a).map(|less| less.negate())
}

/// Unsigned greater-than: unsigned less-than with the operands swapped.
pub(crate) fn bvugt(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvult(aig, b, a)
}

/// Unsigned greater-or-equal: the negation of unsigned less-than.
pub(crate) fn bvuge(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvult(aig, a, b).map(|less| less.negate())
}

/// Signed less-than: when the signs differ, the negative operand is less.
pub(crate) fn bvslt(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let signs_differ = xor(aig, sign(a), sign(b));
    let less_unsigned = bvult(aig, a, b)?;
    Ok(ite(aig, signs_differ, sign(a), less_unsigned))
}

/// Signed less-or-equal.
pub(crate) fn bvsle(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvslt(aig, b, a).map(|less| less.negate())
}

/// Signed greater-than: signed less-than with the operands swapped.
pub(crate) fn bvsgt(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvslt(aig, b, a)
}

/// Signed greater-or-equal: the negation of signed less-than.
pub(crate) fn bvsge(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    bvslt(aig, a, b).map(|less| less.negate())
}

/// Negation overflow: the word is the minimum signed value, its sign bit set
/// and every other bit clear.
pub(crate) fn neg_overflow(aig: &mut Aig, a: &Word) -> AigLit {
    let width = a.width() as usize;
    let mut all = sign(a);
    for i in 0..width - 1 {
        all = aig.and(all, a.bit(i).negate());
    }
    all
}

/// Unsigned addition overflow: the carry out of the sum.
pub(crate) fn add_unsigned_overflow(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    Ok(add_carry(aig, a, b, AigLit::FALSE)?.1)
}

/// Signed addition overflow: same-sign operands producing a result of the
/// opposite sign.
pub(crate) fn add_signed_overflow(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let sum = add(aig, a, b)?;
    let sr = sign(&sum);
    let same_negative = ite(aig, sign(b), sr.negate(), AigLit::FALSE);
    let same_positive = ite(aig, sign(b), AigLit::FALSE, sr);
    Ok(ite(aig, sign(a), same_negative, same_positive))
}

/// Unsigned subtraction overflow: the exact difference is negative, the borrow
/// out of the difference.
pub(crate) fn sub_unsigned_overflow(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    Ok(borrow_out(aig, a, b))
}

/// Signed subtraction overflow: opposite-sign operands producing a result that
/// carries the subtrahend's sign.
pub(crate) fn sub_signed_overflow(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let diff = sub(aig, a, b)?;
    let sr = sign(&diff);
    let a_negative = ite(aig, sign(b), AigLit::FALSE, sr.negate());
    let a_positive = ite(aig, sign(b), sr, AigLit::FALSE);
    Ok(ite(aig, sign(a), a_negative, a_positive))
}

/// The zero extension: `k` clear bits above the word.
pub(crate) fn zero_extend(a: &Word, k: u32) -> Result<Word, WordError> {
    let width = a.width();
    width.checked_add(k).ok_or(WordError::WidthTooLarge)?;
    let mut bits = reserve_word_edges((width + k) as usize)?;
    bits.extend(a.bits.iter().copied());
    bits.extend((0..k as usize).map(|_| AigLit::FALSE));
    Ok(Word::of(bits))
}

/// The sign extension: `k` copies of the top bit above the word.
pub(crate) fn sign_extend(a: &Word, k: u32) -> Result<Word, WordError> {
    let width = a.width();
    width.checked_add(k).ok_or(WordError::WidthTooLarge)?;
    let sign = sign(a);
    let mut bits = reserve_word_edges((width + k) as usize)?;
    bits.extend(a.bits.iter().copied());
    bits.extend((0..k as usize).map(|_| sign));
    Ok(Word::of(bits))
}

/// The bitwise negation of the word: each bit's edge with its sign flipped.
pub(crate) fn not(a: &Word) -> Result<Word, WordError> {
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for edge in a.bits.iter().copied() {
        bits.push(edge.negate());
    }
    Ok(Word::of(bits))
}

/// The bitwise conjunction of the words, one AND gate per bit.
pub(crate) fn bitwise_and(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(aig.and(a.bit(i), b.bit(i)));
    }
    Ok(Word::of(bits))
}

/// The bitwise disjunction of the words, one negated AND gate per bit.
pub(crate) fn bitwise_or(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(or(aig, a.bit(i), b.bit(i)));
    }
    Ok(Word::of(bits))
}

/// The bitwise exclusive disjunction of the words.
pub(crate) fn bitwise_xor(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(xor(aig, a.bit(i), b.bit(i)));
    }
    Ok(Word::of(bits))
}

/// The negation of the bitwise conjunction, one negated AND gate per bit.
pub(crate) fn bitwise_nand(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(aig.and(a.bit(i), b.bit(i)).negate());
    }
    Ok(Word::of(bits))
}

/// The negation of the bitwise disjunction.
pub(crate) fn bitwise_nor(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(or(aig, a.bit(i), b.bit(i)).negate());
    }
    Ok(Word::of(bits))
}

/// The negation of the bitwise exclusive disjunction.
pub(crate) fn bitwise_xnor(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let mut bits = reserve_word_edges(a.width() as usize)?;
    for i in 0..a.width() as usize {
        bits.push(xor(aig, a.bit(i), b.bit(i)).negate());
    }
    Ok(Word::of(bits))
}

/// The one-bit word that is 1 exactly when the words are bitwise equal.
pub(crate) fn comp(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    Ok(Word::of(vec![equal(aig, a, b)?]))
}

/// The concatenation with `high` above `low`: the low word's bits, then the
/// high word's bits; no gate is built.
pub(crate) fn concat(high: &Word, low: &Word) -> Result<Word, WordError> {
    let width = u64::from(high.width()) + u64::from(low.width());
    u32::try_from(width).map_err(|_| WordError::WidthTooLarge)?;
    let mut bits = reserve_word_edges(width as usize)?;
    bits.extend_from_slice(&low.bits);
    bits.extend_from_slice(&high.bits);
    Ok(Word::of(bits))
}

/// The bits lower..=upper of the word, least significant bit first; no gate
/// is built.
pub(crate) fn extract(word: &Word, upper: u32, lower: u32) -> Result<Word, WordError> {
    let width = word.width();
    if upper >= width {
        return Err(WordError::IndexOutOfRange {
            width,
            index: upper,
        });
    }
    if upper < lower {
        return Err(WordError::InvertedRange { upper, lower });
    }
    let mut bits = reserve_word_edges((upper - lower + 1) as usize)?;
    for i in lower..=upper {
        bits.push(word.bit(i as usize));
    }
    Ok(Word::of(bits))
}

/// The word repeated count times, the original word in the low part; no gate
/// is built.
pub(crate) fn repeat(word: &Word, count: u32) -> Result<Word, WordError> {
    if count == 0 {
        return Err(WordError::Empty);
    }
    let width = u64::from(word.width()) * u64::from(count);
    u32::try_from(width).map_err(|_| WordError::WidthTooLarge)?;
    let mut bits = reserve_word_edges(width as usize)?;
    for _ in 0..count {
        bits.extend_from_slice(&word.bits);
    }
    Ok(Word::of(bits))
}

/// The rotation toward the most significant end, by count modulo the width;
/// no gate is built.
pub(crate) fn rotate_left(word: &Word, count: u32) -> Result<Word, WordError> {
    let width = word.width() as usize;
    let shift = (count as usize) % width;
    let mut bits = reserve_word_edges(width)?;
    for i in 0..width {
        bits.push(word.bit((i + width - shift) % width));
    }
    Ok(Word::of(bits))
}

/// The rotation toward the least significant end, by count modulo the width;
/// no gate is built.
pub(crate) fn rotate_right(word: &Word, count: u32) -> Result<Word, WordError> {
    let width = word.width() as usize;
    let shift = (count as usize) % width;
    let mut bits = reserve_word_edges(width)?;
    for i in 0..width {
        bits.push(word.bit((i + shift) % width));
    }
    Ok(Word::of(bits))
}

fn multiply_columns(aig: &mut Aig, a: &Word, b: &Word, columns: usize) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let width = a.width() as usize;
    let mut acc = Word::of(constant_edges(columns, AigLit::FALSE)?);
    for i in 0..width {
        let bit = b.bit(i);
        let mut partial = constant_edges(columns, AigLit::FALSE)?;
        for k in 0..width.min(columns - i) {
            partial[i + k] = aig.and(bit, a.bit(k));
        }
        let shifted = Word::of(partial);
        acc = Word::of(add_carry(aig, &acc, &shifted, AigLit::FALSE)?.0);
    }
    Ok(acc)
}

pub(crate) fn full_multiply(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    multiply_columns(aig, a, b, 2 * a.width() as usize)
}

pub(crate) fn multiply(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    check_widths(a, b)?;
    if aig.circuit_style() == crate::engine::aig::CircuitStyle::Expanded {
        let product = full_multiply(aig, a, b)?;
        let mut bits = reserve_word_edges(a.width() as usize)?;
        for i in 0..a.width() as usize {
            bits.push(product.bit(i));
        }
        return Ok(Word::of(bits));
    }
    if a.bits.iter().all(|&bit| bit == AigLit::TRUE) {
        return negate(aig, b);
    }
    if b.bits.iter().all(|&bit| bit == AigLit::TRUE) {
        return negate(aig, a);
    }
    // A constant factor such as 65599 = 2^16 + 2^6 - 1 adds a partial product per set bit; its
    // signed digits, when far fewer, add or subtract one shifted copy each.
    if let Some(digits) = signed_digits(b)? {
        return shift_add(aig, a, &digits);
    }
    if let Some(digits) = signed_digits(a)? {
        return shift_add(aig, b, &digits);
    }
    // A dense constant factor, -2 say, would add a partial product per set bit; its sparser
    // negation does the same product with few, and one negation restores the sign. The
    // orientation stays: the constant keeps its side.
    if let Some(negation) = sparser_negation(b)? {
        let product = multiply_columns(aig, a, &negation, a.width() as usize)?;
        return negate(aig, &product);
    }
    if let Some(negation) = sparser_negation(a)? {
        let product = multiply_columns(aig, &negation, b, a.width() as usize)?;
        return negate(aig, &product);
    }
    multiply_columns(aig, a, b, a.width() as usize)
}

/// The non-adjacent signed binary digits of a constant word, least significant first, as
/// (subtracted, position): the fewest nonzero digits whose signed sum of powers of two is the
/// word modulo two to its width. `None` for a word with a non-constant bit, or unless the digits
/// are at most half the word's set bits and at least two fewer than both those and one more than
/// its negation's: a constant of a few runs of ones, not one whose bits merely look random.
fn signed_digits(word: &Word) -> Result<Option<Vec<(bool, usize)>>, WordError> {
    let width = word.bits.len();
    let mut set = 0usize;
    let mut lowest = None;
    for (position, &bit) in word.bits.iter().enumerate() {
        if bit == AigLit::TRUE {
            set += 1;
            lowest.get_or_insert(position);
        } else if bit != AigLit::FALSE {
            return Ok(None);
        }
    }
    let Some(lowest) = lowest else {
        return Ok(None);
    };
    // The negation keeps the bits up to the lowest set one and flips every bit above it.
    let negated_set = 1 + (width - 1 - lowest) - (set - 1);
    let mut digits = Vec::new();
    let mut carry = false;
    for position in 0..width {
        let bit = word.bits[position] == AigLit::TRUE;
        if bit == carry {
            // Digit 0; a carry into a set bit moves on.
            continue;
        }
        // The value at this position is odd: by the next bit, 1 or 3 modulo 4.
        let next = position + 1 < width && word.bits[position + 1] == AigLit::TRUE;
        let subtract = next;
        digits
            .try_reserve(1)
            .map_err(|_| WordError::AllocationFailed)?;
        digits.push((subtract, position));
        carry = subtract;
    }
    let few = 2 * digits.len() <= set && digits.len() + 2 <= set.min(negated_set + 1);
    Ok(few.then_some(digits))
}

/// The product of a word and the constant whose signed digits are given: the word shifted to
/// each digit's position, added or subtracted, starting from the lowest added copy and taking
/// the others from the least significant.
fn shift_add(aig: &mut Aig, word: &Word, digits: &[(bool, usize)]) -> Result<Word, WordError> {
    let width = word.bits.len();
    let shifted = |position: usize| -> Result<Word, WordError> {
        let mut bits = constant_edges(position, AigLit::FALSE)?;
        bits.try_reserve_exact(width - position)
            .map_err(|_| WordError::AllocationFailed)?;
        bits.extend_from_slice(&word.bits[..width - position]);
        Ok(Word::of(bits))
    };
    let first = digits.iter().position(|&(subtract, _)| !subtract);
    let mut product = match first {
        Some(index) => shifted(digits[index].1)?,
        None => Word::of(constant_edges(width, AigLit::FALSE)?),
    };
    for (index, &(subtract, position)) in digits.iter().enumerate() {
        if Some(index) == first {
            continue;
        }
        let copy = shifted(position)?;
        product = if subtract {
            sub(aig, &product, &copy)?
        } else {
            add(aig, &product, &copy)?
        };
    }
    Ok(product)
}

/// The negation of a constant word, when it has at least two set bits fewer than the word: a
/// product by the word is then the negation of the product by it. `None` for a word with a
/// non-constant bit.
fn sparser_negation(word: &Word) -> Result<Option<Word>, WordError> {
    let mut set = 0usize;
    for &bit in &word.bits {
        if bit == AigLit::TRUE {
            set += 1;
        } else if bit != AigLit::FALSE {
            return Ok(None);
        }
    }
    // Two's complement: the bits up to the lowest set one stay, every bit above it flips.
    let mut bits = reserve_word_edges(word.bits.len())?;
    let mut negated_set = 0usize;
    let mut below = true;
    for &bit in &word.bits {
        let negated = if below {
            bit
        } else if bit == AigLit::TRUE {
            AigLit::FALSE
        } else {
            AigLit::TRUE
        };
        if bit == AigLit::TRUE {
            below = false;
        }
        if negated == AigLit::TRUE {
            negated_set += 1;
        }
        bits.push(negated);
    }
    Ok((negated_set + 1 < set).then(|| Word::of(bits)))
}

pub(crate) fn mul_unsigned_overflow(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
) -> Result<AigLit, WordError> {
    let width = a.width() as usize;
    let product = full_multiply(aig, a, b)?;
    let mut any = AigLit::FALSE;
    for i in width..2 * width {
        any = or(aig, any, product.bit(i));
    }
    Ok(any)
}

pub(crate) fn mul_signed_overflow(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let width = a.width();
    let doubled = width as usize;
    let ax = sign_extend(a, width)?;
    let by = sign_extend(b, width)?;
    let product = full_multiply(aig, &ax, &by)?;
    let sign = product.bit(doubled - 1);
    let mut over = AigLit::FALSE;
    for i in doubled..2 * doubled {
        let differs = xor(aig, product.bit(i), sign);
        over = or(aig, over, differs);
    }
    Ok(over)
}

pub(crate) fn div_signed_overflow(aig: &mut Aig, a: &Word, b: &Word) -> Result<AigLit, WordError> {
    check_widths(a, b)?;
    let width = a.width() as usize;
    // Built bit by bit at every width, so no host-word value is formed above 64:
    // the minimum sets only the top bit, minus one sets every bit.
    let mut min_bits = constant_edges(width, AigLit::FALSE)?;
    min_bits[width - 1] = AigLit::TRUE;
    let min = Word::of(min_bits);
    let minus_one = Word::of(constant_edges(width, AigLit::TRUE)?);
    let is_min = equal(aig, a, &min)?;
    let is_minus_one = equal(aig, b, &minus_one)?;
    Ok(aig.and(is_min, is_minus_one))
}

#[cfg(test)]
mod tests;

#[allow(
    dead_code,
    reason = "The word-level shift circuits' first consumer is built in a later unit."
)]
pub(crate) mod shift;

#[cfg(test)]
mod shape_table_tests;

#[cfg(test)]
mod shape_circuits_tests;

#[cfg(test)]
mod shape_compose_refusal_tests;

#[cfg(test)]
mod shift_compose_refusal_tests;

#[cfg(test)]
mod division_compose_refusal_tests;

#[cfg(test)]
mod negate_tests;

#[cfg(test)]
mod truncated_multiply_tests;

#[cfg(test)]
mod minus_one_multiply_tests;
