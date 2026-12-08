//! The three bit-vector shifts as word circuits over the append-only AIG:
//! logical left, logical right, arithmetic right. The amount is a word of the
//! same width, read as a binary select. The smallest s with 2^s >= width:
//! width 1 gives s 0, width 2 gives 1, width 5 gives 3, width 8 gives 3,
//! width 100 gives 7. Then s stages: stage k, position i, the next stage's bit
//! is the ite of the amount's bit k between the moved bit and the previous
//! stage's bit; the moved bit is the previous stage's bit i - 2^k for bvshl
//! when i >= 2^k, else the fill, and the previous stage's bit i + 2^k for
//! bvlshr and bvashr when i + 2^k < width, else the fill; the fill is the
//! constant false for bvshl and bvlshr, the sign bit for bvashr. An amount
//! from width to 2^s - 1 needs no extra gate: the stages move every bit out
//! and the fill in. Then the OR of the amount's bits s and up, folded from the
//! left: one bit alone is itself, and s is below the width, so there is always
//! at least one. The result's bit i is the ite of that OR between the fill and
//! the last stage's bit i.

use super::{check_widths, ite, or, Word, WordError};
use crate::engine::aig::{Aig, AigLit};

/// Where the moved bit of a stage comes from.
#[derive(Clone, Copy)]
enum Direction {
    /// bvshl: the moved bit of position i is at i - 2^k.
    Left,
    /// bvlshr and bvashr: the moved bit of position i is at i + 2^k.
    Right,
}

/// The smallest s with 2^s >= width; width is at least one, so s is below it.
fn stage_count(width: u32) -> usize {
    let bitlen = 32usize - width.leading_zeros() as usize;
    if width.is_power_of_two() {
        bitlen - 1
    } else {
        bitlen
    }
}

/// The OR of the amount's bits s and up, folded from the left:
/// or(or(b[s], b[s+1]), b[s+2]).
fn big_amount(aig: &mut Aig, b: &Word, stages: usize, width: usize) -> AigLit {
    let mut big = b.bit(stages);
    for i in (stages + 1)..width {
        big = or(aig, big, b.bit(i));
    }
    big
}

fn shift(
    aig: &mut Aig,
    a: &Word,
    b: &Word,
    fill: AigLit,
    direction: Direction,
) -> Result<Word, WordError> {
    check_widths(a, b)?;
    let width = a.width();
    let stages = stage_count(width);
    let w = width as usize;
    let mut current = Word::of({
        let mut bits = crate::engine::bitblast::reserve_word_edges(w)?;
        bits.extend_from_slice(&a.bits);
        bits
    });
    for k in 0..stages {
        let offset = 1usize << k;
        let mut next = crate::engine::bitblast::reserve_word_edges(w)?;
        for i in 0..w {
            let moved = match direction {
                Direction::Left if i >= offset => current.bit(i - offset),
                Direction::Left => fill,
                Direction::Right if i + offset < w => current.bit(i + offset),
                Direction::Right => fill,
            };
            next.push(ite(aig, b.bit(k), moved, current.bit(i)));
        }
        current = Word::of(next);
    }
    let big = big_amount(aig, b, stages, w);
    let mut result = crate::engine::bitblast::reserve_word_edges(w)?;
    for i in 0..w {
        result.push(ite(aig, big, fill, current.bit(i)));
    }
    Ok(Word::of(result))
}

/// The word's logical left shift by the amount.
pub(crate) fn bvshl(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    shift(aig, a, b, AigLit::FALSE, Direction::Left)
}

/// The word's logical right shift by the amount.
pub(crate) fn bvlshr(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    shift(aig, a, b, AigLit::FALSE, Direction::Right)
}

/// The word's arithmetic right shift by the amount; the fill is the sign bit.
pub(crate) fn bvashr(aig: &mut Aig, a: &Word, b: &Word) -> Result<Word, WordError> {
    shift(aig, a, b, a.bit(a.width() as usize - 1), Direction::Right)
}

#[cfg(test)]
#[path = "shift_tests.rs"]
mod tests;
