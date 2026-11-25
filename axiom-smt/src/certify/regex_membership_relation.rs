//! The relation algebra of the membership kernel: relations over the
//! word's positions as bit rows, composition, reflexive-transitive closure,
//! exact powers, and the meter every step is charged to.

use super::{check_stop, RegexBound, RegexError, RegexOperation};
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;

/// The work left to the running membership: every step is charged before
/// it runs, and an exhausted meter is an incompletion, never a guess.
pub(super) struct Meter {
    pub(super) left: usize,
}

impl Meter {
    pub(super) fn charge(&mut self, units: usize) -> Result<(), RegexError> {
        self.left = self.left.checked_sub(units).ok_or(RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries,
        })?;
        Ok(())
    }
}

/// A relation over the word's positions `0..=l`: bit `q` of row `p` is set
/// exactly when `word[p..q)` is in the language. Only `q >= p` is ever set.
#[derive(Clone)]
pub(super) struct Relation {
    pub(super) rows: usize,
    pub(super) words: usize,
    pub(super) bits: Vec<u64>,
}

impl Relation {
    /// A relation with no pair, charged one unit per byte it allocates.
    pub(super) fn empty(rows: usize, meter: &mut Meter) -> Result<Self, RegexError> {
        let words = rows.div_ceil(64);
        meter.charge(8 * rows * words)?;
        Ok(Self {
            rows,
            words,
            bits: vec![0; rows * words],
        })
    }

    pub(super) fn get(&self, p: usize, q: usize) -> bool {
        self.bits[p * self.words + q / 64] >> (q % 64) & 1 == 1
    }

    pub(super) fn set(&mut self, p: usize, q: usize) {
        self.bits[p * self.words + q / 64] |= 1 << (q % 64);
    }

    pub(super) fn clear(&mut self, p: usize, q: usize) {
        self.bits[p * self.words + q / 64] &= !(1 << (q % 64));
    }

    /// The bits of word `k` that name a position `q` with `p <= q <= l`.
    pub(super) fn upper(&self, p: usize, k: usize) -> u64 {
        let first = k * 64;
        let from = if p <= first {
            u64::MAX
        } else if p - first >= 64 {
            0
        } else {
            u64::MAX << (p - first)
        };
        let to = if self.rows >= first + 64 {
            u64::MAX
        } else {
            (1u64 << (self.rows - first)) - 1
        };
        from & to
    }

    fn row(&self, p: usize) -> &[u64] {
        &self.bits[p * self.words..(p + 1) * self.words]
    }

    pub(super) fn copy_of(other: &Relation, meter: &mut Meter) -> Result<Self, RegexError> {
        let mut out = Self::empty(other.rows, meter)?;
        meter.charge(out.bits.len())?;
        out.bits.copy_from_slice(&other.bits);
        Ok(out)
    }

    /// The set bits of row `p`, ascending.
    fn row_bits(&self, p: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for (k, &word) in self.row(p).iter().enumerate() {
            let mut rest = word;
            while rest != 0 {
                out.push(k * 64 + rest.trailing_zeros() as usize);
                rest &= rest - 1;
            }
        }
        out
    }
}

/// The composition `a ; b`: `word[p..r)` splits at some `q` into a piece
/// of `a` and a piece of `b`.
pub(super) fn compose(
    a: &Relation,
    b: &Relation,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<Relation, RegexError> {
    let mut out = Relation::empty(a.rows, meter)?;
    for p in 0..a.rows {
        check_stop(control)?;
        meter.charge(a.words)?;
        for q in a.row_bits(p) {
            meter.charge(a.words)?;
            let start = p * out.words;
            for (o, x) in out.bits[start..start + out.words].iter_mut().zip(b.row(q)) {
                *o |= *x;
            }
        }
    }
    Ok(out)
}

/// The reflexive-transitive closure: `word[p..q)` cuts into zero or more
/// non-empty pieces of `c`. Rows are built from the last position down, so
/// a row reads only rows already final.
pub(super) fn closure(
    c: &Relation,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<Relation, RegexError> {
    let mut out = Relation::empty(c.rows, meter)?;
    let words = out.words;
    for p in (0..c.rows).rev() {
        check_stop(control)?;
        meter.charge(words + 2)?;
        out.set(p, p);
        for q in c.row_bits(p) {
            if q == p {
                continue;
            }
            meter.charge(words)?;
            let (low, high) = out.bits.split_at_mut(q * words);
            for (o, x) in low[p * words..(p + 1) * words]
                .iter_mut()
                .zip(&high[..words])
            {
                *o |= *x;
            }
        }
    }
    Ok(out)
}

/// `c^e`: `e` consecutive pieces of `c`, by repeated squaring; `c^0` is the
/// identity.
pub(super) fn power(
    c: &Relation,
    e: usize,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<Relation, RegexError> {
    let mut result = Relation::empty(c.rows, meter)?;
    meter.charge(c.rows)?;
    for p in 0..c.rows {
        result.set(p, p);
    }
    let mut square = Relation::copy_of(c, meter)?;
    let mut e = e;
    while e > 0 {
        if e & 1 == 1 {
            result = compose(&result, &square, meter, control)?;
        }
        e >>= 1;
        if e > 0 {
            square = compose(&square, &square, meter, control)?;
        }
    }
    Ok(result)
}

/// `c` with the empty word: `c` and every `(p, p)`.
pub(super) fn with_empty_word(c: &Relation, meter: &mut Meter) -> Result<Relation, RegexError> {
    let mut out = Relation::copy_of(c, meter)?;
    meter.charge(c.rows)?;
    for p in 0..c.rows {
        out.set(p, p);
    }
    Ok(out)
}

/// A repetition count against a word of `l` letters.
pub(super) enum Pieces {
    /// No count of pieces is negative.
    Negative,
    /// A count of at most `l` pieces.
    Within(usize),
    /// More than `l` pieces: only empty pieces can fill the excess.
    Beyond,
}

pub(super) fn pieces(count: &ExactInteger, l: usize) -> Pieces {
    if count.is_negative() {
        return Pieces::Negative;
    }
    match count.as_small().and_then(|v| usize::try_from(v).ok()) {
        Some(v) if v <= l => Pieces::Within(v),
        _ => Pieces::Beyond,
    }
}

/// `hi - lo` for `lo <= hi`, saturated to `usize`.
pub(super) fn exact_sub(hi: &ExactInteger, lo: &ExactInteger) -> usize {
    let lo = if lo.is_negative() {
        ExactInteger::from(0)
    } else {
        lo.clone()
    };
    hi.sub(&lo)
        .as_small()
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(usize::MAX)
}
