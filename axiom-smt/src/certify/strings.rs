//! Independent concrete-word and exact-integer evaluation of the SMT-LIB
//! UnicodeStrings theory on a model's values. Every operation is total over
//! words and exact integers, leaves its operands untouched, and returns one of
//! four things: a value, a typed refusal of a structurally malformed input, an
//! exact incompleteness naming the operation and the bound it would exceed, or
//! a cooperative stop. A word is an exact sequence of alphabet code points in
//! `0..=MAX_STRING_CODE_POINT`; there is no normalization, no grapheme folding,
//! and no host parse. Index arguments are exact integers compared against the
//! word's length before any conversion to a machine index, so a value beyond
//! any machine word is decided exactly, never truncated.

use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::regular_language::MAX_STRING_CODE_POINT;

/// The ASCII digit characters, as code points: '0' through '9'. These are the
/// only characters `str.is_digit` and `str.to_int` accept.
const ASCII_DIGIT_LO: u32 = 0x30;
const ASCII_DIGIT_HI: u32 = 0x39;

/// A concrete word: an exact sequence of alphabet code points, each validated
/// to `0..=MAX_STRING_CODE_POINT`. The word's length is its symbol count.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Word(Vec<u32>);

impl Word {
    /// Builds a word from raw code points; a code point above the alphabet
    /// maximum is a typed refusal, not a silent wrap or a normalization.
    pub(crate) fn try_from_codepoints(
        codepoints: impl IntoIterator<Item = u32>,
    ) -> Result<Self, StringError> {
        let mut points = Vec::new();
        for codepoint in codepoints {
            if codepoint > MAX_STRING_CODE_POINT {
                return Err(StringError::Invalid(StringInvalid::OutOfAlphabet));
            }
            points.push(codepoint);
        }
        Ok(Self(points))
    }

    /// The empty word.
    pub(crate) fn empty() -> Self {
        Self(Vec::new())
    }

    /// The number of code points in the word.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the word is empty.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The word's code points, for the kernels and tests.
    pub(crate) fn points(&self) -> &[u32] {
        &self.0
    }
}

impl From<&[u32]> for Word {
    /// A test-side word built from code points already known to be in the
    /// alphabet; the table reader and the by-hand tests hold this invariant.
    fn from(points: &[u32]) -> Self {
        Self(points.to_vec())
    }
}

/// A structurally malformed input the kernel refuses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringInvalid {
    /// A code point above the alphabet's maximum.
    OutOfAlphabet,
}

/// The operation running when a bound refused to expand.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringOperation {
    Concat,
    At,
    Substr,
    Replace,
    ReplaceAll,
    FromInt,
    FromCode,
}

/// The budget bound that a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringBound {
    /// The result would be longer than the caller's length bound.
    ResultLength,
}

/// The three distinct outcomes of a budgeted string operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StringError {
    Invalid(StringInvalid),
    Stopped(StopReason),
    Incomplete {
        operation: StringOperation,
        bound: StringBound,
    },
}

/// The caller's bound on the length of any word a kernel builds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WordBudget {
    max_len: usize,
}

impl WordBudget {
    /// A budget that never exhausts a kernel's result-length check.
    pub(crate) const fn unbounded() -> Self {
        Self {
            max_len: usize::MAX,
        }
    }

    pub(crate) const fn new(max_len: usize) -> Self {
        Self { max_len }
    }

    /// Whether a word of `len` code points fits the bound.
    fn fits(&self, len: usize) -> bool {
        len <= self.max_len
    }
}

/// Polls the check control, mapping a stop to the kernel's stop outcome. A
/// stopped control is observed before any bound is checked, so a stop is never
/// reported as a budget refusal.
fn check_stop(control: &CheckControl) -> Result<(), StringError> {
    control.poll().map_err(StringError::Stopped)
}

/// The word's length as an exact integer, for exact comparisons against index
/// arguments that may be larger than any machine word.
fn exact_len(s: &Word) -> ExactInteger {
    ExactInteger::from(s.len() as i64)
}

/// The machine index of an exact integer argument that must satisfy
/// `0 <= n < len(s)`. Exact comparison precedes conversion: a negative value,
/// a value at or past the length, and a value beyond any machine word all
/// refuse, none truncate.
fn index_in_range(s: &Word, n: &ExactInteger) -> Option<usize> {
    let len = s.len() as i64;
    match n.as_small() {
        Some(v) if v >= 0 && v < len => Some(v as usize),
        _ => None,
    }
}

/// The length, in code points, of `substr(s, start, length)`, or zero when the
/// argument is invalid. `start` is a valid machine index with `start < len(s)`.
fn substr_len(s: &Word, start: usize, length: &ExactInteger) -> usize {
    if length.is_zero() || length.is_negative() {
        return 0;
    }
    let remaining = s.len() - start;
    match length.as_small() {
        Some(v) => v.min(remaining as i64) as usize,
        // A length beyond any machine word consumes the rest of the word.
        None => remaining,
    }
}

/// `(str.++ s t)`: the concatenation of `s` and `t`.
pub(crate) fn concat(
    s: &Word,
    t: &Word,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    let total = s
        .len()
        .checked_add(t.len())
        .ok_or(StringError::Incomplete {
            operation: StringOperation::Concat,
            bound: StringBound::ResultLength,
        })?;
    if !budget.fits(total) {
        return Err(StringError::Incomplete {
            operation: StringOperation::Concat,
            bound: StringBound::ResultLength,
        });
    }
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(s.points());
    for &codepoint in t.points() {
        check_stop(control)?;
        out.push(codepoint);
    }
    Ok(Word(out))
}

/// `(str.len s)`: the number of code points in `s`.
pub(crate) fn length(s: &Word, control: &CheckControl) -> Result<ExactInteger, StringError> {
    check_stop(control)?;
    Ok(exact_len(s))
}

/// `(str.at s n)`: the single code point at index `n`, or the empty word when
/// `n` is negative or past the last index.
pub(crate) fn at(
    s: &Word,
    n: &ExactInteger,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    let Some(pos) = index_in_range(s, n) else {
        return Ok(Word::empty());
    };
    if !budget.fits(1) {
        return Err(StringError::Incomplete {
            operation: StringOperation::At,
            bound: StringBound::ResultLength,
        });
    }
    Ok(Word(vec![s.points()[pos]]))
}

/// `(str.substr s i j)`: the substring of length `j` starting at index `i`, or
/// the empty word when `i` is negative or past the end, or `j` is non-positive;
/// a positive `j` longer than the remainder is clamped to the end.
pub(crate) fn substr(
    s: &Word,
    i: &ExactInteger,
    j: &ExactInteger,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    let Some(start) = index_in_range(s, i) else {
        return Ok(Word::empty());
    };
    let take = substr_len(s, start, j);
    if take == 0 {
        return Ok(Word::empty());
    }
    if !budget.fits(take) {
        return Err(StringError::Incomplete {
            operation: StringOperation::Substr,
            bound: StringBound::ResultLength,
        });
    }
    let points = s.points();
    let mut out = Vec::with_capacity(take);
    for &codepoint in &points[start..start + take] {
        check_stop(control)?;
        out.push(codepoint);
    }
    Ok(Word(out))
}

/// `(str.indexof s needle i)`: the first index at or after `i` where `needle`
/// begins, or -1. An empty needle answers `i` when `0 <= i <= len(s)`, else -1;
/// a start outside `[0, len(s)]` answers -1.
pub(crate) fn indexof(
    s: &Word,
    needle: &Word,
    i: &ExactInteger,
    control: &CheckControl,
) -> Result<ExactInteger, StringError> {
    check_stop(control)?;
    let len = s.len();
    let start = match i.as_small() {
        Some(v) if v >= 0 && (v as usize) <= len => Some(v as usize),
        _ => None,
    };
    let Some(start) = start else {
        return Ok(ExactInteger::from(-1));
    };
    if needle.is_empty() {
        return Ok(ExactInteger::from(start as i64));
    }
    let needle_len = needle.len();
    if needle_len > len {
        return Ok(ExactInteger::from(-1));
    }
    let points = s.points();
    let needle_points = needle.points();
    let last_start = len - needle_len;
    if start <= last_start {
        for pos in start..=last_start {
            check_stop(control)?;
            if &points[pos..pos + needle_len] == needle_points {
                return Ok(ExactInteger::from(pos as i64));
            }
        }
    }
    Ok(ExactInteger::from(-1))
}

/// `(str.contains s t)`: whether `t` occurs as a substring of `s`. The empty
/// needle is contained everywhere.
pub(crate) fn contains(s: &Word, t: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    if t.is_empty() {
        return Ok(true);
    }
    let s_len = s.len();
    let t_len = t.len();
    if t_len > s_len {
        return Ok(false);
    }
    let points = s.points();
    let needle = t.points();
    for pos in 0..=s_len - t_len {
        check_stop(control)?;
        if &points[pos..pos + t_len] == needle {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `(str.prefixof s t)`: whether `s` is a prefix of `t`.
pub(crate) fn prefixof(s: &Word, t: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    if s.len() > t.len() {
        return Ok(false);
    }
    let s_points = s.points();
    let t_points = t.points();
    for (i, &a) in s_points.iter().enumerate() {
        check_stop(control)?;
        if a != t_points[i] {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `(str.suffixof s t)`: whether `s` is a suffix of `t`.
pub(crate) fn suffixof(s: &Word, t: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    if s.len() > t.len() {
        return Ok(false);
    }
    let s_points = s.points();
    let t_points = t.points();
    let offset = t.len() - s.len();
    for (i, &a) in s_points.iter().enumerate() {
        check_stop(control)?;
        if a != t_points[offset + i] {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `(str.< s t)`: lexicographic order over code points. `s` precedes `t` when
/// the first differing code point of `s` is smaller, or when `s` is a proper
/// prefix of `t`.
pub(crate) fn lt(s: &Word, t: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    for (&a, &b) in s.points().iter().zip(t.points().iter()) {
        check_stop(control)?;
        if a != b {
            return Ok(a < b);
        }
    }
    Ok(s.len() < t.len())
}

/// `(str.<= s t)`: lexicographic order with equality; `s` is at most `t`.
pub(crate) fn le(s: &Word, t: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    for (&a, &b) in s.points().iter().zip(t.points().iter()) {
        check_stop(control)?;
        if a != b {
            return Ok(a < b);
        }
    }
    Ok(s.len() <= t.len())
}

/// `(str.replace s t r)`: `r` in place of the first occurrence of `t` in `s`.
/// An empty needle prepends `r`; a needle with no occurrence leaves `s` alone.
pub(crate) fn replace(
    s: &Word,
    t: &Word,
    r: &Word,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    let points = s.points();
    if t.is_empty() {
        let total = r.len() + s.len();
        if !budget.fits(total) {
            return Err(StringError::Incomplete {
                operation: StringOperation::Replace,
                bound: StringBound::ResultLength,
            });
        }
        let mut out = Vec::with_capacity(total);
        out.extend_from_slice(r.points());
        for &codepoint in points {
            check_stop(control)?;
            out.push(codepoint);
        }
        return Ok(Word(out));
    }
    let t_len = t.len();
    let found = if t_len <= s.len() {
        let needle = t.points();
        (0..=s.len() - t_len).find(|&pos| &points[pos..pos + t_len] == needle)
    } else {
        None
    };
    let Some(pos) = found else {
        return build_copy(points, s.len(), budget, control, StringOperation::Replace);
    };
    let tail = s.len() - (pos + t_len);
    let total = pos + r.len() + tail;
    if !budget.fits(total) {
        return Err(StringError::Incomplete {
            operation: StringOperation::Replace,
            bound: StringBound::ResultLength,
        });
    }
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&points[..pos]);
    out.extend_from_slice(r.points());
    for &codepoint in &points[pos + t_len..] {
        check_stop(control)?;
        out.push(codepoint);
    }
    Ok(Word(out))
}

/// `(str.replace_all s t r)`: `r` in place of every non-overlapping, leftmost
/// occurrence of `t` in `s`, the replacement never re-scanned. An empty needle
/// leaves `s` unchanged. The result length is decided before any allocation.
pub(crate) fn replace_all(
    s: &Word,
    t: &Word,
    r: &Word,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    let points = s.points();
    let s_len = s.len();
    let t_len = t.len();
    if t.is_empty() {
        return build_copy(points, s_len, budget, control, StringOperation::ReplaceAll);
    }
    let needle = t.points();
    // Count occurrences and the exact result length in one pass, building
    // nothing, so an over-bound result is refused before it allocates.
    let mut total = 0usize;
    let mut cursor = 0usize;
    while cursor + t_len <= s_len {
        check_stop(control)?;
        if &points[cursor..cursor + t_len] == needle {
            total += r.len();
            cursor += t_len;
        } else {
            total += 1;
            cursor += 1;
        }
    }
    total += s_len - cursor;
    if !budget.fits(total) {
        return Err(StringError::Incomplete {
            operation: StringOperation::ReplaceAll,
            bound: StringBound::ResultLength,
        });
    }
    let mut out = Vec::with_capacity(total);
    cursor = 0;
    while cursor + t_len <= s_len {
        check_stop(control)?;
        if &points[cursor..cursor + t_len] == needle {
            out.extend_from_slice(r.points());
            cursor += t_len;
        } else {
            out.push(points[cursor]);
            cursor += 1;
        }
    }
    for &codepoint in &points[cursor..] {
        check_stop(control)?;
        out.push(codepoint);
    }
    Ok(Word(out))
}

/// `(str.is_digit s)`: whether `s` is exactly one code point and that code
/// point is an ASCII digit. The empty word and a longer word are not a digit.
pub(crate) fn is_digit(s: &Word, control: &CheckControl) -> Result<bool, StringError> {
    check_stop(control)?;
    if s.len() != 1 {
        return Ok(false);
    }
    Ok((ASCII_DIGIT_LO..=ASCII_DIGIT_HI).contains(&s.points()[0]))
}

/// `(str.to_int s)`: the exact value of `s` when `s` is a non-empty run of
/// ASCII digits, leading zeros included; -1 otherwise. A sign, a space, and any
/// non-ASCII character are not a decimal literal.
pub(crate) fn to_int(s: &Word, control: &CheckControl) -> Result<ExactInteger, StringError> {
    check_stop(control)?;
    if s.is_empty() {
        return Ok(ExactInteger::from(-1));
    }
    let ten = ExactInteger::from(10);
    let mut value = ExactInteger::from(0);
    for &codepoint in s.points() {
        check_stop(control)?;
        if !(ASCII_DIGIT_LO..=ASCII_DIGIT_HI).contains(&codepoint) {
            return Ok(ExactInteger::from(-1));
        }
        value = value.mul(&ten).add(&ExactInteger::from(
            codepoint as i64 - ASCII_DIGIT_LO as i64,
        ));
    }
    Ok(value)
}

/// The decimal digit values of a non-negative exact integer, most significant
/// first. The value's own decimal formatting supplies the digits, so no digit
/// is ever truncated through a machine word; every character of a non-negative
/// integer's decimal form is an ASCII digit.
fn decimal_digits(n: &ExactInteger) -> Vec<u8> {
    n.to_string().bytes().map(|b| b - b'0').collect()
}

/// `(str.from_int n)`: the decimal digits of `n`, or the empty word when `n` is
/// negative. The digit count is decided before the word is built.
pub(crate) fn from_int(
    n: &ExactInteger,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    if n.is_negative() {
        return Ok(Word::empty());
    }
    let digits = decimal_digits(n);
    if !budget.fits(digits.len()) {
        return Err(StringError::Incomplete {
            operation: StringOperation::FromInt,
            bound: StringBound::ResultLength,
        });
    }
    let mut out = Vec::with_capacity(digits.len());
    for &digit in &digits {
        check_stop(control)?;
        out.push(ASCII_DIGIT_LO + digit as u32);
    }
    Ok(Word(out))
}

/// `(str.to_code s)`: the code point of `s` when `s` is exactly one code point
/// long; -1 for the empty word and for a longer word.
pub(crate) fn to_code(s: &Word, control: &CheckControl) -> Result<ExactInteger, StringError> {
    check_stop(control)?;
    if s.len() != 1 {
        return Ok(ExactInteger::from(-1));
    }
    Ok(ExactInteger::from(s.points()[0] as i64))
}

/// `(str.from_code n)`: the one-code-point word for `n` when `n` is in the
/// alphabet; the empty word for a negative or out-of-alphabet code point.
pub(crate) fn from_code(
    n: &ExactInteger,
    budget: &WordBudget,
    control: &CheckControl,
) -> Result<Word, StringError> {
    check_stop(control)?;
    // The exact value is checked before it becomes a code point: a negative
    // value and a value past 32 bits are both outside the alphabet.
    let Some(codepoint) = n.as_small().and_then(|v| u32::try_from(v).ok()) else {
        return Ok(Word::empty());
    };
    if codepoint > MAX_STRING_CODE_POINT {
        return Ok(Word::empty());
    }
    if !budget.fits(1) {
        return Err(StringError::Incomplete {
            operation: StringOperation::FromCode,
            bound: StringBound::ResultLength,
        });
    }
    Ok(Word(vec![codepoint]))
}

/// Copies a slice of `points` into a fresh word under the bound, polling in
/// the copy loop.
fn build_copy(
    points: &[u32],
    len: usize,
    budget: &WordBudget,
    control: &CheckControl,
    operation: StringOperation,
) -> Result<Word, StringError> {
    if !budget.fits(len) {
        return Err(StringError::Incomplete {
            operation,
            bound: StringBound::ResultLength,
        });
    }
    let mut out = Vec::with_capacity(len);
    for &codepoint in &points[..len] {
        check_stop(control)?;
        out.push(codepoint);
    }
    Ok(Word(out))
}
