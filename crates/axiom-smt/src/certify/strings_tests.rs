//! The concrete-word and exact-integer kernels, edge by edge. Every test names
//! the standard's sentence it pins and writes the expected value out in full.
//! A stopped control is observed before any bound, and a result longer than the
//! bound is refused before it is built.

use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};

use super::strings::{
    at, concat, contains, from_code, from_int, indexof, is_digit, le, length, lt, prefixof,
    replace, replace_all, substr, suffixof, to_code, to_int, StringBound, StringError,
    StringInvalid, StringOperation, Word, WordBudget,
};

/// A live check control: no timeout, no cancellation.
fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// A check control whose cancellation token is already set.
fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    token.cancel();
    control
}

/// A word built from code points known to be in the alphabet.
fn word(pts: &[u32]) -> Word {
    Word::from(pts)
}

/// An exact integer from an i64 literal.
fn z(v: i64) -> ExactInteger {
    ExactInteger::from(v)
}

/// An exact integer parsed from a decimal literal, for values beyond i64.
fn big(v: &str) -> ExactInteger {
    ExactInteger::parse(v).expect("a decimal literal")
}

const NO_BOUND: WordBudget = WordBudget::new(usize::MAX);

// --- Word construction -------------------------------------------------------

#[test]
fn word_counts_theory_symbols_not_bytes() {
    let w = word(&[0, 0x41, 0xd800, 0x1f600, 0x2ffff]);
    assert_eq!(w.len(), 5);
    assert_eq!(length(&w, &live()), Ok(z(5)));
}

#[test]
fn word_refuses_a_code_point_above_the_alphabet() {
    assert_eq!(
        Word::try_from_codepoints([0x41, 0x30000]),
        Err(StringError::Invalid(StringInvalid::OutOfAlphabet))
    );
}

#[test]
fn word_accepts_the_last_alphabet_code_point() {
    let w = Word::try_from_codepoints([0x2ffff]).expect("0x2ffff is in the alphabet");
    assert_eq!(w.len(), 1);
    assert_eq!(to_code(&w, &live()), Ok(z(0x2ffff_i64)));
}

// --- str.at ------------------------------------------------------------------

#[test]
fn at_out_of_range_negative_gives_empty() {
    assert_eq!(
        at(&word(&[0x61, 0x62, 0x61]), &z(-1), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
}

#[test]
fn at_out_of_range_past_end_gives_empty() {
    assert_eq!(
        at(&word(&[0x61, 0x62, 0x61]), &z(3), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
}

#[test]
fn at_mid_index_gives_one_symbol() {
    assert_eq!(
        at(&word(&[0x61, 0x62, 0x61]), &z(1), &NO_BOUND, &live()),
        Ok(word(&[0x62]))
    );
}

// --- str.substr --------------------------------------------------------------

#[test]
fn substr_negative_start_gives_empty() {
    assert_eq!(
        substr(
            &word(&[0x61, 0x62, 0x61]),
            &z(-1),
            &z(1),
            &NO_BOUND,
            &live()
        ),
        Ok(Word::empty())
    );
}

#[test]
fn substr_start_past_end_gives_empty() {
    assert_eq!(
        substr(&word(&[0x61, 0x62, 0x61]), &z(3), &z(1), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
}

#[test]
fn substr_nonpositive_length_gives_empty() {
    assert_eq!(
        substr(
            &word(&[0x61, 0x62, 0x61]),
            &z(0),
            &z(-1),
            &NO_BOUND,
            &live()
        ),
        Ok(Word::empty())
    );
    assert_eq!(
        substr(&word(&[0x61, 0x62, 0x61]), &z(0), &z(0), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
}

#[test]
fn substr_clamps_a_length_past_the_end() {
    assert_eq!(
        substr(
            &word(&[0x61, 0x62, 0x61]),
            &z(1),
            &z(99),
            &NO_BOUND,
            &live()
        ),
        Ok(word(&[0x62, 0x61]))
    );
}

#[test]
fn substr_exact_end_is_not_one_past() {
    // A length that ends exactly at the last symbol includes that symbol.
    assert_eq!(
        substr(&word(&[0x61, 0x62, 0x61]), &z(1), &z(2), &NO_BOUND, &live()),
        Ok(word(&[0x62, 0x61]))
    );
    assert_eq!(
        substr(&word(&[0x61, 0x62, 0x61]), &z(2), &z(2), &NO_BOUND, &live()),
        Ok(word(&[0x61]))
    );
}

// --- str.indexof -------------------------------------------------------------

#[test]
fn indexof_empty_needle_returns_the_start() {
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(indexof(&hay, &Word::empty(), &z(0), &live()), Ok(z(0)));
    assert_eq!(indexof(&hay, &Word::empty(), &z(3), &live()), Ok(z(3)));
}

#[test]
fn indexof_empty_needle_out_of_range_returns_minus_one() {
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(indexof(&hay, &Word::empty(), &z(-1), &live()), Ok(z(-1)));
    assert_eq!(indexof(&hay, &Word::empty(), &z(4), &live()), Ok(z(-1)));
}

#[test]
fn indexof_not_found_returns_minus_one() {
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(indexof(&hay, &word(&[0x63]), &z(0), &live()), Ok(z(-1)));
}

#[test]
fn indexof_skips_earlier_occurrences() {
    // "aba": the first 'a' is at 0; asked from 1, the next 'a' is at 2.
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(indexof(&hay, &word(&[0x61]), &z(1), &live()), Ok(z(2)));
}

#[test]
fn indexof_start_past_end_returns_minus_one() {
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(indexof(&hay, &word(&[0x61]), &z(3), &live()), Ok(z(-1)));
}

// --- str.contains / str.prefixof / str.suffixof -------------------------------

#[test]
fn contains_empty_needle_is_true() {
    assert_eq!(
        contains(&word(&[0x61, 0x62]), &Word::empty(), &live()),
        Ok(true)
    );
}

#[test]
fn contains_reports_presence() {
    let hay = word(&[0x61, 0x62, 0x61]);
    assert_eq!(contains(&hay, &word(&[0x62]), &live()), Ok(true));
    assert_eq!(contains(&hay, &word(&[0x61, 0x61]), &live()), Ok(false));
    assert_eq!(
        contains(&hay, &word(&[0x61, 0x62, 0x61, 0x61]), &live()),
        Ok(false)
    );
}

#[test]
fn prefixof_and_suffixof_boundaries() {
    let a = word(&[0x61]);
    let ab = word(&[0x61, 0x62]);
    assert_eq!(prefixof(&a, &ab, &live()), Ok(true));
    assert_eq!(prefixof(&ab, &a, &live()), Ok(false));
    assert_eq!(prefixof(&a, &a, &live()), Ok(true));
    assert_eq!(suffixof(&word(&[0x62]), &ab, &live()), Ok(true));
    assert_eq!(suffixof(&a, &ab, &live()), Ok(false));
}

// --- str.< / str.<= ----------------------------------------------------------

#[test]
fn lexicographic_orders_code_points_above_0xffff() {
    let lo = word(&[0x10000]);
    let hi = word(&[0x10001]);
    assert_eq!(lt(&lo, &hi, &live()), Ok(true));
    assert_eq!(lt(&hi, &lo, &live()), Ok(false));
    assert_eq!(le(&lo, &hi, &live()), Ok(true));
    assert_eq!(le(&hi, &lo, &live()), Ok(false));
    let top = word(&[0x2ffff]);
    let next = word(&[0x2fffe]);
    assert_eq!(lt(&next, &top, &live()), Ok(true));
}

#[test]
fn lexicographic_prefix_comes_before_its_extension() {
    let a = word(&[0x41]);
    let ab = word(&[0x41, 0x42]);
    assert_eq!(lt(&a, &ab, &live()), Ok(true));
    assert_eq!(lt(&ab, &a, &live()), Ok(false));
    assert_eq!(le(&a, &a, &live()), Ok(true));
    assert_eq!(le(&ab, &a, &live()), Ok(false));
}

// --- str.replace / str.replace_all --------------------------------------------

#[test]
fn replace_uses_the_first_occurrence() {
    let aaa = word(&[0x61, 0x61, 0x61]);
    let aa = word(&[0x61, 0x61]);
    let b = word(&[0x62]);
    assert_eq!(
        replace(&aaa, &aa, &b, &NO_BOUND, &live()),
        Ok(word(&[0x62, 0x61]))
    );
}

#[test]
fn replace_empty_needle_prepends() {
    let ab = word(&[0x61, 0x62]);
    let x = word(&[0x58]);
    assert_eq!(
        replace(&ab, &Word::empty(), &x, &NO_BOUND, &live()),
        Ok(word(&[0x58, 0x61, 0x62]))
    );
}

#[test]
fn replace_not_found_leaves_the_word() {
    let ab = word(&[0x61, 0x62]);
    let c = word(&[0x63]);
    assert_eq!(replace(&ab, &c, &word(&[0x58]), &NO_BOUND, &live()), Ok(ab));
}

#[test]
fn replace_all_is_non_overlapping_and_leftmost() {
    let aaa = word(&[0x61, 0x61, 0x61]);
    let aa = word(&[0x61, 0x61]);
    let b = word(&[0x62]);
    assert_eq!(
        replace_all(&aaa, &aa, &b, &NO_BOUND, &live()),
        Ok(word(&[0x62, 0x61]))
    );
}

#[test]
fn replace_all_does_not_rescan_the_replacement() {
    // replace_all("ab", "b", "ab"): the single 'b' at 1 becomes "ab", giving
    // "aab"; the replacement's own 'b' is not replaced again.
    let ab = word(&[0x61, 0x62]);
    let b = word(&[0x62]);
    let abr = word(&[0x61, 0x62]);
    assert_eq!(
        replace_all(&ab, &b, &abr, &NO_BOUND, &live()),
        Ok(word(&[0x61, 0x61, 0x62]))
    );
}

#[test]
fn replace_all_empty_needle_leaves_the_word() {
    let ab = word(&[0x61, 0x62]);
    let x = word(&[0x58]);
    assert_eq!(
        replace_all(&ab, &Word::empty(), &x, &NO_BOUND, &live()),
        Ok(ab)
    );
}

// --- str.is_digit ------------------------------------------------------------

#[test]
fn is_digit_is_true_only_for_a_single_ascii_digit() {
    assert_eq!(is_digit(&word(&[0x30]), &live()), Ok(true));
    assert_eq!(is_digit(&word(&[0x39]), &live()), Ok(true));
    assert_eq!(is_digit(&word(&[0x41]), &live()), Ok(false));
    assert_eq!(is_digit(&Word::empty(), &live()), Ok(false));
    assert_eq!(is_digit(&word(&[0x30, 0x39]), &live()), Ok(false));
    assert_eq!(is_digit(&word(&[0x2480]), &live()), Ok(false));
}

// --- str.to_int / str.from_int ------------------------------------------------

#[test]
fn to_int_reads_nonempty_ascii_digits_with_leading_zeros() {
    assert_eq!(to_int(&word(&[0x30, 0x30, 0x30, 0x37]), &live()), Ok(z(7)));
    assert_eq!(to_int(&word(&[0x30]), &live()), Ok(z(0)));
}

#[test]
fn to_int_refuses_empty_sign_and_whitespace() {
    assert_eq!(to_int(&Word::empty(), &live()), Ok(z(-1)));
    assert_eq!(to_int(&word(&[0x2d, 0x31]), &live()), Ok(z(-1)));
    assert_eq!(to_int(&word(&[0x2b, 0x31]), &live()), Ok(z(-1)));
    assert_eq!(to_int(&word(&[0x20, 0x31]), &live()), Ok(z(-1)));
    assert_eq!(to_int(&word(&[0x31, 0x20]), &live()), Ok(z(-1)));
}

#[test]
fn to_int_refuses_a_non_ascii_digit() {
    // U+FF10 FULLWIDTH DIGIT ZERO is a Unicode decimal digit (Nd), not an ASCII digit.
    assert_eq!(to_int(&word(&[0xFF10, 0x31]), &live()), Ok(z(-1)));
}

#[test]
fn from_int_negative_gives_empty_and_zero_gives_zero() {
    assert_eq!(from_int(&z(-1), &NO_BOUND, &live()), Ok(Word::empty()));
    assert_eq!(from_int(&z(0), &NO_BOUND, &live()), Ok(word(&[0x30])));
    assert_eq!(
        from_int(&z(123), &NO_BOUND, &live()),
        Ok(word(&[0x31, 0x32, 0x33]))
    );
}

#[test]
fn from_int_keeps_every_digit_of_a_huge_value() {
    let value = big("123456789012345678901234567890");
    let word = from_int(&value, &NO_BOUND, &live()).expect("fits the unbounded budget");
    let digits: Vec<u32> = word.points().iter().map(|d| d - 0x30).collect();
    assert_eq!(digits.len(), 30);
    assert_eq!(digits[0], 1);
    assert_eq!(digits.last(), Some(&0));
}

// --- str.to_code / str.from_code ----------------------------------------------

#[test]
fn to_code_requires_a_singleton() {
    assert_eq!(to_code(&Word::empty(), &live()), Ok(z(-1)));
    assert_eq!(to_code(&word(&[0x61, 0x62]), &live()), Ok(z(-1)));
    assert_eq!(to_code(&word(&[0x61]), &live()), Ok(z(0x61)));
    assert_eq!(to_code(&word(&[0]), &live()), Ok(z(0)));
}

#[test]
fn from_code_bounds_the_theory_alphabet() {
    assert_eq!(from_code(&z(-1), &NO_BOUND, &live()), Ok(Word::empty()));
    assert_eq!(
        from_code(&z(0x30000), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
    assert_eq!(
        from_code(&z(0x2ffff), &NO_BOUND, &live()),
        Ok(word(&[0x2ffff]))
    );
    assert_eq!(from_code(&z(0), &NO_BOUND, &live()), Ok(word(&[0])));
}

#[test]
fn from_code_of_an_integer_past_thirty_two_bits_is_empty() {
    // 2^32 and 2^32 + 0x41 are outside the alphabet; their low 32 bits (0 and
    // 0x41) are code points and must not be read as the argument.
    assert_eq!(
        from_code(&z(0x1_0000_0000), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
    assert_eq!(
        from_code(&z(0x1_0000_0041), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
    assert_eq!(
        from_code(&z(i64::MAX), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
}

// --- exact indices never truncate ---------------------------------------------

#[test]
fn an_index_beyond_any_machine_word_is_decided_not_truncated() {
    // 2^64 and 2^64 + 1 are exact integers past u64; a truncated index would
    // land at 0 and return a character, but the argument is out of range.
    let hay = word(&[0x61, 0x62, 0x63]);
    assert_eq!(
        at(&hay, &big("18446744073709551616"), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
    assert_eq!(
        at(&hay, &big("18446744073709551617"), &NO_BOUND, &live()),
        Ok(Word::empty())
    );
    // A length far beyond any machine word still clamps to the remainder.
    assert_eq!(
        substr(
            &hay,
            &z(1),
            &big("18446744073709551616"),
            &NO_BOUND,
            &live()
        ),
        Ok(word(&[0x62, 0x63]))
    );
}

// --- budgets: each bound exhausted, nothing partial ---------------------------

#[test]
fn concat_refuses_before_it_builds_when_over_bound() {
    let a = word(&[0x61, 0x62]);
    let b = word(&[0x63]);
    assert_eq!(
        concat(&a, &b, &WordBudget::new(2), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::Concat,
            bound: StringBound::ResultLength
        })
    );
    // At exactly the bound it builds.
    assert_eq!(
        concat(&a, &b, &WordBudget::new(3), &live()),
        Ok(word(&[0x61, 0x62, 0x63]))
    );
}

#[test]
fn at_and_from_code_refuse_a_zero_length_bound() {
    assert_eq!(
        at(&word(&[0x61]), &z(0), &WordBudget::new(0), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::At,
            bound: StringBound::ResultLength
        })
    );
    assert_eq!(
        from_code(&z(0x61), &WordBudget::new(0), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::FromCode,
            bound: StringBound::ResultLength
        })
    );
}

#[test]
fn substr_refuses_before_it_builds_when_over_bound() {
    let w = word(&[0x61, 0x62, 0x63]);
    assert_eq!(
        substr(&w, &z(0), &z(3), &WordBudget::new(2), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::Substr,
            bound: StringBound::ResultLength
        })
    );
}

#[test]
fn replace_refuses_before_it_builds_when_over_bound() {
    let aaa = word(&[0x61, 0x61, 0x61]);
    let aa = word(&[0x61, 0x61]);
    let xy = word(&[0x58, 0x59]);
    assert_eq!(
        replace(&aaa, &aa, &xy, &WordBudget::new(2), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::Replace,
            bound: StringBound::ResultLength
        })
    );
}

#[test]
fn replace_all_refuses_before_it_allocates_when_over_bound() {
    // The result would be 3 code points; a bound of 2 refuses before any
    // allocation, and the operands are left untouched.
    let aaa = word(&[0x61, 0x61, 0x61]);
    let a = word(&[0x61]);
    let x = word(&[0x58]);
    assert_eq!(
        replace_all(&aaa, &a, &x, &WordBudget::new(2), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::ReplaceAll,
            bound: StringBound::ResultLength
        })
    );
    assert_eq!(aaa.points(), &[0x61, 0x61, 0x61]);
}

#[test]
fn from_int_refuses_before_it_builds_when_over_bound() {
    assert_eq!(
        from_int(&z(1234567), &WordBudget::new(6), &live()),
        Err(StringError::Incomplete {
            operation: StringOperation::FromInt,
            bound: StringBound::ResultLength
        })
    );
    assert_eq!(
        from_int(&z(1234567), &WordBudget::new(7), &live()),
        Ok(word(&[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37]))
    );
}

// --- stops: a stopped control gives the stop, never a budget ------------------

#[test]
fn a_stopped_control_stops_before_any_bound_is_checked() {
    let hay = word(&[0x61, 0x62, 0x63]);
    let t = word(&[0x61]);
    let c = stopped();
    let is_stop = |e: StringError| e == StringError::Stopped(StopReason::Cancelled);
    assert!(is_stop(
        concat(&hay, &t, &WordBudget::new(1), &c).unwrap_err()
    ));
    assert!(is_stop(length(&hay, &c).unwrap_err()));
    assert!(is_stop(
        at(&hay, &z(0), &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(
        substr(&hay, &z(0), &z(1), &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(
        replace(&hay, &t, &t, &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(
        replace_all(&hay, &t, &t, &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(
        from_int(&z(1), &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(
        from_code(&z(1), &WordBudget::new(0), &c).unwrap_err()
    ));
    assert!(is_stop(indexof(&hay, &t, &z(0), &c).unwrap_err()));
    assert!(is_stop(contains(&hay, &t, &c).unwrap_err()));
    assert!(is_stop(prefixof(&t, &hay, &c).unwrap_err()));
    assert!(is_stop(suffixof(&t, &hay, &c).unwrap_err()));
    assert!(is_stop(lt(&hay, &t, &c).unwrap_err()));
    assert!(is_stop(le(&hay, &t, &c).unwrap_err()));
    assert!(is_stop(is_digit(&hay, &c).unwrap_err()));
    assert!(is_stop(to_int(&hay, &c).unwrap_err()));
    assert!(is_stop(to_code(&hay, &c).unwrap_err()));
}
