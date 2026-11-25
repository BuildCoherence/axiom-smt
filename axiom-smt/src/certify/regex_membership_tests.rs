//! Whole-word regex membership, edge by edge. Every test names the standard's
//! sentence it pins and writes the expected value out in full. A stopped
//! control is observed before any bound; a bound refusal is `Incomplete`, never
//! a guessed truth value.

use crate::certify::regex_membership::{
    Node, Re, RegexBound, RegexBudget, RegexError, RegexInvalid, RegexOperation,
};
use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    token.cancel();
    control
}

fn w(pts: &[u32]) -> Word {
    Word::from(pts)
}

fn z(v: i64) -> ExactInteger {
    ExactInteger::from(v)
}

fn big(v: &str) -> ExactInteger {
    ExactInteger::parse(v).expect("a decimal literal")
}

const NOB: RegexBudget = RegexBudget::new(usize::MAX);

/// Decides whole-word membership on a live control with the unbounded budget.
fn member(re: &Re, root: u32, word: &Word) -> bool {
    re.membership(root, word, &NOB, &live())
        .expect("a live, unbounded evaluation completes")
}

/// A single-code-point word.
fn c(c: u32) -> Word {
    w(&[c])
}

/// The code point for "a".
const A: u32 = 0x61;
/// The code point for "b".
const B: u32 = 0x62;
/// The code point for "c".
const C: u32 = 0x63;

// --- whole-word membership ---------------------------------------------------

#[test]
fn to_re_rejects_a_proper_prefix_and_suffix() {
    let mut re = Re::new();
    let ab = re.to_re(w(&[A, B])).expect("a well-formed test table");
    assert!(member(&re, ab, &w(&[A, B])));
    // The proper prefix "a" is not a match.
    assert!(!member(&re, ab, &w(&[A])));
    // The proper suffix "b" is not a match.
    assert!(!member(&re, ab, &w(&[B])));
    // A longer extension is not a match.
    assert!(!member(&re, ab, &w(&[A, B, A])));
}

#[test]
fn to_re_of_the_empty_word_is_the_empty_word_alone() {
    let mut re = Re::new();
    let empty = re.to_re(w(&[])).expect("a well-formed test table");
    assert!(member(&re, empty, &w(&[])));
    assert!(!member(&re, empty, &w(&[A])));
}

// --- star --------------------------------------------------------------------

#[test]
fn star_of_an_operand_accepting_the_empty_word() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let oa = re.opt(a).expect("a well-formed test table");
    let star = re.star(oa).expect("a well-formed test table");
    // Empty word: zero pieces.
    assert!(member(&re, star, &w(&[])));
    // "a": one piece.
    assert!(member(&re, star, &w(&[A])));
    // "aa": two pieces, or a piece plus padding.
    assert!(member(&re, star, &w(&[A, A])));
    // "b" is not in opt(a).
    assert!(!member(&re, star, &w(&[B])));
}

#[test]
fn star_of_a_star() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let inner = re.star(a).expect("a well-formed test table");
    let outer = re.star(inner).expect("a well-formed test table");
    assert!(member(&re, outer, &w(&[])));
    assert!(member(&re, outer, &w(&[A])));
    assert!(member(&re, outer, &w(&[A, A, A])));
    assert!(!member(&re, outer, &w(&[B])));
}

#[test]
fn star_of_the_empty_language_is_exactly_the_empty_word() {
    let mut re = Re::new();
    let none = re.none().expect("a well-formed test table");
    let star = re.star(none).expect("a well-formed test table");
    assert!(member(&re, star, &w(&[])));
    assert!(!member(&re, star, &w(&[A])));
    assert!(!member(&re, star, &w(&[A, B])));
}

#[test]
fn star_always_accepts_the_empty_word() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let star = re.star(a).expect("a well-formed test table");
    // The star never rejects the empty word, no matter the operand.
    assert!(member(&re, star, &w(&[])));
}

// --- power and loop ----------------------------------------------------------

#[test]
fn power_zero_of_re_none_is_the_empty_word_alone() {
    let mut re = Re::new();
    let none = re.none().expect("a well-formed test table");
    let p = re.pow(none, z(0)).expect("a well-formed test table");
    assert!(member(&re, p, &w(&[])));
    assert!(!member(&re, p, &w(&[A])));
}

#[test]
fn power_zero_of_anything_is_the_empty_word_alone() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let sa = re.star(a).expect("a well-formed test table");
    let p = re.pow(sa, z(0)).expect("a well-formed test table");
    assert!(member(&re, p, &w(&[])));
    assert!(!member(&re, p, &w(&[A, A])));
}

#[test]
fn power_above_length_of_non_nullable_operand_is_false() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let p = re.pow(a, z(5)).expect("a well-formed test table");
    // "a" has length 1 < 5, the operand is non-nullable: five pieces are needed.
    assert!(!member(&re, p, &w(&[A])));
    assert!(!member(&re, p, &w(&[])));
    // Five pieces: "aaaaa".
    assert!(member(&re, p, &w(&[A; 5])));
}

#[test]
fn power_above_length_of_nullable_operand_is_decided_by_the_pieces() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let oa = re.opt(a).expect("a well-formed test table");
    let p = re.pow(oa, z(5)).expect("a well-formed test table");
    // "a" with four empty paddings: true.
    assert!(member(&re, p, &w(&[A])));
    // The empty word: five empty pieces: true.
    assert!(member(&re, p, &w(&[])));
    // "b": not in opt(a), a non-empty word: false.
    assert!(!member(&re, p, &w(&[B])));
}

#[test]
fn power_of_a_hundred_and_something_thirty_billion_decides_exactly() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let oa = re.opt(a).expect("a well-formed test table");
    let p = re
        .pow(oa, big("1000000000000000000000000000000"))
        .expect("a well-formed test table");
    assert!(member(&re, p, &w(&[A])));
    assert!(member(&re, p, &w(&[])));
    assert!(!member(&re, p, &w(&[B])));
    // A non-nullable operand at the same index cannot match a short word.
    let p2 = re
        .pow(a, big("1000000000000000000000000000000"))
        .expect("a well-formed test table");
    assert!(!member(&re, p2, &w(&[A])));
}

#[test]
fn loop_from_two_to_a_huge_upper_bound_decides_exactly() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let l = re
        .loop_(a, z(2), big("1000000000000000000000000000000"))
        .expect("a well-formed test table");
    // Two or more "a" pieces.
    assert!(member(&re, l, &w(&[A, A])));
    assert!(member(&re, l, &w(&[A; 7])));
    // One piece is below the lower bound.
    assert!(!member(&re, l, &w(&[A])));
    assert!(!member(&re, l, &w(&[])));
}

#[test]
fn a_reversed_loop_is_empty() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let l = re.loop_(a, z(2), z(1)).expect("a well-formed test table");
    assert!(!member(&re, l, &w(&[])));
    assert!(!member(&re, l, &w(&[A])));
    assert!(!member(&re, l, &w(&[A, A])));
}

#[test]
fn a_loop_with_equal_bounds_is_that_exact_power() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let l = re.loop_(a, z(3), z(3)).expect("a well-formed test table");
    assert!(member(&re, l, &w(&[A; 3])));
    assert!(!member(&re, l, &w(&[A; 2])));
    assert!(!member(&re, l, &w(&[A; 4])));
}

#[test]
fn loop_zero_to_one_of_a_non_nullable_is_empty_or_one_piece() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let l = re.loop_(a, z(0), z(1)).expect("a well-formed test table");
    assert!(member(&re, l, &w(&[A])));
    // a^0 is the empty word, so it is in the loop even though the operand is
    // non-nullable.
    assert!(member(&re, l, &w(&[])));
    assert!(!member(&re, l, &w(&[A, A])));
}

// --- plus and opt ------------------------------------------------------------

#[test]
fn opt_of_a_literal_is_the_empty_word_or_the_literal() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let o = re.opt(a).expect("a well-formed test table");
    assert!(member(&re, o, &w(&[])));
    assert!(member(&re, o, &w(&[A])));
    assert!(!member(&re, o, &w(&[A, A])));
    assert!(!member(&re, o, &w(&[B])));
}

#[test]
fn plus_of_a_non_nullable_operand_never_accepts_empty() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let p = re.plus(a).expect("a well-formed test table");
    assert!(!member(&re, p, &w(&[])));
    assert!(member(&re, p, &w(&[A])));
    assert!(member(&re, p, &w(&[A, A])));
}

#[test]
fn plus_of_a_nullable_operand_accepts_the_empty_word() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let oa = re.opt(a).expect("a well-formed test table");
    let p = re.plus(oa).expect("a well-formed test table");
    assert!(member(&re, p, &w(&[])));
    assert!(member(&re, p, &w(&[A])));
    assert!(!member(&re, p, &w(&[B])));
}

// --- complement and difference ----------------------------------------------

#[test]
fn complement_accepts_a_code_point_outside_every_literal() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let cmp = re.comp(a).expect("a well-formed test table");
    // The last alphabet code point is not in to_re("a").
    assert!(member(&re, cmp, &c(0x2FFFF)));
    assert!(member(&re, cmp, &c(B)));
    assert!(!member(&re, cmp, &c(A)));
    // The complement is over every word of the alphabet, including empty.
    assert!(member(&re, cmp, &w(&[])));
}

#[test]
fn complement_of_re_all_is_empty() {
    let mut re = Re::new();
    let all = re.all().expect("a well-formed test table");
    let cmp = re.comp(all).expect("a well-formed test table");
    assert!(!member(&re, cmp, &w(&[])));
    assert!(!member(&re, cmp, &w(&[A])));
    assert!(!member(&re, cmp, &c(0x2FFFF)));
}

#[test]
fn complement_of_re_allchar_accepts_all_but_single_letters() {
    let mut re = Re::new();
    let ac = re.allchar().expect("a well-formed test table");
    let cmp = re.comp(ac).expect("a well-formed test table");
    assert!(member(&re, cmp, &w(&[])));
    assert!(member(&re, cmp, &w(&[A, B])));
    assert!(!member(&re, cmp, &c(A)));
}

#[test]
fn difference_excludes_the_second_language() {
    let mut re = Re::new();
    let ac = re.allchar().expect("a well-formed test table");
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let d = re.diff(ac, a).expect("a well-formed test table");
    assert!(member(&re, d, &c(B)));
    assert!(!member(&re, d, &c(A)));
    // A two-letter word is not in allchar, hence not in the difference.
    assert!(!member(&re, d, &w(&[A, B])));
}

#[test]
fn difference_of_a_literal_from_itself_is_empty() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let d = re.diff(a, a).expect("a well-formed test table");
    assert!(!member(&re, d, &w(&[])));
    assert!(!member(&re, d, &c(A)));
}

// --- intersection and union --------------------------------------------------

#[test]
fn intersection_of_disjoint_literals_is_empty() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let b = re.to_re(w(&[B])).expect("a well-formed test table");
    let i = re.inter(vec![a, b]).expect("a well-formed test table");
    assert!(!member(&re, i, &c(A)));
    assert!(!member(&re, i, &c(B)));
    assert!(!member(&re, i, &w(&[])));
}

#[test]
fn intersection_with_a_complement_is_nonempty_where_expected() {
    let mut re = Re::new();
    let ac = re.allchar().expect("a well-formed test table");
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let ca = re.comp(a).expect("a well-formed test table");
    let i = re.inter(vec![ac, ca]).expect("a well-formed test table");
    // allchar and the complement of "a": every one-letter word but "a".
    assert!(member(&re, i, &c(B)));
    assert!(!member(&re, i, &c(A)));
}

#[test]
fn union_of_literals_is_their_disjunction() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let b = re.to_re(w(&[B])).expect("a well-formed test table");
    let u = re.union(vec![a, b]).expect("a well-formed test table");
    assert!(member(&re, u, &c(A)));
    assert!(member(&re, u, &c(B)));
    assert!(!member(&re, u, &c(C)));
    assert!(!member(&re, u, &w(&[A, B])));
}

// --- range -------------------------------------------------------------------

#[test]
fn range_between_two_single_letters() {
    let mut re = Re::new();
    let r = re
        .range(w(&[A]), w(&[B]))
        .expect("a well-formed test table");
    assert!(member(&re, r, &c(A)));
    assert!(member(&re, r, &c(B)));
    assert!(!member(&re, r, &c(C)));
    // A two-letter word is not in the range.
    assert!(!member(&re, r, &w(&[A, B])));
}

#[test]
fn a_reversed_range_is_empty() {
    let mut re = Re::new();
    let r = re
        .range(w(&[B]), w(&[A]))
        .expect("a well-formed test table");
    assert!(!member(&re, r, &c(A)));
    assert!(!member(&re, r, &c(B)));
    assert!(!member(&re, r, &w(&[])));
}

#[test]
fn a_range_with_a_two_letter_endpoint_is_empty() {
    let mut re = Re::new();
    let r = re
        .range(w(&[A, B]), w(&[B]))
        .expect("a well-formed test table");
    assert!(!member(&re, r, &c(B)));
    assert!(!member(&re, r, &w(&[A, B])));
}

#[test]
fn the_alphabets_last_code_point_in_a_range() {
    let mut re = Re::new();
    let r = re
        .range(w(&[0x2FFFF]), w(&[0x2FFFF]))
        .expect("a well-formed test table");
    assert!(member(&re, r, &c(0x2FFFF)));
    assert!(!member(&re, r, &c(0x2FFFE)));
}

// --- allchar -----------------------------------------------------------------

#[test]
fn allchar_accepts_exactly_one_letter() {
    let mut re = Re::new();
    let ac = re.allchar().expect("a well-formed test table");
    assert!(!member(&re, ac, &w(&[])));
    assert!(member(&re, ac, &c(A)));
    assert!(member(&re, ac, &c(0x2FFFF)));
    assert!(!member(&re, ac, &w(&[A, B])));
}

// --- concatenation -----------------------------------------------------------

#[test]
fn concatenation_with_an_empty_language_factor_is_empty() {
    let mut re = Re::new();
    let none = re.none().expect("a well-formed test table");
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let cnode = re.concat(vec![none, a]).expect("a well-formed test table");
    assert!(!member(&re, cnode, &w(&[])));
    assert!(!member(&re, cnode, &c(A)));
    assert!(!member(&re, cnode, &w(&[A, A])));
}

#[test]
fn three_way_concatenation_with_only_one_working_split() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let b = re.to_re(w(&[B])).expect("a well-formed test table");
    let cnode = re.to_re(w(&[C])).expect("a well-formed test table");
    let c = re
        .concat(vec![a, b, cnode])
        .expect("a well-formed test table");
    assert!(member(&re, c, &w(&[A, B, C])));
    // Only the single split a|b|c works; a permuted word does not.
    assert!(!member(&re, c, &w(&[A, C, B])));
    assert!(!member(&re, c, &w(&[A, B])));
}

#[test]
fn concatenation_of_a_nullable_and_non_nullable() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let oa = re.opt(a).expect("a well-formed test table");
    let b = re.to_re(w(&[B])).expect("a well-formed test table");
    let cat = re.concat(vec![oa, b]).expect("a well-formed test table");
    assert!(member(&re, cat, &c(B)));
    assert!(member(&re, cat, &w(&[A, B])));
    assert!(!member(&re, cat, &c(A)));
    assert!(!member(&re, cat, &w(&[])));
}

// --- stops -------------------------------------------------------------------

#[test]
fn a_stopped_control_stops_before_anything_is_decided() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let star = re.star(a).expect("a well-formed test table");
    let out = re.membership(star, &w(&[A; 4]), &NOB, &stopped());
    match out {
        Err(RegexError::Stopped(StopReason::Cancelled)) => {}
        other => panic!("a stopped control must stop, got {other:?}"),
    }
}

// --- the shared operand ------------------------------------------------------

#[test]
fn a_shared_subexpression_is_decided_once_and_reused() {
    let mut re = Re::new();
    // The same `a*` node is interned and reused at both operands.
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let star = re.star(a).expect("a well-formed test table");
    // Two operands share the same node id; the inter of star with itself.
    let i = re
        .inter(vec![star, star])
        .expect("a well-formed test table");
    assert!(member(&re, i, &w(&[A, A])));
    assert!(member(&re, i, &w(&[])));
    assert!(!member(&re, i, &c(B)));
}

#[test]
fn a_reversed_loop_is_empty_for_every_word() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let rev = re
        .loop_(a, ExactInteger::from(2), ExactInteger::from(1))
        .expect("a well-formed test table");
    // n1 > n2: the union over an empty range is the empty language.
    assert!(!member(&re, rev, &w(&[A])));
    assert!(!member(&re, rev, &w(&[A, A])));
    assert!(!member(&re, rev, &w(&[])));
}

#[test]
fn a_loop_with_equal_bounds_is_that_single_power() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed test table");
    let l = re
        .loop_(a, ExactInteger::from(2), ExactInteger::from(2))
        .expect("a well-formed test table");
    assert!(member(&re, l, &w(&[A, A])));
    assert!(!member(&re, l, &w(&[A])));
    assert!(!member(&re, l, &w(&[A, A, A])));
}

#[test]
fn allchar_rejects_the_empty_word_and_two_letter_words() {
    let mut re = Re::new();
    let ac = re.allchar().expect("a well-formed test table");
    assert!(!member(&re, ac, &w(&[])));
    assert!(!member(&re, ac, &w(&[A, B])));
    assert!(member(&re, ac, &c(A)));
    assert!(member(&re, ac, &c(0x2FFFF)));
}

#[test]
fn piece_counts_carry_across_the_words_of_the_count_set() {
    // A count of pieces is one bit of a multi-word set; the counts 64, 128 and
    // 192 sit on a word boundary.
    for n in [63usize, 64, 65, 127, 128, 129, 191, 192, 193, 200] {
        let mut re = Re::new();
        let a = re.to_re(w(&[A])).expect("a well-formed test table");
        let count = i64::try_from(n).unwrap();
        let p = re.pow(a, z(count)).expect("a well-formed test table");
        let l = re
            .loop_(a, z(count), z(count))
            .expect("a well-formed test table");
        for node in [p, l] {
            assert!(member(&re, node, &w(&vec![A; n])), "{n} pieces");
            assert!(!member(&re, node, &w(&vec![A; n - 1])), "{n} pieces");
            assert!(!member(&re, node, &w(&vec![A; n + 1])), "{n} pieces");
        }
    }
}

// --- the word-boundary carry ------------------------------------------------

#[test]
fn a_non_nullable_power_of_sixty_four_reaches_the_sixty_fifth_bit() {
    let mut re = Re::new();
    let lit = re.to_re(c(A)).expect("a well-formed test table");
    let root = re.pow(lit, z(64)).expect("a well-formed test table");
    // Sixty-four pieces of one letter each: the piece count is bit 64, past
    // the last bit of the first word. The power is exact, so any other
    // letter count is out.
    assert!(member(&re, root, &w(&vec![A; 64])));
    assert!(!member(&re, root, &w(&vec![A; 63])));
    assert!(!member(&re, root, &w(&vec![A; 65])));
}

#[test]
fn a_two_letter_piece_power_at_128_reaches_the_sixty_fifth_bit() {
    let mut re = Re::new();
    let lit = re.to_re(w(&[A, B])).expect("a well-formed test table");
    let root = re.pow(lit, z(64)).expect("a well-formed test table");
    fn ab(n: u32) -> Word {
        let mut pts = Vec::with_capacity(n as usize * 2);
        for _ in 0..n {
            pts.push(A);
            pts.push(B);
        }
        Word::from(pts.as_slice())
    }
    // Sixty-four two-letter pieces: 128 letters, piece count bit 64, past the
    // first word. The power is exact, so any other piece count is out.
    assert!(member(&re, root, &ab(64)));
    assert!(!member(&re, root, &ab(63)));
    assert!(!member(&re, root, &ab(65)));
}

// --- polling inside the relation loops ---------------------------------------

#[test]
fn a_cancelled_control_is_observed_inside_the_relation_loops() {
    let mut re = Re::new();
    let lit = re.to_re(c(A)).expect("a well-formed test table");
    let star = re.star(lit).expect("a well-formed test table");
    let root = re
        .concat(vec![star, star])
        .expect("a well-formed test table");
    let word = w(&vec![A; 12000]);
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    // Cancel while the dense closure of the star, or its composition, runs.
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(1150));
        token.cancel();
    });
    let outcome = re.membership(root, &word, &NOB, &control);
    assert!(matches!(outcome, Err(RegexError::Stopped(_))));
}

// --- sub-interval lists reserved against the work budget ---------------------

#[test]
fn a_frames_sub_interval_list_is_reserved_against_the_work_budget() {
    let mut re = Re::new();
    let lit = re.to_re(c(A)).expect("a well-formed test table");
    let st = re.star(lit).expect("a well-formed test table");
    let root = re.pow(st, z(1)).expect("a well-formed test table");
    // 3 nodes x 28 intervals = 84 entries; the bound also clears the
    // split-set check (104/4 + 64 + 14 <= 104).
    let budget = RegexBudget::new(104);
    let outcome = re.membership(root, &w(&[A; 6]), &budget, &live());
    assert!(matches!(
        outcome,
        Err(RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries
        })
    ));
}

// --- typed refusals of malformed nodes ---------------------------------------

#[test]
fn an_n_ary_construction_with_one_child_is_a_typed_refusal() {
    let mut re = Re::new();
    let a = re.all().expect("a well-formed test table");
    let out = re.intern(Node::Concat(vec![a]));
    assert!(matches!(
        out,
        Err(RegexError::Invalid(RegexInvalid::NaryTooFew))
    ));
    // The refusal leaves the table unchanged: the next intern takes the id
    // the refused node would have had.
    let next = re.none().expect("a well-formed test table");
    assert_eq!(next, 1);
}

#[test]
fn a_child_not_lower_than_its_parent_is_a_typed_refusal() {
    let mut re = Re::new();
    let a = re.none().expect("a well-formed test table");
    // The new node would receive id 1; a child at 3 is not strictly lower.
    let out = re.intern(Node::Concat(vec![a, 3]));
    assert!(matches!(
        out,
        Err(RegexError::Invalid(RegexInvalid::ChildNotLower))
    ));
    // A single-child constructor naming an absent node is refused the same
    // way, and the refused node is never pushed.
    let mut re2 = Re::new();
    let out2 = re2.intern(Node::Star(7));
    assert!(matches!(
        out2,
        Err(RegexError::Invalid(RegexInvalid::ChildNotLower))
    ));
    let next = re2.all().expect("a well-formed test table");
    assert_eq!(next, 0);
}
