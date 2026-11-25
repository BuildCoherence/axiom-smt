//! The membership kernel's work bound, pinned per constructor, the work it
//! spends against that bound, the budget checked before anything is built,
//! and the relations it holds at once. Every figure is written out from the
//! charges: a word of 70 letters has 71 positions, two relation words per
//! row, 142 words per relation and 1136 units for allocating one.

use crate::certify::regex_membership::{Re, RegexBound, RegexBudget, RegexError, RegexOperation};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::CheckLimits;

const A: u32 = 0x61;
const B: u32 = 0x62;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn w(pts: &[u32]) -> Word {
    Word::from(pts)
}

fn z(v: i64) -> ExactInteger {
    ExactInteger::from(v)
}

/// The literal "a" alone: 1136 + 71 * 2 = 1278.
const LITERAL: usize = 1278;

/// A table holding the literal "a" and one parent built over it by `build`.
fn over_literal(build: impl Fn(&mut Re, u32) -> u32) -> (Re, u32) {
    let mut re = Re::new();
    let lit = re.to_re(w(&[A])).expect("a well-formed table");
    let root = build(&mut re, lit);
    (re, root)
}

fn bound(re: &Re, root: u32, l: usize) -> usize {
    re.membership_work(root, l, &live())
        .expect("a bound that fits")
}

#[test]
fn each_constructors_own_bound_is_pinned_over_two_words_per_row() {
    let leaf = |make: fn(&mut Re) -> u32| {
        let mut re = Re::new();
        let root = make(&mut re);
        bound(&re, root, 70)
    };
    assert_eq!(leaf(|re| re.none().unwrap()), 1136);
    assert_eq!(leaf(|re| re.all().unwrap()), 1136 + 142);
    assert_eq!(leaf(|re| re.allchar().unwrap()), 1136 + 71);
    assert_eq!(leaf(|re| re.range(w(&[A]), w(&[B])).unwrap()), 1136 + 71);
    assert_eq!(leaf(|re| re.to_re(w(&[A, B])).unwrap()), 1136 + 71 * 3);
    let own = |build: fn(&mut Re, u32) -> u32| {
        let (re, root) = over_literal(build);
        bound(&re, root, 70) - LITERAL
    };
    assert_eq!(own(|re, a| re.union(vec![a, a]).unwrap()), 1136 + 2 * 142);
    assert_eq!(
        own(|re, a| re.inter(vec![a, a, a]).unwrap()),
        1136 + 3 * 142
    );
    assert_eq!(own(|re, a| re.comp(a).unwrap()), 1136 + 142);
    assert_eq!(own(|re, a| re.opt(a).unwrap()), 1136 + 142 + 71);
    assert_eq!(own(|re, a| re.diff(a, a).unwrap()), 1136 + 2 * 142);
    // A closure: the allocation, per row two units and a scan, and per
    // set bit a row union: 1136 + 71 * 4 + 71 * 142 + 71.
    assert_eq!(own(|re, a| re.star(a).unwrap()), 11_573);
    assert_eq!(own(|re, a| re.plus(a).unwrap()), 11_573);
    // A composition: 1136 + 142 + 71 * 142 = 11 360, one per operand after
    // the first.
    assert_eq!(own(|re, a| re.concat(vec![a, a]).unwrap()), 11_360);
    assert_eq!(own(|re, a| re.concat(vec![a, a, a]).unwrap()), 22_720);
    // The counted repetitions: 5 * 1136 + 3 * 142 + 3 * 71 + (4 * 7 + 1)
    // compositions, seven bits in 71.
    assert_eq!(own(|re, a| re.pow(a, z(3)).unwrap()), 335_759);
    assert_eq!(own(|re, a| re.loop_(a, z(1), z(3)).unwrap()), 335_759);
}

#[test]
fn the_bound_counts_each_shared_node_once_and_grows_with_the_rows() {
    let (re, root) = over_literal(|re, a| {
        let s = re.star(a).unwrap();
        re.concat(vec![s, a, s]).unwrap()
    });
    assert_eq!(bound(&re, root, 70), LITERAL + 11_573 + 2 * 11_360);
    // Sixty-four positions fit one relation word per row, sixty-five need
    // two: the literal alone is 8 * 64 + 64 * 2 and 8 * 130 + 65 * 2.
    let mut lit = Re::new();
    let a = lit.to_re(w(&[A])).unwrap();
    assert_eq!(bound(&lit, a, 63), 640);
    assert_eq!(bound(&lit, a, 64), 1170);
}

/// The work a decided membership spent, checked against its bound.
fn spent(re: &Re, root: u32, word: &Word) -> usize {
    let run = re
        .membership_with_work(root, word, &RegexBudget::unbounded(), &live())
        .expect("an unbounded membership decides");
    assert!(run.work <= bound(re, root, word.len()));
    run.work
}

#[test]
fn the_work_spent_is_the_bound_where_the_bound_is_exact() {
    let word = w(&[A; 70]);
    let exact: [fn(&mut Re, u32) -> u32; 6] = [
        |re, a| re.union(vec![a, a]).unwrap(),
        |re, a| re.inter(vec![a, a]).unwrap(),
        |re, a| re.comp(a).unwrap(),
        |re, a| re.opt(a).unwrap(),
        |re, a| re.diff(a, a).unwrap(),
        |re, _| re.allchar().unwrap(),
    ];
    for build in exact {
        let (re, root) = over_literal(build);
        assert_eq!(spent(&re, root, &word), bound(&re, root, 70));
    }
    for make in [Re::none, Re::all] {
        let mut re = Re::new();
        let root = make(&mut re).unwrap();
        assert_eq!(spent(&re, root, &word), bound(&re, root, 70));
    }
}

#[test]
fn the_work_spent_by_the_repetitions_is_pinned() {
    let word = w(&[A; 70]);
    // The closure of the literal: 1136 + 71 * 4 + 70 row unions of two words.
    let (re, root) = over_literal(|re, a| re.star(a).unwrap());
    assert_eq!(spent(&re, root, &word), LITERAL + 1560);
    let (re, root) = over_literal(|re, a| re.plus(a).unwrap());
    assert_eq!(spent(&re, root, &word), LITERAL + 1560 + 71);
    // One composition: 1136 + 142 + 70 row unions of two words.
    let (re, root) = over_literal(|re, a| re.concat(vec![a, a]).unwrap());
    assert_eq!(spent(&re, root, &word), LITERAL + 1418);
    // The cube by squaring: the identity and the copied base, 1136 + 71 +
    // 1278, then the identity times the base (1420), the base squared and
    // the base times the square (1418 each).
    let (re, root) = over_literal(|re, a| re.pow(a, z(3)).unwrap());
    assert_eq!(spent(&re, root, &word), LITERAL + 6741);
    // One to three: the optional piece (1349), the base to the first
    // (3905), the optional piece squared (5465) and their composition
    // (1418).
    let (re, root) = over_literal(|re, a| re.loop_(a, z(1), z(3)).unwrap());
    assert_eq!(spent(&re, root, &word), LITERAL + 12_137);
}

#[test]
fn a_budget_below_the_bound_is_incomplete_before_anything_is_built() {
    let (re, root) = over_literal(|re, a| re.star(a).unwrap());
    let word = w(&[A; 70]);
    let total = bound(&re, root, 70);
    let below = re.membership_with_work(root, &word, &RegexBudget::new(total - 1), &live());
    assert!(matches!(
        below,
        Err(RegexError::Incomplete {
            operation: RegexOperation::Membership,
            bound: RegexBound::MemoEntries
        })
    ));
    let at = re
        .membership_with_work(root, &word, &RegexBudget::new(total), &live())
        .expect("the bound fits");
    assert!(at.member);
}

#[test]
fn a_relation_is_dropped_once_its_last_parent_is_built() {
    // A column of a thousand options holds two relations at once: the
    // child and the parent being built.
    let mut re = Re::new();
    let mut cur = re.to_re(w(&[A])).unwrap();
    for _ in 0..1000 {
        cur = re.opt(cur).unwrap();
    }
    let run = re
        .membership_with_work(cur, &w(&[A; 5]), &RegexBudget::unbounded(), &live())
        .expect("an unbounded membership decides");
    assert!(!run.member);
    assert_eq!(run.held, 2);
    // A node shared by two parents built apart is held until the second.
    let (re, root) = over_literal(|re, a| {
        let s = re.star(a).unwrap();
        let o = re.opt(a).unwrap();
        re.concat(vec![s, o]).unwrap()
    });
    let run = re
        .membership_with_work(root, &w(&[A; 3]), &RegexBudget::unbounded(), &live())
        .expect("an unbounded membership decides");
    assert!(run.member);
    assert_eq!(run.held, 3);
}

#[test]
fn a_loop_from_below_zero_counts_from_zero() {
    // `(_ re.loop -2 1)` of "a": zero pieces or one.
    let (re, root) = over_literal(|re, a| re.loop_(a, z(-2), z(1)).unwrap());
    for (letters, member) in [(0, true), (1, true), (2, false), (3, false)] {
        let run = re
            .membership_with_work(
                root,
                &w(&vec![A; letters]),
                &RegexBudget::unbounded(),
                &live(),
            )
            .expect("an unbounded membership decides");
        assert_eq!(run.member, member, "{letters} letters");
    }
}

/// A control that times out after `polls` polls.
fn stop_after(polls: usize) -> CheckControl {
    let seen = std::rc::Rc::new(std::cell::Cell::new(0usize));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            ..Default::default()
        },
        move || {
            seen.set(seen.get() + 1);
            if seen.get() <= polls {
                std::time::Duration::ZERO
            } else {
                std::time::Duration::from_secs(10)
            }
        },
    )
}

#[test]
fn a_stop_inside_the_closure_loop_is_stopped() {
    // `a*` on fifty letters polls once on entry, twice in each of the two
    // walks over the two nodes, once per row of the literal and once per
    // row of the closure: 1 + 2 + 2 + 51 + 51. Every stop before the last
    // of those polls is Stopped, and the closure's rows are the last 51.
    let (re, root) = over_literal(|re, a| re.star(a).unwrap());
    let word = w(&[A; 50]);
    let decided = (0..1000).find(|&polls| {
        match re.membership_with_work(root, &word, &RegexBudget::unbounded(), &stop_after(polls)) {
            Err(RegexError::Stopped(_)) => false,
            Ok(run) => {
                assert!(run.member);
                true
            }
            Err(other) => panic!("after {polls} polls: {other:?}"),
        }
    });
    assert_eq!(decided, Some(107));
}
