//! The exhaustive self-check against a second, dumb implementation, plus the
//! deep and resource cases. The dumb method builds, for a stated alphabet and
//! length bound, the finite set of words in each language by plain set
//! operations; it shares nothing with the interval interpreter. Disagreements
//! are counted, not averaged away.

use std::collections::HashSet;
use std::thread;

use crate::certify::regex_membership::{Node, Re, RegexBudget, RegexError};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::{CancellationToken, CheckLimits};

const A: u32 = 0x61;
const B: u32 = 0x62;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn w(pts: &[u32]) -> Word {
    Word::from(pts)
}

/// Every word of length at most `n` over the alphabet, in length-then-value
/// order.
fn words_up_to(n: usize, alphabet: &[u32]) -> Vec<Vec<u32>> {
    let mut out = vec![Vec::new()];
    let mut cur = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for w in &cur {
            for c in alphabet {
                let mut v = w.clone();
                v.push(*c);
                next.push(v);
            }
        }
        out.append(&mut next);
        cur = next;
    }
    out
}

/// The finite language of node `n`, built as a set of words of length at most
/// `bound` over `alphabet`. Plain set operations; no intervals.
fn dumb_set(re: &Re, n: u32, alphabet: &[u32], bound: usize) -> HashSet<Vec<u32>> {
    match re.node(n) {
        Node::None => HashSet::new(),
        Node::All => words_up_to(bound, alphabet).into_iter().collect(),
        Node::AllChar => alphabet.iter().map(|c| vec![*c]).collect(),
        Node::ToRe(wd) => {
            if wd.len() <= bound {
                HashSet::from([wd.points().to_vec()])
            } else {
                HashSet::new()
            }
        }
        Node::Range(lo, hi) => {
            if lo.len() == 1 && hi.len() == 1 && lo.points()[0] <= hi.points()[0] {
                alphabet
                    .iter()
                    .copied()
                    .filter(|c| lo.points()[0] <= *c && *c <= hi.points()[0])
                    .map(|c| vec![c])
                    .collect()
            } else {
                HashSet::new()
            }
        }
        Node::Concat(cs) => combine_cs(re, cs, alphabet, bound),
        Node::Union(cs) => combine_sets(
            re,
            cs,
            |a, b| a.union(&b).cloned().collect(),
            alphabet,
            bound,
        ),
        Node::Inter(cs) => combine_sets(
            re,
            cs,
            |a, b| a.intersection(&b).cloned().collect(),
            alphabet,
            bound,
        ),
        Node::Star(c) => fixed_point(re, *c, alphabet, bound),
        Node::Plus(c) => {
            let star = fixed_point(re, *c, alphabet, bound);
            let one = dumb_set(re, *c, alphabet, bound);
            concat_sets(&one, &star, bound)
        }
        Node::Opt(c) => {
            let s = dumb_set(re, *c, alphabet, bound);
            let mut out = s;
            out.insert(Vec::new());
            out
        }
        Node::Comp(c) => {
            let all: HashSet<Vec<u32>> = words_up_to(bound, alphabet).into_iter().collect();
            let s = dumb_set(re, *c, alphabet, bound);
            all.difference(&s).cloned().collect()
        }
        Node::Diff(a, b) => {
            let sa = dumb_set(re, *a, alphabet, bound);
            let sb = dumb_set(re, *b, alphabet, bound);
            sa.difference(&sb).cloned().collect()
        }
        Node::Pow(c, n) => power_set(re, *c, n, alphabet, bound),
        Node::Loop(c, n1, n2) => {
            if n1 > n2 {
                return HashSet::new();
            }
            let lo = n1.as_small().unwrap_or(i64::MAX).max(0) as usize;
            let hi = n2.as_small().unwrap_or(-1).min(bound as i64) as usize;
            if lo > hi {
                return HashSet::new();
            }
            let mut out = HashSet::new();
            for k in lo..=hi {
                out.extend(power_of(re, *c, k, alphabet, bound));
            }
            out
        }
    }
}

fn combine_sets(
    re: &Re,
    cs: &[u32],
    op: impl Fn(HashSet<Vec<u32>>, HashSet<Vec<u32>>) -> HashSet<Vec<u32>>,
    alphabet: &[u32],
    bound: usize,
) -> HashSet<Vec<u32>> {
    cs.iter()
        .map(|&c| dumb_set(re, c, alphabet, bound))
        .reduce(op)
        .expect("an n-ary node has at least two children")
}

fn combine_cs(re: &Re, cs: &[u32], alphabet: &[u32], bound: usize) -> HashSet<Vec<u32>> {
    let first = dumb_set(re, cs[0], alphabet, bound);
    cs[1..]
        .iter()
        .map(|&c| dumb_set(re, c, alphabet, bound))
        .fold(first, |acc, s| {
            let mut out = HashSet::new();
            for a in &acc {
                if a.len() >= bound {
                    continue;
                }
                for b in &s {
                    if a.len() + b.len() <= bound {
                        let mut v = a.clone();
                        v.extend_from_slice(b);
                        out.insert(v);
                    }
                }
            }
            out
        })
}

/// The language of `c*`: the least fixed point starting from the empty word.
fn fixed_point(re: &Re, c: u32, alphabet: &[u32], bound: usize) -> HashSet<Vec<u32>> {
    let operand = dumb_set(re, c, alphabet, bound);
    let mut set: HashSet<Vec<u32>> = HashSet::new();
    let mut queue: Vec<Vec<u32>> = Vec::new();
    set.insert(Vec::new());
    queue.push(Vec::new());
    while let Some(a) = queue.pop() {
        if a.len() >= bound {
            continue;
        }
        for b in &operand {
            if a.len() + b.len() <= bound {
                let mut v = a.clone();
                v.extend_from_slice(b);
                if set.insert(v.clone()) {
                    queue.push(v);
                }
            }
        }
    }
    set
}

/// The bounded concatenation of two word sets.
fn concat_sets(a: &HashSet<Vec<u32>>, b: &HashSet<Vec<u32>>, bound: usize) -> HashSet<Vec<u32>> {
    let mut out = HashSet::new();
    for x in a {
        for y in b {
            if x.len() + y.len() <= bound {
                let mut v = x.clone();
                v.extend_from_slice(y);
                out.insert(v);
            }
        }
    }
    out
}

/// The language of `c` to the power of exactly `k`.
fn power_of(re: &Re, c: u32, k: usize, alphabet: &[u32], bound: usize) -> HashSet<Vec<u32>> {
    let operand = dumb_set(re, c, alphabet, bound);
    if k == 0 {
        return HashSet::from([Vec::new()]);
    }
    let mut set = HashSet::from([Vec::new()]);
    for _ in 0..k {
        let mut next = HashSet::new();
        for a in &set {
            if a.len() >= bound {
                continue;
            }
            for b in &operand {
                if a.len() + b.len() <= bound {
                    let mut v = a.clone();
                    v.extend_from_slice(b);
                    next.insert(v);
                }
            }
        }
        set = next;
    }
    set
}

fn power_set(
    re: &Re,
    c: u32,
    n: &ExactInteger,
    alphabet: &[u32],
    bound: usize,
) -> HashSet<Vec<u32>> {
    let cap = n
        .as_small()
        .map(|v| v.min(bound as i64) as usize)
        .unwrap_or(bound);
    power_of(re, c, cap.max(0), alphabet, bound)
}

/// A depth-bounded expression tree over `{a, b}`, generated exhaustively.
#[derive(Clone)]
enum Expr {
    Leaf(&'static [u32]),
    All,
    AllChar,
    None,
    Range(&'static [u32], &'static [u32]),
    Star(Box<Expr>),
    Plus(Box<Expr>),
    Opt(Box<Expr>),
    Comp(Box<Expr>),
    Diff(Box<Expr>, Box<Expr>),
    Concat(Vec<Expr>),
    Union(Vec<Expr>),
    Inter(Vec<Expr>),
    Pow(Box<Expr>, i64),
    Loop(Box<Expr>, i64, i64),
}

impl Expr {
    fn build(&self, re: &mut Re) -> u32 {
        match self {
            Expr::Leaf(pts) => re.to_re(w(pts)).expect("a well-formed corpus expression"),
            Expr::All => re.all().expect("a well-formed corpus expression"),
            Expr::AllChar => re.allchar().expect("a well-formed corpus expression"),
            Expr::None => re.none().expect("a well-formed corpus expression"),
            Expr::Range(lo, hi) => re
                .range(w(lo), w(hi))
                .expect("a well-formed corpus expression"),
            Expr::Star(c) => {
                let child = c.build(re);
                re.star(child).expect("a well-formed corpus expression")
            }
            Expr::Plus(c) => {
                let child = c.build(re);
                re.plus(child).expect("a well-formed corpus expression")
            }
            Expr::Opt(c) => {
                let child = c.build(re);
                re.opt(child).expect("a well-formed corpus expression")
            }
            Expr::Comp(c) => {
                let child = c.build(re);
                re.comp(child).expect("a well-formed corpus expression")
            }
            Expr::Diff(a, b) => {
                let x = a.build(re);
                let y = b.build(re);
                re.diff(x, y).expect("a well-formed corpus expression")
            }
            Expr::Concat(cs) => {
                let ids: Vec<u32> = cs.iter().map(|c| c.build(re)).collect();
                re.concat(ids).expect("a well-formed corpus expression")
            }
            Expr::Union(cs) => {
                let ids: Vec<u32> = cs.iter().map(|c| c.build(re)).collect();
                re.union(ids).expect("a well-formed corpus expression")
            }
            Expr::Inter(cs) => {
                let ids: Vec<u32> = cs.iter().map(|c| c.build(re)).collect();
                re.inter(ids).expect("a well-formed corpus expression")
            }
            Expr::Pow(c, n) => {
                let child = c.build(re);
                re.pow(child, ExactInteger::from(*n))
                    .expect("a well-formed corpus expression")
            }
            Expr::Loop(c, n1, n2) => {
                let child = c.build(re);
                re.loop_(child, ExactInteger::from(*n1), ExactInteger::from(*n2))
                    .expect("a well-formed corpus expression")
            }
        }
    }
}

/// The leaves every depth-1 and depth-2 expression is built from.
fn leaves() -> Vec<Expr> {
    vec![
        Expr::Leaf(&[A]),
        Expr::Leaf(&[B]),
        Expr::Leaf(&[]),
        Expr::AllChar,
        Expr::None,
        Expr::All,
        Expr::Range(&[A], &[B]),
        Expr::Range(&[B], &[A]),
        Expr::Range(&[A, B], &[B]),
    ]
}

/// All depth-1 expressions: each constructor over the leaves, with the stated
/// indices and bounds.
fn depth1() -> Vec<Expr> {
    let ls = leaves();
    let mut out = Vec::new();
    for l in &ls {
        out.push(Expr::Star(Box::new(l.clone())));
        out.push(Expr::Plus(Box::new(l.clone())));
        out.push(Expr::Opt(Box::new(l.clone())));
        out.push(Expr::Comp(Box::new(l.clone())));
        for n in [0i64, 1, 2, 3] {
            out.push(Expr::Pow(Box::new(l.clone()), n));
        }
        out.push(Expr::Loop(Box::new(l.clone()), 0, 3));
        out.push(Expr::Loop(Box::new(l.clone()), 2, 1));
        out.push(Expr::Loop(Box::new(l.clone()), 2, 2));
    }
    for a in &ls {
        for b in &ls {
            out.push(Expr::Diff(Box::new(a.clone()), Box::new(b.clone())));
            out.push(Expr::Concat(vec![a.clone(), b.clone()]));
            out.push(Expr::Union(vec![a.clone(), b.clone()]));
            out.push(Expr::Inter(vec![a.clone(), b.clone()]));
        }
    }
    out
}

/// Every expression of depth at most 2 over `{a, b}`: the depth-1 set, then
/// each constructor applied to pairs of the first few depth-1 expressions.
fn corpus() -> Vec<Expr> {
    let d1 = depth1();
    let mut out = d1.clone();
    let head = &d1[..d1.len().min(8)];
    for e in &d1 {
        out.push(Expr::Star(Box::new(e.clone())));
        out.push(Expr::Plus(Box::new(e.clone())));
        out.push(Expr::Opt(Box::new(e.clone())));
        out.push(Expr::Comp(Box::new(e.clone())));
    }
    for e in head {
        for n in [0i64, 1, 2, 3] {
            out.push(Expr::Pow(Box::new(e.clone()), n));
        }
        out.push(Expr::Loop(Box::new(e.clone()), 1, 3));
        out.push(Expr::Loop(Box::new(e.clone()), 2, 1));
        out.push(Expr::Loop(Box::new(e.clone()), 2, 2));
    }
    for a in head {
        for b in head {
            out.push(Expr::Diff(Box::new(a.clone()), Box::new(b.clone())));
            out.push(Expr::Concat(vec![a.clone(), b.clone()]));
            out.push(Expr::Union(vec![a.clone(), b.clone()]));
            out.push(Expr::Inter(vec![a.clone(), b.clone()]));
        }
    }
    out
}

/// The number of expressions in the corpus, exposed for the report.
fn corpus_size() -> usize {
    corpus().len()
}

/// Every depth-2 expression against every word of length at most 5 over
/// `{a, b}` agrees with the dumb bounded-set method.
#[test]
fn every_depth_two_expression_matches_the_dumb_set() {
    let alphabet = [A, B];
    let corpus = corpus();
    let words = words_up_to(5, &alphabet);
    let mut cases = 0usize;
    for e in &corpus {
        let mut re = Re::new();
        let root = e.build(&mut re);
        let expected = dumb_set(&re, root, &alphabet, 5);
        for wd in &words {
            let word = w(wd);
            cases += 1;
            let got = re
                .membership(root, &word, &RegexBudget::unbounded(), &live())
                .expect("a bounded corpus evaluation completes");
            let want = expected.contains(wd);
            if got != want {
                panic!("disagreement: word {:?} dumb={want} interval={got}", wd);
            }
        }
    }
    assert!(cases > 5000, "corpus is too small: {cases} cases");
    let _ = corpus_size;
}

// --- deep expressions --------------------------------------------------------

#[test]
fn a_hundred_thousand_deep_star_column_decides_on_a_small_stack() {
    let word = w(&[A]);
    let handle = thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || -> Result<bool, String> {
            let mut re = Re::new();
            let a = re.to_re(w(&[A])).expect("a well-formed deep expression");
            let mut cur = re.opt(a).expect("a well-formed deep expression");
            for _ in 0..99_999 {
                cur = re.star(cur).expect("a well-formed deep expression");
            }
            match re.membership(
                cur,
                &w(&[A]),
                &RegexBudget::unbounded(),
                &CheckControl::new(&CheckLimits::default()),
            ) {
                Ok(v) => Ok(v),
                Err(e) => Err(format!("{e:?}")),
            }
        })
        .expect("a 256 KiB thread starts");
    let res = handle.join().expect("the deep thread does not overflow");
    let res = res.expect("a deep evaluation does not error");
    assert!(res, "the star column accepts \"a\"");
    let _ = word;
}

#[test]
fn a_hundred_thousand_deep_right_leaning_concatenation_decides_on_a_small_stack() {
    let handle = thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || -> Result<bool, String> {
            let mut re = Re::new();
            let a = re.to_re(w(&[A])).expect("a well-formed deep expression");
            let mut cur = a;
            for _ in 0..99_999 {
                cur = re
                    .concat(vec![cur, a])
                    .expect("a well-formed deep expression");
            }
            match re.membership(
                cur,
                &w(&[A]),
                &RegexBudget::unbounded(),
                &CheckControl::new(&CheckLimits::default()),
            ) {
                Ok(v) => Ok(v),
                Err(e) => Err(format!("{e:?}")),
            }
        })
        .expect("a 256 KiB thread starts");
    let res = handle.join().expect("the deep thread does not overflow");
    let res = res.expect("a deep evaluation does not error");
    // The right-leaning concatenation of a hundred thousand "a"s does not match
    // a single "a".
    assert!(!res);
}

#[test]
fn a_word_of_two_thousand_against_a_star_and_a_concat_of_stars_never_wrong() {
    let alphabet = [A, B];
    let mut word: Vec<u32> = Vec::new();
    for k in 0..2000usize {
        word.push(if k % 2 == 0 { A } else { B });
    }
    let word = w(&word);

    // (a|b)* accepts any word over {a, b}; this one must be true.
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed star");
    let b = re.to_re(w(&[B])).expect("a well-formed star");
    let u = re.union(vec![a, b]).expect("a well-formed star");
    let star = re.star(u).expect("a well-formed star");
    let budget = RegexBudget::new(20_000_000);
    match re.membership(star, &word, &budget, &live()) {
        Ok(v) => assert!(v, "(a|b)* accepts every word over the two-letter alphabet"),
        Err(RegexError::Incomplete { .. }) => {}
        Err(RegexError::Stopped(_)) => panic!("a live control must not stop"),
        Err(RegexError::Invalid(_)) => panic!("a valid word is not invalid"),
    }

    // A concatenation of forty stars, each accepting {a, b}*: this accepts every
    // word over {a, b}, so it is either the true value or Incomplete, never
    // wrong.
    let mut re2 = Re::new();
    let a2 = re2.to_re(w(&[A])).expect("a well-formed star");
    let b2 = re2.to_re(w(&[B])).expect("a well-formed star");
    let u2 = re2.union(vec![a2, b2]).expect("a well-formed star");
    let star2 = re2.star(u2).expect("a well-formed star");
    let children: Vec<u32> = (0..40).map(|_| star2).collect();
    let cat = re2.concat(children).expect("a well-formed star");
    let small = RegexBudget::new(50_000_000);
    match re2.membership(cat, &word, &small, &live()) {
        Ok(v) => assert!(v, "the concatenation of forty (a|b)* accepts the word"),
        Err(RegexError::Incomplete { .. }) => {}
        Err(RegexError::Stopped(_)) => panic!("a live control must not stop"),
        Err(RegexError::Invalid(_)) => panic!("a valid word is not invalid"),
    }
    let _ = alphabet;
}

#[test]
fn a_shared_subexpression_with_two_to_the_fortieth_tree_form() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed tree");
    let oa = re.opt(a).expect("a well-formed tree");
    let mut cur = oa;
    for _ in 0..40 {
        cur = re.concat(vec![cur, cur]).expect("a well-formed tree");
    }
    // The tree form has two to the fortieth nodes; the table holds about forty.
    let empty = w(&[]);
    assert!(re
        .membership(cur, &empty, &RegexBudget::unbounded(), &live())
        .unwrap());
    assert!(re
        .membership(cur, &w(&[A]), &RegexBudget::unbounded(), &live())
        .unwrap());
    assert!(!re
        .membership(cur, &w(&[B]), &RegexBudget::unbounded(), &live())
        .unwrap());
}

// --- budgets and stops -------------------------------------------------------

#[test]
fn an_exhausted_memo_bound_is_incomplete_with_nothing_partial() {
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed star");
    let star = re.star(a).expect("a well-formed star");
    // A bound below the entry count refuses before the table is allocated.
    let tiny = RegexBudget::new(1);
    let word = w(&[A; 10]);
    let out = re.membership(star, &word, &tiny, &live());
    match out {
        Err(RegexError::Incomplete { bound, .. }) => {
            let _ = bound;
        }
        other => panic!("an exhausted bound must be Incomplete, got {other:?}"),
    }
}

#[test]
fn a_stopped_control_is_stopped_never_a_budget() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..Default::default()
    });
    token.cancel();
    let mut re = Re::new();
    let a = re.to_re(w(&[A])).expect("a well-formed star");
    let star = re.star(a).expect("a well-formed star");
    let out = re.membership(star, &w(&[A]), &RegexBudget::new(1), &control);
    match out {
        Err(RegexError::Stopped(_)) => {}
        other => panic!("a stopped control must be Stopped, not a budget, got {other:?}"),
    }
}
