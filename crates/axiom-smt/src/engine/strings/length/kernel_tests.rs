//! The evaluator's membership kernel against the interval-method kernel it
//! replaced: seeded (word, expression) pairs and the census witnesses, both
//! kernels on every pair, equal on every one, and the new kernel's work
//! never above its own bound. The ignored writers record the census pairs
//! and the work each kernel spends on them.

use std::fmt::Write as _;
use std::time::{Duration, Instant};

use super::generated_tests::{regex_text, Rng};
use super::reader::read_script;
use super::tests::{budgets, live};
use super::{candidate, Formula, IntegerPolicy};
use crate::certify::regex_membership::{Re, RegexBudget};
use crate::certify::regex_membership_reference as reference;
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::engine::strings::RegExpr;
use crate::exact::ExactInteger;
use crate::query::CheckLimits;
use crate::regular_language::CodePoint;

fn word_of(points: &[CodePoint]) -> Word {
    Word::from(&points.iter().map(|c| c.as_u32()).collect::<Vec<_>>()[..])
}

macro_rules! lower_into {
    ($name:ident, $re:ty) => {
        fn $name(re: &mut $re, e: &RegExpr) -> u32 {
            let count = |n: u32| ExactInteger::from(i64::from(n));
            match e {
                RegExpr::None => re.none(),
                RegExpr::All => re.all(),
                RegExpr::AllChar => re.allchar(),
                RegExpr::ToRe { word } => re.to_re(word_of(word)),
                RegExpr::Range { lo, hi } => re.range(word_of(&[*lo]), word_of(&[*hi])),
                RegExpr::Comp(a) => {
                    let a = $name(re, a);
                    re.comp(a)
                }
                RegExpr::Star(a) => {
                    let a = $name(re, a);
                    re.star(a)
                }
                RegExpr::Plus(a) => {
                    let a = $name(re, a);
                    re.plus(a)
                }
                RegExpr::Opt(a) => {
                    let a = $name(re, a);
                    re.opt(a)
                }
                RegExpr::Diff { e0, e1 } => {
                    let (a, b) = ($name(re, e0), $name(re, e1));
                    re.diff(a, b)
                }
                RegExpr::Union { e0, e1 } => {
                    let (a, b) = ($name(re, e0), $name(re, e1));
                    re.union(vec![a, b])
                }
                RegExpr::Inter { e0, e1 } => {
                    let (a, b) = ($name(re, e0), $name(re, e1));
                    re.inter(vec![a, b])
                }
                RegExpr::Concat { e0, e1 } => {
                    let (a, b) = ($name(re, e0), $name(re, e1));
                    re.concat(vec![a, b])
                }
                RegExpr::Pow { exponent, base } => {
                    let b = $name(re, base);
                    re.pow(b, count(*exponent))
                }
                RegExpr::Loop { lower, upper, base } => {
                    let b = $name(re, base);
                    re.loop_(b, count(*lower), count(*upper))
                }
            }
            .expect("a well-formed expression")
        }
    };
}

lower_into!(lower_new, Re);
lower_into!(lower_old, reference::Re);

/// Both kernels on one pair: the new verdict, its work and bound, the old
/// verdict, `None` where `control` stopped the old kernel, and the old
/// kernel's counted steps, up to the stop.
fn both(
    e: &RegExpr,
    word: &Word,
    control: &CheckControl,
) -> (bool, usize, usize, Option<bool>, u64) {
    let mut new = Re::new();
    let root = lower_new(&mut new, e);
    let bound = new
        .membership_work(root, word.len(), &live())
        .expect("a bound that fits");
    let run = new
        .membership_with_work(root, word, &RegexBudget::unbounded(), &live())
        .expect("an unbounded membership decides");
    let (member, work) = (run.member, run.work);
    let mut old = reference::Re::new();
    let old_root = lower_old(&mut old, e);
    reference::take_steps();
    let old_member = old
        .membership(
            old_root,
            word,
            &reference::RegexBudget::unbounded(),
            control,
        )
        .ok();
    let steps = reference::take_steps();
    (member, work, bound, old_member, steps)
}

/// A seeded expression over the letters a, b, c, every constructor
/// included, counts from zero.
fn expression(rng: &mut Rng, depth: u32) -> RegExpr {
    let letter = |rng: &mut Rng| CodePoint::new(0x61 + rng.below(3) as u32).expect("a letter");
    let pick = if depth == 0 {
        rng.below(5)
    } else {
        rng.below(16)
    };
    let sub = |rng: &mut Rng| Box::new(expression(rng, depth - 1));
    match pick {
        0 => RegExpr::ToRe {
            word: (0..rng.below(4)).map(|_| letter(rng)).collect(),
        },
        1 => RegExpr::AllChar,
        2 => RegExpr::Range {
            lo: letter(rng),
            hi: letter(rng),
        },
        3 => RegExpr::None,
        4 => RegExpr::All,
        5 | 6 => RegExpr::Star(sub(rng)),
        7 => RegExpr::Plus(sub(rng)),
        8 => RegExpr::Opt(sub(rng)),
        9 => RegExpr::Concat {
            e0: sub(rng),
            e1: sub(rng),
        },
        10 => RegExpr::Union {
            e0: sub(rng),
            e1: sub(rng),
        },
        11 => RegExpr::Inter {
            e0: sub(rng),
            e1: sub(rng),
        },
        12 => RegExpr::Comp(sub(rng)),
        13 => RegExpr::Diff {
            e0: sub(rng),
            e1: sub(rng),
        },
        14 => RegExpr::Pow {
            exponent: rng.below(5) as u32,
            base: sub(rng),
        },
        _ => {
            let lower = rng.below(4) as u32;
            RegExpr::Loop {
                lower,
                upper: (lower + rng.below(4) as u32).saturating_sub(1),
                base: sub(rng),
            }
        }
    }
}

#[test]
fn seeded_pairs_are_decided_alike_by_both_kernels_within_the_bound() {
    let mut rng = Rng(0x5eed_0001);
    let mut accepted = 0;
    let control = live();
    for pair in 0..12_000 {
        let depth = 1 + rng.below(4) as u32;
        let e = expression(&mut rng, depth);
        let length = if pair % 6 == 0 {
            rng.below(25)
        } else {
            rng.below(9)
        };
        let points: Vec<u32> = (0..length).map(|_| 0x61 + rng.below(3) as u32).collect();
        let word = Word::from(&points[..]);
        let (member, work, bound, old, _) = both(&e, &word, &control);
        let old_member = old.expect("a live control never stops");
        assert_eq!(
            member,
            old_member,
            "pair {pair}: {} on {points:?}",
            regex_text(&e)
        );
        assert!(
            work <= bound,
            "pair {pair}: work {work} above bound {bound}"
        );
        accepted += usize::from(member);
    }
    assert!(accepted > 1_000, "accepted {accepted} of 12000");
}

/// Every top-level membership of the script, with its variable.
fn memberships(script: &super::Script) -> Vec<(u32, RegExpr)> {
    let mut out = Vec::new();
    let mut stack: Vec<&Formula> = script.assertions.iter().collect();
    while let Some(f) = stack.pop() {
        match f {
            Formula::InRe { var, language } => out.push((*var, language.clone())),
            Formula::Not(inner) => stack.push(inner),
            Formula::And(parts) | Formula::Or(parts) => stack.extend(parts),
            _ => {}
        }
    }
    out
}

fn tree_size(e: &RegExpr) -> u128 {
    1 + match e {
        RegExpr::Comp(a) | RegExpr::Star(a) | RegExpr::Plus(a) | RegExpr::Opt(a) => tree_size(a),
        RegExpr::Diff { e0, e1 }
        | RegExpr::Union { e0, e1 }
        | RegExpr::Inter { e0, e1 }
        | RegExpr::Concat { e0, e1 } => tree_size(e0) + tree_size(e1),
        RegExpr::Pow { base, .. } | RegExpr::Loop { base, .. } => tree_size(base),
        _ => 0,
    }
}

/// For every file of `LENGTH_PAIRS_LIST` with a candidate model, every
/// membership's (word, expression) through both kernels, one row each in
/// `LENGTH_PAIRS_OUT`: file, length, the replaced charge, the old steps
/// (up to the stop after `LENGTH_OLD_SECONDS`), the new bound and work,
/// both verdicts (the old one `stopped` at the stop), and milliseconds of
/// the new kernel and of both.
#[test]
#[ignore = "runs the census witnesses through both kernels"]
fn census_witness_pairs_run_through_both_kernels() {
    let list = std::env::var("LENGTH_PAIRS_LIST").expect("LENGTH_PAIRS_LIST");
    let out = std::env::var("LENGTH_PAIRS_OUT").expect("LENGTH_PAIRS_OUT");
    let seconds: u64 = std::env::var("LENGTH_OLD_SECONDS").map_or(30, |s| s.parse().unwrap());
    let mut rows = std::fs::File::create(out).expect("the pair rows");
    for path in std::fs::read_to_string(list).expect("the list").lines() {
        let text = std::fs::read_to_string(path).expect("a listed file");
        let Ok(read) = read_script(&text) else {
            continue;
        };
        let control = std::rc::Rc::new(CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(10)),
            ..Default::default()
        }));
        let Ok((words, _)) =
            candidate(&read.script, &budgets(), IntegerPolicy::LeastFill, &control)
        else {
            continue;
        };
        let pairs = memberships(&read.script);
        // The replaced charge read the constructor count of the whole
        // evaluator table: every membership's expression, unshared.
        let constructors: u128 = pairs.iter().map(|(_, e)| tree_size(e)).sum();
        for (var, e) in &pairs {
            let word = word_of(&words[*var as usize]);
            let l = word.len() as u128;
            let intervals = (l + 1) * (l + 2) / 2;
            let replaced = 64
                + 4 * constructors
                + constructors * intervals * (intervals.max(constructors) + 2);
            let old_control = CheckControl::new(&CheckLimits {
                timeout: Some(Duration::from_secs(seconds)),
                ..Default::default()
            });
            let started = Instant::now();
            let (member, work, bound, old, steps) = both(e, &word, &old_control);
            let total_ms = started.elapsed().as_millis();
            let new_started = Instant::now();
            let mut new = Re::new();
            let root = lower_new(&mut new, e);
            let again = new
                .membership(root, &word, &RegexBudget::unbounded(), &live())
                .expect("an unbounded membership decides");
            let new_ms = new_started.elapsed().as_millis();
            assert_eq!(again, member);
            let old_member = old.map_or("stopped".to_string(), |m| m.to_string());
            let mut row = String::new();
            writeln!(
                row,
                "{path}\t{l}\t{replaced}\t{steps}\t{bound}\t{work}\t{member}\t{old_member}\t{new_ms}\t{total_ms}"
            )
            .expect("a row");
            std::io::Write::write_all(&mut rows, row.as_bytes()).expect("a pair row");
        }
    }
}
