//! The segment functions against membership: a word moved from the start
//! ends in acceptance exactly when the word is accepted, a concatenation is
//! accepted exactly when some middle state splits it into segments, and the
//! reachability walks on an automaton of known shape.

use super::boolean::determinize;
use super::operations::membership;
use super::segment::{
    bisimulation_quotient, reachable_from, reaching_acceptance, segment, word_successors,
};
use super::{NfaBudget, NfaBuilder, NfaError};
use crate::check_control::CheckControl;
use crate::engine::strings::{Builder, RegExpr};
use crate::query::CheckLimits;
use crate::regular_language::{CodePoint, Nfa, NfaSource, NfaStateId};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn budget() -> NfaBudget {
    NfaBudget::new(10_000, 100_000, 10_000_000)
}

fn cp(c: char) -> CodePoint {
    CodePoint::new(c as u32).expect("a letter")
}

fn lit(text: &str) -> Box<RegExpr> {
    Box::new(RegExpr::ToRe {
        word: text.chars().map(cp).collect(),
    })
}

fn built(e: &RegExpr) -> Nfa {
    Builder::new(budget())
        .build(e, &live())
        .expect("a built automaton")
        .nfa()
        .clone()
}

fn member(nfa: &Nfa, word: &[CodePoint]) -> bool {
    membership(nfa, word, &budget(), &live()).expect("a decided membership")
}

/// Every word over {a, b} of at most `n` letters.
fn words(n: usize) -> Vec<Vec<CodePoint>> {
    let mut out = vec![Vec::new()];
    let mut layer = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for w in &layer {
            for c in ['a', 'b'] {
                let mut longer: Vec<CodePoint> = w.clone();
                longer.push(cp(c));
                next.push(longer);
            }
        }
        out.extend(next.iter().cloned());
        layer = next;
    }
    out
}

fn languages() -> Vec<RegExpr> {
    vec![
        RegExpr::Star(Box::new(RegExpr::Union {
            e0: lit("ab"),
            e1: lit("b"),
        })),
        RegExpr::Concat {
            e0: Box::new(RegExpr::Star(lit("a"))),
            e1: Box::new(RegExpr::Concat {
                e0: lit("b"),
                e1: Box::new(RegExpr::Opt(lit("a"))),
            }),
        },
        RegExpr::Comp(Box::new(RegExpr::Star(lit("ab")))),
    ]
}

#[test]
fn a_word_moved_from_the_start_ends_in_acceptance_exactly_when_accepted() {
    for e in languages() {
        let nfa = built(&e);
        let contents = nfa.contents();
        let starts: Vec<NfaStateId> = (0..contents.state_count())
            .map(NfaStateId::from_index)
            .filter(|&s| contents.is_start(s))
            .collect();
        for w in words(5) {
            let mut accepted = false;
            for &s in &starts {
                let ends = word_successors(&nfa, s, &w, &live()).expect("a move");
                accepted |= ends.iter().any(|&q| contents.is_accepting(q));
            }
            assert_eq!(accepted, member(&nfa, &w), "{e:?} on {w:?}");
        }
    }
}

#[test]
fn a_concatenation_is_accepted_exactly_when_some_middle_state_splits_it() {
    for e in languages() {
        let nfa = built(&e);
        let contents = nfa.contents();
        let n = contents.state_count();
        let ids: Vec<NfaStateId> = (0..n).map(NfaStateId::from_index).collect();
        // Every segment, indexed by its two states.
        let mut segments = Vec::new();
        for &q in &ids {
            for &r in &ids {
                segments.push(segment(&nfa, q, r, &budget(), &live()).expect("a segment"));
            }
        }
        let seg =
            |q: NfaStateId, r: NfaStateId| &segments[q.as_usize() * n as usize + r.as_usize()];
        for u in words(3) {
            for v in words(3) {
                let whole: Vec<CodePoint> = u.iter().chain(&v).copied().collect();
                let split = ids.iter().filter(|&&q| contents.is_start(q)).any(|&q0| {
                    ids.iter().any(|&m| {
                        member(seg(q0, m), &u)
                            && ids
                                .iter()
                                .filter(|&&f| contents.is_accepting(f))
                                .any(|&f| member(seg(m, f), &v))
                    })
                });
                assert_eq!(split, member(&nfa, &whole), "{e:?} on {u:?} {v:?}");
            }
        }
    }
}

/// States 0 -a-> 1 -b-> 2 (accepting), 0 -eps-> 3, and 4 alone.
fn shaped() -> Nfa {
    let mut b = NfaBuilder::with_budget(budget(), NfaSource::Mathematical);
    let s: Vec<NfaStateId> = (0..5).map(|_| b.add_state().unwrap()).collect();
    b.set_start(s[0]).unwrap();
    b.set_accepting(s[2]).unwrap();
    b.add_labelled(s[0], 0x61, 0x61, s[1]).unwrap();
    b.add_labelled(s[1], 0x62, 0x62, s[2]).unwrap();
    b.add_epsilon(s[0], s[3]).unwrap();
    b.freeze().unwrap()
}

#[test]
fn the_reachability_walks_follow_every_edge_and_only_edges() {
    let nfa = shaped();
    let id = NfaStateId::from_index;
    assert_eq!(
        reachable_from(&nfa, id(0), &live()).unwrap(),
        vec![true, true, true, true, false]
    );
    assert_eq!(
        reachable_from(&nfa, id(1), &live()).unwrap(),
        vec![false, true, true, false, false]
    );
    assert_eq!(
        reaching_acceptance(&nfa, &live()).unwrap(),
        vec![true, true, true, false, false]
    );
    // A segment between unconnected states is empty; one along the path
    // keeps only the path.
    let none = segment(&nfa, id(1), id(3), &budget(), &live()).unwrap();
    assert!(words(3).iter().all(|w| !member(&none, w)));
    let path = segment(&nfa, id(0), id(2), &budget(), &live()).unwrap();
    assert_eq!(path.contents().state_count(), 3);
    assert!(member(&path, &[cp('a'), cp('b')]));
    // The epsilon move belongs to the empty word's successors.
    let ends = word_successors(&nfa, id(0), &[], &live()).unwrap();
    assert_eq!(ends, vec![id(0), id(3)]);
}

#[test]
fn a_segment_beyond_the_state_bound_is_incomplete() {
    let nfa = shaped();
    let id = NfaStateId::from_index;
    let tiny = NfaBudget::new(2, 100, 1_000);
    assert!(matches!(
        segment(&nfa, id(0), id(2), &tiny, &live()),
        Err(NfaError::Incomplete { .. })
    ));
}

#[test]
fn the_bisimulation_quotient_accepts_the_same_words() {
    for e in languages() {
        let nfa = built(&e);
        let det = determinize(&nfa, &budget(), &live()).unwrap().nfa().clone();
        for automaton in [nfa, det] {
            let quotient = bisimulation_quotient(&automaton, &budget(), &live()).unwrap();
            assert!(quotient.contents().state_count() <= automaton.contents().state_count());
            for w in words(5) {
                assert_eq!(
                    member(&quotient, &w),
                    member(&automaton, &w),
                    "{e:?} on {w:?}"
                );
            }
        }
    }
}

#[test]
fn equivalent_deterministic_states_merge_into_one() {
    // The deterministic automaton of (a|b|c)*: every accepting state sends
    // a, b and c to an accepting state and every other letter to the
    // sink, so the quotient is one accepting state and the sink.
    let any = RegExpr::Star(Box::new(RegExpr::Union {
        e0: Box::new(RegExpr::Union {
            e0: lit("a"),
            e1: lit("b"),
        }),
        e1: lit("c"),
    }));
    let det = determinize(&built(&any), &budget(), &live())
        .unwrap()
        .nfa()
        .clone();
    assert!(det.contents().state_count() > 2);
    let quotient = bisimulation_quotient(&det, &budget(), &live()).unwrap();
    assert_eq!(quotient.contents().state_count(), 2);
}
