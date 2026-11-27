//! By-hand tests for the chain-free stabilization decision: S1 preprocessing
//! (pin, epsilon propagation, membership absorption, pin contradiction), the
//! chain-free test (SAT, UNSAT, and a typed Incomplete for a non-chain-free
//! system), the noodle refinement (one noodle, several, none, a repeated
//! variable's intersection), and the budget and stop contract at the first,
//! a later, and the final poll.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use crate::check_control::CheckControl;
use crate::engine::nfa::operations::membership;

use crate::engine::nfa::{NfaBudget, NfaError};
use crate::query::{CancellationToken, CheckLimits};
use crate::regular_language::CodePoint;

use super::stab::{
    decide_system, search_system, Answer, Equation, IncompleteReason, Membership, Piece, System,
};
use super::RegExpr;

fn cp(value: u32) -> CodePoint {
    CodePoint::new(value).expect("an in-alphabet code point")
}

pub(super) fn word(xs: &[u32]) -> Vec<CodePoint> {
    xs.iter().map(|&x| cp(x)).collect()
}

pub(super) fn var(v: u32) -> Piece {
    Piece::Var(v)
}

pub(super) fn lit(xs: &[u32]) -> Piece {
    Piece::Lit(word(xs))
}

pub(super) fn eq(idx: u32, lhs: Vec<Piece>, rhs: Vec<Piece>) -> Equation {
    Equation { idx, lhs, rhs }
}

pub(super) fn mem(idx: u32, var: u32, expr: RegExpr, positive: bool) -> Membership {
    Membership {
        idx,
        var,
        expr,
        positive,
    }
}

pub(super) fn star(c: u32) -> RegExpr {
    RegExpr::Star(Box::new(RegExpr::ToRe { word: vec![cp(c)] }))
}

pub(super) fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(super) fn budget() -> NfaBudget {
    NfaBudget::new(4_000_000, 16_000_000, 4_000_000_000)
}

/// A test clock that reports one millisecond per poll; with a timeout of
/// `poll - 1` ms the control is stopped at exactly the `poll`-th poll.
pub(super) fn stop_at(poll: usize) -> CheckControl {
    let counter = Arc::new(AtomicUsize::new(0));
    let c = counter.clone();
    let elapsed = move || {
        let n = c.fetch_add(1, Ordering::SeqCst);
        Duration::from_millis(u64::try_from(n).expect("a poll count fits a u64"))
    };
    let timeout = Duration::from_millis(u64::try_from(poll - 1).expect("a poll count fits a u64"));
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(timeout),
            ..CheckLimits::default()
        },
        elapsed,
    )
}

/// The word a concatenation of pieces denotes under a witness.
fn denote(pieces: &[Piece], witness: &[(u32, Vec<CodePoint>)]) -> Vec<CodePoint> {
    let mut out = Vec::new();
    for p in pieces {
        match p {
            Piece::Var(v) => {
                if let Some((_, w)) = witness.iter().find(|(x, _)| x == v) {
                    out.extend_from_slice(w);
                }
            }
            Piece::Lit(w) => out.extend_from_slice(w),
        }
    }
    out
}

/// Every SAT witness is re-checked by the test against the original system:
/// both sides of each equation equal, and each membership holds.
fn assert_satisfies(system: &System, witness: &[(u32, Vec<CodePoint>)]) {
    for eq in &system.equations {
        assert_eq!(
            denote(&eq.lhs, witness),
            denote(&eq.rhs, witness),
            "an equation's two sides differ under the witness"
        );
    }
    for m in &system.memberships {
        let Some((_, w)) = witness.iter().find(|(x, _)| x == &m.var) else {
            continue;
        };
        let control = live();
        let b = budget();
        let mut builder = crate::engine::strings::Builder::new(b);
        let nfa = builder
            .build(&m.expr, &control)
            .expect("a membership build fits the budget");
        let holds = membership(nfa.nfa(), w, &b, &control).expect("a membership fits the budget");
        assert_eq!(holds, m.positive, "a membership disagrees with its witness");
    }
}

pub(super) fn sat(system: &System, control: &CheckControl) -> Vec<(u32, Vec<CodePoint>)> {
    match decide_system(system, budget(), control) {
        Ok(Answer::Sat { witness }) => {
            assert_satisfies(system, &witness);
            witness
        }
        Ok(other) => panic!("expected Sat, got {other:?}"),
        Err(e) => panic!("a kernel error, not an answer: {e:?}"),
    }
}

fn unsat(system: &System) -> (u64, u64) {
    let published = decide_system(system, budget(), &live());
    assert!(
        matches!(
            published,
            Ok(Answer::Incomplete(IncompleteReason::UncheckedClosure(_)))
        ),
        "an uncertified closure is published as Incomplete, got {published:?}"
    );
    match search_system(system, budget(), &live()) {
        Ok(Answer::Unsat {
            dead_branches,
            branch_tree,
            ref closures,
            ..
        }) => {
            assert!(!closures.is_empty(), "UNSAT needs named branch closures");
            (dead_branches, branch_tree)
        }
        Ok(other) => panic!("expected Unsat, got {other:?}"),
        Err(e) => panic!("a kernel error, not an answer: {e:?}"),
    }
}

pub(super) fn incomplete(system: &System, control: &CheckControl) -> IncompleteReason {
    match decide_system(system, budget(), control) {
        Ok(Answer::Incomplete(reason)) => reason,
        Ok(other) => panic!("expected Incomplete, got {other:?}"),
        Err(e) => panic!("a kernel error, not an answer: {e:?}"),
    }
}

pub(super) fn stopped(system: &System, control: &CheckControl) {
    match decide_system(system, budget(), control) {
        Ok(Answer::Stopped) => {}
        Ok(other) => panic!("expected Stopped, got {other:?}"),
        Err(e) => panic!("a kernel error, not an answer: {e:?}"),
    }
}

// --- S1: the cheap preprocessing steps ------------------------------------

/// A pin: `x = "ab"` pins x to "ab"; the witness is that word.
#[test]
fn pin_literal_word_is_a_witness() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    let reduced = super::stab_pre::preprocess(&system, NfaBudget::unbounded(), &live()).unwrap();
    assert_eq!(reduced.system.nvars, 0);
    assert_eq!(
        reduced.resolve,
        vec![super::stab::VarResolve::Pinned(word(&[97, 98]))]
    );
    let witness = sat(&system, &live());
    assert_eq!(witness, vec![(0, word(&[97, 98]))]);
}

/// Epsilon propagation: `x = ""` pins x to the empty word and removes it from
/// the other equation, so `xy = "ab"` becomes `y = "ab"`.
#[test]
fn epsilon_pin_removes_the_variable() {
    let system = System {
        nvars: 2,
        equations: vec![
            eq(0, vec![var(0)], vec![]),
            eq(1, vec![var(0), var(1)], vec![lit(&[97, 98])]),
        ],
        memberships: vec![],
    };
    let reduced = super::stab_pre::preprocess(&system, NfaBudget::unbounded(), &live()).unwrap();
    assert_eq!(reduced.system.nvars, 0);
    assert_eq!(
        reduced.resolve,
        vec![
            super::stab::VarResolve::Pinned(word(&[])),
            super::stab::VarResolve::Pinned(word(&[97, 98])),
        ]
    );
    let witness = sat(&system, &live());
    assert_eq!(witness[0].1, Vec::<CodePoint>::new());
    assert_eq!(witness[1].1, word(&[97, 98]));
}

/// Membership absorption: `x = y` with x membership-only moves x's membership
/// to y, so the witness is y's shortest word for the moved membership.
#[test]
fn absorption_moves_memberships_to_the_kept_variable() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0)], vec![var(1)])],
        memberships: vec![mem(0, 0, RegExpr::ToRe { word: word(&[97]) }, true)],
    };
    let reduced = super::stab_pre::preprocess(&system, NfaBudget::unbounded(), &live()).unwrap();
    assert_eq!(reduced.system.nvars, 1);
    assert!(reduced.system.equations.is_empty());
    assert_eq!(reduced.system.memberships.len(), 1);
    assert_eq!(reduced.system.memberships[0].var, 0);
    let witness = sat(&system, &live());
    assert_eq!(witness[0].1, word(&[97]));
    assert_eq!(witness[1].1, word(&[97]));
}

/// A pin that contradicts a membership is UNSAT: `x = "a"` but `x in {b}*`.
#[test]
fn pin_contradiction_is_unsat() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[97])])],
        memberships: vec![mem(0, 0, star(98), true)],
    };
    let (dead, tree) = unsat(&system);
    assert!(dead >= 1 && tree >= 1, "an UNSAT core counts a dead branch");
}

// --- the chain-free test ---------------------------------------------------

/// A system whose variable dependency graph has a self-edge (`x = yx`) is not
/// chain-free: a typed Incomplete, never an answer.
#[test]
fn not_chain_free_is_a_typed_incomplete() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0)], vec![var(1), var(0)])],
        memberships: vec![],
    };
    assert_eq!(incomplete(&system, &live()), IncompleteReason::NotChainFree);
}

// --- the noodle refinement -------------------------------------------------

/// Several noodles: `xy = "ab"` has three decompositions; one survives and the
/// system is SAT.
#[test]
fn several_noodles_give_a_sat() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    let _witness = sat(&system, &live());
}

/// None: `xy = "a"` with x, y in {b}* has no decomposition of "a" over {b},
/// so the only branch dies and the system is UNSAT.
#[test]
fn no_noodle_gives_an_unsat() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97])])],
        memberships: vec![mem(0, 0, star(98), true), mem(1, 1, star(98), true)],
    };
    let (dead, _tree) = unsat(&system);
    assert!(dead >= 1, "the dead branch is counted");
}

/// One noodle: `xy = "ab"` with x in {a}*, y in {b}* has exactly one
/// decomposition (x = "a", y = "b").
#[test]
fn one_noodle_gives_the_forced_witness() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![mem(0, 0, star(97), true), mem(1, 1, star(98), true)],
    };
    let witness = sat(&system, &live());
    assert_eq!(witness[0].1, word(&[97]));
    assert_eq!(witness[1].1, word(&[98]));
}

/// A repeated variable's intersection: `xx = "aa"` appears twice on the left;
/// the two pieces are intersected, forcing x = "a".
#[test]
fn repeated_variable_pieces_are_intersected() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0), var(0)], vec![lit(&[97, 97])])],
        memberships: vec![],
    };
    let witness = sat(&system, &live());
    assert_eq!(witness[0].1, word(&[97]));
}

/// `xx = "ab"` is UNSAT only when the two pieces are intersected: no word w
/// has w.w = "ab", because the two pieces of every decomposition disagree.
#[test]
fn repeated_variable_intersection_is_unsat() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0), var(0)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    let (dead, tree) = unsat(&system);
    assert!(
        dead > 0,
        "the intersection must kill the branches; tree {tree}"
    );
}

// --- the budget and the stop ----------------------------------------------

/// A budget that cannot build a membership language is an Incomplete (budget),
/// not an answer and not a kernel error.
#[test]
fn a_budget_bound_is_a_budget_incomplete() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![
            // `a` repeated fifty times needs about fifty states.
            mem(
                0,
                0,
                RegExpr::Loop {
                    lower: 50,
                    upper: 50,
                    base: Box::new(RegExpr::ToRe { word: vec![cp(97)] }),
                },
                true,
            ),
            mem(1, 1, star(98), true),
        ],
    };
    let small = NfaBudget::new(10, 100, 1_000_000);
    match decide_system(&system, small, &live()) {
        Ok(Answer::Incomplete(IncompleteReason::Budget)) => {}
        Ok(Answer::Sat { witness }) => {
            assert_satisfies(&system, &witness);
            panic!("a small budget decided the system, not an Incomplete")
        }
        Ok(other) => panic!("expected a budget Incomplete, got {other:?}"),
        Err(NfaError::Stopped(_)) => panic!("a stop, not a budget bound"),
        Err(other) => panic!("a kernel error: {other:?}"),
    }
}

/// A stop at the first poll: the search is interrupted before it can answer.
#[test]
fn a_stop_at_the_first_poll_is_stopped() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    stopped(&system, &stop_at(1));
}

/// A stop at a later poll: the control is polled at the loops, so a stop
/// mid-search is a Stopped verdict, not an answer.
#[test]
fn a_stop_at_a_later_poll_is_stopped() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    stopped(&system, &stop_at(2));
}

/// With no stop the search reaches its final poll and answers: the last poll
/// is not a spurious stop.
#[test]
fn no_stop_reaches_the_final_poll_and_answers() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0), var(1)], vec![lit(&[97, 98])])],
        memberships: vec![],
    };
    let _witness = sat(&system, &live());
}

/// The cancellation-token stop path is wired.
#[test]
fn the_cancellation_stop_path_is_wired() {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    let system = System {
        nvars: 1,
        equations: vec![],
        memberships: vec![mem(0, 0, star(97), true)],
    };
    stopped(&system, &control);
}
