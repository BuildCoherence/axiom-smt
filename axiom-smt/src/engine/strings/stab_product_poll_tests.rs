//! The epsilon removal and the occurrence product poll once per state of
//! their per-state passes and once per state pair.

use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use super::*;
use crate::query::CheckLimits;

/// A control that never stops and counts its polls.
fn counting() -> (CheckControl, Rc<Cell<usize>>) {
    let polls = Rc::new(Cell::new(0));
    let seen = polls.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(3600)),
            ..CheckLimits::default()
        },
        move || {
            seen.set(seen.get() + 1);
            Duration::ZERO
        },
    );
    (control, polls)
}

fn wide() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 10_000_000)
}

fn literal(text: &str) -> Nfa {
    let points: Vec<CodePoint> = text.chars().map(|c| cp(u32::from(c))).collect();
    Nfa::literal(&points).nfa().clone()
}

/// Without epsilon edges each state is polled in the closure pass (state and
/// pop), the start pass, the edge-union pass and the build pass.
#[test]
fn epsilon_removal_polls_every_state_in_every_pass() {
    let nfa = literal("abcdef");
    let n = usize::try_from(nfa.contents().state_count()).unwrap();
    let (control, polls) = counting();
    eps_free(&Raw::of(&nfa), wide(), &control).unwrap();
    assert!(polls.get() >= 5 * n, "{} polls for {n} states", polls.get());
}

#[test]
fn the_occurrence_product_polls_every_state_pair() {
    let marked = marked_concat(
        &[literal("abcd")],
        wide(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let target = literal("abcd");
    let ns = usize::try_from(marked.raw.state_count()).unwrap();
    let nt = usize::try_from(target.contents().state_count()).unwrap();
    let (control, polls) = counting();
    product(&marked, &Raw::of(&target), wide(), &control).unwrap();
    assert!(
        polls.get() >= ns * nt,
        "{} polls for {ns} x {nt} pairs",
        polls.get()
    );
}
