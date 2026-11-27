//! Stops and budgets in the preprocessing, the inclusion graph and the
//! witness re-check: each loop that grows with the system answers the
//! caller's control.

use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Duration;

use super::*;
use crate::engine::strings::stab_graph::{
    inclusion_nodes, invalidation_edges, is_chain_free, node_edges, topo_order,
};
use crate::engine::strings::stab_reader::read_text;
use crate::engine::strings::stab_solve::recheck_witness;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn wide() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 10_000_000)
}

/// A control that stops at its `poll`-th poll.
fn stop_at(poll: usize) -> CheckControl {
    let counter = Arc::new(AtomicUsize::new(0));
    let elapsed = move || {
        let n = counter.fetch_add(1, Ordering::SeqCst);
        Duration::from_millis(u64::try_from(n).expect("a poll count fits a u64"))
    };
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(
                u64::try_from(poll - 1).expect("a poll count fits a u64"),
            )),
            ..CheckLimits::default()
        },
        elapsed,
    )
}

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

fn system(assertions: &str) -> System {
    read_text(&format!(
        "(set-logic QF_S)\n(declare-const x String)\n(declare-const y String)\n(declare-const z String)\n{assertions}\n(check-sat)\n"
    ))
    .unwrap()
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

#[test]
fn preprocessing_polls_before_its_first_round() {
    let s = system("(assert (= x \"ab\"))");
    assert!(matches!(
        preprocess(&s, wide(), &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
    assert!(preprocess(&s, wide(), &live()).is_ok());
}

#[test]
fn a_stop_inside_a_pin_check_is_a_stop() {
    let s = system("(assert (= x \"ab\"))\n(assert (str.in_re x (re.* (str.to_re \"b\"))))");
    let refuted = pin_contradiction(0, &word("ab"), &s.memberships, wide(), &live()).unwrap();
    assert_eq!(refuted, Some(vec![1]));
    assert!(matches!(
        pin_contradiction(0, &word("ab"), &s.memberships, wide(), &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
}

#[test]
fn a_pin_check_beyond_the_budget_refutes_nothing() {
    let s = system("(assert (= x \"ab\"))\n(assert (str.in_re x (re.* (str.to_re \"b\"))))");
    let refuted = pin_contradiction(
        0,
        &word("ab"),
        &s.memberships,
        NfaBudget::new(1, 1, 1),
        &live(),
    );
    assert_eq!(refuted.unwrap(), None);
}

#[test]
fn the_inclusion_graph_polls_per_node_and_per_equation() {
    let s = system(
        "(assert (= (str.++ x y) (str.++ y z)))\n(assert (= (str.++ z \"a\") (str.++ \"a\" x)))",
    );
    assert!(matches!(
        is_chain_free(&s, &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
    let nodes = inclusion_nodes(&s);
    assert!(matches!(
        topo_order(&s, &nodes, &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
    assert!(matches!(
        invalidation_edges(&s, &nodes, &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
}

/// After the node edges' polls, the chain-free test polls once per equation
/// for the variable edges; a stop at the first of those is a stop.
#[test]
fn the_variable_edges_poll_per_equation() {
    let s = system("(assert (= x (str.++ y \"a\")))\n(assert (= y (str.++ z \"b\")))");
    let (control, polls) = counting();
    node_edges(&s, &inclusion_nodes(&s), &control).unwrap();
    let node_polls = polls.get();
    assert!(is_chain_free(&s, &live()).unwrap());
    assert!(matches!(
        is_chain_free(&s, &stop_at(node_polls + 1)),
        Err(NfaError::Stopped(_))
    ));
}

/// A variable is used by one equation only when it occurs exactly once.
#[test]
fn a_variable_occurring_twice_is_used_by_more_than_one_equation() {
    let s = system("(assert (= x y))\n(assert (= (str.++ x \"a\") (str.++ z z)))");
    let uses = var_uses(&s.equations, s.nvars);
    assert!(uses[0] == Uses::Many);
    assert!(uses[1] == Uses::One(0));
    assert!(uses[2] == Uses::Many);
}

#[test]
fn the_witness_recheck_polls_per_equation() {
    let s = system("(assert (= x (str.++ y \"a\")))");
    let full = vec![(0, word("ba")), (1, word("b")), (2, Vec::new())];
    assert!(recheck_witness(&s, &full, wide(), &live()).unwrap());
    assert!(matches!(
        recheck_witness(&s, &full, wide(), &stop_at(1)),
        Err(NfaError::Stopped(_))
    ));
}
