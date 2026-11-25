//! The certificate's split-branch loop on its own: one poll per atom of the
//! input, and a stop at each of them stops the loop.

use std::cell::Cell;
use std::time::Duration;

use super::super::integer_join::input;
use super::super::runtime::controlled_hub;
use super::super::tests::ID;
use super::*;
use crate::check_control::StopReason;
use crate::engine::lra::atoms::loop_tests::{InputAtom, Node, Problem};
use crate::engine::sat::SolveResult;
use crate::query::CheckLimits;

/// `atoms` comparisons, one variable each: every third an equality, which
/// has split branches; the others strict bounds, which have none.
fn problem(atoms: u32) -> Problem {
    let atoms: Vec<_> = (0..atoms)
        .map(|variable| InputAtom {
            left: Expression {
                terms: vec![(variable, ExactRational::parse("1").unwrap())],
                constant: ExactRational::parse("0").unwrap(),
            },
            relation: if variable % 3 == 0 {
                Relation::Equal
            } else {
                Relation::Greater
            },
            right: Expression {
                terms: Vec::new(),
                constant: ExactRational::parse("1").unwrap(),
            },
        })
        .collect();
    Problem {
        identity: "branches".into(),
        group: "native".into(),
        variables: u32::try_from(atoms.len()).unwrap(),
        nodes: (0..atoms.len()).map(Node::Atom).collect(),
        assertions: (0..atoms.len()).collect(),
        atoms,
        expected: SolveResult::Unknown,
    }
}

/// A control whose clock times out from its `stop_at`-th poll (1-based) on,
/// and the count of polls it has answered.
fn control_stopping_at(stop_at: u64) -> (CheckControl, Rc<Cell<u64>>) {
    let polls = Rc::new(Cell::new(0u64));
    let counter = polls.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            counter.set(counter.get() + 1);
            if counter.get() >= stop_at {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    (control, polls)
}

/// The input's atom count, the polls `split_branches` answers on it under a
/// control that stops from its `stop_at`-th poll on, and the branches it
/// found.
fn branch_polls(atoms: u32, stop_at: u64) -> (u64, u64, Result<usize, RealArithmeticRefusal>) {
    let unstopped = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = input(&problem(atoms), &unstopped, false, 0)
        .unwrap_or_else(|_| panic!("native test input"));
    let hub = controlled_hub(input, unstopped, 100_000).unwrap();
    let plugin = hub.arithmetic(ID);
    let sources = plugin
        .input
        .atoms
        .iter()
        .zip(0..)
        .map(|(&(atom, _), index)| (atom, RealSource::Original(index)))
        .collect();
    let (control, polls) = control_stopping_at(stop_at);
    let branches = split_branches(plugin, &sources, &control).map(|branches| branches.len());
    let count = u64::try_from(plugin.input.atoms.len()).unwrap();
    (count, polls.get(), branches)
}

/// The loop polls once per atom of the input, an equality's three split
/// branches included, and a stop at each of those polls is the loop's
/// `Stopped` at that poll.
#[test]
fn the_certificate_branch_loop_polls_once_per_atom() {
    let (atoms, polls, branches) = branch_polls(9, u64::MAX);
    assert_eq!(polls, atoms);
    assert!(matches!(branches, Ok(count) if count > 0), "{branches:?}");
    for stop_at in 1..=polls {
        let (_, answered, stopped) = branch_polls(9, stop_at);
        assert_eq!(answered, stop_at);
        assert!(
            matches!(
                stopped,
                Err(RealArithmeticRefusal::Stopped(StopReason::TimedOut))
            ),
            "a stop at poll {stop_at}: {stopped:?}"
        );
    }
}
