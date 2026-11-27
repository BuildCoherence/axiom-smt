//! The certificate's per-solve state on its own: a stop before an unchanged
//! synchronization, and the all-integer source table.

use std::cell::Cell;
use std::time::Duration;

use super::super::integer_join::input;
use super::super::original::{DeclaredConstant, OriginalRoots};
use super::super::runtime::controlled_hub;
use super::super::tests::ID;
use super::*;
use crate::check_control::StopReason;
use crate::engine::theory::hub::{Combined, TheoryHub};
use crate::query::CheckLimits;

/// Two integer equalities over four integer variables: each equality has
/// split companions among the fresh atoms.
const PROBLEM: &str =
    "fractional\tconjunctions\t4\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat";

/// The hub over the problem, all variables integer, and its certificates.
fn fixture() -> (TheoryHub<Combined>, Certificates) {
    fixture_problem(crate::engine::lra::atoms::loop_tests::parse_problem(
        PROBLEM,
    ))
}

fn fixture_problem(
    problem: crate::engine::theory::lra::problem::Problem,
) -> (TheoryHub<Combined>, Certificates) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = input(&problem, &control, true, 16).unwrap_or_else(|_| panic!("native test input"));
    let mut sources = input.boolean_nodes.clone();
    sources.extend(source_nodes(&input, &control).unwrap());
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&index| input.boolean_nodes[index])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(index, &node)| DeclaredConstant {
            name: format!("x{index}"),
            node,
            sort: input.real,
        })
        .collect();
    let originals = OriginalProblem::capture_with_sources(
        &input.arena.borrow(),
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &sources,
            lemmas: &[],
        },
        input.real,
        input.boolean,
        &control,
    )
    .unwrap();
    let hub = controlled_hub(input, control.clone(), 100_000).unwrap();
    let certificates =
        Certificates::new(hub.arithmetic(ID), &originals, &Default::default(), control).unwrap();
    (hub, certificates)
}

/// A control whose clock times out from its `stop_at`-th poll (1-based) on,
/// and the count of polls it has answered.
fn control_stopping_at(stop_at: u64) -> (Rc<CheckControl>, Rc<Cell<u64>>) {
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
    (Rc::new(control), polls)
}

/// A new solve's first synchronization admits everything again; a second one
/// with nothing new returns early, and a stop that arrives at that point is
/// still the solve's stop. The first synchronization's polls are the counted
/// prefix; the stop is the next poll.
#[test]
fn a_stop_before_an_unchanged_synchronization_is_stopped() {
    let (hub, mut certificates) = fixture();
    let plugin = hub.arithmetic(ID);
    let (counting, prefix) = control_stopping_at(u64::MAX);
    certificates.begin_solve(counting);
    certificates.synchronize(plugin).unwrap();
    let prefix = prefix.get();
    assert!(prefix > 0);

    let (hub, mut certificates) = fixture();
    let plugin = hub.arithmetic(ID);
    let (control, polls) = control_stopping_at(prefix + 1);
    certificates.begin_solve(control);
    assert_eq!(certificates.synchronize(plugin), Ok(()));
    assert_eq!(polls.get(), prefix);
    assert_eq!(certificates.synchronize(plugin), Err(StopReason::TimedOut));
    assert_eq!(polls.get(), prefix + 1);
}

/// With every variable integer, a split companion of an equality takes no
/// source of its own: the integer records stand for it, and no split branch
/// of the real table is looked up for it.
#[test]
fn all_integer_split_companions_take_no_source() {
    let (hub, certificates) = fixture();
    let plugin = hub.arithmetic(ID);
    assert!(plugin.integer_mode);
    assert_eq!(
        plugin.input.integer_vars.len(),
        plugin.input.variables.len()
    );
    assert!(!plugin.input.fresh.is_empty());
    for &(fresh, _) in &plugin.input.fresh {
        assert!(
            !certificates.sources.contains_key(&fresh),
            "fresh atom {fresh:?} has the source {:?}",
            certificates.sources[&fresh]
        );
    }
    for &(atom, _) in &plugin.input.atoms {
        assert!(matches!(
            certificates.sources[&atom],
            RealSource::Original(_)
        ));
    }
}

fn with_scanned_lookup<R>(scanned: bool, run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            integer::SCANNED_INTEGER_LOOKUP.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(integer::SCANNED_INTEGER_LOOKUP.with(|flag| flag.replace(scanned)));
    run()
}

type Admissions = (
    Vec<(RealSource, SatLiteral)>,
    Vec<RealBoundRecipe>,
    Vec<crate::certify::real_arithmetic::IntegerAtomRecord>,
);

fn admissions(certificates: &Certificates) -> Admissions {
    let pending = certificates.pending.borrow();
    (
        pending.bindings.clone(),
        pending.recipes.clone(),
        pending.integers.clone(),
    )
}

#[test]
fn indexed_integer_synchronization_matches_scanned_admissions() {
    let run = |scanned| {
        with_scanned_lookup(scanned, || {
            let (mut hub, mut certificates) = fixture();
            let initial = admissions(&certificates);
            assert!(!initial.2.is_empty());
            hub.arithmetic_mut(ID).binding_order.reverse();
            certificates.begin_solve(Rc::new(CheckControl::new(&CheckLimits::default())));
            certificates.synchronize(hub.arithmetic(ID)).unwrap();
            let repeated = admissions(&certificates);
            assert_eq!(initial, repeated);
            certificates.synchronize(hub.arithmetic(ID)).unwrap();
            assert_eq!(repeated, admissions(&certificates));
            (initial, repeated)
        })
    };
    assert_eq!(run(false), run(true));
}

#[test]
fn indexed_integer_kinds_preserve_first_occurrences_in_both_tables() {
    let (hub, mut certificates) = fixture();
    let plugin = hub.arithmetic(ID);
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(PROBLEM);
    let mut input = input(&problem, &certificates.control, true, 16)
        .unwrap_or_else(|_| panic!("native test input"));
    let input = Rc::get_mut(&mut input).unwrap();
    assert!(!input.fresh.is_empty());
    assert_ne!(input.atoms[0].1, input.atoms[1].1);
    let original = input.atoms[0].0;
    let fresh = input.fresh[0].0;
    input.atoms.push((original, input.atoms[1].1));
    input.fresh.push((original, input.atoms[1].1));
    input.fresh.push((fresh, input.atoms[1].1));
    certificates.positions.clear();
    for (position, &(atom, _)) in input.atoms.iter().chain(&input.fresh).enumerate() {
        certificates.positions.entry(atom).or_insert(position);
    }
    for &(atom, _) in input.atoms.iter().chain(&input.fresh) {
        let expected = with_scanned_lookup(true, || certificates.integer_atom_kind(input, atom));
        assert_eq!(certificates.integer_atom_kind(input, atom), expected);
    }
    for &(atom, _) in plugin.input.atoms.iter().chain(&plugin.input.fresh) {
        let source = RealSource::Original(0);
        let literal = crate::engine::lit::Var(0).lit(false).into();
        certificates.positions.clear();
        for (position, &(id, _)) in plugin
            .input
            .atoms
            .iter()
            .chain(&plugin.input.fresh)
            .enumerate()
        {
            certificates.positions.entry(id).or_insert(position);
        }
        let before = certificates.pending.borrow().integers.len();
        let indexed = certificates.queue_integer_original(plugin, atom, source, literal);
        let indexed_records = certificates.pending.borrow_mut().integers.split_off(before);
        let scanned = with_scanned_lookup(true, || {
            certificates.queue_integer_original(plugin, atom, source, literal)
        });
        let scanned_records = certificates.pending.borrow_mut().integers.split_off(before);
        assert_eq!(indexed, scanned);
        assert_eq!(indexed_records, scanned_records);
    }
}

fn synchronization_problem(count: usize) -> crate::engine::theory::lra::problem::Problem {
    let mut problem = crate::engine::lra::atoms::loop_tests::parse_problem(PROBLEM);
    let mut atom = problem.atoms[0].clone();
    atom.relation = Relation::LessEqual;
    problem.atoms = (0..count)
        .map(|index| {
            let mut atom = atom.clone();
            atom.right.constant = ExactRational::from_integer(crate::exact::ExactInteger::from(
                i64::try_from(index).unwrap(),
            ));
            atom
        })
        .collect();
    problem.nodes = (0..count)
        .map(crate::engine::theory::lra::problem::Node::Atom)
        .collect();
    problem.assertions = vec![0, count - 1];
    problem
}

#[test]
fn integer_synchronization_matches_scanned_across_input_sizes() {
    for count in [2, 17, 129] {
        let run = |scanned| {
            with_scanned_lookup(scanned, || {
                let (_hub, certificates) = fixture_problem(synchronization_problem(count));
                admissions(&certificates)
            })
        };
        assert_eq!(run(false), run(true));
    }
}

#[test]
#[ignore]
fn integer_synchronization_profile() {
    let count = std::env::var("LRA_SYNC_ATOMS").unwrap().parse().unwrap();
    let scanned = match std::env::var("LRA_SYNC_LOOKUP").unwrap().as_str() {
        "indexed" => false,
        "scanned" => true,
        _ => panic!("unknown lookup"),
    };
    with_scanned_lookup(scanned, || {
        let (hub, mut certificates) = fixture_problem(synchronization_problem(count));
        let first = admissions(&certificates);
        certificates.begin_solve(Rc::new(CheckControl::new(&CheckLimits::default())));
        certificates.synchronize(hub.arithmetic(ID)).unwrap();
        assert_eq!(first, admissions(&certificates));
        assert_eq!(first.2.len(), count);
        std::hint::black_box(first);
    });
}
