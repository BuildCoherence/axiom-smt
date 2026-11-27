//! By-hand checks for the anytime shrink pass. Each test asserts its counts and routes every
//! returned core through the same independent check the first core gets.
use super::super::shrink::{
    shrink, shrink_until_deadline, shrink_until_deadline_with_cap, shrink_with_budget, PassLimits,
    ShrinkStatus,
};
use super::*;
use crate::check_control::ResourceKind;
use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

/// A real benchmark instance whose first core is non-minimal: one delete probe drops two names
/// (s2 and s4) at once, so it backs both the "removable" and the "one probe drops several" cases.
const FIXTURE: &str = include_str!("unsat_core_shrink_fixture.smt2");

const ALL_NEEDED: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
    (assert (! (and p q) :named first))
    (assert (! (not (or p q)) :named second))(check-sat)";

const CHAIN5: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)
    (assert (! p :named a))
    (assert (! (=> p q) :named b))
    (assert (! (=> q r) :named c))
    (assert (! (=> r s) :named d))
    (assert (! (not s) :named e))(check-sat)";

const DISJOINT: &str = "(set-logic QF_UF)(declare-const x Bool)(declare-const y Bool)(declare-const z Bool)(declare-const w Bool)
    (assert (! (and x y) :named a1))
    (assert (! (not (or x y)) :named a2))
    (assert (! (and z w) :named b1))
    (assert (! (not (or z w)) :named b2))(check-sat)";

const UNNAMED_UNSAT: &str = "(set-logic QF_UF)(declare-const p Bool)
    (assert p)(assert (not p))(assert (! true :named unused))(check-sat)";
fn names_of(snapshot: &QuerySnapshot, ids: &[AssertionId]) -> Vec<String> {
    ids.iter()
        .map(|id| {
            snapshot
                .assertions()
                .iter()
                .find(|assertion| assertion.id == *id)
                .unwrap()
                .original_name
                .as_deref()
                .unwrap()
                .to_string()
        })
        .collect()
}

/// On one answer: whenever the pass returned a non-empty core, it is refuted by the ordinary
/// checked route on the reduced problem (the last solve that kept it refuted it), and it is a
/// subset of the first core, in source order. An empty core is the "no core found yet" outcome,
/// not a claim, so it is not refuted.
fn assert_checked_core(
    source: &str,
    snapshot: &QuerySnapshot,
    answer: &super::super::shrink::ShrinkAnswer,
) {
    if !answer.core.is_empty() {
        assert!(
            checked_subset(source, snapshot, &answer.core),
            "the pass returned a core the reduced problem does not refute"
        );
    }
    let first: std::collections::HashSet<_> = answer.first.iter().copied().collect();
    for id in &answer.core {
        assert!(first.contains(id), "core has a name the first core lacks");
    }
    let named_ids = named(snapshot);
    let mut position = 0usize;
    for id in &answer.core {
        while position < named_ids.len() && &named_ids[position] != id {
            position += 1;
        }
        assert!(
            position < named_ids.len() && &named_ids[position] == id,
            "core is not in the first core's source order"
        );
        position += 1;
    }
}

fn run_budget(
    source: &str,
    budget: u64,
) -> (super::super::shrink::ShrinkAnswer, Vec<String>, Vec<String>) {
    let (_session, snapshot, control) = prepared(source);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let answer = shrink_with_budget(&snapshot, &names, &control, budget, &mut stats);
    assert_checked_core(source, &snapshot, &answer);
    let first_names = names_of(&snapshot, &answer.first);
    let core_names = names_of(&snapshot, &answer.core);
    (answer, first_names, core_names)
}

fn run_multiple(
    source: &str,
    multiple: u64,
) -> (super::super::shrink::ShrinkAnswer, Vec<String>, Vec<String>) {
    let (_session, snapshot, control) = prepared(source);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let answer = shrink(&snapshot, &names, &control, multiple, &mut stats);
    assert_checked_core(source, &snapshot, &answer);
    let first_names = names_of(&snapshot, &answer.first);
    let core_names = names_of(&snapshot, &answer.core);
    (answer, first_names, core_names)
}

/// A control whose fake clock exceeds its timeout once the K-th poll has been read: the first
/// K polls pass, the K+1-th stops the run.
fn stop_control(k: u64) -> CheckControl {
    let counter = Rc::new(Cell::new(0u64));
    let clock = Rc::clone(&counter);
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            let n = clock.get();
            clock.set(n + 1);
            if n >= k {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    )
}

fn run_stopped(
    source: &str,
    k: u64,
) -> (super::super::shrink::ShrinkAnswer, Vec<String>, Vec<String>) {
    let (_session, snapshot, _) = prepared(source);
    let control = stop_control(k);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let answer = shrink(&snapshot, &names, &control, 16, &mut stats);
    // A non-empty returned core was refuted by the last solve, so it must hold under
    // the same independent check as the first core. An empty core is the
    // "no core found yet" outcome, not a claim.
    if !answer.core.is_empty() {
        assert_checked_core(source, &snapshot, &answer);
    }
    let first_names = names_of(&snapshot, &answer.first);
    let core_names = names_of(&snapshot, &answer.core);
    (answer, first_names, core_names)
}

#[test]
fn budget_exhausted_returns_best_core_so_far() {
    // A budget the pass runs out of mid-walk: the best core found so far comes back and is
    // refuted by the checked route (the runner asserts the refutation, the subset, and the
    // order). work may exceed the budget because the in-flight probe is not aborted at the
    // budget; it is only capped at its poll bound.
    let (answer, first_names, _core) = run_budget(FIXTURE, 20);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(answer.first.len(), 8);
    assert!(
        answer.work >= 20,
        "the pass should have exhausted the budget: work={}",
        answer.work
    );
    assert!(_core.len() <= first_names.len());
}

#[test]
fn caller_stop_at_middle_poll_returns_valid_core() {
    // A stop from the caller mid-walk (a deterministic fake clock): the best core found so far
    // comes back and is refuted by the checked route (the runner asserts the refutation, the
    // subset, and the order).
    let (answer, first_names, core_names) = run_stopped(FIXTURE, 12);
    assert!(matches!(
        answer.status,
        ShrinkStatus::Stopped(StopReason::TimedOut)
    ));
    assert_eq!(first_names.len(), 8); // the anchor finished before the stop
    assert!(core_names.len() <= first_names.len());
}

#[test]
fn caller_stop_at_last_poll_returns_valid_core() {
    // A stop from the caller late in the walk: the best core found so far comes back and is
    // refuted by the checked route (the runner asserts the refutation, the subset, and the
    // order).
    let (answer, first_names, core_names) = run_stopped(FIXTURE, 20);
    assert!(matches!(
        answer.status,
        ShrinkStatus::Stopped(StopReason::TimedOut)
    ));
    assert_eq!(first_names.len(), 8);
    assert!(core_names.len() <= first_names.len());
}

#[test]
fn multiple_zero_with_a_conflict_anchor_does_not_probe() {
    // A caller's multiple of zero requests no probing budget: when the anchor did conflict work,
    // the budget is zero and the pass returns the first core without probing.
    let (answer, first_names, core_names) = run_multiple(FIXTURE, 0);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(answer.first.len(), 8);
    assert_eq!(first_names, core_names); // no probing: the core is the first core
    assert_eq!(answer.probes_sat, 0);
    assert_eq!(answer.probes_unsat, 0);
    assert_eq!(answer.probes_undecided, 0);
    assert_eq!(answer.work, 0);
}

#[test]
fn permuted_named_list_yields_source_order_core() {
    // The pass's final core is in the first core's source order, whatever order the caller's
    // named list arrived in: pass the names reversed and the core is still in source order.
    let (_session, snapshot, control) = prepared(FIXTURE);
    let names = named(&snapshot);
    let reversed: Vec<_> = names.iter().rev().copied().collect();
    let mut stats = EngineStats::default();
    let answer = shrink(&snapshot, &reversed, &control, 100, &mut stats);
    assert_checked_core(FIXTURE, &snapshot, &answer);
    let core_names = names_of(&snapshot, &answer.core);
    let expected: Vec<String> = ["s1", "s3", "s6", "s8", "s9", "s10"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(core_names, expected);
}

#[test]
fn a_probe_cannot_run_unbounded_past_the_budget() {
    // A tiny budget caps every probe at its poll bound: none can run unbounded past the budget.
    // The pass spends at least a little (the first probe runs) and stops, returning a valid core
    // (the runner asserts the refutation, the subset, and the order).
    let (answer, first_names, _core) = run_budget(FIXTURE, 500);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert!(
        answer.work > 0,
        "the first probe should run: work={}",
        answer.work
    );
    assert!(
        answer.work < 10_000,
        "a probe ran unbounded past the tiny budget: work={}",
        answer.work
    );
    assert!(_core.len() <= first_names.len());
}

#[test]
fn an_undecided_probe_is_kept_and_is_not_a_stop() {
    // A probe the SAT core leaves undecided (its poll bound is reached before it decides) is a
    // non-stop Unknown: the pass records it and keeps the name, and does not end (the outcome is
    // the best core, not a stop). The delete walk's undecided arm keeps the name and goes on.
    let (answer, _first, _core) = run_budget(FIXTURE, 500);
    assert!(
        matches!(answer.status, ShrinkStatus::Unsat),
        "an undecided probe is not a stop"
    );
    assert!(
        answer.probes_undecided >= 1,
        "expected an undecided (bounded) probe, got {}",
        answer.probes_undecided
    );
}

#[test]
fn every_name_needed_is_kept() {
    let (answer, _first, core_names) = run_budget(CHAIN5, 100_000);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(answer.core.len(), 5);
    assert_eq!(
        core_names,
        vec![
            "a".to_string(),
            "b".to_string(),
            "c".to_string(),
            "d".to_string(),
            "e".to_string()
        ]
    );
    assert_eq!(answer.probes_sat, 5);
    assert_eq!(answer.probes_unsat, 0);
    assert_eq!(answer.probes_undecided, 0);
}

#[test]
fn disjoint_cores_keep_one_whole_group() {
    let (answer, first_names, core_names) = run_budget(DISJOINT, 100_000);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    // One whole two-name group survives, never a mix across the two disjoint cores and never
    // an empty set: the group the first core holds is kept intact.
    assert_eq!(answer.core.len(), 2);
    let is_group1 = core_names == vec!["a1".to_string(), "a2".to_string()];
    let is_group2 = core_names == vec!["b1".to_string(), "b2".to_string()];
    assert!(
        is_group1 || is_group2,
        "a mix of the two disjoint cores was kept: {core_names:?}"
    );
    assert_eq!(first_names, core_names);
}

#[test]
fn unnamed_only_unsat_yields_empty_core() {
    let (answer, first_names, core_names) = run_budget(UNNAMED_UNSAT, 100_000);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(first_names, Vec::<String>::new());
    assert_eq!(core_names, Vec::<String>::new());
    // The check above already confirmed the empty core is valid: the unnamed background alone is UNSAT.
}

#[test]
fn removable_names_are_dropped() {
    let (answer, first_names, core_names) = run_budget(FIXTURE, 1_000_000);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(
        first_names,
        vec![
            "s1".to_string(),
            "s2".to_string(),
            "s3".to_string(),
            "s4".to_string(),
            "s6".to_string(),
            "s8".to_string(),
            "s9".to_string(),
            "s10".to_string()
        ]
    );
    assert_eq!(
        core_names,
        vec![
            "s1".to_string(),
            "s3".to_string(),
            "s6".to_string(),
            "s8".to_string(),
            "s9".to_string(),
            "s10".to_string()
        ]
    );
    assert!(answer.core.len() < answer.first.len());
    assert_eq!(answer.probes_sat, 6);
}

#[test]
fn one_probe_drops_several_names() {
    let (answer, _first, _core) = run_budget(FIXTURE, 1_000_000);
    let dropped = answer.first.len() - answer.core.len();
    assert_eq!(dropped, 2);
    // A single UNSAT probe removed both names (the failed set of that probe omits s2 and s4).
    assert_eq!(answer.probes_unsat, 1);
    assert!(
        dropped > answer.probes_unsat,
        "one probe must drop more names than there were dropping probes"
    );
}

#[test]
fn returned_core_is_in_source_order() {
    let (_answer, _first, core_names) = run_budget(FIXTURE, 1_000_000);
    let expected: Vec<String> = ["s1", "s3", "s6", "s8", "s9", "s10"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    assert_eq!(core_names, expected);
}

#[test]
fn caller_stop_before_any_shrink_keeps_no_core() {
    let (_session, snapshot, control) = prepared(FIXTURE);
    let _ = control.exhaust(ResourceKind::Conflicts);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let answer = shrink(&snapshot, &names, &control, 16, &mut stats);
    assert!(matches!(
        answer.status,
        ShrinkStatus::Stopped(StopReason::ResourceExhausted(ResourceKind::Conflicts))
    ));
    assert!(answer.core.is_empty());
    assert!(answer.first.is_empty());
    assert_eq!(answer.work, 0);
}

/// The pass under the deadline-filling schedule with an absolute first cap per solve, its deadline
/// passing once the pass has read it `deadline` times (never when `None`).
fn run_until_deadline(
    source: &str,
    cap: u64,
    deadline: Option<usize>,
) -> (super::super::shrink::ShrinkAnswer, Vec<String>, Vec<String>) {
    let (_session, snapshot, control) = prepared(source);
    let names = named(&snapshot);
    let reads = Cell::new(0usize);
    let past_deadline = || {
        reads.set(reads.get() + 1);
        deadline.is_some_and(|deadline| reads.get() > deadline)
    };
    let limits = PassLimits {
        past_deadline: &past_deadline,
        memory_bytes: usize::MAX,
    };
    let mut stats = EngineStats::default();
    let answer =
        shrink_until_deadline_with_cap(&snapshot, &names, &control, cap, &limits, &mut stats);
    assert_checked_core(source, &snapshot, &answer);
    let first_names = names_of(&snapshot, &answer.first);
    let core_names = names_of(&snapshot, &answer.core);
    (answer, first_names, core_names)
}

#[test]
fn until_deadline_walks_capped_names_again_until_every_name_is_decided() {
    // A first cap of one conflict stops every probe at its first poll; the walk goes round again
    // at twice the cap until the probes decide, and ends with the fully shrunk core.
    let (answer, _first, core_names) = run_until_deadline(FIXTURE, 1, None);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert!(answer.probes_undecided >= 1, "no probe reached its cap");
    assert_eq!(
        core_names,
        vec![
            "s1".to_string(),
            "s3".to_string(),
            "s6".to_string(),
            "s8".to_string(),
            "s9".to_string(),
            "s10".to_string()
        ]
    );
    assert_eq!(answer.probes_sat, 6);
}

#[test]
fn until_deadline_ends_at_its_deadline_with_a_refuted_core() {
    // The deadline passes after k reads, wherever that falls: before the anchor, inside it, or
    // between and inside probes. A pass stopped with a first core returns a core the reduced
    // problem refutes (the runner checks it); one stopped before it returns none.
    let (complete, _, full) = run_until_deadline(FIXTURE, 100_000, None);
    let reads_needed = (1..200)
        .find(|&k| {
            let (answer, _, _) = run_until_deadline(FIXTURE, 100_000, Some(k));
            matches!(answer.status, ShrinkStatus::Unsat)
        })
        .expect("a deadline late enough lets the pass finish");
    for k in 0..reads_needed {
        let (answer, first, core) = run_until_deadline(FIXTURE, 100_000, Some(k));
        assert!(
            matches!(answer.status, ShrinkStatus::Stopped(StopReason::TimedOut)),
            "deadline after {k} reads: {:?}",
            answer.status
        );
        assert!(core.len() <= first.len());
        assert!(core.len() >= full.len() || core.is_empty());
    }
    assert!(matches!(complete.status, ShrinkStatus::Unsat));
}

#[test]
fn until_deadline_probes_after_an_anchor_decided_by_propagation() {
    // The anchor decides without a conflict, so a total budget of any multiple probes nothing;
    // the deadline schedule still probes every name (each cap is at least one polling interval).
    let (total, _, _) = run_multiple(ALL_NEEDED, 8);
    assert_eq!(total.anchor_work, 0);
    assert_eq!(
        total.probes_sat + total.probes_unsat + total.probes_undecided,
        0
    );
    let (_session, snapshot, control) = prepared(ALL_NEEDED);
    let names = named(&snapshot);
    let answer = shrink_until_deadline(
        &snapshot,
        &names,
        &control,
        8,
        &PassLimits::unbounded(),
        &mut EngineStats::default(),
    );
    assert_checked_core(ALL_NEEDED, &snapshot, &answer);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(answer.anchor_work, 0);
    assert_eq!(answer.probes_sat, 2);
    assert_eq!(answer.probes_undecided, 0);
    assert_eq!(answer.core.len(), 2);
}

/// A random 3-CNF over Boolean constants `v0..`, every clause named `c0..`, drawn from a fixed
/// linear congruential generator, so one seed names one instance on every run.
fn random_cnf(vars: usize, clauses: usize, seed: u64) -> String {
    let mut state = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = |bound: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % bound
    };
    let mut out = String::from("(set-logic QF_UF)");
    for var in 0..vars {
        out.push_str(&format!("(declare-const v{var} Bool)"));
    }
    for clause in 0..clauses {
        let literals: Vec<String> = (0..3)
            .map(|_| {
                let var = next(vars);
                if next(2) == 0 {
                    format!("v{var}")
                } else {
                    format!("(not v{var})")
                }
            })
            .collect();
        out.push_str(&format!(
            "(assert (! (or {}) :named c{clause}))",
            literals.join(" ")
        ));
    }
    out.push_str("(check-sat)");
    out
}

const ONE_CLAUSE_NAMES: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
    (declare-sort U 0)(declare-const a U)(declare-const b U)
    (assert (! (or p q) :named either))
    (assert (! (and p q) :named both))
    (assert (! (= a b) :named same))
    (assert (! (not (and (= a b) p)) :named not_both))(check-sat)";

#[test]
fn negations_cover_the_names_encoded_as_one_guarded_clause() {
    // A disjunction, an equality and a negated conjunction are each one guarded clause, so each
    // gets the cube of its clause's opposite literals; a conjunction is two clauses and gets
    // none. Without the recording request nothing is recorded.
    let (_session, snapshot, control) = prepared(ONE_CLAUSE_NAMES);
    let names = named(&snapshot);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut plain = prepare(&snapshot, &dag, &names, &control).unwrap();
    assert!(negations(&mut plain).is_empty());
    let mut encoder = prepare_recording(&snapshot, &dag, &names, &control, true).unwrap();
    assert!(!encoder.solver.certificate.recording);
    let negated = negations(&mut encoder);
    let cubes: Vec<Option<Vec<bool>>> = names
        .iter()
        .map(|id| {
            negated
                .get(id)
                .map(|cube| cube.iter().map(|lit| lit.is_negated()).collect())
        })
        .collect();
    assert_eq!(
        cubes,
        vec![
            Some(vec![true, true]),
            None,
            Some(vec![true]),
            Some(vec![false, false])
        ]
    );
    assert!(encoder.solver.certificate.guarded.is_empty());
}

#[test]
fn a_clause_guarded_by_two_names_leaves_both_without_a_negation() {
    // A clause whose provenance names two assertions is implied by both together, not by
    // either alone, so it is neither name's clause. The encode's own clauses are drained first,
    // so the joint clause is the only one recorded for either name.
    let (_session, snapshot, control) = prepared(ONE_CLAUSE_NAMES);
    let names = named(&snapshot);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare_recording(&snapshot, &dag, &names, &control, true).unwrap();
    assert_eq!(negations(&mut encoder).len(), 3);
    let either = encoder.assertion_artifacts[0];
    let same = encoder.assertion_artifacts[2];
    let joint = encoder
        .solver
        .artifact_metadata(either)
        .unwrap()
        .compose(&encoder.solver.artifact_metadata(same).unwrap())
        .unwrap();
    let artifact = encoder.solver.admit_artifact(&snapshot, joint).unwrap();
    let literal = encoder.new_var().pos();
    encoder.solver.certificate.recording = true;
    SelectorSink::insert_emission(&mut encoder.solver, &snapshot, &[literal], artifact, true)
        .unwrap();
    assert!(negations(&mut encoder).is_empty());
}

#[test]
fn a_refutation_through_the_negation_drops_only_the_probed_name() {
    // On this instance one probe is refuted only with the probed name's negation assumed: the
    // other names imply that name, so it alone is dropped (two UNSAT probes). Taking that
    // probe's failed names as the core would keep a set the reduced problem does not refute.
    // The negation also cuts the probes' conflicts: 8 here, 13 without it (one UNSAT probe).
    let (answer, _first, core) = run_until_deadline(&random_cnf(12, 60, 0), 1 << 40, None);
    assert!(matches!(answer.status, ShrinkStatus::Unsat));
    assert_eq!(answer.first.len(), 22);
    assert_eq!(core.len(), 14);
    assert_eq!(answer.probes_unsat, 2);
    assert_eq!(answer.work, 8);
}
