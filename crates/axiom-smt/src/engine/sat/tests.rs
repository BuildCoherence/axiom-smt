use super::propagate::{first_non_false, BinaryEdge, Watcher};
use super::walk;
use super::{Decision, Reason, ReasonKind, RephasePolicy, SolveResult, SolveUnknown, Solver, Step};
pub(crate) use crate::check_control::test_allocations::{
    allocations_so_far, measured_allocations, refusing_allocations_from,
};
use crate::engine::artifact::{
    ArtifactError, ArtifactId, ArtifactMeta, PassDiscipline, ProvenanceSet, ScopeToken,
    SingleQueryKey, ValidityContext,
};
use crate::engine::lit::{LBool, Lit, Var};
use crate::engine::theory::{CallbackError, ClauseGuard, FinalCheck, NoTheory, Theory, TheoryCtx};
use crate::query::{CheckLimits, Logic, QuerySnapshot, SessionConfig};
use crate::session::{AssertionId, Session};
use crate::term::{Operator, Term};
use std::cell::Cell;
use std::collections::HashMap;
use std::convert::Infallible;
use std::mem::size_of;
use std::rc::Rc;

mod bve_decisions;
mod deferred_joins;
mod mode_policy;
mod restart_reuse;

/// SplitMix64, so failures reproduce from the printed seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn lit(&mut self, vars: u32) -> Lit {
        Var(self.below(u64::from(vars)) as u32).lit(self.below(2) == 1)
    }
}

type Cnf = Vec<Vec<Lit>>;

fn random_cnf(rng: &mut Rng, vars: u32, clauses: usize) -> Cnf {
    (0..clauses)
        .map(|_| {
            let len = 1 + rng.below(4) as usize;
            (0..len).map(|_| rng.lit(vars)).collect()
        })
        .collect()
}

fn holds(lit: Lit, assignment: u32) -> bool {
    (assignment >> lit.var().0 & 1 == 1) != lit.is_negated()
}

fn satisfies(cnf: &Cnf, assignment: u32) -> bool {
    cnf.iter()
        .all(|clause| clause.iter().any(|&l| holds(l, assignment)))
}

/// Assignments of `vars` variables satisfying `cnf`, the literals in `units`, and `extra`.
fn brute_force(vars: u32, cnf: &Cnf, units: &[Lit], extra: impl Fn(u32) -> bool) -> Option<u32> {
    (0..1u32 << vars).find(|&a| satisfies(cnf, a) && units.iter().all(|&l| holds(l, a)) && extra(a))
}

fn model_of<T: Theory>(solver: &Solver<T>) -> u32 {
    (0..solver.num_vars()).fold(0, |acc, v| match solver.model_value(Var(v).pos()) {
        LBool::True => acc | 1 << v,
        LBool::False => acc,
        LBool::Undef => panic!("model leaves v{v} unassigned"),
    })
}

fn solver_with<T: Theory>(theory: T, vars: u32, cnf: &Cnf) -> Solver<T> {
    let mut solver = Solver::new(theory);
    for _ in 0..vars {
        solver.new_var();
    }
    for clause in cnf {
        solver.add_clause(clause);
    }
    solver
}

fn never() -> impl FnMut() -> bool {
    || false
}

fn force_rephase<T: Theory>(solver: &mut Solver<T>, policy: RephasePolicy, assumptions: &[Lit]) {
    solver.rephase_policy = policy;
    solver.assumptions.clear();
    solver.assumptions.extend_from_slice(assumptions);
    solver.stats.rephases = 1;
    solver.ticks = solver.walk_last_ticks.saturating_add(1_000_000);
    assert!(solver.rephase(&mut never()));
}

fn clause_cost(cnf: &Cnf, phases: &[bool]) -> usize {
    cnf.iter()
        .filter(|clause| {
            !clause
                .iter()
                .any(|lit| phases[lit.var().index()] != lit.is_negated())
        })
        .count()
}

fn search_cnf(
    clauses: &Cnf,
    phases: Vec<bool>,
    fixed: &[bool],
    budget: u64,
    random_seed: u64,
    stop: &mut dyn FnMut() -> bool,
) -> walk::SnapshotResult {
    let mut arena = super::clause::Arena::default();
    let mut workspace = walk::Workspace::default();
    for clause in clauses {
        let cref = arena.alloc(clause, super::clause::Kind::Original, 0, ArtifactId::LOCAL);
        workspace.clauses.push(walk::Clause::Long(cref));
    }
    workspace.phases = phases;
    workspace.fixed.extend_from_slice(fixed);
    let result = walk::search(&mut workspace, &arena, budget, random_seed, stop);
    walk::SnapshotResult {
        phases: result.improved.then(|| workspace.best().to_vec()),
        ticks: result.ticks,
        stopped: result.stopped,
    }
}

fn old_walk_snapshot<T: Theory>(solver: &Solver<T>) -> (Cnf, Vec<bool>, Vec<bool>) {
    let mut binaries = Vec::new();
    for (index, others) in solver.bins.iter().enumerate() {
        let first = Lit(index as u32);
        for edge in others.iter() {
            if first < edge.other {
                binaries.push((first, edge.other));
            }
        }
    }
    binaries.sort_unstable();
    binaries.dedup();
    let mut clauses: Cnf = binaries.into_iter().map(|(a, b)| vec![a, b]).collect();
    for &cref in solver.originals.iter().chain(&solver.learnts) {
        if !solver.arena.is_deleted(cref) {
            clauses.push(solver.arena.lits(cref).to_vec());
        }
    }
    let mut seed: Vec<bool> = solver
        .phases
        .target
        .iter()
        .zip(&solver.phases.saved)
        .map(|(&target, &saved)| if target == 0 { saved } else { target > 0 })
        .collect();
    let mut fixed = vec![false; solver.levels.len()];
    for variable in 0..solver.levels.len() {
        let value = solver.value(Var(variable as u32).pos());
        if solver.levels[variable] == 0 && !value.is_undef() {
            seed[variable] = value.is_true();
            fixed[variable] = true;
        }
    }
    for &assumption in &solver.assumptions {
        let variable = assumption.var().index();
        let value = !assumption.is_negated();
        assert!(!fixed[variable] || seed[variable] == value);
        seed[variable] = value;
        fixed[variable] = true;
    }
    (clauses, seed, fixed)
}

fn assert_walk_matches_snapshot<T: Theory>(solver: &Solver<T>) {
    let (clauses, seed, fixed) = old_walk_snapshot(solver);
    let mut workspace = walk::Workspace::default();
    let literal_count = solver
        .prepare_walk(&mut workspace, &mut never())
        .unwrap()
        .unwrap();
    assert_eq!(
        literal_count,
        clauses.iter().map(Vec::len).sum::<usize>() as u64
    );
    assert_eq!(workspace.phases, seed);
    assert_eq!(workspace.fixed, fixed);
    assert_eq!(
        workspace
            .clauses
            .iter()
            .map(|c| c.lits(&solver.arena).to_vec())
            .collect::<Cnf>(),
        clauses
    );
    let random_seed = walk::seed(1, seed.len(), clauses.len());
    let old = walk::search_snapshot(
        &clauses,
        seed.clone(),
        &fixed,
        80_000,
        random_seed,
        &mut never(),
    );
    let new = walk::search(
        &mut workspace,
        &solver.arena,
        80_000,
        random_seed,
        &mut never(),
    );
    assert_eq!(new.improved.then(|| workspace.best().to_vec()), old.phases);
    assert_eq!(new.ticks, old.ticks);
    assert_eq!(new.stopped, old.stopped);
    if new.improved {
        assert_eq!(
            clause_cost(&clauses, workspace.best()),
            clause_cost(&clauses, old.phases.as_ref().unwrap())
        );
    }
}

#[test]
fn walk_view_matches_snapshot_order_and_literals() {
    let mut rng = Rng(14);
    for count in [0, 1, 7, 5_000] {
        let mut pairs: Vec<_> = (0..count)
            .map(|_| (Lit(rng.next() as u32), Lit(rng.next() as u32)))
            .collect();
        pairs.extend_from_within(..count.min(7));
        let mut expected = pairs.clone();
        expected.sort_unstable();
        expected.dedup();
        let mut workspace = walk::Workspace::default();
        for _ in 0..2 {
            workspace.clear();
            workspace.binaries.extend_from_slice(&pairs);
            assert!(workspace.sort_binaries(&mut walk::SetupPoll::new(), &mut never()));
            assert_eq!(workspace.binaries, expected);
        }
        workspace.clear();
        workspace.binaries.extend_from_slice(&pairs);
        assert_eq!(
            measured_allocations(|| {
                assert!(workspace.sort_binaries(&mut walk::SetupPoll::new(), &mut never()));
            }),
            0
        );
        assert_eq!(workspace.binaries, expected);
        if count == 5_000 {
            workspace.clear();
            workspace.binaries.extend_from_slice(&pairs);
            let mut polls = 0;
            assert!(
                !workspace.sort_binaries(&mut walk::SetupPoll::new(), &mut || {
                    polls += 1;
                    polls == 3
                })
            );
            assert_eq!(polls, 3);
        }
    }

    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let vars: Vec<_> = (0..7).map(|_| solver.new_var()).collect();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    let joined = solver.artifacts.compose(scoped, query).unwrap();
    for artifact in [scoped, query, joined] {
        solver
            .add_clause_with_artifact(&[vars[3].pos(), vars[1].neg()], artifact)
            .unwrap();
    }
    solver
        .add_clause_with_artifact(&[vars[1].pos(), vars[2].pos(), vars[5].neg()], scoped)
        .unwrap();
    solver.add_learnt_clause(&[vars[2].pos(), vars[4].pos(), vars[6].neg()], 2, joined);
    solver
        .add_clause_with_artifact(&[vars[0].pos(), vars[1].pos(), vars[6].pos()], query)
        .unwrap();
    solver.arena.delete(*solver.originals.last().unwrap());
    let explanation = solver.arena.alloc(
        &[vars[0].neg(), vars[2].pos(), vars[4].pos()],
        super::clause::Kind::Explanation,
        0,
        query,
    );
    solver.explanations.push(explanation);
    solver.assumptions.push(vars[5].pos());
    assert_walk_matches_snapshot(&solver);
    let mut workspace = walk::Workspace::default();
    solver.prepare_walk(&mut workspace, &mut never()).unwrap();
    assert_eq!(workspace.clauses.len(), 3);
    assert_eq!(solver.bins[vars[1].neg().index()].iter().count(), 3);
}

#[test]
fn walk_workspace_reuses_capacity_after_warmup() {
    let mut solver = solver_with(NoTheory, 8, &uniquely_true_cnf(8));
    force_rephase(&mut solver, RephasePolicy::Classic, &[]);
    assert!(solver.walk_workspace.is_none());
    for variables in [8, 16] {
        if variables > solver.num_vars() {
            for _ in solver.num_vars()..variables {
                solver.new_var();
            }
            for clause in uniquely_true_cnf(variables) {
                solver.add_clause(&clause);
            }
            solver.add_clause(&[
                Var(8).pos(),
                Var(9).pos(),
                Var(10).pos(),
                Var(11).pos(),
                Var(12).pos(),
            ]);
        }
        let run = |solver: &mut Solver<NoTheory>| {
            solver.phases.saved.fill(false);
            solver.phases.target.fill(-1);
            force_rephase(solver, RephasePolicy::LocalSearch, &[]);
        };
        run(&mut solver);
        assert!(solver.phases.saved.iter().all(|&phase| phase));
        for _ in 0..4 {
            assert_eq!(measured_allocations(|| run(&mut solver)), 0);
        }
        let workspace = solver.walk_workspace.as_ref().unwrap();
        assert!(
            workspace.clauses.is_empty()
                && workspace.phases.is_empty()
                && workspace.fixed.is_empty()
                && workspace.best().is_empty()
        );
    }
}

#[test]
fn walk_workspace_rebuilds_after_gc_and_context_change() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = solver_with(NoTheory, 7, &uniquely_true_cnf(7));
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[Var(0).pos(), Var(1).pos(), Var(6).neg()], scoped)
        .unwrap();
    solver.add_learnt_clause(&[Var(2).pos(), Var(3).pos(), Var(6).neg()], 2, query);
    force_rephase(&mut solver, RephasePolicy::LocalSearch, &[Var(6).pos()]);
    solver.arena.delete(solver.originals[0]);
    solver.collect_garbage();
    let fresh = solver.new_var();
    solver.set_theory_var(fresh);
    solver
        .add_clause_with_artifact(&[fresh.pos(), Var(1).neg()], query)
        .unwrap();
    solver
        .add_clause_with_artifact(&[Var(0).pos(), fresh.pos(), Var(6).pos()], scoped)
        .unwrap();
    solver.phases.target.fill(0);
    solver.phases.saved.fill(false);
    solver.assumptions = vec![Var(6).neg(), fresh.pos()];
    assert_walk_matches_snapshot(&solver);
    let (clauses, seed, fixed) = old_walk_snapshot(&solver);
    let expected = walk::search_snapshot(
        &clauses,
        seed,
        &fixed,
        80_000,
        walk::seed(2, solver.num_vars() as usize, clauses.len()),
        &mut never(),
    );
    let ledger = format!("{:?}", solver.artifacts);
    force_rephase(
        &mut solver,
        RephasePolicy::LocalSearch,
        &[Var(6).neg(), fresh.pos()],
    );
    if let Some(phases) = expected.phases {
        assert_eq!(solver.phases.saved, phases);
    }
    assert_eq!(format!("{:?}", solver.artifacts), ledger);
    assert_eq!(solver.solve(&[fresh.pos()], &mut never()), SolveResult::Sat);
    solver.validate_artifacts(&snapshot).unwrap();
}

#[test]
fn walk_effort_and_cancellation_remain_bounded() {
    let cnf = uniquely_true_cnf(8);
    for budget in [0, 1, 32, 1_000, u64::MAX] {
        let seed = vec![false; 8];
        let fixed = vec![false; 8];
        let old = walk::search_snapshot(&cnf, seed.clone(), &fixed, budget, 7, &mut never());
        let new = search_cnf(&cnf, seed, &fixed, budget, 7, &mut never());
        assert!(new.ticks <= budget);
        assert_eq!(new.phases, old.phases);
        assert_eq!(new.ticks, old.ticks);
        assert_eq!(new.stopped, old.stopped);
    }
    assert_eq!(super::control::walk_budget(100, 0), 100);
    assert_eq!(super::control::walk_budget(0, 1_000), 80);
    assert_eq!(super::control::walk_budget(0, u64::MAX), u64::MAX / 1_000);

    let mut solver = solver_with(NoTheory, 8, &cnf);
    solver.rephase_policy = RephasePolicy::LocalSearch;
    solver.phases.saved.fill(false);
    solver.phases.target.fill(-1);
    let before = (solver.phases.saved.clone(), solver.phases.target.clone());
    solver.stats.rephases = 1;
    solver.ticks = u64::MAX;
    let mut polls = 0;
    assert!(!solver.rephase(&mut || {
        polls += 1;
        true
    }));
    assert_eq!(polls, 1);
    assert_eq!(
        (solver.phases.saved.clone(), solver.phases.target.clone()),
        before
    );
    assert_eq!(solver.walk_last_ticks, u64::MAX);
    assert!(solver.walk_workspace.as_ref().unwrap().clauses.is_empty());
    force_rephase(
        &mut solver,
        RephasePolicy::LocalSearch,
        &[Var(0).pos(), Var(0).neg()],
    );
    assert_eq!(solver.walk_ticks, 0);
    solver.ticks = 0;
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);

    let many = vec![vec![Var(0).pos(); 5_000]];
    let mut polls = 0;
    let stopped = search_cnf(&many, vec![false], &[false], 20_000, 7, &mut || {
        polls += 1;
        polls == 2
    });
    assert!(stopped.stopped && stopped.phases.is_none());
    assert_eq!(stopped.ticks, 4_096);

    let mut solver = solver_with(NoTheory, 8, &cnf);
    force_rephase(&mut solver, RephasePolicy::LocalSearch, &[]);
    solver.phases.saved.fill(false);
    solver.phases.target.fill(-1);
    solver.stats.rephases = 1;
    solver.ticks += 1_000_000;
    let mut total_polls = 0;
    assert!(solver.rephase(&mut || {
        total_polls += 1;
        false
    }));
    assert!(solver.phases.saved.iter().all(|&phase| phase));
    for cancel_at in 1..=total_polls {
        solver.phases.saved.fill(false);
        solver.phases.target.fill(-1);
        solver.stats.rephases = 1;
        solver.ticks += 1_000_000;
        let mut polls = 0;
        assert!(!solver.rephase(&mut || {
            polls += 1;
            polls == cancel_at
        }));
        assert!(solver.phases.saved.iter().all(|&phase| !phase));
        assert!(solver.phases.target.iter().all(|&phase| phase == -1));
        let workspace = solver.walk_workspace.as_ref().unwrap();
        assert!(
            workspace.clauses.is_empty()
                && workspace.phases.is_empty()
                && workspace.fixed.is_empty()
                && workspace.best().is_empty()
        );
    }
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);

    let unsat = vec![vec![Var(0).pos()], vec![Var(0).pos()], vec![Var(0).neg()]];
    let improved = search_cnf(&unsat, vec![false], &[false], 100, 7, &mut never());
    assert!(improved.phases.is_some());
    let mut polls = 0;
    let stopped = search_cnf(&unsat, vec![false], &[false], 20_000, 7, &mut || {
        polls += 1;
        polls >= 2
    });
    assert!(stopped.stopped && stopped.phases.is_none());
    assert_eq!(stopped.ticks, 4_096);
}

#[test]
fn walk_improves_only_phase_scratch() {
    let a = Var(0);
    let b = Var(1);
    let cnf = vec![vec![a.pos(), b.pos()], vec![a.pos(), b.neg()]];
    let seed = vec![false, false];
    let fixed = vec![false, true];
    let mut stop = never();
    let first = search_cnf(&cnf, seed.clone(), &fixed, 1_000, 7, &mut stop);
    let mut stop = never();
    let second = search_cnf(&cnf, seed.clone(), &fixed, 1_000, 7, &mut stop);
    assert!(!first.stopped && !second.stopped);
    assert_eq!(first.phases, second.phases);
    let improved = first.phases.expect("strict improvement");
    assert!(clause_cost(&cnf, &improved) < clause_cost(&cnf, &seed));
    assert_eq!(improved[1], seed[1]);

    let mut stop = never();
    let unchanged = search_cnf(&cnf, improved, &fixed, 1_000, 7, &mut stop);
    assert!(unchanged.phases.is_none());

    let many = vec![vec![a.pos()]; 5_000];
    let mut polls = 0;
    let stopped = search_cnf(&many, seed, &fixed, 10_000, 7, &mut || {
        polls += 1;
        true
    });
    assert!(stopped.stopped);
    assert!(stopped.phases.is_none());
    assert_eq!(polls, 1);
}

#[test]
fn local_search_rephase_mutates_only_phase_state() {
    let mut solver = Solver::new(NoTheory);
    let vars: Vec<Var> = (0..5).map(|_| solver.new_var()).collect();
    solver.add_clause(&[vars[0].pos()]);
    solver.add_clause(&[vars[1].pos(), vars[2].pos()]);
    solver.add_clause(&[vars[1].pos(), vars[2].neg()]);
    solver.add_clause(&[vars[2].pos(), vars[3].pos(), vars[4].pos()]);
    solver.assumptions.push(vars[3].neg());
    solver.theory_phase_hint = Some(vars[4].pos());
    solver.theory_decision_hint = Some(vars[4].neg());

    let (snapshot, first, second) = artifact_snapshot();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    let joined = solver.artifacts.compose(scoped, query).unwrap();
    solver
        .add_clause_with_artifact(&[vars[1].pos(), vars[2].pos()], scoped)
        .unwrap();
    solver
        .add_clause_with_artifact(&[vars[1].pos(), vars[2].pos()], query)
        .unwrap();
    solver.add_learnt_clause(&[vars[2].pos(), vars[3].neg(), vars[4].pos()], 2, joined);
    let ledger = format!("{:?}", solver.artifacts);
    let phase_history = (solver.phases.initial.clone(), solver.phases.best.clone());
    solver.ticks = 1_000_000;
    let clocks = (
        solver.ticks,
        solver.mode_start_ticks,
        solver.mode_ticks,
        solver.mode_unit,
        solver.next_poll_conflicts,
        solver.next_poll_propagations,
    );

    let values = solver.values.clone();
    let var_data: Vec<_> = solver
        .levels
        .iter()
        .copied()
        .zip(solver.reasons.iter().copied())
        .collect();
    let trail = solver.trail.clone();
    let trail_lim = solver.trail_lim.clone();
    let queue = (solver.qhead, solver.theory_head);
    let arena = solver.arena.data.clone();
    let arena_shape = (solver.arena.len(), solver.arena.wasted());
    let watches: Vec<Vec<_>> = solver
        .watches
        .iter()
        .map(|list| list.iter().map(|w| (w.blocker, w.cref)).collect())
        .collect();
    let bins = solver.bins.clone();
    let clause_lists = (
        solver.originals.clone(),
        solver.learnts.clone(),
        solver.explanations.clone(),
    );
    let identities = (solver.is_theory.clone(), solver.frozen.clone());
    let artifacts = (
        solver.assumptions.clone(),
        solver.failed.clone(),
        solver.model.clone(),
    );
    let hints = (solver.theory_phase_hint, solver.theory_decision_hint);
    let requests = format!("{:?}", solver.requests);
    let stats = solver.stats.clone();
    let next_reduce = solver.next_reduce;

    force_rephase(&mut solver, RephasePolicy::LocalSearch, &[vars[3].neg()]);

    assert_eq!(solver.values, values);
    assert_eq!(
        solver
            .levels
            .iter()
            .copied()
            .zip(solver.reasons.iter().copied())
            .collect::<Vec<_>>(),
        var_data
    );
    assert_eq!(solver.trail, trail);
    assert_eq!(solver.trail_lim, trail_lim);
    assert_eq!((solver.qhead, solver.theory_head), queue);
    assert_eq!(solver.arena.data, arena);
    assert_eq!((solver.arena.len(), solver.arena.wasted()), arena_shape);
    assert_eq!(
        solver
            .watches
            .iter()
            .map(|list| list.iter().map(|w| (w.blocker, w.cref)).collect())
            .collect::<Vec<Vec<_>>>(),
        watches
    );
    assert_eq!(solver.bins, bins);
    assert_eq!(
        (
            solver.originals.clone(),
            solver.learnts.clone(),
            solver.explanations.clone()
        ),
        clause_lists
    );
    assert_eq!(
        (solver.is_theory.clone(), solver.frozen.clone()),
        identities
    );
    assert_eq!(
        (
            solver.assumptions.clone(),
            solver.failed.clone(),
            solver.model.clone()
        ),
        artifacts
    );
    assert_eq!(
        (solver.theory_phase_hint, solver.theory_decision_hint),
        hints
    );
    assert_eq!(format!("{:?}", solver.requests), requests);
    assert_eq!(solver.next_reduce, next_reduce);
    assert_eq!(solver.stats.decisions, stats.decisions);
    assert_eq!(solver.stats.propagations, stats.propagations);
    assert_eq!(solver.stats.conflicts, stats.conflicts);
    assert_eq!(solver.stats.learned_clauses, stats.learned_clauses);
    assert_eq!(solver.stats.theory_propagations, stats.theory_propagations);
    assert_eq!(solver.stats.theory_conflicts, stats.theory_conflicts);
    assert_eq!(solver.stats.theory_lemmas, stats.theory_lemmas);
    assert_eq!(solver.stats.explanations, stats.explanations);
    assert_eq!(format!("{:?}", solver.artifacts), ledger);
    assert_eq!(
        (solver.phases.initial.clone(), solver.phases.best.clone()),
        phase_history
    );
    assert_eq!(
        (
            solver.ticks,
            solver.mode_start_ticks,
            solver.mode_ticks,
            solver.mode_unit,
            solver.next_poll_conflicts,
            solver.next_poll_propagations
        ),
        clocks
    );
    solver.validate_artifacts(&snapshot).unwrap();
    assert_eq!(solver.walks, 1);
    assert!(solver.walk_ticks > 0);
}

fn uniquely_true_cnf(variables: u32) -> Cnf {
    (0..variables)
        .flat_map(|index| {
            let variable = Var(index);
            let next = Var((index + 1) % variables);
            [
                vec![variable.pos(), next.pos()],
                vec![variable.pos(), next.neg()],
            ]
        })
        .collect()
}

#[test]
fn local_search_rephase_same_query_matches_classic() {
    let variables = 8;
    let sat_cnf = uniquely_true_cnf(variables);
    let mut classic = solver_with(NoTheory, variables, &sat_cnf);
    let mut local = solver_with(NoTheory, variables, &sat_cnf);
    force_rephase(&mut classic, RephasePolicy::Classic, &[]);
    force_rephase(&mut local, RephasePolicy::LocalSearch, &[]);
    assert_eq!((classic.walks, local.walks), (0, 1));
    let classic_answer = classic.solve(&[], &mut never());
    let local_answer = local.solve(&[], &mut never());
    assert_eq!(local_answer, classic_answer);
    assert_eq!(local_answer, SolveResult::Sat);
    assert_eq!(model_of(&local), model_of(&classic));
    assert_eq!(model_of(&local), (1 << variables) - 1);
    assert!(satisfies(&sat_cnf, model_of(&local)));

    let (variables, unsat_cnf) = pigeonhole(4);
    let mut classic = solver_with(NoTheory, variables, &unsat_cnf);
    let mut local = solver_with(NoTheory, variables, &unsat_cnf);
    force_rephase(&mut classic, RephasePolicy::Classic, &[]);
    force_rephase(&mut local, RephasePolicy::LocalSearch, &[]);
    assert_eq!((classic.walks, local.walks), (0, 1));
    assert_eq!(local.solve(&[], &mut never()), SolveResult::Unsat);
    assert_eq!(classic.solve(&[], &mut never()), SolveResult::Unsat);
    assert!(brute_force(variables, &unsat_cnf, &[], |_| true).is_none());
    assert!(local.model.is_empty() && classic.model.is_empty());
}

fn guarded_pigeonhole(holes: u32) -> (u32, Var, Cnf) {
    let (variables, cnf) = pigeonhole(holes);
    let gate = Var(variables);
    let guarded = cnf
        .into_iter()
        .map(|mut clause| {
            clause.push(gate.neg());
            clause
        })
        .collect();
    (variables + 1, gate, guarded)
}

#[test]
fn local_search_rephase_changed_context_matches_classic() {
    let (variables, gate, mut cnf) = guarded_pigeonhole(4);
    let mut classic = solver_with(NoTheory, variables, &cnf);
    let mut local = solver_with(NoTheory, variables, &cnf);

    for assumptions in [[gate.pos()].as_slice(), [gate.neg()].as_slice()] {
        force_rephase(&mut classic, RephasePolicy::Classic, assumptions);
        force_rephase(&mut local, RephasePolicy::LocalSearch, assumptions);
        let classic_answer = classic.solve(assumptions, &mut never());
        let local_answer = local.solve(assumptions, &mut never());
        assert_eq!(local_answer, classic_answer);
        if local_answer == SolveResult::Sat {
            let local_model = model_of(&local);
            let classic_model = model_of(&classic);
            assert!(satisfies(&cnf, local_model));
            assert!(satisfies(&cnf, classic_model));
            assert!(assumptions.iter().all(|&lit| holds(lit, local_model)));
            assert!(assumptions.iter().all(|&lit| holds(lit, classic_model)));
        } else {
            assert_eq!(local.failed_assumptions(), &[gate.pos()]);
            assert_eq!(classic.failed_assumptions(), &[gate.pos()]);
        }
    }

    let fresh = local.new_var();
    assert_eq!(classic.new_var(), fresh);
    local.set_theory_var(fresh);
    classic.set_theory_var(fresh);
    let added = vec![gate.pos(), fresh.pos()];
    assert!(local.add_clause(&added));
    assert!(classic.add_clause(&added));
    cnf.push(added);
    for assumptions in [[gate.neg()].as_slice(), [gate.pos()].as_slice()] {
        force_rephase(&mut classic, RephasePolicy::Classic, assumptions);
        force_rephase(&mut local, RephasePolicy::LocalSearch, assumptions);
        let classic_answer = classic.solve(assumptions, &mut never());
        let local_answer = local.solve(assumptions, &mut never());
        assert_eq!(local_answer, classic_answer);
        if local_answer == SolveResult::Sat {
            assert!(satisfies(&cnf, model_of(&local)));
            assert_eq!(local.model_value(fresh.pos()), LBool::True);
        } else {
            assert_eq!(local.failed_assumptions(), &[gate.pos()]);
            assert_eq!(classic.failed_assumptions(), &[gate.pos()]);
        }
    }
    assert_eq!(classic.walks, 0);
    assert_eq!(local.walks, 4);
}

#[test]
fn random_cnfs_agree_with_brute_force() {
    let mut rng = Rng(1);
    for round in 0..3000 {
        let vars = 1 + rng.below(12) as u32;
        let clauses = rng.below(u64::from(vars) * 6) as usize;
        let cnf = random_cnf(&mut rng, vars, clauses);
        let mut solver = solver_with(NoTheory, vars, &cnf);
        let result = solver.solve(&[], &mut never());
        let expected = brute_force(vars, &cnf, &[], |_| true);
        match result {
            SolveResult::Sat => assert!(
                satisfies(&cnf, model_of(&solver)),
                "round {round}: bad model"
            ),
            SolveResult::Unsat => assert!(expected.is_none(), "round {round}: wrong UNSAT"),
            SolveResult::Unknown => panic!("round {round}: unknown"),
        }
        assert_eq!(
            result == SolveResult::Sat,
            expected.is_some(),
            "round {round}"
        );
    }
}

#[test]
fn hard_random_cnfs_agree_with_brute_force() {
    let mut rng = Rng(2);
    for round in 0..40 {
        let vars = 16 + rng.below(5) as u32;
        let clauses = (f64::from(vars) * 4.3) as usize;
        let cnf: Cnf = (0..clauses)
            .map(|_| (0..3).map(|_| rng.lit(vars)).collect())
            .collect();
        let mut solver = solver_with(NoTheory, vars, &cnf);
        let result = solver.solve(&[], &mut never());
        let expected = brute_force(vars, &cnf, &[], |_| true);
        assert_eq!(
            result == SolveResult::Sat,
            expected.is_some(),
            "round {round}"
        );
        if result == SolveResult::Sat {
            assert!(
                satisfies(&cnf, model_of(&solver)),
                "round {round}: bad model"
            );
        }
    }
}

#[test]
fn long_clauses_agree_with_brute_force() {
    let mut rng = Rng(7);
    for round in 0..300 {
        let vars = 12 + rng.below(5) as u32;
        let clauses = vars as usize * 16;
        let cnf: Cnf = (0..clauses)
            .map(|_| {
                let len = 3 + rng.below(6) as usize;
                (0..len).map(|_| rng.lit(vars)).collect()
            })
            .collect();
        let mut solver = solver_with(NoTheory, vars, &cnf);
        let result = solver.solve(&[], &mut never());
        let expected = brute_force(vars, &cnf, &[], |_| true);
        assert_eq!(
            result == SolveResult::Sat,
            expected.is_some(),
            "round {round}"
        );
        if result == SolveResult::Sat {
            assert!(
                satisfies(&cnf, model_of(&solver)),
                "round {round}: bad model"
            );
        }
    }
}

#[test]
fn first_non_false_matches_a_linear_scan() {
    let mut rng = Rng(8);
    let values: Vec<LBool> = (0..64)
        .map(|_| match rng.below(4) {
            0 => LBool::True,
            1 => LBool::Undef,
            _ => LBool::False,
        })
        .collect();
    for _ in 0..2000 {
        let size = 3 + rng.below(18) as usize;
        let lits: Vec<Lit> = (0..size).map(|_| rng.lit(32)).collect();
        let expected = (2..size)
            .find(|&k| values[lits[k].index()] != LBool::False)
            .unwrap_or(size);
        // SAFETY: `lits` holds `size` literals of variables below 32, within `values`.
        let found = unsafe { first_non_false(&values, lits.as_ptr(), size) };
        assert_eq!(found, expected, "{lits:?}");
    }
}

#[test]
fn incremental_clauses_and_assumptions_agree_with_brute_force() {
    let mut rng = Rng(3);
    for round in 0..600 {
        let vars = 2 + rng.below(10) as u32;
        let mut solver = solver_with(NoTheory, vars, &Vec::new());
        let mut cnf = Cnf::new();
        for step in 0..6 {
            let count = rng.below(u64::from(vars) + 2) as usize;
            let batch = random_cnf(&mut rng, vars, count);
            for clause in &batch {
                solver.add_clause(clause);
            }
            cnf.extend(batch);
            let assumptions: Vec<Lit> = (0..rng.below(4)).map(|_| rng.lit(vars)).collect();
            let result = solver.solve(&assumptions, &mut never());
            let expected = brute_force(vars, &cnf, &assumptions, |_| true);
            let context = format!("round {round} step {step} assumptions {assumptions:?}");
            match result {
                SolveResult::Sat => {
                    let model = model_of(&solver);
                    assert!(satisfies(&cnf, model), "{context}: bad model");
                    assert!(
                        assumptions.iter().all(|&l| holds(l, model)),
                        "{context}: assumption violated"
                    );
                }
                SolveResult::Unsat => {
                    assert!(expected.is_none(), "{context}: wrong UNSAT");
                    let failed = solver.failed_assumptions().to_vec();
                    assert!(
                        failed.iter().all(|l| assumptions.contains(l)),
                        "{context}: failed {failed:?}"
                    );
                    assert!(
                        brute_force(vars, &cnf, &failed, |_| true).is_none(),
                        "{context}: failed {failed:?} is consistent"
                    );
                }
                SolveResult::Unknown => panic!("{context}: unknown"),
            }
            assert_eq!(result == SolveResult::Sat, expected.is_some(), "{context}");
        }
    }
}

#[test]
fn variables_added_between_solves_agree_with_brute_force() {
    let mut rng = Rng(6);
    for round in 0..300 {
        let mut vars = 1 + rng.below(4) as u32;
        let mut solver = solver_with(NoTheory, vars, &Vec::new());
        let mut cnf = Cnf::new();
        while vars < 14 {
            let count = rng.below(u64::from(vars) * 2 + 1) as usize;
            let batch = random_cnf(&mut rng, vars, count);
            for clause in &batch {
                solver.add_clause(clause);
            }
            cnf.extend(batch);
            let result = solver.solve(&[], &mut never());
            let expected = brute_force(vars, &cnf, &[], |_| true);
            assert_eq!(
                result == SolveResult::Sat,
                expected.is_some(),
                "round {round} vars {vars}"
            );
            if result == SolveResult::Sat {
                assert!(
                    satisfies(&cnf, model_of(&solver)),
                    "round {round} vars {vars}: bad model"
                );
            }
            for _ in 0..1 + rng.below(3) {
                solver.new_var();
                vars += 1;
            }
        }
    }
}

fn pigeonhole(holes: u32) -> (u32, Cnf) {
    let pigeons = holes + 1;
    let var = |p: u32, h: u32| Var(p * holes + h);
    let mut cnf: Cnf = (0..pigeons)
        .map(|p| (0..holes).map(|h| var(p, h).pos()).collect())
        .collect();
    for h in 0..holes {
        for p in 0..pigeons {
            for q in p + 1..pigeons {
                cnf.push(vec![var(p, h).neg(), var(q, h).neg()]);
            }
        }
    }
    (pigeons * holes, cnf)
}

#[test]
fn pigeonhole_is_unsat_and_stop_yields_unknown() {
    let (vars, cnf) = pigeonhole(6);
    let mut solver = solver_with(NoTheory, vars, &cnf);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unsat);

    let (vars, cnf) = pigeonhole(8);
    let mut solver = solver_with(NoTheory, vars, &cnf);
    let mut polls = 0;
    let result = solver.solve(&[], &mut || {
        polls += 1;
        true
    });
    assert_eq!(result, SolveResult::Unknown);
    assert_eq!(polls, 1);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unsat);
    assert!(solver.stats().conflicts > 1_000);
}

#[test]
fn root_level_contradiction_and_unknown_literals() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    assert!(solver.add_clause(&[a.pos(), b.pos()]));
    assert!(solver.add_clause(&[a.neg()]));
    assert!(solver.add_clause(&[b.pos(), b.neg()]));
    assert_eq!(solver.solve(&[b.neg()], &mut never()), SolveResult::Unsat);
    assert_eq!(solver.failed_assumptions(), &[b.neg()]);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.model_value(b.pos()), LBool::True);
    assert!(!solver.add_clause(&[b.neg()]));
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unsat);
    assert!(solver.failed_assumptions().is_empty());
    assert!(!solver.add_clause(&[a.pos(), b.pos()]));
}

/// Parity constraints propagated and explained eagerly, plus at-most-one groups enforced only
/// by lemmas or conflicts at final check. Checks the level discipline of every callback.
#[derive(Default)]
struct MockTheory {
    xors: Vec<(Vec<Var>, bool)>,
    amos: Vec<Vec<Var>>,
    amo_by_conflict: bool,
    /// Asserted literals by level, mirroring the core's decision levels.
    levels: Vec<Vec<Lit>>,
    value: HashMap<Var, bool>,
    explanations: HashMap<Lit, Vec<Lit>>,
    pushes: u64,
    pops: u64,
    explained: u64,
    lemmas: u64,
    conflicts: u64,
}

impl MockTheory {
    fn level(&self) -> u32 {
        self.levels.len() as u32 - 1
    }

    fn lit_of(&self, v: Var) -> Option<Lit> {
        self.value.get(&v).map(|&b| v.lit(!b))
    }

    fn check_view(&self, ctx: &TheoryCtx<'_>) {
        assert_eq!(ctx.level(), self.level(), "theory level out of sync");
        for (&v, &b) in &self.value {
            assert_eq!(
                ctx.value(v.lit(!b)),
                LBool::True,
                "theory believes {:?}",
                v.lit(!b)
            );
        }
    }

    fn propagate_xors(&mut self, ctx: &mut TheoryCtx<'_>) {
        for (vars, parity) in &self.xors {
            let unknown: Vec<Var> = vars
                .iter()
                .copied()
                .filter(|v| !self.value.contains_key(v))
                .collect();
            let sum = vars
                .iter()
                .filter(|v| self.value.get(v) == Some(&true))
                .count()
                % 2
                == 1;
            let antecedents: Vec<Lit> = vars.iter().filter_map(|&v| self.lit_of(v)).collect();
            match unknown.as_slice() {
                [] if sum != *parity => {
                    self.conflicts += 1;
                    ctx.conflict(&antecedents);
                    return;
                }
                [v] => {
                    let lit = v.lit(sum == *parity);
                    self.explanations.insert(lit, antecedents);
                    ctx.propagate(lit);
                }
                _ => {}
            }
        }
    }
}

impl Theory for MockTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {
        self.pushes += 1;
        self.levels.push(Vec::new());
    }

    fn pop_levels(&mut self, levels: u32) {
        assert!(
            levels >= 1 && levels <= self.level(),
            "pop {levels} from level {}",
            self.level()
        );
        self.pops += u64::from(levels);
        for _ in 0..levels {
            for lit in self.levels.pop().unwrap() {
                self.value.remove(&lit.var());
            }
        }
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        assert!(!lits.is_empty());
        for &lit in lits {
            assert_eq!(ctx.value(lit), LBool::True);
            assert!(
                self.value.insert(lit.var(), !lit.is_negated()).is_none(),
                "{lit:?} asserted twice"
            );
            self.levels.last_mut().unwrap().push(lit);
        }
        self.check_view(ctx);
        self.propagate_xors(ctx);
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        self.check_view(ctx);
        for (vars, parity) in &self.xors {
            let sum = vars.iter().filter(|v| self.value[v]).count() % 2 == 1;
            assert_eq!(
                sum, *parity,
                "final check with a violated parity constraint"
            );
        }
        for group in &self.amos {
            let on: Vec<Var> = group.iter().copied().filter(|v| self.value[v]).collect();
            if let [a, b, ..] = on.as_slice() {
                if self.amo_by_conflict {
                    self.conflicts += 1;
                    ctx.conflict(&[a.pos(), b.pos()]);
                } else {
                    self.lemmas += 1;
                    ctx.add_lemma(&[a.neg(), b.neg()]);
                }
                return FinalCheck::Progress;
            }
        }
        FinalCheck::Done
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        self.explained += 1;
        out.extend_from_slice(&self.explanations[&lit]);
    }
}

fn theory_constraints_hold(theory: &MockTheory, assignment: u32) -> bool {
    let holds_var = |v: &Var| assignment >> v.0 & 1 == 1;
    theory
        .xors
        .iter()
        .all(|(vars, parity)| (vars.iter().filter(|v| holds_var(v)).count() % 2 == 1) == *parity)
        && theory
            .amos
            .iter()
            .all(|group| group.iter().filter(|v| holds_var(v)).count() <= 1)
}

fn random_theory(rng: &mut Rng, vars: u32, by_conflict: bool) -> MockTheory {
    let mut theory = MockTheory {
        amo_by_conflict: by_conflict,
        levels: vec![Vec::new()],
        ..MockTheory::default()
    };
    for _ in 0..2 + rng.below(5) {
        let size = 2 + rng.below(4) as u32;
        let group: Vec<Var> = (0..size)
            .map(|_| Var(rng.below(u64::from(vars)) as u32))
            .collect();
        let mut group_vars = group.clone();
        group_vars.sort();
        group_vars.dedup();
        theory.xors.push((group_vars, rng.below(2) == 1));
    }
    for _ in 0..1 + rng.below(3) {
        let mut group: Vec<Var> = (0..2 + rng.below(3))
            .map(|_| Var(rng.below(u64::from(vars)) as u32))
            .collect();
        group.sort();
        group.dedup();
        theory.amos.push(group);
    }
    theory
}

#[test]
fn mock_theory_agrees_with_brute_force() {
    let mut rng = Rng(4);
    let (mut explained, mut lemmas, mut conflicts, mut propagations) = (0, 0, 0, 0);
    for round in 0..1500 {
        let vars = 3 + rng.below(9) as u32;
        let by_conflict = round % 2 == 1;
        let theory = random_theory(&mut rng, vars, by_conflict);
        let count = rng.below(u64::from(vars) * 3) as usize;
        let cnf = random_cnf(&mut rng, vars, count);
        let mut solver = solver_with(theory, vars, &cnf);
        for v in 0..vars {
            solver.set_theory_var(Var(v));
        }
        for step in 0..3 {
            let assumptions: Vec<Lit> = (0..rng.below(3)).map(|_| rng.lit(vars)).collect();
            let result = solver.solve(&assumptions, &mut never());
            let context = format!("round {round} step {step}");
            let expected = brute_force(vars, &cnf, &assumptions, |a| {
                theory_constraints_hold(solver.theory(), a)
            });
            match result {
                SolveResult::Sat => {
                    let model = model_of(&solver);
                    assert!(satisfies(&cnf, model), "{context}: bad model");
                    assert!(
                        theory_constraints_hold(solver.theory(), model),
                        "{context}: theory violated"
                    );
                    assert!(
                        assumptions.iter().all(|&l| holds(l, model)),
                        "{context}: assumption violated"
                    );
                    assert_eq!(
                        solver.theory().level(),
                        solver.decision_level(),
                        "{context}"
                    );
                }
                SolveResult::Unsat => {
                    assert!(expected.is_none(), "{context}: wrong UNSAT");
                    let failed = solver.failed_assumptions().to_vec();
                    assert!(failed.iter().all(|l| assumptions.contains(l)), "{context}");
                    let theory = solver.theory();
                    let consistent =
                        brute_force(vars, &cnf, &failed, |a| theory_constraints_hold(theory, a));
                    assert!(
                        consistent.is_none(),
                        "{context}: failed {failed:?} is consistent"
                    );
                }
                SolveResult::Unknown => panic!("{context}: unknown"),
            }
            assert_eq!(result == SolveResult::Sat, expected.is_some(), "{context}");
            let theory = solver.theory();
            assert_eq!(
                theory.pushes - theory.pops,
                u64::from(theory.level()),
                "{context}"
            );
        }
        let theory = solver.theory();
        explained += theory.explained;
        lemmas += theory.lemmas;
        conflicts += theory.conflicts;
        propagations += solver.stats().theory_propagations;
    }
    let counts = (explained, lemmas, conflicts, propagations);
    assert!(
        explained > 500 && lemmas > 80 && conflicts > 300 && propagations > 2_000,
        "{counts:?}"
    );
}

#[test]
fn walked_theory_atoms_still_require_theory_acceptance() {
    let variables = 3;
    let vars = [Var(0), Var(1), Var(2)];
    let cnf = vec![
        vec![vars[0].pos(), vars[1].pos()],
        vec![vars[1].pos(), vars[2].pos()],
        vec![vars[0].pos(), vars[2].pos()],
    ];
    let theory = || MockTheory {
        amos: vec![vars.to_vec()],
        levels: vec![Vec::new()],
        ..MockTheory::default()
    };
    let mut classic = solver_with(theory(), variables, &cnf);
    let mut local = solver_with(theory(), variables, &cnf);
    for variable in vars {
        classic.set_theory_var(variable);
        local.set_theory_var(variable);
    }
    force_rephase(&mut classic, RephasePolicy::Classic, &[]);
    force_rephase(&mut local, RephasePolicy::LocalSearch, &[]);
    assert_eq!(local.walks, 1);
    assert_eq!(local.solve(&[], &mut never()), SolveResult::Unsat);
    assert_eq!(classic.solve(&[], &mut never()), SolveResult::Unsat);
    assert!(brute_force(variables, &cnf, &[], |assignment| {
        theory_constraints_hold(local.theory(), assignment)
    })
    .is_none());
    assert!(local.theory().lemmas > 0 || local.theory().conflicts > 0);
    assert!(local.model.is_empty() && classic.model.is_empty());
}

#[test]
fn theory_phase_hint_overrides_walk_target() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    solver.add_clause(&[a.pos(), b.pos()]);
    solver.add_clause(&[a.pos(), b.neg()]);
    force_rephase(&mut solver, RephasePolicy::LocalSearch, &[]);
    assert_eq!(solver.phases.target[a.index()], 1);
    solver.theory_phase_hint = Some(a.neg());
    solver.scores.bump(a.0);
    assert_eq!(solver.theory_phase_hint, Some(a.neg()));
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert_eq!(solver.trail.last(), Some(&a.neg()));
    assert_eq!(solver.reasons[a.index()], super::Reason::DECISION);
    assert_eq!(solver.theory_phase_hint, None);
    assert_eq!(solver.phases.target[a.index()], 1);
}

struct ModelPhase {
    phase: bool,
    queried: Cell<Option<Var>>,
}

impl Theory for ModelPhase {
    type IncompleteReason = Infallible;

    fn preferred_phase(&self, variable: Var) -> Option<bool> {
        self.queried.set(Some(variable));
        Some(self.phase)
    }

    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _levels: u32) {}
    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx<'_>) {}
    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Infallible> {
        FinalCheck::Done
    }
    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!("phase preferences produce no implications")
    }
}

#[test]
fn selected_model_phase_yields_to_explicit_hints_and_forced_phases() {
    for (phase, forced, hint, expected) in [
        (true, None, None, true),
        (false, None, None, false),
        (false, Some(true), None, true),
        (false, Some(true), Some(false), false),
    ] {
        let mut solver = Solver::new(ModelPhase {
            phase,
            queried: Cell::new(None),
        });
        let selected = solver.new_var();
        solver.phases.saved[selected.index()] = !phase;
        solver.phases.target[selected.index()] = if phase { -1 } else { 1 };
        solver.stable = false;
        if let Some(phase) = forced {
            solver.force_phase(selected, phase);
        }
        solver.theory_phase_hint = hint.map(|phase| selected.lit(!phase));
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail, [selected.lit(!expected)]);
        assert_eq!(solver.reasons[selected.index()], Reason::DECISION);
        assert_eq!(
            solver.theory().queried.get(),
            if forced.is_none() && hint.is_none() {
                Some(selected)
            } else {
                None
            }
        );
    }
}

#[test]
fn assumptions_precede_queries_for_the_selected_model_phase() {
    let mut solver = Solver::new(ModelPhase {
        phase: true,
        queried: Cell::new(None),
    });
    solver.stable = false;
    let assumption = solver.new_var();
    let selected = solver.new_var();
    solver.assumptions = vec![assumption.neg()];
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert_eq!(solver.trail, [assumption.neg()]);
    assert_eq!(solver.theory().queried.get(), None);
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert_eq!(solver.trail, [assumption.neg(), selected.pos()]);
    assert_eq!(solver.theory().queried.get(), Some(selected));
}

#[test]
fn stable_targets_precede_the_selected_model_phase() {
    for (target, saved, expected) in [(1, false, true), (-1, true, false)] {
        let mut solver = Solver::new(ModelPhase {
            phase: !expected,
            queried: Cell::new(None),
        });
        let selected = solver.new_var();
        solver.stable = true;
        solver.phases.target[selected.index()] = target;
        solver.phases.saved[selected.index()] = saved;
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail, [selected.lit(!expected)]);
        assert_eq!(solver.theory().queried.get(), None);
    }
}

#[test]
fn an_enabled_model_phase_precedes_the_initial_saved_phase() {
    for phase in [false, true] {
        let mut solver = Solver::new(ModelPhase {
            phase,
            queried: Cell::new(None),
        });
        let selected = solver.new_var();
        solver.phases.saved[selected.index()] = !phase;
        assert!(solver.stable);
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert_eq!(solver.trail, [selected.lit(!phase)]);
        assert_eq!(solver.theory().queried.get(), Some(selected));
    }
}

#[test]
fn forced_phase_overrides_saved_and_target_phases_but_not_a_theory_hint() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    solver.force_phase(a, true);
    solver.force_phase(b, false);
    for stable in [false, true] {
        solver.backtrack(0);
        solver.stable = stable;
        solver.phases.saved = vec![false, true];
        solver.phases.target = vec![-1, 1];
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert!(matches!(solver.decide(), Decision::Assigned));
        let mut decided = solver.trail.clone();
        decided.sort_by_key(|lit| lit.var().index());
        assert_eq!(decided, [a.pos(), b.neg()], "stable {stable}");
    }
    solver.backtrack(0);
    solver.theory_phase_hint = Some(a.neg());
    assert!(matches!(solver.decide(), Decision::Assigned));
    assert!(matches!(solver.decide(), Decision::Assigned));
    let mut decided = solver.trail.clone();
    decided.sort_by_key(|lit| lit.var().index());
    assert_eq!(decided, [a.neg(), b.neg()]);
}

#[test]
fn a_new_variable_has_no_forced_phase_and_decides_by_its_saved_phase() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    assert_eq!(solver.phases.forced, [0, 0]);
    for stable in [false, true] {
        solver.backtrack(0);
        solver.stable = stable;
        solver.phases.saved = vec![false, true];
        solver.phases.target = vec![0, 0];
        assert!(matches!(solver.decide(), Decision::Assigned));
        assert!(matches!(solver.decide(), Decision::Assigned));
        let mut decided = solver.trail.clone();
        decided.sort_by_key(|lit| lit.var().index());
        assert_eq!(decided, [a.neg(), b.pos()], "stable {stable}");
    }
}

/// Theory lemmas arriving at final check, when the assignment is complete, must be handled
/// whether they are unit or false several levels below the current one.
#[test]
fn final_check_lemmas_on_lower_levels_backjump() {
    let mut rng = Rng(5);
    for round in 0..400 {
        let vars = 8 + rng.below(8) as u32;
        let mut theory = MockTheory {
            levels: vec![Vec::new()],
            ..MockTheory::default()
        };
        for _ in 0..3 + rng.below(4) {
            let mut group: Vec<Var> = (0..3)
                .map(|_| Var(rng.below(u64::from(vars)) as u32))
                .collect();
            group.sort();
            group.dedup();
            theory.amos.push(group);
        }
        let cnf: Cnf = (0..vars / 2)
            .map(|_| (0..3).map(|_| rng.lit(vars).var().pos()).collect())
            .collect();
        let mut solver = solver_with(theory, vars, &cnf);
        for v in 0..vars {
            solver.set_theory_var(Var(v));
        }
        let result = solver.solve(&[], &mut never());
        let expected = brute_force(vars, &cnf, &[], |a| {
            theory_constraints_hold(solver.theory(), a)
        });
        assert_eq!(
            result == SolveResult::Sat,
            expected.is_some(),
            "round {round}"
        );
        if result == SolveResult::Sat {
            assert!(
                theory_constraints_hold(solver.theory(), model_of(&solver)),
                "round {round}"
            );
        }
    }
}

/// A variable marked for the theory after it was fixed at level 0 is still delivered, once.
#[test]
fn theory_var_marked_after_root_assignment_is_delivered() {
    let mut solver = Solver::new(MockTheory {
        levels: vec![Vec::new()],
        ..MockTheory::default()
    });
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    solver.set_theory_var(c);
    solver.add_clause(&[a.pos()]);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    solver.theory_mut().xors.push((vec![a, b], true));
    solver.set_theory_var(a);
    solver.set_theory_var(b);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.model_value(b.pos()), LBool::False);
    assert_eq!(solver.solve(&[b.pos()], &mut never()), SolveResult::Unsat);
    assert_eq!(solver.failed_assumptions(), &[b.pos()]);
}

#[derive(Default)]
struct InsertingTheory {
    atom: Option<Var>,
    guard: Option<ClauseGuard>,
    contradictory: bool,
    root: bool,
}

impl Theory for InsertingTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if self.atom.is_some() {
            return;
        }
        let a = lits[0];
        let guard = if self.root {
            ctx.global_guard().unwrap()
        } else {
            ctx.assumption_guard(a).unwrap()
        };
        let atom = ctx.new_atom(Some(guard)).unwrap();
        ctx.add_guarded_clause(Some(guard), &[atom.pos()]).unwrap();
        if self.contradictory {
            ctx.add_guarded_clause(Some(guard), &[atom.neg()]).unwrap();
        }
        self.atom = Some(atom);
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        assert_eq!(
            ctx.add_guarded_clause(None, &[]),
            Err(CallbackError::MissingGuard)
        );
        assert_eq!(ctx.new_atom(None), Err(CallbackError::MissingGuard));
        if let Some(previous) = self.guard {
            assert_eq!(
                ctx.add_guarded_clause(Some(previous), &[]),
                Err(CallbackError::StaleGuard)
            );
        }
        self.guard = Some(ctx.global_guard().unwrap());
        FinalCheck::Done
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!()
    }
}

#[test]
fn root_callback_inserts_frozen_atom_and_clause() {
    let mut solver = Solver::new(InsertingTheory {
        root: true,
        ..InsertingTheory::default()
    });
    let a = solver.new_var();
    solver.set_theory_var(a);
    solver.add_clause(&[a.pos()]);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    let atom = solver.theory().atom.unwrap();
    assert_eq!(solver.num_vars(), 2);
    assert_eq!(solver.model_value(atom.pos()), LBool::True);
    assert!(solver.is_frozen(a) && solver.is_frozen(atom));
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.num_vars(), 2);
}

#[test]
fn guarded_nonroot_insertion_backjumps_without_poisoning_other_solves() {
    let mut solver = Solver::new(InsertingTheory {
        contradictory: true,
        ..InsertingTheory::default()
    });
    let a = solver.new_var();
    solver.set_theory_var(a);
    assert_eq!(solver.solve(&[a.pos()], &mut never()), SolveResult::Unsat);
    let atom = solver.theory().atom.unwrap();
    assert!(solver.is_frozen(atom));
    assert!(solver.stats().conflicts > 0);
    assert_eq!(solver.failed_assumptions(), &[a.pos()]);
    assert_eq!(solver.solve(&[a.neg()], &mut never()), SolveResult::Sat);
    assert_eq!(solver.model_value(a.neg()), LBool::True);
}

#[derive(Default)]
struct LongInsertionTheory {
    atom: Option<Var>,
    b: Option<Var>,
    c: Option<Var>,
}

impl Theory for LongInsertionTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if self.atom.is_some() {
            return;
        }
        let guard = ctx.assumption_guard(lits[0]).unwrap();
        let atom = ctx.new_atom(Some(guard)).unwrap();
        ctx.add_guarded_clause(
            Some(guard),
            &[atom.pos(), self.b.unwrap().pos(), self.c.unwrap().pos()],
        )
        .unwrap();
        self.atom = Some(atom);
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!()
    }
}

#[test]
fn guarded_long_clause_watches_new_atom_across_assumptions() {
    let mut solver = Solver::new(LongInsertionTheory::default());
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    solver.theory_mut().b = Some(b);
    solver.theory_mut().c = Some(c);
    solver.set_theory_var(a);
    let guarded = [a.pos(), b.neg(), c.neg()];
    assert_eq!(solver.solve(&guarded, &mut never()), SolveResult::Sat);
    let atom = solver.theory().atom.unwrap();
    assert_eq!(solver.model_value(atom.pos()), LBool::True);
    assert_eq!(solver.originals.len(), 1);
    assert_eq!(
        solver.solve(&[a.pos(), b.neg(), c.neg(), atom.neg()], &mut never()),
        SolveResult::Unsat
    );
    assert_eq!(
        solver.solve(&[a.neg(), b.neg(), c.neg(), atom.neg()], &mut never()),
        SolveResult::Sat
    );
}

#[test]
fn guarded_requests_reject_stale_unguarded_and_unknown_variables() {
    let mut requests = crate::engine::theory::TheoryRequests::default();
    let values = [LBool::True, LBool::False];
    let mut ctx = TheoryCtx::for_search(&values, 0, &mut requests, &[], super::MAX_VARS);
    let guard = ctx.global_guard().unwrap();
    assert_eq!(ctx.new_atom(None), Err(CallbackError::MissingGuard));
    assert_eq!(
        ctx.add_guarded_clause(None, &[Var(0).pos()]),
        Err(CallbackError::MissingGuard)
    );
    assert_eq!(
        ctx.add_guarded_clause(Some(guard), &[Var(1).pos()]),
        Err(CallbackError::UnknownVariable)
    );
    assert_eq!(
        ctx.assumption_guard(Var(0).pos()),
        Err(CallbackError::InactiveAssumption)
    );
    assert_eq!(requests.fresh_atoms(), 0);
    assert!(requests.lemmas().next().is_none());
    let mut next = TheoryCtx::for_search(&values, 0, &mut requests, &[], super::MAX_VARS);
    assert_eq!(
        next.add_guarded_clause(Some(guard), &[]),
        Err(CallbackError::StaleGuard)
    );
    assert_eq!(next.new_atom(Some(guard)), Err(CallbackError::StaleGuard));
}

#[derive(Default)]
struct FixpointProbe {
    target: Option<Var>,
    fired: bool,
}

impl Theory for FixpointProbe {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if self.fired {
            return;
        }
        self.fired = true;
        for &lit in lits {
            if !lit.is_negated() {
                let target = self.target.expect("probe target set");
                assert_eq!(
                    ctx.value(target.pos()),
                    LBool::True,
                    "propagation has not settled"
                );
            }
        }
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!()
    }
}

#[test]
fn theory_callback_runs_after_propagation_reaches_a_fixpoint() {
    let mut solver = Solver::new(FixpointProbe::default());
    let a = solver.new_var();
    solver.set_theory_var(a);
    let c = solver.new_var();
    let d = solver.new_var();
    let e = solver.new_var();
    let b = solver.new_var();
    solver.theory_mut().target = Some(b);
    assert!(solver.add_clause(&[a.neg(), c.pos()]));
    assert!(solver.add_clause(&[c.neg(), d.pos()]));
    assert!(solver.add_clause(&[d.neg(), e.pos()]));
    assert!(solver.add_clause(&[e.neg(), b.pos()]));
    assert_eq!(solver.solve(&[a.pos()], &mut never()), SolveResult::Sat);
    assert_eq!(solver.model_value(b.pos()), LBool::True);
}

#[test]
fn hints_and_model_rejection_validate_callback_state() {
    let mut requests = crate::engine::theory::TheoryRequests::default();
    let values = [LBool::Undef, LBool::Undef];
    let mut ctx = TheoryCtx::for_search(&values, 0, &mut requests, &[], super::MAX_VARS);
    let guard = ctx.global_guard().unwrap();
    assert_eq!(ctx.phase_hint(Var(0).pos()), Ok(()));
    assert_eq!(ctx.phase_hint(Var(0).neg()), Err(CallbackError::HintLimit));
    assert_eq!(ctx.decision_hint(Var(0).neg()), Ok(()));
    assert_eq!(
        ctx.decision_hint(Var(0).pos()),
        Err(CallbackError::HintLimit)
    );
    assert_eq!(
        ctx.phase_hint(Var(1).pos()),
        Err(CallbackError::UnknownVariable)
    );
    assert_eq!(
        ctx.reject_model(Some(guard), &[Var(0).pos()]),
        Err(CallbackError::NoCandidate)
    );

    requests.clear();
    let values = [LBool::True, LBool::False];
    let mut ctx = TheoryCtx::for_final_check(&values, 0, &mut requests, &[], super::MAX_VARS);
    let guard = ctx.global_guard().unwrap();
    assert_eq!(
        ctx.phase_hint(Var(0).neg()),
        Err(CallbackError::AssignedVariable)
    );
    assert_eq!(
        ctx.reject_model(Some(guard), &[Var(0).pos()]),
        Err(CallbackError::NonBlockingClause)
    );
    assert_eq!(ctx.reject_model(Some(guard), &[Var(0).neg()]), Ok(()));
}

struct HintRejectTheory {
    assumption: Var,
    prefix: Var,
    decision: Var,
    implied: Var,
    phased: Var,
    atom: Option<Var>,
    levels: Vec<Vec<Lit>>,
    values: HashMap<Var, bool>,
    installed: bool,
    hinted_decision_seen: bool,
    hinted_phase_seen: bool,
    final_checks: u32,
    explanations: u32,
    rejected: Option<[bool; 4]>,
    accepted: Option<[bool; 4]>,
}

impl HintRejectTheory {
    fn new(assumption: Var, prefix: Var, decision: Var, implied: Var, phased: Var) -> Self {
        Self {
            assumption,
            prefix,
            decision,
            implied,
            phased,
            atom: None,
            levels: vec![Vec::new()],
            values: HashMap::new(),
            installed: false,
            hinted_decision_seen: false,
            hinted_phase_seen: false,
            final_checks: 0,
            explanations: 0,
            rejected: None,
            accepted: None,
        }
    }

    fn candidate(&self, ctx: &TheoryCtx<'_>) -> [bool; 4] {
        [
            ctx.value(self.decision.pos()) == LBool::True,
            ctx.value(self.implied.pos()) == LBool::True,
            ctx.value(self.phased.pos()) == LBool::True,
            ctx.value(self.atom.expect("installed atom").pos()) == LBool::True,
        ]
    }
}

impl Theory for HintRejectTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {
        self.levels.push(Vec::new());
    }

    fn pop_levels(&mut self, levels: u32) {
        for _ in 0..levels {
            for lit in self.levels.pop().expect("theory level") {
                self.values.remove(&lit.var());
            }
        }
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        for &lit in lits {
            self.values.insert(lit.var(), !lit.is_negated());
            self.levels.last_mut().expect("root level").push(lit);
        }
        if !self.installed && ctx.value(self.assumption.pos()) == LBool::True {
            let guard = ctx.assumption_guard(self.assumption.pos()).unwrap();
            let atom = ctx.new_atom(Some(guard)).unwrap();
            ctx.add_guarded_clause(Some(guard), &[atom.pos()]).unwrap();
            ctx.decision_hint(self.decision.pos()).unwrap();
            ctx.phase_hint(self.phased.pos()).unwrap();
            self.atom = Some(atom);
            self.installed = true;
        }
        if lits.contains(&self.decision.pos()) && !self.hinted_decision_seen {
            assert_eq!(ctx.value(self.prefix.pos()), LBool::True);
            assert_eq!(ctx.value(self.implied.pos()), LBool::Undef);
            assert_eq!(ctx.value(self.phased.pos()), LBool::Undef);
            self.hinted_decision_seen = true;
        }
        if ctx.value(self.decision.pos()) == LBool::True
            && ctx.value(self.implied.pos()) == LBool::Undef
        {
            ctx.propagate(self.implied.pos());
        }
        if lits.contains(&self.phased.pos()) {
            self.hinted_phase_seen = true;
        }
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        self.final_checks += 1;
        if ctx.value(self.assumption.pos()) == LBool::True && self.rejected.is_none() {
            let guard = ctx.assumption_guard(self.assumption.pos()).unwrap();
            self.rejected = Some(self.candidate(ctx));
            ctx.reject_model(Some(guard), &[self.decision.neg(), self.implied.neg()])
                .unwrap();
            FinalCheck::Progress
        } else if ctx.value(self.assumption.pos()) == LBool::True {
            self.accepted = Some(self.candidate(ctx));
            FinalCheck::Done
        } else {
            FinalCheck::Done
        }
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        assert_eq!(lit, self.implied.pos());
        self.explanations += 1;
        out.push(self.decision.pos());
    }
}

fn hint_reject_solver() -> (Solver<HintRejectTheory>, [Var; 5]) {
    let vars = [Var(0), Var(1), Var(2), Var(3), Var(4)];
    let theory = HintRejectTheory::new(vars[0], vars[1], vars[2], vars[3], vars[4]);
    let mut solver = Solver::new(theory);
    for expected in vars {
        assert_eq!(solver.new_var(), expected);
        solver.set_theory_var(expected);
    }
    (solver, vars)
}

#[test]
fn guarded_rejection_honors_hints_then_publishes_a_later_model() {
    let (mut solver, [assumption, prefix, decision, implied, phased]) = hint_reject_solver();

    let mut polls = 0;
    assert_eq!(
        solver.solve(&[assumption.pos(), prefix.pos()], &mut || {
            polls += 1;
            false
        }),
        SolveResult::Sat
    );
    let rejected = solver.theory().rejected.expect("rejected candidate");
    let accepted = solver.theory().accepted.expect("accepted candidate");
    assert_ne!(accepted, rejected);
    assert!(!accepted[0]);
    assert!(accepted[2]);
    assert!(solver.theory().hinted_decision_seen);
    assert!(solver.theory().hinted_phase_seen);
    assert_eq!(solver.theory().final_checks, 2);
    assert!(solver.theory().explanations > 0);
    assert!(solver.stats().conflicts > 0);
    assert!(solver.stats().learned_clauses > 0);
    assert_eq!(polls, 2);
    let atom = solver.theory().atom.expect("fresh atom");
    assert!(solver.is_frozen(atom));
    assert_eq!(solver.model_value(decision.neg()), LBool::True);
    assert_eq!(solver.model_value(phased.pos()), LBool::True);

    assert_eq!(
        solver.solve(
            &[assumption.neg(), decision.pos(), implied.pos()],
            &mut never()
        ),
        SolveResult::Sat
    );
}

#[test]
fn stop_after_model_rejection_publishes_no_candidate() {
    let (mut solver, [assumption, prefix, decision, implied, phased]) = hint_reject_solver();
    let mut polls = 0;
    assert_eq!(
        solver.solve(&[assumption.pos(), prefix.pos()], &mut || {
            polls += 1;
            true
        }),
        SolveResult::Unknown
    );
    assert_eq!(polls, 1);
    assert_eq!(solver.theory().final_checks, 1);
    assert!(solver.theory().rejected.is_some());
    for var in [assumption, prefix, decision, implied, phased] {
        assert_eq!(solver.model_value(var.pos()), LBool::Undef);
    }
    let atom = solver.theory().atom.expect("fresh atom");
    assert_eq!(solver.model_value(atom.pos()), LBool::Undef);

    assert_eq!(
        solver.solve(&[assumption.pos(), prefix.pos()], &mut never()),
        SolveResult::Sat
    );
    assert_eq!(solver.theory().final_checks, 2);
    assert_eq!(solver.model_value(decision.neg()), LBool::True);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MockIncomplete {
    Bound,
}

struct FinalOutcomeTheory {
    outcomes: Vec<FinalCheck<MockIncomplete>>,
    checks: usize,
    stop_on_first: Option<Rc<Cell<bool>>>,
    reject_on_first: Option<Var>,
    rejected: Option<Lit>,
}

impl FinalOutcomeTheory {
    fn new(outcomes: Vec<FinalCheck<MockIncomplete>>) -> Self {
        Self {
            outcomes,
            checks: 0,
            stop_on_first: None,
            reject_on_first: None,
            rejected: None,
        }
    }
}

impl Theory for FinalOutcomeTheory {
    type IncompleteReason = MockIncomplete;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx<'_>) {}

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        let check = self.checks;
        self.checks += 1;
        if check == 0 {
            if let Some(stopped) = &self.stop_on_first {
                stopped.set(true);
            }
            if let Some(var) = self.reject_on_first {
                let candidate = if ctx.value(var.pos()) == LBool::True {
                    var.pos()
                } else {
                    var.neg()
                };
                let guard = ctx.global_guard().unwrap();
                ctx.reject_model(Some(guard), &[!candidate]).unwrap();
                self.rejected = Some(candidate);
            }
        }
        self.outcomes
            .get(check)
            .copied()
            .unwrap_or(FinalCheck::Done)
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!()
    }
}

#[test]
fn incomplete_final_check_is_reasoned_unknown_without_model_or_core_and_recovers() {
    let theory = FinalOutcomeTheory::new(vec![
        FinalCheck::Incomplete(MockIncomplete::Bound),
        FinalCheck::Done,
    ]);
    let mut solver = Solver::new(theory);
    let var = solver.new_var();

    assert_eq!(
        solver.solve(&[var.pos()], &mut never()),
        SolveResult::Unknown
    );
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(MockIncomplete::Bound))
    );
    assert_eq!(solver.model_value(var.pos()), LBool::Undef);
    assert!(solver.failed_assumptions().is_empty());

    assert_eq!(solver.solve(&[var.pos()], &mut never()), SolveResult::Sat);
    assert_eq!(solver.unknown_reason(), None);
    assert_eq!(solver.model_value(var.pos()), LBool::True);
}

#[test]
fn walk_preserves_reasoned_incomplete_final_check() {
    let cnf = uniquely_true_cnf(4);
    let theory = || FinalOutcomeTheory::new(vec![FinalCheck::Incomplete(MockIncomplete::Bound)]);
    let mut classic = solver_with(theory(), 4, &cnf);
    let mut local = solver_with(theory(), 4, &cnf);
    force_rephase(&mut classic, RephasePolicy::Classic, &[]);
    force_rephase(&mut local, RephasePolicy::LocalSearch, &[]);
    assert_eq!(local.solve(&[], &mut never()), SolveResult::Unknown);
    assert_eq!(classic.solve(&[], &mut never()), SolveResult::Unknown);
    assert_eq!(
        local.unknown_reason(),
        Some(SolveUnknown::Incomplete(MockIncomplete::Bound))
    );
    assert_eq!(local.unknown_reason(), classic.unknown_reason());
    assert!(local.model.is_empty() && classic.model.is_empty());
    assert!(local.failed_assumptions().is_empty());
    assert!(classic.failed_assumptions().is_empty());
}

#[test]
fn stop_during_final_check_wins_without_candidate_and_recovers() {
    let stopped = Rc::new(Cell::new(false));
    let mut theory = FinalOutcomeTheory::new(vec![
        FinalCheck::Incomplete(MockIncomplete::Bound),
        FinalCheck::Done,
    ]);
    theory.stop_on_first = Some(Rc::clone(&stopped));
    let mut solver = Solver::new(theory);
    let var = solver.new_var();

    assert_eq!(
        solver.solve(&[var.pos()], &mut || stopped.get()),
        SolveResult::Unknown
    );
    assert_eq!(solver.unknown_reason(), Some(SolveUnknown::Stopped));
    assert_eq!(solver.model_value(var.pos()), LBool::Undef);
    assert!(solver.failed_assumptions().is_empty());

    stopped.set(false);
    assert_eq!(solver.solve(&[var.pos()], &mut never()), SolveResult::Sat);
    assert_eq!(solver.unknown_reason(), None);
    assert_eq!(solver.model_value(var.pos()), LBool::True);
}

#[test]
fn no_request_progress_fails_closed_without_spinning() {
    let theory = FinalOutcomeTheory::new(vec![FinalCheck::Progress, FinalCheck::Done]);
    let mut solver = Solver::new(theory);
    let var = solver.new_var();

    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unknown);
    assert_eq!(solver.unknown_reason(), Some(SolveUnknown::NoProgress));
    assert_eq!(solver.theory().checks, 1);
    assert_eq!(solver.model_value(var.pos()), LBool::Undef);

    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.theory().checks, 2);
    assert_eq!(solver.unknown_reason(), None);
}

#[test]
fn applied_request_takes_precedence_over_incomplete_candidate() {
    let theory = FinalOutcomeTheory::new(vec![
        FinalCheck::Incomplete(MockIncomplete::Bound),
        FinalCheck::Done,
    ]);
    let mut solver = Solver::new(theory);
    let var = solver.new_var();
    solver.theory_mut().reject_on_first = Some(var);

    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.theory().checks, 2);
    assert_eq!(solver.unknown_reason(), None);
    let rejected = solver.theory().rejected.expect("rejected candidate");
    assert_eq!(solver.model_value(!rejected), LBool::True);
}

#[test]
fn reduced_boolean_reduction_interval_tracks_conflicts() {
    let mut solver = Solver::new(NoTheory);
    let eliminated = solver.new_var();
    let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
    assert!(solver
        .exclude_eliminated_variables(&[eliminated], &control)
        .unwrap());
    solver.focus_reduced_search();
    for reductions in [0, 15, 255] {
        solver.stats.conflicts = 40_000;
        solver.stats.reductions = reductions;
        solver.reduce();
        assert_eq!(solver.next_reduce, 45_000);
    }
}

#[test]
fn ordinary_reduction_interval_keeps_round_scaling() {
    let mut solver = Solver::new(NoTheory);
    solver.stats.conflicts = 40_000;
    solver.stats.reductions = 3;
    solver.reduce();
    assert_eq!(solver.next_reduce, 40_600);
}

#[test]
fn frozen_variables_survive_root_satisfied_clause_removal() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let d = solver.new_var();
    let e = solver.new_var();
    assert!(solver.add_clause(&[a.pos(), b.pos(), c.pos()]));
    assert!(solver.add_clause(&[a.pos(), d.pos(), e.pos()]));
    solver.freeze_var(b);
    assert!(solver.add_clause(&[a.pos()]));
    solver.reduce();
    assert_eq!(solver.originals.len(), 1);
    assert!(solver.arena.lits(solver.originals[0]).contains(&b.pos()));
    assert!(solver.is_frozen(b));
}

#[test]
fn theory_variable_remains_frozen_through_clause_simplification() {
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    solver.set_theory_var(a);
    let c = solver.new_var();
    let d = solver.new_var();
    assert!(solver.add_clause(&[a.pos(), c.pos(), d.pos()]));
    assert!(solver.add_clause(&[a.pos()]));
    assert!(solver.is_frozen(a));
    solver.reduce();
    assert!(solver.is_frozen(a));
    assert!(solver
        .originals
        .iter()
        .any(|&clause| solver.arena.lits(clause) == [a.pos(), c.pos(), d.pos()]));
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    assert_eq!(solver.model_value(a.pos()), LBool::True);
}

fn artifact_boolean(session: &mut Session, name: &str) -> Term {
    let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
    session
        .construct(Operator::Apply(declaration), &[])
        .unwrap()
}

fn artifact_snapshot() -> (QuerySnapshot, AssertionId, AssertionId) {
    let mut session = Session::new();
    let p = artifact_boolean(&mut session, "artifact-p");
    let q = artifact_boolean(&mut session, "artifact-q");
    let first = session.assert(p, None).unwrap();
    let second = session.assert(q, None).unwrap();
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    (snapshot, first, second)
}

fn admit_test_artifacts<T: Theory>(
    solver: &mut Solver<T>,
    snapshot: &QuerySnapshot,
    scoped_support: AssertionId,
    query_support: AssertionId,
) -> (ArtifactId, ArtifactId, ArtifactId) {
    let local = solver
        .admit_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::Local,
            )
            .unwrap(),
        )
        .unwrap();
    let scoped = solver
        .admit_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_snapshot([scoped_support], snapshot).unwrap(),
                ValidityContext::Scoped(ScopeToken::for_snapshot(snapshot)),
            )
            .unwrap(),
        )
        .unwrap();
    let query = solver
        .admit_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_snapshot([query_support], snapshot).unwrap(),
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(snapshot).unwrap()),
            )
            .unwrap(),
        )
        .unwrap();
    solver.set_artifact_context(local, query).unwrap();
    (local, scoped, query)
}

#[derive(Default)]
struct DescendantTheory {
    source: Option<Var>,
    target: Option<Var>,
    asserted: Vec<Lit>,
    limits: Vec<usize>,
}

impl Theory for DescendantTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {
        self.limits.push(self.asserted.len());
    }

    fn pop_levels(&mut self, levels: u32) {
        for _ in 0..levels {
            self.asserted
                .truncate(self.limits.pop().expect("theory level"));
        }
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.asserted.extend_from_slice(lits);
        let source = self.source.expect("source variable").pos();
        let target = self.target.expect("target variable").pos();
        if self.asserted.contains(&source) && ctx.value(target) != LBool::True {
            ctx.propagate(target);
        }
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        assert_eq!(lit, self.target.expect("target variable").pos());
        out.push(self.source.expect("source variable").pos());
    }
}

#[test]
fn single_query_dependency_taints_binary_long_theory_and_learned_descendants() {
    assert_eq!(size_of::<Reason>(), 8);
    assert_eq!(size_of::<BinaryEdge>(), 8);
    assert_eq!(size_of::<Watcher>(), 8);
    assert_eq!(size_of::<u32>(), 4);

    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(DescendantTheory::default());
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let d = solver.new_var();
    solver.theory_mut().source = Some(b);
    solver.theory_mut().target = Some(c);
    solver.set_theory_var(b);
    solver.set_theory_var(c);
    let (local, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);

    assert!(solver
        .add_clause_with_artifact(&[a.neg(), b.pos()], query)
        .unwrap());
    let binary = solver.bins[a.neg().index()]
        .iter()
        .find(|edge| edge.other == b.pos())
        .unwrap();
    assert_eq!(binary.artifact, query);

    solver.new_level();
    solver.assign(a.pos(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    assert!(matches!(
        solver.reasons[b.index()].kind(),
        ReasonKind::Binary(_)
    ));
    assert_eq!(solver.reasons[b.index()].artifact(), query);
    assert_eq!(solver.theory_assert(), Step::Progress);
    assert!(solver.reasons[c.index()].is_theory());
    solver.explain_var(c, false).unwrap();
    let theory_artifact = solver.reasons[c.index()].artifact();
    assert_eq!(
        solver
            .artifact_metadata(theory_artifact)
            .unwrap()
            .discipline(),
        PassDiscipline::SingleQuery
    );
    let explanation = match solver.reasons[c.index()].kind() {
        ReasonKind::Clause(cref) => cref,
        _ => panic!("theory explanation was not materialized"),
    };
    assert_eq!(solver.arena.artifact(explanation), theory_artifact);
    solver.backtrack(0);

    assert!(solver
        .add_clause_with_artifact(&[c.neg(), a.neg(), d.pos()], scoped)
        .unwrap());
    let long = *solver.originals.last().unwrap();
    assert_eq!(solver.arena.artifact(long), scoped);
    assert!(solver.add_clause_with_artifact(&[d.neg()], local).unwrap());
    assert_eq!(solver.solve(&[a.pos()], &mut never()), SolveResult::Unsat);

    let learned = solver
        .units
        .iter()
        .rev()
        .find(|unit| unit.kind == super::clause::Kind::Learnt)
        .expect("conflict analysis learned a tagged unit");
    assert_eq!(learned.lit, a.neg());
    let metadata = solver.artifact_metadata(learned.artifact).unwrap();
    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
    assert_eq!(metadata.provenance().as_slice(), &[first, second]);
    solver.validate_artifacts(&snapshot).unwrap();
}

#[test]
fn incompatible_solve_discards_tagged_descendants() {
    let mut session = Session::new();
    let p = artifact_boolean(&mut session, "incompatible-p");
    let q = artifact_boolean(&mut session, "incompatible-q");
    let first = session.assert(p, None).unwrap();
    let second = session.assert(q, None).unwrap();
    let owning = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &owning, first, second);
    let descendant = solver.artifacts.compose(scoped, query).unwrap();
    solver.add_learnt_clause(&[a.pos(), b.pos(), c.pos()], 2, descendant);
    assert!(solver.artifacts.len() >= 3);

    let incompatible = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let error = solver
        .admit_artifact(
            &incompatible,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(&incompatible),
                ValidityContext::Local,
            )
            .unwrap(),
        )
        .unwrap_err();
    assert_eq!(error, ArtifactError::IncompatibleSingleQueryContexts);
    assert_eq!(solver.artifacts.len(), 0);
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unknown);
    assert_eq!(solver.unknown_reason(), Some(SolveUnknown::Artifact(error)));
}

#[test]
fn clause_compaction_preserves_artifact_metadata() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let vars = (0..6).map(|_| solver.new_var()).collect::<Vec<_>>();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[vars[0].pos(), vars[1].pos(), vars[2].pos()], scoped)
        .unwrap();
    solver
        .add_clause_with_artifact(&[vars[3].pos(), vars[4].pos(), vars[5].pos()], query)
        .unwrap();
    let removed = solver.originals[0];
    let kept = solver.originals[1];
    solver.new_level();
    solver.assign(vars[4].neg(), Reason::DECISION);
    solver.assign(vars[5].neg(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    assert_eq!(solver.reasons[vars[3].index()], Reason::clause(kept, query));
    solver.delete_clause(removed);
    solver.collect_garbage();

    let moved = solver.originals[0];
    assert_eq!(solver.arena.artifact(moved), query);
    assert_eq!(solver.reasons[vars[3].index()].artifact(), query);
    assert!(matches!(
        solver.reasons[vars[3].index()].kind(),
        ReasonKind::Clause(reason) if reason == moved
    ));
    for watched in [vars[3].pos(), vars[4].pos()] {
        assert!(solver.watches[watched.index()]
            .iter()
            .any(|watcher| watcher.cref == moved));
    }
    solver.validate_artifacts(&snapshot).unwrap();
}

#[test]
fn maximum_binary_literal_preserves_polarity_and_artifact() {
    for lit in [
        Var(super::MAX_VARS - 1).pos(),
        Var(super::MAX_VARS - 1).neg(),
    ] {
        for artifact in [ArtifactId::LOCAL, ArtifactId::from_raw(u32::MAX - 1)] {
            let mut edges = super::propagate::BinaryEdges::default();
            edges.push(BinaryEdge {
                other: lit,
                artifact,
            });
            edges.push(BinaryEdge {
                other: !lit,
                artifact: ArtifactId::LOCAL,
            });
            let decoded = edges.iter().collect::<Vec<_>>();
            assert_eq!(decoded.len(), 2);
            assert_eq!(decoded[0].other, lit);
            assert_eq!(decoded[0].artifact, artifact);
            assert_eq!(decoded[1].other, !lit);
            assert_eq!(decoded[1].artifact, ArtifactId::LOCAL);
            let reason = Reason::binary(lit, artifact);
            assert!(matches!(reason.kind(), ReasonKind::Binary(other) if other == lit));
            assert_eq!(reason.artifact(), artifact);
        }
    }
}

#[test]
fn binary_dependency_storage_aligns_local_prefixes_and_duplicate_literals() {
    let lit = Lit(22);
    let artifacts = [
        ArtifactId::LOCAL,
        ArtifactId::LOCAL,
        ArtifactId::from_raw(5),
        ArtifactId::LOCAL,
        ArtifactId::from_raw(8),
    ];
    let mut edges = super::propagate::BinaryEdges::default();
    for artifact in artifacts {
        edges.push(BinaryEdge {
            other: lit,
            artifact,
        });
    }
    let decoded: Vec<_> = edges.iter().collect();
    assert_eq!(decoded.len(), artifacts.len());
    for (edge, artifact) in decoded.iter().zip(artifacts) {
        assert_eq!(edge.other, lit);
        assert_eq!(edge.artifact, artifact);
    }
}

#[test]
fn uniform_scoped_analysis_retains_one_dependency_leaf() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let (_, scoped, _) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    for clause in [
        [a.pos(), b.pos()],
        [a.pos(), b.neg()],
        [a.neg(), b.pos()],
        [a.neg(), b.neg()],
    ] {
        assert!(solver.add_clause_with_artifact(&clause, scoped).unwrap());
    }
    let entries = solver.artifacts.len();
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unsat);
    assert!(solver.stats().conflicts > 0);
    assert_eq!(solver.artifacts.len(), entries);
    let learned = solver
        .units
        .iter()
        .find(|unit| unit.kind == super::clause::Kind::Learnt)
        .unwrap();
    assert_eq!(learned.artifact, scoped);
    assert_eq!(
        solver
            .artifact_metadata(learned.artifact)
            .unwrap()
            .provenance()
            .as_slice(),
        &[first]
    );
    solver.validate_artifacts(&snapshot).unwrap();
}

#[test]
fn clause_metadata_does_not_change_garbage_collection_schedule() {
    let mut arena = super::clause::Arena::default();
    let artifact = ArtifactId::from_raw(7);
    let first = arena.alloc(
        &[Lit(0), Lit(2), Lit(4)],
        super::clause::Kind::Original,
        0,
        artifact,
    );
    let second = arena.alloc(
        &[Lit(6), Lit(8), Lit(10), Lit(12)],
        super::clause::Kind::Learnt,
        1,
        artifact,
    );
    arena.delete(first);
    assert_eq!(arena.garbage_fraction(), 5.0 / 11.0);
    let mut originals = vec![first];
    let mut learnts = vec![second];
    let mut explanations = Vec::new();
    arena.compact([&mut originals, &mut learnts, &mut explanations]);
    assert!(originals.is_empty());
    assert_eq!(arena.garbage_fraction(), 0.0);
    assert_eq!(arena.artifact(learnts[0]), artifact);
    assert_eq!(arena.lits(learnts[0]), &[Lit(6), Lit(8), Lit(10), Lit(12)]);
}

#[test]
fn same_scope_resolvents_keep_distinct_source_unions_and_local_discipline() {
    let mut session = Session::new();
    let p = artifact_boolean(&mut session, "supports");
    let ids = [
        session.assert(p, None).unwrap(),
        session.assert(p, None).unwrap(),
        session.assert(p, None).unwrap(),
    ];
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    for second in [ids[1], ids[2]] {
        let mut solver = Solver::new(NoTheory);
        let a = solver.new_var();
        let b = solver.new_var();
        let (_, first, _) = admit_test_artifacts(&mut solver, &snapshot, ids[0], ids[1]);
        let second_leaf = solver
            .admit_artifact(
                &snapshot,
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([second], &snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                )
                .unwrap(),
            )
            .unwrap();
        solver
            .add_clause_with_artifact(&[a.neg(), b.pos()], first)
            .unwrap();
        solver
            .add_clause_with_artifact(&[a.neg(), b.neg()], second_leaf)
            .unwrap();
        solver.new_level();
        solver.assign(a.pos(), Reason::DECISION);
        let conflict = solver.propagate().unwrap();
        let (_, _, result) = solver.analyze(conflict).unwrap();
        let metadata = solver.artifact_metadata(result).unwrap();
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        assert_eq!(metadata.provenance().as_slice(), &[ids[0], second]);
    }
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    admit_test_artifacts(&mut solver, &snapshot, ids[0], ids[1]);
    solver.add_clause(&[a.neg(), b.pos()]);
    solver.add_clause(&[a.neg(), b.neg()]);
    solver.new_level();
    solver.assign(a.pos(), Reason::DECISION);
    let conflict = solver.propagate().unwrap();
    let (_, _, result) = solver.analyze(conflict).unwrap();
    let metadata = solver.artifact_metadata(result).unwrap();
    assert_eq!(metadata.discipline(), PassDiscipline::Local);
    assert!(metadata.provenance().as_slice().is_empty());
}

#[test]
fn duplicate_binary_dependencies_keep_identity_across_propagation() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[a.neg(), b.pos()], scoped)
        .unwrap();
    solver
        .add_clause_with_artifact(&[a.neg(), b.pos()], query)
        .unwrap();
    let edges: Vec<_> = solver.bins[a.neg().index()].iter().collect();
    assert_eq!(edges.len(), 2);
    assert_ne!(edges[0].artifact, edges[1].artifact);
    for (edge, artifact) in edges.iter().zip([scoped, query]) {
        assert_eq!(edge.other, b.pos());
        assert_eq!(edge.artifact, artifact);
    }
    for _ in 0..3 {
        solver.new_level();
        solver.assign(a.pos(), Reason::DECISION);
        assert!(solver.propagate().is_none());
        assert!(
            matches!(solver.reasons[b.index()].kind(), ReasonKind::Binary(other) if other == a.neg())
        );
        assert_eq!(solver.reasons[b.index()].artifact(), scoped);
        solver.backtrack(0);
    }
}

#[test]
fn asserting_learned_and_cached_theory_binaries_keep_antecedent_identity() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let (_, scoped, _) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver.new_level();
    solver.assign(b.pos(), Reason::DECISION);
    solver.learnt = vec![a.pos(), b.neg()];
    solver.assert_learnt(1, scoped);
    let reason = solver.reasons[a.index()];
    assert!(matches!(reason.kind(), ReasonKind::Binary(other) if other == b.neg()));
    assert_eq!(reason.artifact(), scoped);
    assert_eq!(
        solver.bins[b.neg().index()].iter().next().unwrap().artifact,
        reason.artifact()
    );

    let mut solver = Solver::new(DescendantTheory::default());
    let a = solver.new_var();
    let b = solver.new_var();
    solver.theory.source = Some(a);
    solver.theory.target = Some(b);
    let (_, scoped, _) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    let source = Reason::unit(scoped);
    solver.new_level();
    solver.assign(a.pos(), source);
    solver.assign(b.pos(), Reason::theory(solver.local_artifact));
    solver.explain_var(b, true).unwrap();
    let reason = solver.reasons[b.index()];
    assert!(matches!(reason.kind(), ReasonKind::Binary(other) if other == a.neg()));
    let metadata = solver.artifact_metadata(reason.artifact()).unwrap();
    assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
    assert_eq!(metadata.provenance().as_slice(), &[first]);
    assert_eq!(
        solver.bins[a.neg().index()].iter().next().unwrap().artifact,
        reason.artifact()
    );
}

#[test]
fn root_units_keep_identity_after_clause_deletion_gc_and_repeated_reduction() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let (_, _, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[a.pos(), b.pos(), c.pos()], query)
        .unwrap();
    solver.add_clause(&[b.neg()]);
    solver.add_clause(&[c.neg()]);
    assert!(solver.propagate().is_none());
    assert_eq!(solver.reasons[a.index()], Reason::unit(query));
    solver.reduce();
    let unit = solver.reasons[a.index()];
    assert!(matches!(unit.kind(), ReasonKind::Unit));
    assert_eq!(unit.artifact(), query);
    assert!(solver.originals.is_empty());
    assert!(
        !solver.units.iter().any(|unit| unit.lit == a.pos()),
        "the propagated root is a reason, not an admitted unit store"
    );
    assert!(solver
        .bins
        .iter()
        .all(|edges| edges.iter().all(|edge| edge.other != a.pos())));
    solver.collect_garbage();
    for _ in 0..3 {
        solver.reduce();
        assert_eq!(solver.reasons[a.index()], unit);
    }
    solver.validate_artifacts(&snapshot).unwrap();
    assert_eq!(
        solver
            .artifact_metadata(unit.artifact())
            .unwrap()
            .provenance()
            .as_slice(),
        &[second]
    );
}

struct MixedExplanation {
    antecedents: Vec<Lit>,
}

impl Theory for MixedExplanation {
    type IncompleteReason = Infallible;
    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _levels: u32) {}
    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx<'_>) {}
    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        FinalCheck::Done
    }
    fn explain(&mut self, _lit: Lit, out: &mut Vec<Lit>) {
        out.extend_from_slice(&self.antecedents);
    }
}

#[test]
fn mixed_scoped_query_explanation_and_minimization_keep_exact_support() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(MixedExplanation {
        antecedents: Vec::new(),
    });
    let a = solver.new_var();
    let x = solver.new_var();
    let y = solver.new_var();
    let target = solver.new_var();
    solver.theory.antecedents = vec![x.pos(), y.pos()];
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[a.neg(), x.pos()], scoped)
        .unwrap();
    solver
        .add_clause_with_artifact(&[a.neg(), y.pos()], query)
        .unwrap();
    solver.new_level();
    solver.assign(a.pos(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    solver.assign(target.pos(), Reason::theory(solver.local_artifact));
    solver.explain_var(target, true).unwrap();
    let artifact = solver.reasons[target.index()].artifact();
    let metadata = solver.artifact_metadata(artifact).unwrap();
    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
    assert_eq!(metadata.provenance().as_slice(), &[first, second]);
    let decision = solver.new_var();
    solver.new_level();
    solver.assign(decision.pos(), Reason::DECISION);
    solver.conflict_lits = vec![decision.neg(), target.neg(), x.neg(), y.neg()];
    let (_, _, dependencies) = solver
        .analyze(super::propagate::Conflict::Lits(ArtifactId::LOCAL))
        .unwrap();
    assert_eq!(solver.learnt, vec![decision.neg(), x.neg(), y.neg()]);
    assert_eq!(solver.stats.minimized_literals, 1);
    let metadata = solver.artifact_metadata(dependencies).unwrap();
    assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
    assert_eq!(metadata.provenance().as_slice(), &[first, second]);
}

#[test]
fn reviewer_root_binary_chain_support() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let d = solver.new_var();
    let e = solver.new_var();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[a.neg(), b.pos()], query)
        .unwrap();
    solver.add_clause(&[b.neg(), d.neg(), e.pos()]);
    solver.add_clause(&[d.neg(), e.neg()]);
    solver.add_clause_with_artifact(&[a.pos()], scoped).unwrap();
    solver.new_level();
    solver.assign(d.pos(), Reason::DECISION);
    let conflict = solver.propagate().unwrap();
    let (jump, glue, artifact) = solver.analyze(conflict).unwrap();
    solver.backtrack(jump);
    solver.assert_learnt(glue, artifact);
    assert_eq!(solver.units.last().unwrap().artifact, artifact);
    solver.validate_artifacts(&snapshot).unwrap();
    assert_eq!(solver.learnt, vec![d.neg()]);
    assert_eq!(
        solver.artifact_metadata(artifact).unwrap().discipline(),
        PassDiscipline::SingleQuery
    );
    assert_eq!(
        solver
            .artifact_metadata(artifact)
            .unwrap()
            .provenance()
            .as_slice(),
        &[first, second]
    );
}
#[test]
fn reviewer_root_theory_reason_support() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(DescendantTheory::default());
    let a = solver.new_var();
    let b = solver.new_var();
    let d = solver.new_var();
    let e = solver.new_var();
    solver.theory.source = Some(a);
    solver.theory.target = Some(b);
    solver.set_theory_var(a);
    solver.set_theory_var(b);
    let (_, scoped, _) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver.add_clause(&[b.neg(), d.neg(), e.pos()]);
    solver.add_clause(&[d.neg(), e.neg()]);
    solver.add_clause_with_artifact(&[a.pos()], scoped).unwrap();
    assert_eq!(solver.theory_assert(), Step::Progress);
    assert!(matches!(solver.reasons[b.index()].kind(), ReasonKind::Unit));
    assert!(solver.propagate().is_none());
    solver.new_level();
    solver.assign(d.pos(), Reason::DECISION);
    let conflict = solver.propagate().unwrap();
    let (jump, glue, artifact) = solver.analyze(conflict).unwrap();
    solver.backtrack(jump);
    solver.assert_learnt(glue, artifact);
    assert_eq!(solver.units.last().unwrap().artifact, artifact);
    solver.validate_artifacts(&snapshot).unwrap();
    assert_eq!(solver.learnt, vec![d.neg()]);
    assert_eq!(
        solver.artifact_metadata(artifact).unwrap().discipline(),
        PassDiscipline::Scoped
    );
    assert_eq!(
        solver
            .artifact_metadata(artifact)
            .unwrap()
            .provenance()
            .as_slice(),
        &[first]
    );
}

#[test]
fn transitive_root_units_keep_binary_and_long_support_through_reduction() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let auxiliary = solver.new_var();
    let d = solver.new_var();
    let e = solver.new_var();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver.add_clause(&[a.neg(), b.pos()]);
    solver
        .add_clause_with_artifact(&[b.neg(), auxiliary.neg(), c.pos()], query)
        .unwrap();
    solver.add_clause(&[c.neg(), d.neg(), e.pos()]);
    solver.add_clause(&[d.neg(), e.neg()]);
    solver.add_clause(&[auxiliary.pos()]);
    solver.add_clause_with_artifact(&[a.pos()], scoped).unwrap();
    assert_eq!(solver.reasons[b.index()], Reason::unit(scoped));
    let unit = solver.reasons[c.index()];
    assert!(matches!(unit.kind(), ReasonKind::Unit));
    solver.reduce();
    solver.collect_garbage();
    solver.reduce();
    assert_eq!(solver.reasons[c.index()], unit);
    solver.new_level();
    solver.assign(d.pos(), Reason::DECISION);
    let conflict = solver.propagate().unwrap();
    let (jump, glue, artifact) = solver.analyze(conflict).unwrap();
    solver.backtrack(jump);
    solver.assert_learnt(glue, artifact);
    solver.validate_artifacts(&snapshot).unwrap();
    assert_eq!(solver.learnt, vec![d.neg()]);
    for id in [unit.artifact(), solver.units.last().unwrap().artifact] {
        let metadata = solver.artifact_metadata(id).unwrap();
        assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
        assert_eq!(metadata.provenance().as_slice(), &[first, second]);
    }
}

#[test]
fn cached_long_explanation_repropagates_after_backtrack() {
    let (snapshot, first, second) = artifact_snapshot();
    let mut solver = Solver::new(MixedExplanation {
        antecedents: Vec::new(),
    });
    let decision = solver.new_var();
    let left = solver.new_var();
    let right = solver.new_var();
    let target = solver.new_var();
    let (_, scoped, query) = admit_test_artifacts(&mut solver, &snapshot, first, second);
    solver
        .add_clause_with_artifact(&[decision.neg(), left.pos()], scoped)
        .unwrap();
    solver
        .add_clause_with_artifact(&[decision.neg(), right.pos()], query)
        .unwrap();
    solver.theory.antecedents = vec![left.pos(), right.pos()];
    solver.new_level();
    solver.assign(decision.pos(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    solver.assign(target.pos(), Reason::theory(solver.local_artifact));
    solver.explain_var(target, true).unwrap();
    assert!(matches!(
        solver.reasons[target.index()].kind(),
        ReasonKind::Clause(_)
    ));
    solver.backtrack(0);
    assert!(solver.value(target.pos()).is_undef());
    solver.new_level();
    solver.assign(decision.pos(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    assert_eq!(
        solver.value(target.pos()),
        LBool::True,
        "cached theory implication must propagate after backtrack"
    );
}

#[test]
fn checked_exit_parks_the_remains_until_reclaim() {
    let (snapshot, _first, _second) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    solver.new_var();
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    let before = crate::check_control::PARK_DROP_COUNT.load(std::sync::atomic::Ordering::Relaxed);
    // The synthetic snapshot carries no answer context, so the ledger may be refused; the park
    // must run either way.
    let (_, _certificate) = solver.into_checked_artifacts(&snapshot);
    let mut arena = snapshot
        .ir_arena()
        .expect("engine query has an IR arena")
        .write()
        .expect("IR arena lock poisoned");
    let remains = arena
        .parked_remains_for_test()
        .expect("the checked exit parks the remains");
    type SmallFields = (
        crate::engine::artifact::ArtifactRegistry,
        Vec<Vec<Watcher>>,
        Vec<super::propagate::BinaryEdges>,
        crate::engine::theory::TheoryRequests,
        Option<Box<walk::Workspace>>,
    );
    let small: &SmallFields = remains
        .downcast_ref()
        .expect("the park holds the five engine fields including the binary lists");
    assert!(
        !small.1.is_empty() && !small.2.is_empty(),
        "the watch lists and the binary lists must be parked with their contents"
    );
    arena.reclaim_check_remains();
    assert_eq!(
        crate::check_control::PARK_DROP_COUNT.load(std::sync::atomic::Ordering::Relaxed),
        before + 1,
        "the reclaim must free the parked remains exactly once"
    );
}

#[test]
fn glue_spans_dummy_levels_opened_for_satisfied_assumptions() {
    // decide() opens a decision level for an assumption that already holds without
    // assigning a variable (MiniSat's dummy level), so the decision level can exceed the
    // variable count. The glue tables are indexed by decision level, so they must stay
    // defined for every level a repeated satisfied assumption can reach.
    let mut solver = Solver::new(NoTheory);
    let vars: Vec<_> = (0..4).map(|_| solver.new_var()).collect();
    let (a, x, y, z) = (vars[0], vars[1], vars[2], vars[3]);
    solver.add_clause(&[a.pos()]);
    solver.add_clause(&[x.neg(), y.pos()]);
    solver.add_clause(&[x.neg(), z.pos()]);
    solver.add_clause(&[y.neg(), z.neg()]);
    // The satisfied unit, assumed four times, opens four dummy levels before x is decided
    // at level five, past the four variables and the original table length.
    let assumptions = [a.pos(), a.pos(), a.pos(), a.pos(), x.pos()];
    assert_eq!(solver.solve(&assumptions, &mut never()), SolveResult::Unsat);
    assert_eq!(solver.failed_assumptions(), &[x.pos()]);
}

#[test]
fn kept_assumption_levels_floor_stable_restarts_and_mode_switches() {
    for keep in [false, true] {
        let mut solver = Solver::new(NoTheory);
        let vars: Vec<Var> = (0..4).map(|_| solver.new_var()).collect();
        for &var in &vars {
            solver.freeze_var(var);
        }
        solver.add_clause(&[vars[2].pos(), vars[3].pos()]);
        solver.keep_assumption_levels(keep);
        let assumptions = [vars[0].pos(), vars[1].pos()];
        assert_eq!(solver.solve(&assumptions, &mut || false), SolveResult::Sat);
        // The satisfying assignment stays in place: both assumption levels and a decision.
        assert!(solver.decision_level() > 2);
        let floor = if keep { 2 } else { 0 };
        assert_eq!(solver.floor_level(), floor);
        solver.stable = true;
        solver.restart();
        assert_eq!(solver.decision_level(), floor);
        assert_eq!(solver.solve(&assumptions, &mut || false), SolveResult::Sat);
        solver.switch_mode();
        assert_eq!(solver.decision_level(), floor);
    }
}

#[test]
fn assumption_levels_are_not_retained_without_an_opt_in() {
    let mut solver = Solver::new(NoTheory);
    let vars: Vec<Var> = (0..4).map(|_| solver.new_var()).collect();
    for &var in &vars {
        solver.freeze_var(var);
    }
    solver.add_clause(&[vars[2].pos(), vars[3].pos()]);
    let assumptions = [vars[0].pos(), vars[1].pos()];
    assert_eq!(solver.solve(&assumptions, &mut || false), SolveResult::Sat);
    assert!(solver.decision_level() > 2);
    solver.stable = true;
    solver.restart();
    assert_eq!(solver.decision_level(), 0);
    assert_eq!(solver.solve(&assumptions, &mut || false), SolveResult::Sat);
    solver.switch_mode();
    assert_eq!(solver.decision_level(), 0);
}

#[test]
fn check_remains_park_in_the_ir_arena_or_stay_with_a_bit_vector_solver() {
    let (snapshot, _, _) = artifact_snapshot();
    let mut solver = Solver::new(NoTheory);
    solver.new_var();
    solver.park_check_remains(&snapshot);
    assert!(solver.watches.is_empty());
    let arena = snapshot.ir_arena().unwrap().read().unwrap();
    assert!(arena.check_remains_parked());
    drop(arena);

    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    })
    .unwrap();
    let p = artifact_boolean(&mut session, "remains-p");
    session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot.ir_arena().is_none());
    let mut solver = Solver::new(NoTheory);
    solver.new_var();
    solver.park_check_remains(&snapshot);
    assert_eq!(solver.watches.len(), 2);
}
