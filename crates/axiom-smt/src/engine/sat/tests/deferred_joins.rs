//! A solver whose sink defers artifact joins, against the solver that composes pairs. Every solve of the deferring
//! solver also compares its ledger with the pair ledger fed at the recording call sites.

use super::*;
use crate::engine::artifact::{JoinShape, ShadowAudit};
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use crate::engine::sat::analyze::ArtifactAccumulator;
use crate::engine::sat::certificate::{ConsumptionSink, DeferredJoinSink};
use std::cell::RefCell;

type Deferring<T> = Solver<T, DeferredJoinSink>;

fn deferring<T: Theory>(theory: T) -> Deferring<T> {
    Solver::new_with_certificate(theory, DeferredJoinSink)
}

/// A session with `assertions` assertions in its outer scope and one query over them.
fn query(assertions: usize) -> (Session, QuerySnapshot, Vec<AssertionId>) {
    let mut session = Session::new();
    let p = artifact_boolean(&mut session, "deferred-join");
    let ids = (0..assertions)
        .map(|_| session.assert(p, None).unwrap())
        .collect();
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    (session, snapshot, ids)
}

fn scoped_leaf(snapshot: &QuerySnapshot, support: &[AssertionId]) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_snapshot(support.iter().copied(), snapshot).unwrap(),
        ValidityContext::Scoped(ScopeToken::for_snapshot(snapshot)),
    )
    .unwrap()
}

fn query_leaf(snapshot: &QuerySnapshot, support: &[AssertionId]) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_snapshot(support.iter().copied(), snapshot).unwrap(),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(snapshot).unwrap()),
    )
    .unwrap()
}

/// Admits the local scaffolding leaf and `leaves`; the last leaf also supports assumptions. Returns the
/// identities, the local one first.
fn admit_leaves<T: Theory, C: ConsumptionSink>(
    solver: &mut Solver<T, C>,
    snapshot: &QuerySnapshot,
    leaves: &[ArtifactMeta],
) -> Vec<ArtifactId> {
    let local = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let ids: Vec<_> = std::iter::once(&local)
        .chain(leaves)
        .map(|leaf| solver.admit_artifact(snapshot, leaf.clone()).unwrap())
        .collect();
    solver
        .set_artifact_context(ids[0], *ids.last().unwrap())
        .unwrap();
    ids
}

fn random_support(rng: &mut Rng, ids: &[AssertionId]) -> Vec<AssertionId> {
    if rng.below(4) == 0 {
        return ids.to_vec();
    }
    let support: Vec<_> = ids.iter().copied().filter(|_| rng.below(3) == 0).collect();
    if support.is_empty() {
        vec![ids[rng.below(ids.len() as u64) as usize]]
    } else {
        support
    }
}

/// Scoped leaves, then single-query leaves or none: with and without a full-support leaf of the strongest
/// context.
fn random_leaves(
    rng: &mut Rng,
    snapshot: &QuerySnapshot,
    ids: &[AssertionId],
) -> Vec<ArtifactMeta> {
    let mut leaves: Vec<_> = (0..1 + rng.below(4))
        .map(|_| scoped_leaf(snapshot, &random_support(rng, ids)))
        .collect();
    leaves.extend((0..rng.below(3)).map(|_| query_leaf(snapshot, &random_support(rng, ids))));
    leaves
}

/// Requires the two solvers to stand at the same answer with the same search and the same unit artifacts.
fn assert_same_conclusion<T: Theory>(
    pairs: &mut Solver<T>,
    lists: &mut Deferring<T>,
    snapshot: &QuerySnapshot,
    results: (SolveResult, SolveResult),
    context: &str,
) {
    assert_eq!(results.0, results.1, "{context}");
    assert_eq!(
        pairs.unknown_reason().is_none(),
        lists.unknown_reason().is_none(),
        "{context}"
    );
    let counters = |stats: &super::super::SolverStats| {
        [
            stats.decisions,
            stats.propagations,
            stats.conflicts,
            stats.restarts,
            stats.learned_clauses,
            stats.minimized_literals,
            stats.explanations,
        ]
    };
    assert_eq!(
        counters(pairs.stats()),
        counters(lists.stats()),
        "{context}"
    );
    assert_eq!(
        pairs.failed_assumptions(),
        lists.failed_assumptions(),
        "{context}"
    );
    if results.0 == SolveResult::Sat {
        for v in 0..pairs.num_vars() {
            let lit = Var(v).pos();
            assert_eq!(pairs.model_value(lit), lists.model_value(lit), "{context}");
        }
    }
    assert_eq!(pairs.units.len(), lists.units.len(), "{context}");
    for (pair, list) in pairs.units.iter().zip(&lists.units) {
        assert_eq!((pair.lit, pair.kind), (list.lit, list.kind), "{context}");
        assert_eq!(
            pairs.artifact_metadata(pair.artifact),
            lists.artifact_metadata(list.artifact),
            "{context}: unit {:?}",
            pair.lit
        );
    }
    assert_eq!(pairs.validate_artifacts(snapshot), Ok(()), "{context}");
    assert_eq!(lists.validate_artifacts(snapshot), Ok(()), "{context}");
}

/// What the comparisons of this test thread must have covered to mean anything.
fn assert_audit(minimum_joins: usize) {
    let audit = ShadowAudit::totals();
    assert!(audit.comparisons > 0, "{audit:?}");
    assert_eq!(audit.rejections, 0, "{audit:?}");
    assert!(audit.joins >= minimum_joins, "{audit:?}");
    assert!(audit.antecedents >= 2 * audit.joins, "{audit:?}");
    assert!(audit.pairwise_entries > audit.artifacts, "{audit:?}");
    assert!(audit.materialized > 0, "{audit:?}");
}

#[test]
fn random_incremental_solves_match_the_pair_solver_artifact_by_artifact() {
    ShadowAudit::reset();
    let (_session, snapshot, ids) = query(5);
    let mut rng = Rng(0x1ed9e5);
    let (mut conflicts, mut minimized, mut absorbed) = (0, 0, 0);
    for round in 0..700 {
        // Every fifth round is near the satisfiability threshold; the others mostly settle at the root.
        let hard = round % 5 == 0;
        let vars = if hard {
            30 + rng.below(20)
        } else {
            3 + rng.below(10)
        } as u32;
        let leaves = random_leaves(&mut rng, &snapshot, &ids);
        let mut pairs = Solver::new(NoTheory);
        let mut lists = deferring(NoTheory);
        for _ in 0..vars {
            pairs.new_var();
            lists.new_var();
        }
        let artifacts = admit_leaves(&mut pairs, &snapshot, &leaves);
        assert_eq!(admit_leaves(&mut lists, &snapshot, &leaves), artifacts);
        let admitted = lists.artifacts.len();
        for step in 0..4 {
            let batch: Cnf = if !hard {
                let count = rng.below(u64::from(vars) * 2 + 2) as usize;
                random_cnf(&mut rng, vars, count)
            } else if step == 0 {
                (0..(f64::from(vars) * 4.3) as usize)
                    .map(|_| (0..3).map(|_| rng.lit(vars)).collect())
                    .collect()
            } else {
                Cnf::new()
            };
            for clause in batch {
                let artifact = match rng.below(artifacts.len() as u64 + 1) as usize {
                    0 => ArtifactId::LOCAL,
                    index => artifacts[index - 1],
                };
                assert_eq!(
                    pairs.add_clause_with_artifact(&clause, artifact),
                    lists.add_clause_with_artifact(&clause, artifact)
                );
            }
            let assumptions: Vec<Lit> = (0..rng.below(4)).map(|_| rng.lit(vars)).collect();
            let results = (
                pairs.solve(&assumptions, &mut never()),
                lists.solve(&assumptions, &mut never()),
            );
            assert_ne!(results.0, SolveResult::Unknown);
            assert_same_conclusion(
                &mut pairs,
                &mut lists,
                &snapshot,
                results,
                &format!("round {round} step {step} assumptions {assumptions:?}"),
            );
        }
        assert_eq!(pairs.artifacts.join_shape(), JoinShape::Pairs);
        assert_eq!(lists.artifacts.join_shape(), JoinShape::AntecedentLists);
        // An absorber keeps the antecedent-list ledger at its leaves through every conflict.
        absorbed += usize::from(lists.stats().conflicts > 0 && lists.artifacts.len() == admitted);
        conflicts += lists.stats().conflicts;
        minimized += lists.stats().minimized_literals;
    }
    assert!(
        conflicts > 2000 && minimized > 1000 && absorbed > 20,
        "{conflicts} conflicts, {minimized} minimized literals, {absorbed} absorbed rounds"
    );
    assert_audit(1000);
}

#[test]
fn random_theory_solves_match_the_pair_solver_artifact_by_artifact() {
    ShadowAudit::reset();
    let (_session, snapshot, ids) = query(4);
    let mut rng = Rng(0x7e0);
    let mut explanations = 0;
    for round in 0..400 {
        let vars = 3 + rng.below(9) as u32;
        let leaves = random_leaves(&mut rng, &snapshot, &ids);
        let mut twin = Rng(rng.0);
        let by_conflict = round % 2 == 1;
        let mut pairs = Solver::new(random_theory(&mut twin, vars, by_conflict));
        let mut lists = deferring(random_theory(&mut rng, vars, by_conflict));
        for v in 0..vars {
            assert_eq!(pairs.new_var(), lists.new_var());
            pairs.set_theory_var(Var(v));
            lists.set_theory_var(Var(v));
        }
        let artifacts = admit_leaves(&mut pairs, &snapshot, &leaves);
        assert_eq!(admit_leaves(&mut lists, &snapshot, &leaves), artifacts);
        let count = rng.below(u64::from(vars) * 3) as usize;
        for clause in random_cnf(&mut rng, vars, count) {
            let artifact = artifacts[rng.below(artifacts.len() as u64) as usize];
            assert_eq!(
                pairs.add_clause_with_artifact(&clause, artifact),
                lists.add_clause_with_artifact(&clause, artifact)
            );
        }
        for step in 0..3 {
            let assumptions: Vec<Lit> = (0..rng.below(3)).map(|_| rng.lit(vars)).collect();
            let results = (
                pairs.solve(&assumptions, &mut never()),
                lists.solve(&assumptions, &mut never()),
            );
            assert_same_conclusion(
                &mut pairs,
                &mut lists,
                &snapshot,
                results,
                &format!("round {round} step {step} assumptions {assumptions:?}"),
            );
        }
        explanations += lists.stats().explanations;
    }
    assert!(explanations > 100);
    assert_audit(100);
}

/// The eight clauses over three variables, which no assignment satisfies.
fn cube(solver: &mut Deferring<NoTheory>, artifacts: impl Fn(usize) -> ArtifactId) {
    let vars: Vec<_> = (0..3).map(|_| solver.new_var()).collect();
    for signs in 0..8 {
        let clause: Vec<_> = (0..3).map(|v| vars[v].lit(signs >> v & 1 == 1)).collect();
        solver
            .add_clause_with_artifact(&clause, artifacts(signs))
            .unwrap();
    }
}

#[test]
fn an_accumulation_closes_into_the_seed_its_antecedent_or_one_join() {
    let (_session, snapshot, ids) = query(3);
    let mut solver = deferring(NoTheory);
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| scoped_leaf(&snapshot, &[id]))
        .collect();
    let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
    let (local, a, b, c) = (artifacts[0], artifacts[1], artifacts[2], artifacts[3]);
    let entries = solver.artifacts.len();
    let support = |solver: &Deferring<NoTheory>, id| {
        solver
            .artifact_metadata(id)
            .unwrap()
            .provenance()
            .as_slice()
            .to_vec()
    };

    // Nothing recorded, or nothing but local artifacts and repetitions of the seed: the seed.
    for seed in [ArtifactId::LOCAL, local, a] {
        let mut artifact = solver.open_accumulation(seed);
        for antecedent in [ArtifactId::LOCAL, local, seed] {
            solver.record_artifact(&mut artifact, antecedent).unwrap();
        }
        assert_eq!(solver.close_accumulation(artifact, seed), Ok(seed));
    }
    // One antecedent under a local seed: the antecedent.
    let mut artifact = solver.open_accumulation(local);
    for antecedent in [b, b, local] {
        solver.record_artifact(&mut artifact, antecedent).unwrap();
    }
    assert_eq!(solver.close_accumulation(artifact, local), Ok(b));
    assert_eq!(solver.artifacts.len(), entries);
    // The seed joins what was recorded, and a discarded inner accumulation contributes nothing.
    let mut artifact = solver.open_accumulation(a);
    solver.record_artifact(&mut artifact, b).unwrap();
    let mut attempt = solver.open_accumulation(local);
    solver.record_artifact(&mut attempt, c).unwrap();
    solver.discard_accumulation(attempt);
    let joined = solver.close_accumulation(artifact, a).unwrap();
    assert_eq!(solver.artifacts.len(), entries + 1);
    assert_eq!(support(&solver, joined), &ids[..2]);
    // An inner accumulation closes into its own join, which the outer one records like any artifact.
    let mut artifact = solver.open_accumulation(local);
    solver.record_artifact(&mut artifact, c).unwrap();
    let mut inner = solver.open_accumulation(a);
    solver.record_artifact(&mut inner, b).unwrap();
    let inner = solver.close_accumulation(inner, a).unwrap();
    solver.record_artifact(&mut artifact, inner).unwrap();
    let outer = solver.close_accumulation(artifact, local).unwrap();
    assert_eq!(solver.artifacts.len(), entries + 3);
    assert_eq!(support(&solver, inner), &ids[..2]);
    assert_eq!(support(&solver, outer), ids.as_slice());
    assert!(solver.noted.is_empty());
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Sat);
    solver.validate_artifacts(&snapshot).unwrap();
}

/// The assertions behind the clause learned from `(!d | y) (!y | z) (!a | !z | b) (!a | !z | !b)` under the
/// decisions `d`, then `a`. Minimization tries to drop `!z`: it reads the reasons of `z` and `y`, the first two
/// clauses, and gives up at the decision `d`.
fn support_after_a_failed_minimization<C: ConsumptionSink>(
    mut solver: Solver<NoTheory, C>,
    snapshot: &QuerySnapshot,
    ids: &[AssertionId],
) -> Vec<AssertionId> {
    let leaves: Vec<_> = ids.iter().map(|&id| scoped_leaf(snapshot, &[id])).collect();
    let artifacts = admit_leaves(&mut solver, snapshot, &leaves);
    let [d, y, z, a, b] = std::array::from_fn(|_| solver.new_var());
    let clauses = [
        vec![d.neg(), y.pos()],
        vec![y.neg(), z.pos()],
        vec![a.neg(), z.neg(), b.pos()],
        vec![a.neg(), z.neg(), b.neg()],
    ];
    for (clause, &artifact) in clauses.iter().zip(&artifacts[1..]) {
        solver.add_clause_with_artifact(clause, artifact).unwrap();
    }
    solver.new_level();
    solver.assign(d.pos(), Reason::DECISION);
    assert!(solver.propagate().is_none());
    solver.new_level();
    solver.assign(a.pos(), Reason::DECISION);
    let conflict = solver.propagate().unwrap();
    let observation = super::super::observe::Observation::start();
    let (_, _, learned) = solver.analyze(conflict).ok().unwrap();
    let consumed: Vec<_> = observation
        .take()
        .into_iter()
        .filter_map(|event| match event {
            super::super::observe::Event::Consumed(artifact) => Some(artifact),
            _ => None,
        })
        .collect();
    assert!(artifacts[1..3].iter().all(|read| consumed.contains(read)));
    assert_eq!(solver.learnt, [a.neg(), z.neg()]);
    solver
        .artifact_metadata(learned)
        .unwrap()
        .provenance()
        .as_slice()
        .to_vec()
}

#[test]
fn a_minimization_attempt_that_fails_contributes_no_antecedent() {
    let (_session, snapshot, ids) = query(4);
    assert_eq!(
        support_after_a_failed_minimization(Solver::new(NoTheory), &snapshot, &ids),
        &ids[2..]
    );
    assert_eq!(
        support_after_a_failed_minimization(deferring(NoTheory), &snapshot, &ids),
        &ids[2..]
    );
}

/// The assertions the exported ledger of `solver` gives the join of one leaf per assertion.
fn exported_join_support<C: ConsumptionSink>(
    mut solver: Solver<NoTheory, C>,
    snapshot: &QuerySnapshot,
    ids: &[AssertionId],
) -> Vec<AssertionId> {
    let leaves: Vec<_> = ids.iter().map(|&id| scoped_leaf(snapshot, &[id])).collect();
    let artifacts = admit_leaves(&mut solver, snapshot, &leaves);
    let mut artifact = solver.open_accumulation(artifacts[0]);
    for &antecedent in &artifacts[1..] {
        solver.record_artifact(&mut artifact, antecedent).unwrap();
    }
    let joined = solver.close_accumulation(artifact, artifacts[0]).unwrap();
    // The comparison with pair composition would materialize the join before the export.
    solver.artifacts.drop_shadow_for_test();
    let export = solver.take_checked_artifacts(snapshot).unwrap();
    let answer = export.ids.answer_id(joined).unwrap();
    export
        .ledger
        .try_get(answer)
        .unwrap()
        .provenance()
        .as_slice()
        .to_vec()
}

#[test]
fn an_exported_ledger_materializes_its_joins() {
    let (_session, snapshot, ids) = query(3);
    assert_eq!(
        exported_join_support(Solver::new(NoTheory), &snapshot, &ids),
        ids
    );
    assert_eq!(
        exported_join_support(deferring(NoTheory), &snapshot, &ids),
        ids
    );
}

#[test]
fn an_accumulation_left_open_fails_the_next_conclusion() {
    let (_session, snapshot, ids) = query(2);
    // A leak met by a search conclusion, a leak met by an export without a search, and no leak.
    for (leak, search) in [(true, true), (true, false), (false, true)] {
        let mut solver = deferring(NoTheory);
        let leaves: Vec<_> = ids
            .iter()
            .map(|&id| scoped_leaf(&snapshot, &[id]))
            .collect();
        let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
        solver.artifacts.drop_shadow_for_test();
        cube(&mut solver, |signs| artifacts[1 + signs % 2]);
        let mut artifact = solver.open_accumulation(artifacts[0]);
        solver.record_artifact(&mut artifact, artifacts[1]).unwrap();
        if leak {
            let _ = artifact;
            if search {
                assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unknown);
                assert_eq!(
                    solver.unknown_reason(),
                    Some(SolveUnknown::Artifact(ArtifactError::SuspectLedger))
                );
            }
            assert_eq!(
                solver.validate_artifacts(&snapshot),
                Err(ArtifactError::SuspectLedger)
            );
        } else {
            solver.discard_accumulation(artifact);
            assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unsat);
            solver.validate_artifacts(&snapshot).unwrap();
        }
    }
}

#[test]
#[should_panic(expected = "antecedent lists differ from pair composition")]
fn the_pair_comparison_reports_an_accumulation_left_open() {
    let (_session, snapshot, ids) = query(2);
    let mut solver = deferring(NoTheory);
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| scoped_leaf(&snapshot, &[id]))
        .collect();
    let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
    cube(&mut solver, |signs| artifacts[1 + signs % 2]);
    let mut artifact = solver.open_accumulation(artifacts[0]);
    solver.record_artifact(&mut artifact, artifacts[1]).unwrap();
    let _ = artifact;
    solver.solve(&[], &mut never());
}

#[test]
fn an_accumulation_count_that_wraps_fails_the_next_conclusion() {
    let (_session, snapshot, ids) = query(2);
    let mut solver = deferring(NoTheory);
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| scoped_leaf(&snapshot, &[id]))
        .collect();
    let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
    solver.artifacts.drop_shadow_for_test();
    cube(&mut solver, |signs| artifacts[1 + signs % 2]);
    // The count stands one antecedent short of 2^32; the next one wraps it to none.
    let mut artifact = ArtifactAccumulator::holding_for_test(artifacts[0], u32::MAX);
    solver.record_artifact(&mut artifact, artifacts[1]).unwrap();
    assert_eq!(
        solver.close_accumulation(artifact, artifacts[0]),
        Ok(artifacts[0])
    );
    assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Artifact(ArtifactError::SuspectLedger))
    );
    // A count beyond what the solver holds is rejected where it would be read.
    let mut solver = deferring(NoTheory);
    let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
    solver.artifacts.drop_shadow_for_test();
    let artifact = ArtifactAccumulator::holding_for_test(artifacts[0], 2);
    assert_eq!(
        solver.close_accumulation(artifact, artifacts[0]),
        Err(ArtifactError::SuspectLedger)
    );
    assert_eq!(
        solver.artifacts.failure(),
        Some(ArtifactError::SuspectLedger)
    );
}

/// Pops the scope of the query at its first callback of the selected kind.
struct RetiringTheory {
    session: Rc<RefCell<Session>>,
    at_final_check: bool,
    retired: bool,
}

impl RetiringTheory {
    fn retire(&mut self) {
        if !std::mem::replace(&mut self.retired, true) {
            self.session.borrow_mut().pop(1).unwrap();
        }
    }
}

impl Theory for RetiringTheory {
    type IncompleteReason = Infallible;

    fn push_level(&mut self) {}

    fn pop_levels(&mut self, _levels: u32) {}

    fn assert_lits(&mut self, _lits: &[Lit], _ctx: &mut TheoryCtx<'_>) {
        if !self.at_final_check {
            self.retire();
        }
    }

    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        self.retire();
        FinalCheck::Done
    }

    fn explain(&mut self, _lit: Lit, _out: &mut Vec<Lit>) {
        unreachable!("the theory propagates nothing")
    }
}

/// How a query's clauses conclude: at the root while they are added, by propagation alone, or by search.
#[derive(Clone, Copy, Debug)]
enum Conclusion {
    RootUnsat,
    SatWithoutDecision,
    SatByDecision,
    UnsatByConflict,
}

#[test]
fn every_sat_and_unsat_conclusion_requires_live_scopes() {
    use Conclusion::*;
    for conclusion in [
        RootUnsat,
        SatWithoutDecision,
        SatByDecision,
        UnsatByConflict,
    ] {
        for retire in [false, true] {
            let session = Rc::new(RefCell::new(Session::new()));
            let (snapshot, leaf) = {
                let mut session = session.borrow_mut();
                session.push(1).unwrap();
                let p = artifact_boolean(&mut session, "retiring");
                let id = session.assert(p, None).unwrap();
                let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                let leaf = scoped_leaf(&snapshot, &[id]);
                (snapshot, leaf)
            };
            let mut solver = deferring(RetiringTheory {
                session: Rc::clone(&session),
                at_final_check: matches!(conclusion, SatByDecision),
                retired: !retire,
            });
            let scoped = admit_leaves(&mut solver, &snapshot, &[leaf])[1];
            let vars: Vec<_> = (0..3).map(|_| solver.new_var()).collect();
            for &var in &vars {
                solver.set_theory_var(var);
            }
            let mut add = |clause: &[Lit]| solver.add_clause_with_artifact(clause, scoped).unwrap();
            let (a, b, c) = (vars[0], vars[1], vars[2]);
            let expected = match conclusion {
                RootUnsat => {
                    add(&[a.pos()]);
                    add(&[a.neg(), b.pos()]);
                    assert!(!add(&[b.neg()]));
                    SolveResult::Unsat
                }
                SatWithoutDecision => {
                    add(&[a.pos()]);
                    add(&[a.neg(), b.pos()]);
                    add(&[b.neg(), c.pos()]);
                    SolveResult::Sat
                }
                SatByDecision => {
                    add(&[a.pos(), b.pos(), c.pos()]);
                    SolveResult::Sat
                }
                UnsatByConflict => {
                    for signs in 0..8 {
                        let clause: Vec<_> =
                            (0..3).map(|v| vars[v].lit(signs >> v & 1 == 1)).collect();
                        add(&clause);
                    }
                    SolveResult::Unsat
                }
            };
            if retire && matches!(conclusion, RootUnsat | SatWithoutDecision) {
                // No callback reaches the theory before these conclude.
                solver.theory.retire();
            }
            let result = solver.solve(&[], &mut never());
            let context = format!("{conclusion:?} retire {retire}");
            assert!(solver.theory.retired, "{context}");
            if retire {
                assert_eq!(result, SolveResult::Unknown, "{context}");
                assert_eq!(
                    solver.unknown_reason(),
                    Some(SolveUnknown::Artifact(
                        ArtifactError::IncompatibleScopedContexts
                    )),
                    "{context}"
                );
                assert_eq!(
                    solver.validate_artifacts(&snapshot),
                    Err(ArtifactError::IncompatibleScopedContexts),
                    "{context}"
                );
            } else {
                assert_eq!(result, expected, "{context}");
                solver.validate_artifacts(&snapshot).unwrap();
            }
        }
    }
}

#[test]
fn a_corrupted_clause_artifact_ends_in_unknown() {
    const CORRUPT: u32 = 1 << 20;
    let (_session, snapshot, ids) = query(2);
    // Without and with a full-support leaf that absorbs every join.
    for absorber in [false, true] {
        let leaves = [
            scoped_leaf(&snapshot, &ids[..1]),
            scoped_leaf(&snapshot, if absorber { &ids } else { &ids[1..] }),
        ];
        let mut solver = deferring(NoTheory);
        let artifacts = admit_leaves(&mut solver, &snapshot, &leaves);
        cube(&mut solver, |signs| artifacts[1 + signs % 2]);
        assert_eq!(solver.arena.artifact(0), artifacts[1]);
        solver.arena.data[2] = Lit(CORRUPT);
        let entries = solver.artifacts.len();
        assert_eq!(solver.solve(&[], &mut never()), SolveResult::Unknown);
        assert_eq!(
            solver.unknown_reason(),
            Some(SolveUnknown::Artifact(ArtifactError::UnknownArtifactId(
                CORRUPT
            ))),
            "absorber {absorber}"
        );
        assert_eq!(solver.artifacts.len(), 0, "absorber {absorber}: {entries}");
        assert_eq!(
            solver.validate_artifacts(&snapshot),
            Err(ArtifactError::UnknownArtifactId(CORRUPT))
        );

        // The pair-composing solver ends the same way.
        let mut pairs = Solver::new(NoTheory);
        let artifacts = admit_leaves(&mut pairs, &snapshot, &leaves);
        let vars: Vec<_> = (0..3).map(|_| pairs.new_var()).collect();
        for signs in 0..8 {
            let clause: Vec<_> = (0..3).map(|v| vars[v].lit(signs >> v & 1 == 1)).collect();
            pairs
                .add_clause_with_artifact(&clause, artifacts[1 + signs % 2])
                .unwrap();
        }
        pairs.arena.data[2] = Lit(CORRUPT);
        assert_eq!(pairs.solve(&[], &mut never()), SolveResult::Unknown);
        assert_eq!(
            pairs.unknown_reason(),
            Some(SolveUnknown::Artifact(ArtifactError::UnknownArtifactId(
                CORRUPT
            )))
        );
    }
}

#[test]
fn a_deferring_solver_never_becomes_a_retained_owner() {
    let (_session, snapshot, ids) = query(1);
    let mut solver = deferring(NoTheory);
    admit_leaves(&mut solver, &snapshot, &[scoped_leaf(&snapshot, &ids)]);
    assert_eq!(solver.artifacts.join_shape(), JoinShape::AntecedentLists);
    assert_eq!(
        solver.detach_artifact_storage(),
        Err(ArtifactError::InvalidRetainedContext)
    );
    assert!(matches!(
        solver.issue_retained_check(&snapshot),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
    assert_eq!(solver.artifacts.join_shape(), JoinShape::AntecedentLists);
    assert_eq!(solver.artifacts.failure(), None);

    let mut pairs = Solver::new(NoTheory);
    admit_leaves(&mut pairs, &snapshot, &[scoped_leaf(&snapshot, &ids)]);
    assert_eq!(pairs.artifacts.join_shape(), JoinShape::Pairs);
    pairs.detach_artifact_storage().unwrap();
    assert_eq!(pairs.artifacts.join_shape(), JoinShape::Pairs);
}

struct AssumptionLemma {
    fired: bool,
}

impl Theory for AssumptionLemma {
    type IncompleteReason = ();
    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _: u32) {}
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        if !self.fired {
            let guard = lits.iter().find_map(|lit| ctx.assumption_guard(*lit).ok());
            self.fired =
                guard.is_some_and(|g| ctx.add_guarded_clause(Some(g), &[Var(1).neg()]).is_ok());
        }
    }
    fn final_check(&mut self, _ctx: &mut TheoryCtx<'_>) -> FinalCheck<()> {
        FinalCheck::Done
    }
    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        out.push(lit);
    }
}

#[test]
fn an_assumption_guarded_lemma_carries_the_assumption_artifact() {
    let (_session, snapshot, ids) = query(2);
    let leaves = [
        scoped_leaf(&snapshot, &[ids[0]]),
        scoped_leaf(&snapshot, &[ids[1]]),
    ];
    let mut solver = deferring(AssumptionLemma { fired: false });
    for v in [0u32, 1] {
        solver.new_var();
        solver.set_theory_var(Var(v));
    }
    admit_leaves(&mut solver, &snapshot, &leaves);
    let a = Var(0).pos();
    assert_eq!(solver.solve(&[a], &mut never()), SolveResult::Sat);
    assert_eq!(
        solver.reasons[Var(1).index()].artifact(),
        solver.assumption_artifact,
        "the assumption-guarded lemma must rest on the assumption artifact, not the local scaffolding"
    );
}
