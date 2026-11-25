use super::*;
use crate::certify::{TransientCertificateSink, TransientEvidence};
use crate::engine::sat::certificate::ProofPolicy;
use crate::engine::sat::clause::Kind;
use crate::engine::theory::NoTheory;
use crate::query::CheckLimits;
use crate::session::Session;

#[derive(Default)]
struct EpochSink(u64);

thread_local! {
    static HELD_STORES: std::cell::RefCell<Vec<(Vec<Lit>, ArtifactId)>> = const { std::cell::RefCell::new(Vec::new()) };
    static DELETED_TRANSIENT: std::cell::RefCell<Vec<(Vec<Lit>, ArtifactId)>> = const { std::cell::RefCell::new(Vec::new()) };
}

impl TransientCertificateSink for EpochSink {
    type Failure = std::convert::Infallible;
    const CHECK_TRANSIENT: bool = false;
    fn check_transient(&mut self, _: TransientEvidence) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl ProofPolicy for EpochSink {
    type ProofClauses = crate::engine::sat::certificate::NoLrat;
    const CAPTURE_ROOTS: bool = true;
    fn record_storage_mutation(&mut self) {
        self.0 += 1;
    }
    fn has_transient_store(&self, body: &[Lit], artifact: ArtifactId) -> bool {
        assert!(
            body.windows(2).all(|pair| pair[0] <= pair[1]),
            "deletion queries use the canonical sorted store key"
        );
        HELD_STORES.with(|held| {
            held.borrow()
                .iter()
                .any(|(raw, id)| raw == body && *id == artifact)
        })
    }
    fn transient_clause_deleted(&mut self, body: &[Lit], artifact: ArtifactId) {
        HELD_STORES.with(|held| {
            let mut held = held.borrow_mut();
            if let Some(index) = held
                .iter()
                .position(|(raw, id)| raw == body && *id == artifact)
            {
                held.remove(index);
            }
        });
        DELETED_TRANSIENT.with(|events| events.borrow_mut().push((body.to_vec(), artifact)));
    }
}

fn populated() -> Solver<NoTheory, EpochSink> {
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    for _ in 0..9 {
        solver.new_var();
    }
    // Leave enough live arena payload that this single-deletion test does not also collect.
    for _ in 0..30 {
        assert!(solver.add_clause(&[Var(6).pos(), Var(7).pos(), Var(8).pos()]));
    }
    solver
}

#[test]
fn mutation_epoch_admits_variables_units_binaries_and_longs() {
    let mut solver = populated();
    let epoch = solver.certificate.0;
    let a = solver.new_var();
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    solver.set_theory_var(a);
    assert_eq!(solver.certificate.0, epoch + 1);
    solver.set_theory_var(a);
    assert_eq!(
        solver.certificate.0,
        epoch + 1,
        "an unchanged theory registration is not a new producer"
    );
    let epoch = solver.certificate.0;
    assert!(solver.add_clause(&[a.pos(), Var(0).pos()]));
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    assert!(solver.add_clause(&[a.pos(), Var(1).pos(), Var(2).pos()]));
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let artifact = solver
        .admit_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::Local,
            )
            .unwrap(),
        )
        .unwrap();
    assert!(solver
        .add_clause_with_artifact(&[Var(3).pos()], artifact)
        .unwrap());
    assert_eq!(
        solver.certificate.0,
        epoch + 3,
        "stored unit, assignment and propagation each count"
    );
    assert_eq!(solver.units.len(), 1);
}

#[test]
fn mutation_epoch_delete_clause_and_reduce_explanation_are_distinct_reached_sites() {
    let mut solver = populated();
    let clause = solver.originals.pop().unwrap();
    let epoch = solver.certificate.0;
    solver.delete_clause(clause);
    assert!(solver.arena.is_deleted(clause));
    assert_eq!(
        solver.certificate.0,
        epoch + 1,
        "watched delete_clause bumps"
    );
    let explanation = solver.arena.alloc(
        &[Var(0).pos(), Var(1).pos(), Var(2).pos()],
        Kind::Explanation,
        0,
        ArtifactId::LOCAL,
    );
    solver.explanations.push(explanation);
    assert!(!solver.is_locked(explanation));
    let epoch = solver.certificate.0;
    solver.reduce();
    assert!(solver.arena.is_deleted(explanation));
    assert!(solver.explanations.is_empty());
    assert_eq!(solver.stats.reductions, 1);
    assert_eq!(
        solver.certificate.0,
        epoch + 1,
        "direct explanation-loop deletion bumps without another mutation"
    );
}

#[test]
fn mutation_epoch_reduction_deletes_real_learned_clauses() {
    let mut solver = populated();
    for glue in 21..25 {
        solver.add_learnt_clause(
            &[Var(0).pos(), Var(1).pos(), Var(2).pos()],
            glue,
            ArtifactId::LOCAL,
        );
    }
    let clauses = solver.learnts.clone();
    let epoch = solver.certificate.0;
    solver.reduce();
    let deleted = clauses
        .iter()
        .filter(|&&c| solver.arena.is_deleted(c))
        .count();
    assert_eq!(deleted, 3);
    assert_eq!(solver.certificate.0, epoch + deleted as u64);
}

#[test]
fn mutation_epoch_purge_deletes_both_watched_and_unwatched_clauses() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    for explanation in [false, true] {
        let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
        let first = solver.begin_retained_check(&snapshot, &control).unwrap();
        let activation = solver
            .prepare_retained_transaction(&snapshot, &first, &control)
            .unwrap()
            .activation
            .to_vec();
        let vars: Vec<_> = (0..3).map(|_| solver.new_var()).collect();
        let query = solver
            .admit_guarded_artifact(
                &snapshot,
                ArtifactMeta::new(
                    PassDiscipline::SingleQuery,
                    ProvenanceSet::for_local_scaffolding(&snapshot),
                    ValidityContext::SingleQuery(
                        crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                    ),
                )
                .unwrap(),
            )
            .unwrap();
        let mut body: Vec<_> = vars.iter().map(|v| v.pos()).collect();
        body.extend(activation.iter().map(|&lit| !lit));
        let clause = solver.arena.alloc(
            &body,
            if explanation {
                Kind::Explanation
            } else {
                Kind::Learnt
            },
            20,
            query,
        );
        if explanation {
            solver.explanations.push(clause);
        } else {
            solver.learnts.push(clause);
            solver.watch_clause(clause);
        }
        // Typed storage fixture; native census, classification, and purge execute unchanged.
        let (_, census, retirement) = solver
            .inspect_retained_state(&snapshot, false, &[], &mut || Ok(()))
            .unwrap();
        assert_eq!(census.counts.long_clauses, 1);
        assert!(retirement.expires(query));
        let epoch = solver.certificate.0;
        solver
            .purge_retained_consumers(&retirement, &control)
            .unwrap();
        assert!(solver.arena.is_deleted(clause));
        assert!(solver.learnts.is_empty() && solver.explanations.is_empty());
        assert_eq!(
            solver.certificate.0,
            epoch + 1,
            "purge lane explanation={explanation} must bump independently"
        );
    }
}

#[test]
fn mutation_epoch_reason_replacement_backtrack_and_compaction_bump() {
    let mut solver = populated();
    solver.new_level();
    let epoch = solver.certificate.0;
    solver.assign(Var(0).pos(), Reason::DECISION);
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    solver.backtrack(0);
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    solver.collect_garbage();
    assert_eq!(solver.certificate.0, epoch + 1);
    assert_eq!(solver.originals.len(), 30);
}

#[test]
fn mutation_epoch_purge_binary_unit_and_unassigned_reason_bump_separately() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    let first = solver.begin_retained_check(&snapshot, &control).unwrap();
    solver
        .prepare_retained_transaction(&snapshot, &first, &control)
        .unwrap();
    let query = solver
        .admit_guarded_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::SingleQuery(
                    crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                ),
            )
            .unwrap(),
        )
        .unwrap();
    let (_, _, retirement) = solver
        .inspect_retained_state(&snapshot, false, &[query], &mut || Ok(()))
        .unwrap();
    assert!(retirement.expires(query));
    for lane in 0..3 {
        let a = solver.new_var();
        let b = solver.new_var();
        match lane {
            0 => solver.add_binary(a.pos(), b.pos(), query),
            1 => solver.units.push(crate::engine::sat::UnitClause {
                lit: a.pos(),
                kind: Kind::Original,
                artifact: query,
            }),
            2 => solver.reasons[a.index()] = Reason::unit(query),
            _ => unreachable!(),
        }
        let epoch = solver.certificate.0;
        solver
            .purge_retained_consumers(&retirement, &control)
            .unwrap();
        assert_eq!(
            solver.certificate.0,
            epoch + if lane == 0 { 2 } else { 1 },
            "typed physical deletion/replacement lane={lane}"
        );
        assert!(solver
            .bins
            .iter()
            .all(|edges| edges.iter().all(|edge| edge.artifact != query)));
        assert!(solver.units.is_empty());
        assert_eq!(solver.reasons[a.index()], Reason::DECISION);
    }
}

#[test]
fn mutation_epoch_selector_unit_replacement_and_root_reason_release_bump() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    let first = solver.begin_retained_check(&snapshot, &control).unwrap();
    solver
        .prepare_retained_transaction(&snapshot, &first, &control)
        .unwrap();
    let query = solver.retained.as_ref().unwrap().query.as_ref().unwrap().1;
    assert!(solver.add_clause(&[query.neg()]));
    // A retained administrative unit copy already exists when a selector is retired again.
    solver.units.push(crate::engine::sat::UnitClause {
        lit: query.neg(),
        kind: Kind::Original,
        artifact: ArtifactId::LOCAL,
    });
    let next = solver.begin_retained_check(&snapshot, &control).unwrap();
    let mut context = solver.retained.take().unwrap();
    let epoch = solver.certificate.0;
    solver
        .transition_retained(&mut context, &snapshot, &next)
        .unwrap();
    assert_eq!(
        solver.certificate.0,
        epoch + 4,
        "unit deletion, replacement admission, reason replacement, new selector"
    );
    assert_eq!(
        solver
            .units
            .iter()
            .filter(|unit| unit.lit == query.neg())
            .count(),
        1
    );
    assert_eq!(
        solver.reasons[query.index()],
        Reason::unit(ArtifactId::LOCAL)
    );
    solver.retained = Some(context);
    let epoch = solver.certificate.0;
    solver.reduce();
    assert_eq!(solver.certificate.0, epoch + 1);
}

#[test]
fn mutation_epoch_boolean_propagation_replaces_physical_reasons() {
    let mut solver = populated();
    solver.add_binary(Var(0).neg(), Var(1).pos(), ArtifactId::LOCAL);
    solver.new_level();
    solver.assign(Var(0).pos(), Reason::DECISION);
    let epoch = solver.certificate.0;
    assert!(solver.propagate().is_none());
    assert_eq!(solver.value(Var(1).pos()), LBool::True);
    assert!(matches!(solver.reasons[1].kind(), ReasonKind::Binary(_)));
    assert_eq!(solver.certificate.0, epoch + 1);
    let epoch = solver.certificate.0;
    assert!(solver.propagate().is_none());
    assert_eq!(solver.certificate.0, epoch);
}

struct Explanation;
impl Theory for Explanation {
    type IncompleteReason = bool;
    fn push_level(&mut self) {}
    fn pop_levels(&mut self, _: u32) {}
    fn assert_lits(&mut self, _: &[Lit], _: &mut crate::engine::theory::TheoryCtx<'_>) {}
    fn final_check(
        &mut self,
        _: &mut crate::engine::theory::TheoryCtx<'_>,
    ) -> crate::engine::theory::FinalCheck<bool> {
        crate::engine::theory::FinalCheck::Done
    }
    fn explain(&mut self, _: Lit, out: &mut Vec<Lit>) {
        out.push(Var(0).pos());
    }
}

#[test]
fn mutation_epoch_native_explanation_admission_and_reason_replacement_bump() {
    for cached in [false, true] {
        let mut solver = Solver::new_with_certificate(Explanation, EpochSink::default());
        solver.new_var();
        solver.new_var();
        solver.new_level();
        solver.assign(Var(0).pos(), Reason::DECISION);
        solver.assign(Var(1).pos(), Reason::theory(ArtifactId::LOCAL));
        let epoch = solver.certificate.0;
        solver.explain_var(Var(1), cached).unwrap();
        assert_eq!(
            solver.certificate.0,
            epoch + 2,
            "native explanation allocation/cache and reason replacement cached={cached}"
        );
        assert!(!solver.reasons[1].is_theory());
        assert_eq!(solver.explanations.len(), usize::from(!cached));
    }
}

#[test]
fn purge_signals_transient_deletion_on_both_native_clause_paths() {
    DELETED_TRANSIENT.with(|events| events.borrow_mut().clear());
    mutation_epoch_purge_deletes_both_watched_and_unwatched_clauses();
    DELETED_TRANSIENT.with(|events| {
        let events = events.take();
        assert_eq!(
            events.len(),
            2,
            "watched and unwatched purge each signal once"
        );
        for (body, artifact) in events {
            assert!(
                !artifact.is_local(),
                "query-scoped transient storage reached"
            );
            assert!(body.windows(2).all(|pair| pair[0] <= pair[1]));
        }
    });
}

#[test]
fn mutation_epoch_purge_replaces_an_assigned_trail_reason() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    let issued = solver.begin_retained_check(&snapshot, &control).unwrap();
    solver
        .prepare_retained_transaction(&snapshot, &issued, &control)
        .unwrap();
    let query = solver
        .admit_guarded_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::SingleQuery(
                    crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                ),
            )
            .unwrap(),
        )
        .unwrap();
    let (_, _, retirement) = solver
        .inspect_retained_state(&snapshot, false, &[query], &mut || Ok(()))
        .unwrap();
    assert!(retirement.expires(query));
    let literal = solver
        .retained
        .as_ref()
        .unwrap()
        .query
        .as_ref()
        .unwrap()
        .1
        .neg();
    solver.assign(literal, Reason::unit(query));
    assert!(solver.trail.contains(&literal));
    assert_eq!(solver.value(literal), LBool::True);
    assert_eq!(solver.reasons[literal.var().index()], Reason::unit(query));
    let epoch = solver.certificate.0;
    solver
        .purge_retained_consumers(&retirement, &control)
        .unwrap();
    assert_eq!(solver.certificate.0, epoch + 1);
    assert_eq!(
        solver.reasons[literal.var().index()],
        Reason::unit(ArtifactId::LOCAL)
    );
    assert_eq!(solver.value(literal), LBool::True);
}

#[test]
fn purge_linked_original_binaries_and_units_retires_each_physical_store_once() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    let first = solver.begin_retained_check(&snapshot, &control).unwrap();
    solver
        .prepare_retained_transaction(&snapshot, &first, &control)
        .unwrap();
    let query = solver
        .admit_guarded_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(&snapshot),
                ValidityContext::SingleQuery(
                    crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
                ),
            )
            .unwrap(),
        )
        .unwrap();
    let (_, _, retirement) = solver
        .inspect_retained_state(&snapshot, false, &[query], &mut || Ok(()))
        .unwrap();
    assert!(retirement.expires(query));
    let a = solver.new_var();
    let b = solver.new_var();
    let binary = vec![a.pos(), b.pos()];
    let unit = vec![a.pos()];
    for _ in 0..2 {
        solver.add_binary(a.pos(), b.pos(), query);
        solver.units.push(crate::engine::sat::UnitClause {
            lit: a.pos(),
            kind: Kind::Original,
            artifact: query,
        });
        HELD_STORES.with(|held| {
            held.borrow_mut()
                .extend([(binary.clone(), query), (unit.clone(), query)])
        });
    }
    assert_eq!(
        solver.bins.iter().map(|edges| edges.len()).sum::<usize>(),
        4
    );
    assert_eq!(solver.units.len(), 2);
    DELETED_TRANSIENT.with(|events| events.borrow_mut().clear());
    solver
        .purge_retained_consumers(&retirement, &control)
        .unwrap();
    HELD_STORES.with(|held| assert!(held.borrow().is_empty()));
    DELETED_TRANSIENT.with(|events| {
        let events = events.borrow();
        assert_eq!(
            events
                .iter()
                .filter(|(body, id)| *body == binary && *id == query)
                .count(),
            2
        );
        assert_eq!(
            events
                .iter()
                .filter(|(body, id)| *body == unit && *id == query)
                .count(),
            2
        );
        assert_eq!(events.len(), 4);
    });
    assert!(solver.units.is_empty());
    assert!(solver.bins.iter().all(|edges| edges.len() == 0));
}

#[test]
fn semantic_retirement_purge_preserves_unselected_physical_slots() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut solver = Solver::new_with_certificate(NoTheory, EpochSink::default());
    let first = solver.begin_retained_check(&snapshot, &control).unwrap();
    solver
        .prepare_retained_transaction(&snapshot, &first, &control)
        .unwrap();
    let (_, _, retirement) = solver
        .inspect_retained_state(&snapshot, false, &[], &mut || Ok(()))
        .unwrap();
    assert!(!retirement.expires(ArtifactId::LOCAL));
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    let mut selected = crate::engine::hash::FxHashSet::default();
    let mut removed = Vec::new();
    let mut preserved = Vec::new();
    for (role, kind) in [Kind::Original, Kind::Learnt, Kind::Explanation]
        .into_iter()
        .enumerate()
    {
        for occurrence in 0..2 {
            let clause =
                solver
                    .arena
                    .alloc(&[a.pos(), b.pos(), c.pos()], kind, 20, ArtifactId::LOCAL);
            match role {
                0 => {
                    solver.originals.push(clause);
                    solver.watch_clause(clause);
                }
                1 => {
                    solver.learnts.push(clause);
                    solver.watch_clause(clause);
                }
                _ => solver.explanations.push(clause),
            }
            if occurrence == 1 {
                selected.insert(CheckedOccurrenceSource::Long {
                    role: role as u8,
                    reference: clause,
                });
                removed.push(clause);
            } else {
                preserved.push(clause);
            }
        }
    }
    for _ in 0..2 {
        solver.add_binary(a.pos(), b.pos(), ArtifactId::LOCAL);
    }
    for bucket in [a.pos(), b.pos()] {
        selected.insert(CheckedOccurrenceSource::Binary { bucket, slot: 1 });
    }
    for kind in [Kind::Original, Kind::Learnt, Kind::Original] {
        solver.units.push(crate::engine::sat::UnitClause {
            lit: c.pos(),
            kind,
            artifact: ArtifactId::LOCAL,
        });
    }
    selected.insert(CheckedOccurrenceSource::Unit {
        slot: 1,
        role: Kind::Learnt as u8,
    });
    HELD_STORES.with(|held| {
        *held.borrow_mut() = vec![
            (vec![a.pos(), b.pos()], ArtifactId::LOCAL),
            (vec![c.pos()], ArtifactId::LOCAL),
        ];
    });
    DELETED_TRANSIENT.with(|events| events.borrow_mut().clear());
    solver
        .purge_selected_consumers(&retirement, &control, |source| selected.contains(&source))
        .unwrap();
    for clause in removed {
        assert!(solver.arena.is_deleted(clause));
    }
    for clause in preserved {
        assert!(!solver.arena.is_deleted(clause));
    }
    assert_eq!(solver.originals.len(), 1);
    assert_eq!(solver.learnts.len(), 1);
    assert_eq!(solver.explanations.len(), 1);
    assert_eq!(solver.bins[a.pos().index()].len(), 1);
    assert_eq!(solver.bins[b.pos().index()].len(), 1);
    assert_eq!(solver.units.len(), 2);
    assert!(solver.units.iter().all(|unit| unit.kind == Kind::Original));
    HELD_STORES.with(|held| assert!(held.borrow().is_empty()));
    DELETED_TRANSIENT.with(|events| {
        let events = events.borrow();
        assert_eq!(events.iter().filter(|(body, _)| body.len() == 1).count(), 1);
        assert_eq!(events.iter().filter(|(body, _)| body.len() == 2).count(), 1);
        assert_eq!(events.iter().filter(|(body, _)| body.len() == 3).count(), 2);
        assert_eq!(events.len(), 4);
    });
}
