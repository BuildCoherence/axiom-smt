use super::*;
use crate::engine::theory::NoTheory;
use crate::query::{CheckLimits, ScopeIdentity};
use crate::session::Session;

#[test]
fn retained_selector_view_extra_live_scope_rejects_cardinality() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
    let context = solver.retained.as_mut().unwrap();
    context.live.push(context.live[0].clone());
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidRetainedContext)
    ));
}

#[test]
fn retained_selector_view_live_binding_mismatch_rejects_before_membership() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
    let context = solver.retained.as_mut().unwrap();
    context.live[2].1 = context.query.as_ref().unwrap().1;
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

fn scoped_solver(depth: usize) -> (Session, QuerySnapshot, Solver<NoTheory>, RetainedCheckId) {
    let mut session = Session::new();
    session.push(depth - 1).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    (session, snapshot, solver, transaction)
}

#[test]
fn retained_selector_view_permuted_live_lineage_keeps_ordered_activation() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(64);
    let original = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    solver.retained.as_mut().unwrap().live.reverse();
    let permuted = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    assert!(permuted.same_check(&original));
    assert_eq!(permuted.activation(), original.activation());
}

#[test]
fn retained_selector_view_duplicate_live_scope_cannot_cover_missing_ancestor() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
    let context = solver.retained.as_mut().unwrap();
    context.live[3] = context.live[0].clone();
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn retained_selector_view_real_foreign_live_token_rejects_equal_scope_id() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
    let mut foreign = Session::new();
    let alien = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
    let context = solver.retained.as_mut().unwrap();
    assert_eq!(context.live[0].0.scope_id(), alien.scope().id);
    context.live[0].0 = ScopeToken::for_snapshot(&alien);
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn retained_selector_view_partial_transition_defers_lineage_membership() {
    let (mut session, snapshot, mut solver, _transaction) = scoped_solver(8);
    session.pop(7).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let transaction = solver.issue_retained_check(&next).unwrap();
    let view = solver.checked_selector_view(&next, &transaction).unwrap();
    assert_eq!(view.activation().len(), 1);
    assert!(view.same_transaction(&solver.checked_selector_view(&next, &transaction).unwrap()));
    assert_ne!(snapshot.scope().id, next.scope().id);
}

#[test]
fn retained_selector_lineage_identity_keeps_owner_id_and_depth_checks() {
    let (_session, snapshot, _solver, _transaction) = scoped_solver(8);
    let token = ScopeToken::for_snapshot(&snapshot);
    let identity = snapshot.scope();
    assert!(token.matches_lineage_identity(identity.owner, identity.id, identity.depth));
    let mut foreign = Session::new();
    let alien = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(!token.matches_lineage_identity(alien.scope().owner, identity.id, identity.depth));
    assert!(!token.matches_lineage_identity(
        identity.owner,
        identity.parent.as_ref().unwrap().id,
        identity.depth
    ));
    assert!(!token.matches_lineage_identity(identity.owner, identity.id, identity.depth - 1));
}

#[test]
fn retained_selector_view_equal_scope_id_at_another_depth_rejects() {
    for deeper in [false, true] {
        let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
        let lineage = snapshot.scope();
        let parent = lineage.ancestor_at(if deeper { 3 } else { 1 }).unwrap();
        let context = solver.retained.as_mut().unwrap();
        let id = context.live[3].0.scope_id();
        assert_eq!(lineage.ancestor_at(3).unwrap().id, id);
        let moved = ScopeIdentity::new(lineage.owner, id, Some(parent.clone()));
        assert_eq!(moved.depth, if deeper { 4 } else { 2 });
        context.live[3].0 = ScopeToken::from_identity(moved);
        assert!(matches!(
            solver.checked_selector_view(&snapshot, &transaction),
            Err(ArtifactError::InvalidPhysicalGuard)
        ));
    }
}

#[test]
fn retained_selector_view_later_foreign_duplicate_keeps_earlier_witness() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(3);
    let mut foreign = Session::new();
    let alien = foreign.prepare_query(&[], CheckLimits::default()).unwrap();
    let context = solver.retained.as_mut().unwrap();
    let leaf = context.live[2].0.scope_id();
    assert_eq!(context.live[0].0.scope_id(), alien.scope().id);
    context.live[2] = (ScopeToken::for_snapshot(&alien), context.live[0].1);
    context.scopes.remove(&leaf);
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidRetainedContext)
    ));
}

#[test]
fn retained_selector_view_partial_transition_keeps_live_binding_check() {
    let (mut session, _snapshot, mut solver, _transaction) = scoped_solver(8);
    session.pop(3).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let transaction = solver.issue_retained_check(&next).unwrap();
    let context = solver.retained.as_mut().unwrap();
    context.live[6].1 = context.live[5].1;
    assert!(matches!(
        solver.checked_selector_view(&next, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn retained_selector_view_scope_ids_unequal_to_depths_keep_lineage_witnesses() {
    let mut session = Session::new();
    session.push(2).unwrap();
    session.pop(2).unwrap();
    session.push(3).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_ne!(snapshot.scope().id, snapshot.scope().depth as u64);
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    assert_eq!(view.activation().len(), 5);
    solver.retained.as_mut().unwrap().live.swap(1, 3);
    let permuted = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    assert!(permuted.same_check(&view));
}

#[test]
fn retained_selector_view_missing_live_scope_rejects_cardinality() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(8);
    solver.retained.as_mut().unwrap().live.remove(3);
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidRetainedContext)
    ));
}

#[test]
fn retained_selector_projection_rejects_negative_scope_and_query_values() {
    for query in [false, true] {
        let (_session, snapshot, mut solver, transaction) = scoped_solver(3);
        let context = solver.retained.as_ref().unwrap();
        let var = if query {
            context.query.as_ref().unwrap().1
        } else {
            context.live[0].1
        };
        solver.values[var.neg().index()] = LBool::True;
        solver.values[var.pos().index()] = LBool::False;
        assert!(matches!(
            solver.checked_selector_view(&snapshot, &transaction),
            Err(ArtifactError::InvalidPhysicalGuard)
        ));
    }
}

#[test]
fn retained_projection_and_state_reject_invalid_retired_selector() {
    for out_of_bounds in [false, true] {
        let (_session, snapshot, mut solver, transaction) = scoped_solver(3);
        let var = if out_of_bounds {
            Var(u32::MAX)
        } else {
            solver.new_var()
        };
        solver
            .retained
            .as_mut()
            .unwrap()
            .retired_selectors
            .insert(var);
        assert!(matches!(
            solver.checked_selector_view(&snapshot, &transaction),
            Err(ArtifactError::InvalidPhysicalGuard)
        ));
        assert!(matches!(
            solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidSelector
            ))
        ));
    }
}

#[test]
fn retained_raw_projection_rejects_inactive_and_wrong_named_guards_independently() {
    use crate::engine::artifact::PhysicalGuards;
    for inactive in [false, true] {
        let (_session, snapshot, mut solver, transaction) = scoped_solver(3);
        let context = solver.retained.as_ref().unwrap();
        let required = context.live[0].1;
        let wrong = context.live[1].1;
        let (guard, raw) = if inactive {
            let retired = solver.new_var();
            solver.freeze_var(retired);
            solver
                .retained
                .as_mut()
                .unwrap()
                .retired_selectors
                .insert(retired);
            (retired.neg(), retired.neg())
        } else {
            (required.neg(), wrong.neg())
        };
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(vec![guard]).unwrap());
        let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
        assert!(matches!(
            solver.bind_checked_raw_emission(&snapshot, &transaction, &[raw], artifact),
            Err(ArtifactError::InvalidPhysicalGuard)
        ));
    }
}

#[test]
fn retained_state_rejects_missing_ancestry_and_root_source_evidence() {
    for damage in 0..5 {
        let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
        let root = solver.new_var().pos();
        let other = solver.new_var().pos();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
        solver.add_clause_with_artifact(&[root], artifact).unwrap();
        solver
            .inspect_retained_state(&snapshot, true, &[], &mut || Ok(()))
            .unwrap();
        let context = solver.retained.as_mut().unwrap();
        match damage {
            0 => {
                context.root_justifications.remove(&root);
            }
            1 => context.root_justifications.get_mut(&root).unwrap().ancestry = None,
            2 => {
                context.root_justifications.get_mut(&root).unwrap().source = vec![root, root].into()
            }
            3 => {
                context.root_justifications.get_mut(&root).unwrap().source =
                    vec![root, !other].into()
            }
            4 => solver.reasons[root.var().index()] = super::super::Reason::binary(other, artifact),
            _ => unreachable!(),
        }
        assert!(
            matches!(
                solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidRoot
                ))
            ),
            "damage {damage}"
        );
    }
}

#[test]
fn retained_state_rejects_unused_frozen_slot_length_without_later_checks() {
    let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
    solver.frozen.push(false);
    let before = solver.preview_readback_for_test();
    assert!(matches!(
        solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidRoot
        ))
    ));
    assert!(solver.preview_readback_for_test() == before);
}

#[test]
fn retained_state_rejects_duplicate_selector_with_matched_bindings_and_assumptions() {
    let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
    let context = solver.retained.as_mut().unwrap();
    let scope = context.live[0].1;
    context.query.as_mut().unwrap().1 = scope;
    *context.assumptions.last_mut().unwrap() = scope.pos();
    let before = solver.preview_readback_for_test();
    assert!(matches!(
        solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidSelector
        ))
    ));
    assert!(solver.preview_readback_for_test() == before);
}

#[test]
fn retained_state_accepts_two_literal_long_storage_boundary() {
    let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
    let a = solver.new_var().pos();
    let b = solver.new_var().pos();
    let c = solver.new_var().pos();
    solver.add_clause(&[a, b, c]);
    let reference = solver.originals[0];
    solver.arena.data[reference as usize] = Lit(2);
    solver
        .inspect_retained_state(&snapshot, true, &[], &mut || Ok(()))
        .unwrap();
}

#[test]
fn retained_state_rejects_duplicate_and_inconsistent_root_assignments_independently() {
    for damage in 0..4 {
        let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
        let root = solver.new_var().pos();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap();
        let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
        solver.add_clause_with_artifact(&[root], artifact).unwrap();
        solver
            .inspect_retained_state(&snapshot, true, &[], &mut || Ok(()))
            .unwrap();
        match damage {
            0 => {
                solver.trail.push(root);
                solver.qhead = solver.trail.len();
            }
            1 => solver.values[root.0 as usize] = LBool::False,
            2 => solver.values[(!root).0 as usize] = LBool::True,
            3 => solver.levels[root.var().index()] = 1,
            _ => unreachable!(),
        }
        let before = solver.preview_readback_for_test();
        assert!(
            matches!(
                solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidRoot
                ))
            ),
            "damage {damage}"
        );
        assert!(solver.preview_readback_for_test() == before);
    }
}

#[test]
fn retained_state_rejects_each_untrailed_value_independently() {
    for negative in [false, true] {
        let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
        let unused = solver.new_var();
        let lit = if negative { unused.neg() } else { unused.pos() };
        solver.values[lit.0 as usize] = LBool::True;
        let before = solver.preview_readback_for_test();
        assert!(matches!(
            solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidRoot
            ))
        ));
        assert!(solver.preview_readback_for_test() == before);
    }
}

#[test]
fn retained_state_rejects_deleted_watch_bounds_and_moved_second_bucket_independently() {
    for deleted in [false, true] {
        let (_session, snapshot, mut solver, _transaction) = scoped_solver(1);
        let a = solver.new_var().pos();
        let b = solver.new_var().pos();
        let c = solver.new_var().pos();
        solver.add_clause(&[a, b, c]);
        let reference = solver.originals[0];
        if deleted {
            solver.delete_clause(reference);
        }
        solver
            .inspect_retained_state(&snapshot, true, &[], &mut || Ok(()))
            .unwrap();
        if deleted {
            solver.watches[a.index()][0].blocker = Lit(u32::MAX);
        } else {
            let watch = solver.watches[b.index()].pop().unwrap();
            solver.watches[c.index()].push(watch);
        }
        let before = solver.preview_readback_for_test();
        assert!(matches!(
            solver.inspect_retained_state(&snapshot, true, &[], &mut || Ok(())),
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidRoot
            ))
        ));
        assert!(solver.preview_readback_for_test() == before);
    }
}

#[derive(Default)]
struct QueryTerminalSink(Option<crate::engine::sat::certificate::SearchTerminal>);

impl crate::certify::TransientCertificateSink for QueryTerminalSink {
    type Failure = crate::certify::TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    fn check_transient(
        &mut self,
        _: crate::certify::TransientEvidence,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl crate::engine::sat::certificate::ProofPolicy for QueryTerminalSink {
    type ProofClauses = crate::engine::sat::certificate::NoLrat;
    const CAPTURE_ROOTS: bool = true;
    fn record_search_terminal(&mut self, event: crate::engine::sat::certificate::SearchTerminal) {
        assert!(self.0.replace(event).is_none());
    }
    fn search_terminal(&self) -> Option<&crate::engine::sat::certificate::SearchTerminal> {
        self.0.as_ref()
    }
}

#[test]
fn retained_terminal_view_accepts_native_falsified_current_query_guard() {
    use crate::engine::artifact::SingleQueryKey;
    let mut session = Session::new();
    let falsity = session.bool_const(false).unwrap();
    let assertion = session.assert(falsity, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new_with_certificate(NoTheory, QueryTerminalSink::default());
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    assert_eq!(activation.len(), 2);
    let scope = activation[0].var();
    let query = activation[1].var();
    let context = solver.retained.as_ref().unwrap();
    assert_eq!(context.query_ordinal, transaction.ordinal);
    assert_eq!(context.query_ordinal, context.next_transaction);
    let source = solver
        .admit_guarded_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
            )
            .unwrap(),
        )
        .unwrap();
    assert!(solver.add_clause_with_artifact(&[], source).unwrap());
    solver.assumptions = activation.clone();
    // Inspect the native report before solve() backtracks an UNSAT search to zero.
    assert!(matches!(
        solver.search(&mut || false),
        crate::engine::sat::SearchResult::Unsat
    ));
    assert_eq!(solver.value(query.neg()), LBool::True);
    assert_eq!(solver.level(query.neg()), 1);
    for assumption in &activation[..activation.len() - 1] {
        assert_eq!(solver.value(!*assumption), LBool::False);
    }
    let event = solver.certificate.0.as_ref().unwrap();
    assert!(event.is_assumption_failure());
    assert!(transaction.matches_consuming_issuer(event.issuer()));
    assert_eq!(event.assumptions(), activation.as_slice());
    assert_eq!(event.raw(), &[query.neg(), scope.neg()]);
    assert_eq!(event.source(), source);
    assert_eq!(solver.reasons[query.index()].artifact(), source);
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    let terminal = solver.current_terminal_view(&snapshot, event).unwrap();
    assert_eq!(terminal.activation(), activation.as_slice());
    assert!(terminal.active_guard(query.neg()));
}

#[test]
fn retained_held_view_reused_across_variable_introduction() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        1
    );
    for _ in 0..8 {
        solver.new_var();
        let reused = solver
            .checked_selector_view_held(&snapshot, &transaction)
            .unwrap();
        assert!(Arc::ptr_eq(&held, &reused));
    }
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        1
    );
    // The held view's limit is frozen at construction; the live frontier outgrows it.
    assert!(solver.num_vars() > held.limit());
    // The emission bound is read live, not from the held view's frozen limit.
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
    solver
        .bind_checked_raw_emission(
            &snapshot,
            &transaction,
            &[Var(10).pos(), Var(11).pos()],
            artifact,
        )
        .unwrap();
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        1
    );
}

#[test]
fn retained_held_view_rebuilds_across_pop_and_transition() {
    let (mut session, snapshot, mut solver, first) = scoped_solver(8);
    let held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    assert_eq!(solver.retained.as_ref().unwrap().phase, 1);
    session.pop(7).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second = solver.issue_retained_check(&next).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &next, &second)
        .unwrap();
    solver.retained = Some(context);
    assert_eq!(solver.retained.as_ref().unwrap().phase, 2);
    let rebuilt = solver.checked_selector_view_held(&next, &second).unwrap();
    assert!(!Arc::ptr_eq(&held, &rebuilt));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
    assert_eq!(rebuilt.activation().len(), 2);
    assert_eq!(held.activation().len(), 9);
}

#[test]
fn retained_held_view_rebuilds_across_push_and_transition() {
    let (mut session, snapshot, mut solver, first) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    session.push(1).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second = solver.issue_retained_check(&next).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &next, &second)
        .unwrap();
    solver.retained = Some(context);
    assert!(solver.retained.as_ref().unwrap().phase > 1);
    let rebuilt = solver.checked_selector_view_held(&next, &second).unwrap();
    assert!(!Arc::ptr_eq(&held, &rebuilt));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
    assert_eq!(rebuilt.activation().len(), held.activation().len() + 1);
}

#[test]
fn retained_held_view_rebuilds_with_retired_selector_present() {
    let (mut session, snapshot, mut solver, first) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    session.pop(1).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second = solver.issue_retained_check(&next).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &next, &second)
        .unwrap();
    solver.retained = Some(context);
    let retired = *solver
        .retained
        .as_ref()
        .unwrap()
        .retired_selectors
        .iter()
        .next()
        .unwrap();
    let rebuilt = solver.checked_selector_view_held(&next, &second).unwrap();
    assert!(!Arc::ptr_eq(&held, &rebuilt));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
    assert!(rebuilt.is_selector(retired));
    assert!(!rebuilt.activation().iter().any(|&lit| lit.var() == retired));
}

#[test]
fn retained_held_view_refused_by_foreign_owner_at_use() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    solver.foreign_detach_owner_for_test(&snapshot);
    // The gate re-evaluated at use refuses both the held and the fresh build.
    assert!(solver
        .checked_selector_view_held(&snapshot, &transaction)
        .is_err());
    assert!(solver
        .checked_selector_view(&snapshot, &transaction)
        .is_err());
    let _ = held;
}

#[test]
fn retained_held_view_not_reused_after_transaction_move() {
    let (_session, snapshot, mut solver, first) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    let second = solver.issue_retained_check(&snapshot).unwrap();
    assert!(solver
        .checked_selector_view_held(&snapshot, &first)
        .is_err());
    let moved = solver
        .checked_selector_view_held(&snapshot, &second)
        .unwrap();
    assert!(!Arc::ptr_eq(&held, &moved));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        3
    );
}

#[test]
fn retained_held_view_builds_fresh_above_decision_level_zero() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    let decision = solver.new_var();
    solver.new_level();
    solver.assign(decision.neg(), super::super::Reason::DECISION);
    let fresh = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(!Arc::ptr_eq(&held, &fresh));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
    // The fresh build is not held: back at level zero the original view is live again.
    solver.backtrack(0);
    let reused = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(Arc::ptr_eq(&held, &reused));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
}

#[test]
fn retained_held_view_refused_after_root_selector_unit() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    let selector = solver.retained_query_for_test().unwrap();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
    // The guarded clause simplifies to the unit on its own selector at root.
    solver
        .add_clause_with_artifact(&[selector.neg()], artifact)
        .unwrap();
    assert_eq!(solver.value(selector.neg()), LBool::True);
    assert!(solver
        .checked_selector_view_held(&snapshot, &transaction)
        .is_err());
    assert!(solver
        .checked_selector_view(&snapshot, &transaction)
        .is_err());
    let _ = held;
}

#[test]
fn retained_held_view_phase_stamp_forces_rebuild_after_first_transition() {
    let mut session = Session::new();
    session.push(3).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver.issue_retained_check(&snapshot).unwrap();
    // The pre-transition view is deferred: no activation yet.
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert_eq!(held.activation().len(), 0);
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &snapshot, &transaction)
        .unwrap();
    solver.retained = Some(context);
    // The transition retires no selector, so only the phase stamp invalidates the hold.
    let rebuilt = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(!Arc::ptr_eq(&held, &rebuilt));
    assert_eq!(rebuilt.activation().len(), 5);
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        2
    );
}

// The stamp condition (held_view_live) is pinned: corrupting the binding bumps
// selector_state_stamp, so the held path must rebuild and land on the same typed
// refusal a fresh construction gives, instead of returning the stale held Arc.
#[test]
fn retained_held_view_rebuilds_after_state_stamp_corruption() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    let constructions = solver
        .retained
        .as_ref()
        .unwrap()
        .view_constructions
        .load(Ordering::Relaxed);
    // Corrupt kind 2 rewrites live[0]'s binding to the query variable; the gate is
    // untouched, so only the stamp and the projection can notice.
    solver.corrupt_retained_binding_for_test(2);
    let fresh = solver.checked_selector_view(&snapshot, &transaction);
    assert!(matches!(fresh, Err(ArtifactError::InvalidPhysicalGuard)));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        constructions + 1
    );
    assert!(matches!(
        solver.checked_selector_view_held(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        constructions + 2
    );
}

// At level zero, in the same phase, a root trail shorter than the one the held view last
// examined (test-only truncation; production cannot reach it) is an unexamined state: the
// held view is not reused and a fresh one is constructed and held.
#[test]
fn retained_held_view_rebuilds_when_the_root_trail_is_shorter_than_examined() {
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let held = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    let x = solver.new_var();
    solver
        .add_clause_with_artifact(&[x.pos()], ArtifactId::LOCAL)
        .unwrap();
    let again = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(std::sync::Arc::ptr_eq(&held, &again));
    let constructions = solver
        .retained
        .as_ref()
        .unwrap()
        .view_constructions
        .load(Ordering::Relaxed);
    // Test-only: shorten the root trail below the examined length and unassign x.
    assert_eq!(solver.trail.last(), Some(&x.pos()));
    solver.trail.pop();
    solver.qhead = solver.trail.len();
    solver.values[x.pos().index()] = LBool::Undef;
    solver.values[x.neg().index()] = LBool::Undef;
    solver.levels[x.index()] = 0;
    let rebuilt = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(!std::sync::Arc::ptr_eq(&held, &rebuilt));
    assert_eq!(
        solver
            .retained
            .as_ref()
            .unwrap()
            .view_constructions
            .load(Ordering::Relaxed),
        constructions + 1
    );
    let reused = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(std::sync::Arc::ptr_eq(&rebuilt, &reused));
}

// Held-path vs fresh construction, compared at every use across scope churn and
// introduced variables: same view or a fresh rebuild the context now holds, never a
// different view, and never a typed refusal where the fresh construction succeeds.
fn assert_held_matches_fresh(
    solver: &mut Solver<NoTheory>,
    snapshot: &QuerySnapshot,
    transaction: &RetainedCheckId,
) -> std::sync::Arc<CheckedSelectorView> {
    let fresh = solver.checked_selector_view(snapshot, transaction).unwrap();
    let held = solver
        .checked_selector_view_held(snapshot, transaction)
        .unwrap();
    assert!(fresh.transaction().same_transaction(held.transaction()));
    assert_eq!(fresh.projection.selectors, held.projection.selectors);
    assert_eq!(fresh.projection.activation, held.projection.activation);
    if let Some(context_held) = solver.retained.as_ref().unwrap().held.as_ref() {
        assert!(
            std::sync::Arc::ptr_eq(&held, context_held),
            "the held path returned a view the context does not hold"
        );
    }
    held
}

// push, check, push, check, pop, check, pop, check, with introduced variables in
// every check: within a check the held Arc is reused; across each scope change and
// transition the held path rebuilds, and every use matches the fresh construction.
#[test]
fn retained_held_view_matches_fresh_across_scope_churn_and_introduced_variables() {
    let (mut session, snapshot, mut solver, first) = scoped_solver(2);

    solver.new_var();
    assert_held_matches_fresh(&mut solver, &snapshot, &first);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &snapshot, &first);

    session.push(1).unwrap();
    let second = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second_transaction = solver.issue_retained_check(&second).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &second, &second_transaction)
        .unwrap();
    solver.retained = Some(context);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &second, &second_transaction);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &second, &second_transaction);

    session.pop(1).unwrap();
    let third = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let third_transaction = solver.issue_retained_check(&third).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &third, &third_transaction)
        .unwrap();
    solver.retained = Some(context);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &third, &third_transaction);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &third, &third_transaction);

    session.pop(1).unwrap();
    let fourth = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let fourth_transaction = solver.issue_retained_check(&fourth).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &fourth, &fourth_transaction)
        .unwrap();
    solver.retained = Some(context);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &fourth, &fourth_transaction);
    solver.new_var();
    assert_held_matches_fresh(&mut solver, &fourth, &fourth_transaction);
}

// A unit learned at the root falsifies a live scope selector: the stale held view is
// never returned (the suffix scan rebuilds, the fresh construction refuses), and a
// further check in the same scope is refused at the transition.
#[test]
fn retained_held_view_refused_when_root_unit_falsifies_live_scope_selector() {
    let (_session, snapshot, mut solver, first) = scoped_solver(2);
    let _held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    let selector = solver.retained.as_ref().unwrap().live[0].1;
    assert_ne!(
        selector,
        solver.retained.as_ref().unwrap().query.as_ref().unwrap().1
    );
    let a = solver.new_var();
    // Root units learned at level zero: a, then [!selector, !a] reduces to the unit
    // on the live scope selector.
    solver
        .add_clause_with_artifact(&[a.pos()], ArtifactId::LOCAL)
        .unwrap();
    solver
        .add_clause_with_artifact(&[selector.neg(), a.neg()], ArtifactId::LOCAL)
        .unwrap();
    assert_eq!(solver.value(selector.neg()), LBool::True);
    assert_eq!(solver.decision_level(), 0);
    assert!(matches!(
        solver.checked_selector_view_held(&snapshot, &first),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &first),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    // Another check in the same scope cannot be transitioned: keeping the scope live
    // while its selector is falsified at the root is refused, so no check
    // authenticates on the stale held view.
    let second = solver.issue_retained_check(&snapshot).unwrap();
    let mut context = solver.retained.take().unwrap();
    assert!(solver
        .transition_retained(&mut context, &snapshot, &second)
        .is_err());
    solver.retained = Some(context);
}

#[test]
fn retained_guard_membership_binary_search_matches_linear_scan() {
    // The production slices are sorted by construction: PhysicalGuards::new sorts
    // and dedups, and the view activation walks the lineage root-first, so the
    // binary-search membership used at the emission must equal the linear scan.
    let mut state = 0x9E3779B97F4A7C15u64;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as u32
    };
    for _ in 0..500 {
        let mut guards: Vec<Lit> = (0..next() % 96)
            .map(|_| {
                let var = Var(next() % 512);
                if next() % 2 == 0 {
                    var.neg()
                } else {
                    var.pos()
                }
            })
            .collect();
        guards.sort_unstable();
        let probes: Vec<Lit> = guards
            .iter()
            .copied()
            .chain((0..256).map(|_| {
                let var = Var(next() % 512);
                if next() % 2 == 0 {
                    var.neg()
                } else {
                    var.pos()
                }
            }))
            .collect();
        for probe in probes {
            assert_eq!(
                guards.contains(&probe),
                guards.binary_search(&probe).is_ok()
            );
        }
    }
    // The real emission slices: the required set from a live view's activation and
    // the guards stored on an admitted artifact.
    let (_session, snapshot, solver, transaction) = scoped_solver(16);
    let view = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap();
    let required: Vec<Lit> = view.activation().iter().map(|lit| !*lit).collect();
    let stored = PhysicalGuards::new(required.clone())
        .unwrap()
        .as_slice()
        .to_vec();
    let absent = Var(4096).neg();
    for probe in required.into_iter().chain(std::iter::once(absent)) {
        assert_eq!(
            stored.contains(&probe),
            stored.binary_search(&probe).is_ok()
        );
    }
}

#[test]
fn retained_view_activation_stays_sorted_by_variable() {
    // The emission's binary search depends on the guard slices and the activation
    // staying sorted; the real view must keep the activation in variable order at
    // every depth the retention context serves.
    for depth in [2, 8, 64, 512] {
        let (_session, snapshot, solver, transaction) = scoped_solver(depth);
        let view = solver
            .checked_selector_view(&snapshot, &transaction)
            .unwrap();
        let activation = view.activation();
        assert!(
            activation.windows(2).all(|pair| pair[0] < pair[1]),
            "depth {depth}: activation out of variable order"
        );
    }
}

#[test]
fn retained_emission_missing_required_guard_refused() {
    // A scoped artifact stores the guard its scope held at admission. Remapping the
    // scope row to another variable changes the required guard; the stored artifact
    // lacks it, so the emission is refused.
    let (_session, snapshot, mut solver, transaction) = scoped_solver(3);
    let (root_scope, root_var) = solver.retained.as_ref().unwrap().live[0].clone();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(root_scope),
    )
    .unwrap();
    let artifact = solver.admit_guarded_artifact(&snapshot, metadata).unwrap();
    assert_eq!(
        solver.artifacts.guards(artifact).unwrap(),
        &[root_var.neg()]
    );
    // Remap the root scope to a fresh variable: the required guard is now the fresh
    // variable's negation, which the stored artifact lacks.
    let remapped = solver.new_var();
    solver.corrupt_retained_selector_role_for_test(remapped, true);
    assert!(matches!(
        solver.bind_checked_raw_emission(&snapshot, &transaction, &[], artifact),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn retained_emission_stored_guard_literal_accepted() {
    // Presenting a live scope's selector in the raw emission is the guarded half
    // of the emission; the stored guard must be found by the new comparison.
    let (_session, snapshot, mut solver, transaction) = scoped_solver(4);
    let (scope, scope_var) = solver.retained.as_ref().unwrap().live[3].clone();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(scope),
    )
    .unwrap();
    let artifact = solver.admit_guarded_artifact(&snapshot, metadata).unwrap();
    assert!(solver
        .bind_checked_raw_emission(&snapshot, &transaction, &[scope_var.neg()], artifact)
        .is_ok());
}

#[test]
fn retained_scoped_metadata_missing_required_guard_refused() {
    // Admitting metadata whose stored guards do not cover the scope it claims is
    // refused, and the new comparison must refuse the same way.
    let (_session, snapshot, mut solver, _transaction) = scoped_solver(4);
    let (scope_a, _var_a) = solver.retained.as_ref().unwrap().live[3].clone();
    let (_scope_b, var_b) = solver.retained.as_ref().unwrap().live[2].clone();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(scope_a),
    )
    .unwrap()
    .with_guards(PhysicalGuards::new(vec![var_b.neg()]).unwrap());
    assert!(matches!(
        solver.admit_artifact(&snapshot, metadata),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn retained_preflight_reuse_scans_stored_single_query_guards() {
    // A snapshot that actually carries a check-sat-assuming query: the admitted
    // SingleQuery artifact is a census root, so the preflight reuse pass scans its
    // stored guards against every assumption the retention context tracks.
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let declaration = session.declare("p", &[], boolean).unwrap();
    let p = session.apply(declaration, &[]).unwrap();
    session.push(4).unwrap();
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let key = crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap();
    let metadata = ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::SingleQuery(key),
    )
    .unwrap();
    let artifact = solver.admit_guarded_artifact(&snapshot, metadata).unwrap();
    let unit = solver.new_var();
    solver.freeze_var(unit);
    solver
        .add_clause_with_artifact(&[unit.pos()], artifact)
        .unwrap();
    assert!(solver
        .inspect_retained_transaction(&snapshot, &transaction, &mut || Ok(()))
        .is_ok());
}

#[test]
fn retained_scope_rows_retire_with_their_scopes() {
    // Successive checks on one owner, each pushing its own scopes: the scopes table
    // must follow the live depth, and the view must stay equal to what a fresh
    // owner builds for the same live scopes.
    let (mut session, snapshot, mut solver, first) = scoped_solver(3);
    let view = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    for round in 1..=4usize {
        session.push(3).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let second = solver.issue_retained_check(&next).unwrap();
        let mut context = solver.retained.take().unwrap();
        solver
            .transition_retained(&mut context, &next, &second)
            .unwrap();
        solver.retained = Some(context);
        // The view is built while this round's scopes are still live; the session
        // pops them only afterwards, so the gate sees a live scope.
        let rebuilt = solver.checked_selector_view_held(&next, &second).unwrap();
        assert!(!rebuilt.same_check(&view));
        // The table follows the live depth, not every scope ever transitioned: the
        // root, the two kept scopes, and this round's three. Earlier rounds' rows
        // are retired, so the length stays at the live depth.
        assert_eq!(
            solver.retained.as_ref().unwrap().scopes.len(),
            6,
            "round {round}"
        );
        // The live projection equals what a fresh owner builds for the same live
        // scopes: same activation length, same active selectors.
        let (_fresh, _fresh_next, _fresh_second, fresh_view) = fresh_owner_at_depth_six();
        let live: Vec<Var> = solver
            .retained
            .as_ref()
            .unwrap()
            .live
            .iter()
            .map(|(_, var)| *var)
            .collect();
        let query_var = solver.retained.as_ref().unwrap().query.as_ref().unwrap().1;
        let live_vars: Vec<Var> = live
            .iter()
            .copied()
            .chain(std::iter::once(query_var))
            .collect();
        assert_eq!(rebuilt.activation().len(), fresh_view.activation().len());
        for var in &live_vars {
            assert!(
                rebuilt.is_selector(*var) && rebuilt.active_guard(var.neg()),
                "round {round}"
            );
        }
        assert_eq!(
            active_selector_count(&rebuilt),
            active_selector_count(&fresh_view),
            "round {round}"
        );
        assert_eq!(active_selector_count(&fresh_view), 7, "round {round}");
        // Every selector that is not a live scope or the query is retired and
        // inactive; the fresh owner carries none of them.
        let live_set: std::collections::HashSet<Var> = live_vars.into_iter().collect();
        let mut retired = 0usize;
        for var in rebuilt.selector_variables() {
            let active = rebuilt.active_guard(var.neg());
            if live_set.contains(&var) {
                assert!(active, "round {round}: live selector {var:?} inactive");
            } else {
                assert!(!active, "round {round}: retired selector {var:?} active");
                retired += 1;
            }
        }
        assert!(retired > 0 || round == 1, "round {round}");
        session.pop(3).unwrap();
    }
}

fn active_selector_count(view: &Arc<CheckedSelectorView>) -> usize {
    view.selector_variables()
        .filter(|var| view.active_guard(var.neg()))
        .count()
}

fn fresh_owner_at_depth_six() -> (
    Solver<NoTheory>,
    crate::query::QuerySnapshot,
    RetainedCheckId,
    Arc<CheckedSelectorView>,
) {
    let (mut session, _snapshot, mut solver, _first) = scoped_solver(3);
    session.push(3).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second = solver.issue_retained_check(&next).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &next, &second)
        .unwrap();
    solver.retained = Some(context);
    let view = solver.checked_selector_view_held(&next, &second).unwrap();
    (solver, next, second, view)
}

#[test]
fn retained_retired_scope_selector_still_refused_after_row_retirement() {
    // A retired scope's row is gone from the scopes table, but the selector is
    // still refused in a raw emission with the same error as before the row
    // existed.
    let (mut session, snapshot, mut solver, first) = scoped_solver(4);
    let (top, top_var) = solver.retained.as_ref().unwrap().live[3].clone();
    let held = solver
        .checked_selector_view_held(&snapshot, &first)
        .unwrap();
    assert!(held.activation().iter().any(|lit| lit.var() == top_var));
    session.pop(1).unwrap();
    let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let second = solver.issue_retained_check(&next).unwrap();
    let mut context = solver.retained.take().unwrap();
    solver
        .transition_retained(&mut context, &next, &second)
        .unwrap();
    solver.retained = Some(context);
    assert!(!solver
        .retained
        .as_ref()
        .unwrap()
        .scopes
        .contains_key(&top.scope_id()));
    let rebuilt = solver.checked_selector_view_held(&next, &second).unwrap();
    assert!(rebuilt.is_selector(top_var));
    assert!(!rebuilt.active_guard(top_var.neg()));
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&next),
        ValidityContext::Local,
    )
    .unwrap();
    let artifact = solver.artifacts.admit(metadata, &next).unwrap();
    assert!(matches!(
        solver.bind_checked_raw_emission(&next, &second, &[top_var.neg()], artifact),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}

#[test]
fn occurrence_preparation_accepts_a_falsified_current_query_guard() {
    use crate::engine::artifact::SingleQueryKey;
    let mut session = Session::new();
    let falsity = session.bool_const(false).unwrap();
    let assertion = session.assert(falsity, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new_with_certificate(NoTheory, QueryTerminalSink::default());
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    assert_eq!(activation.len(), 2);
    let scope = activation[0].var();
    let query = activation[1].var();
    let context = solver.retained.as_ref().unwrap();
    assert_eq!(context.query_ordinal, transaction.ordinal);
    assert_eq!(context.query_ordinal, context.next_transaction);
    let source = solver
        .admit_guarded_artifact(
            &snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_snapshot([assertion], &snapshot).unwrap(),
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
            )
            .unwrap(),
        )
        .unwrap();
    assert!(solver.add_clause_with_artifact(&[], source).unwrap());
    solver.assumptions = activation.clone();
    // Inspect the native report before solve() backtracks an UNSAT search to zero.
    assert!(matches!(
        solver.search(&mut || false),
        crate::engine::sat::SearchResult::Unsat
    ));
    assert_eq!(solver.value(query.neg()), LBool::True);
    assert_eq!(solver.level(query.neg()), 1);
    for assumption in &activation[..activation.len() - 1] {
        assert_eq!(solver.value(!*assumption), LBool::False);
    }
    let event = solver.certificate.0.as_ref().unwrap();
    assert!(event.is_assumption_failure());
    assert!(transaction.matches_consuming_issuer(event.issuer()));
    assert_eq!(event.assumptions(), activation.as_slice());
    assert_eq!(event.raw(), &[query.neg(), scope.neg()]);
    assert_eq!(event.source(), source);
    assert_eq!(solver.reasons[query.index()].artifact(), source);
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    let terminal = solver.current_terminal_view(&snapshot, event).unwrap();
    assert_eq!(terminal.activation(), activation.as_slice());
    assert!(terminal.active_guard(query.neg()));

    let control = CheckControl::new(&CheckLimits::default());
    let ((current_view, records, _), pending) = solver
        .current_occurrence_records_by_induction(&snapshot, &control)
        .unwrap();
    assert_eq!(current_view.activation(), activation.as_slice());
    assert!(!records.is_empty());
    solver
        .publish_occurrence_baseline(pending, &control)
        .unwrap();
}

impl crate::engine::sat::certificate::AttachmentSink for QueryTerminalSink {
    fn revoke_retained_authority(&mut self) {}
    fn attachment_failure(&self) -> Option<Self::Failure> {
        None
    }
    fn attachment_matches(&self, _: &QuerySnapshot, _: &CheckControl) -> bool {
        true
    }
}
