use super::replay_plan_tests::*;
use super::*;
use crate::engine::encode::replay_approval::{recapture_approvals, recapture_records};
use crate::engine::encode::replay_plan::{ClauseDiscovery, ReplayPlan};
use crate::engine::encode::structural_capture::TransientLinkTarget;
use crate::engine::sat::certificate::RootNormalizationOutcome;

const XOR_FIRST: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)";

const MIXED_THEORY_FIRST: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)",
    "(declare-fun f (U) U)(declare-fun p (U U) Bool)(push 1)",
    "(assert (or (= c d) (= a c) (= b c)))",
    "(assert (or (= a b) (p b d) (= a c)))",
    "(assert (or (= (f c) (f d)) (p b d) (= (f a) (f b))))",
    "(assert (or (p b c) (not (= (f c) (f d))) (= a c)))(check-sat)"
);

#[derive(Clone, Copy)]
enum MixedTheoryDamage {
    None,
    MissingTerm,
    InvalidProof,
}

fn replay_natural_mixed_theory(damage: MixedTheoryDamage) {
    use crate::engine::encode::structural_capture::{CapturedTerm, CapturedUfNode, CapturedUfStep};
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    use crate::engine::sat::transport::RetainedTransportError;

    let (mut session, first, control) = prepared_script(MIXED_THEORY_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let (owner, truth, funcs, next_func, bool_atoms, theory_atom, equalities) = {
        let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.try_symmetry_breaking().unwrap();
        encoder.assert_implied_equalities().unwrap();
        encoder.bind_certificate_nodes();
        let activation = encoder.solver.certificate.activation_prefix();
        assert!(matches!(
            encoder.solver.solve(&activation, &mut || false),
            SolveResult::Sat
        ));
        let truth = encoder.true_lit;
        let original = encoder.engine.0;
        let equalities = original
            .equalities
            .into_iter()
            .map(|(key, value)| {
                (
                    key,
                    crate::engine::retained::EncodedEquality {
                        lit: value.lit,
                        terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                    },
                )
            })
            .collect();
        (
            RetainedEngine::from_solver(original.solver, truth),
            truth,
            original.funcs,
            original.next_func,
            original.bool_atoms,
            original.theory_atom,
            equalities,
        )
    };
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let (theory, trusted, artifact, raw) = capture
        .graph()
        .links()
        .iter()
        .find_map(|link| {
            let IntroductionRecipe::Theory(witness) = &capture.graph().introductions()[link.record]
            else {
                return None;
            };
            let TransientLinkTarget::Clause(raw) = &link.target else {
                return None;
            };
            if raw.len() < 3 {
                return None;
            }
            let duplicate = capture.graph().links().iter().find(|other| {
                other.artifact == link.artifact
                    && matches!(&other.target, TransientLinkTarget::Clause(body)
                    if canonical_clause(body) == canonical_clause(raw))
                    && matches!(&capture.graph().introductions()[other.record],
                    IntroductionRecipe::TrustedLearned { clause, scope }
                    if clause == &witness.clause && *scope == witness.scope)
            })?;
            census
                .planning_records()
                .any(|(_, emission, administrative)| {
                    !administrative
                        && emission.artifact() == link.artifact
                        && canonical_clause(emission.raw()) == canonical_clause(raw)
                })
                .then(|| (link.record, duplicate.record, link.artifact, raw.to_vec()))
        })
        .expect("real search leaves a surviving matching Theory and trusted store");
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.records.contains(&theory));
    assert!(!plan.records.contains(&trusted));
    let selected = census
        .planning_records()
        .zip(&plan.occurrences)
        .filter(|((_, emission, administrative), _)| {
            !administrative
                && emission.artifact() == artifact
                && canonical_clause(emission.raw()) == canonical_clause(&raw)
        })
        .collect::<Vec<_>>();
    assert_eq!(selected.len(), 1);
    assert!(selected
        .iter()
        .all(|(_, origin)| origin.is_some_and(|origin| origin.record == theory)));
    match damage {
        MixedTheoryDamage::None => {}
        MixedTheoryDamage::MissingTerm => {
            let IntroductionRecipe::Theory(witness) =
                &mut capture.graph_mut_for_test().introductions_mut_for_test()[theory]
            else {
                unreachable!()
            };
            let CapturedUfStep::Congruence { left, .. } = &mut witness.steps[0] else {
                unreachable!()
            };
            *left = CapturedUfNode::Term(CapturedTerm::Derived(usize::MAX));
        }
        MixedTheoryDamage::InvalidProof => {
            let IntroductionRecipe::Theory(witness) =
                &mut capture.graph_mut_for_test().introductions_mut_for_test()[theory]
            else {
                unreachable!()
            };
            witness.steps = Box::new([]);
        }
    }
    let receipts = recapture_records(&mut census, capture.graph(), &plan, &second, &control);
    match damage {
        MixedTheoryDamage::MissingTerm => {
            assert!(matches!(
                receipts,
                Err(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        ReplayIncompatibility::MissingRecipe
                    ))
                ))
            ));
            return;
        }
        MixedTheoryDamage::InvalidProof => {
            assert!(
                matches!(receipts, Err(RetainedTransportError::Certificate(error)) if error.is_rejected())
            );
            assert!(!census.certificate().ready_for_search());
            assert!(matches!(
                recapture_records(&mut census, capture.graph(), &plan, &second, &control),
                Err(RetainedTransportError::Certificate(_))
            ));
            assert!(matches!(
                solve(&second, &control, &mut EngineStats::default()),
                EngineAnswer::Sat(_)
            ));
            return;
        }
        MixedTheoryDamage::None => {}
    }
    let receipts = receipts.unwrap();
    assert_eq!(
        receipts
            .iter()
            .filter(|(origin, _)| origin.record == theory)
            .count(),
        1
    );
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    assert!(census.certificate().ready_for_search());
    let current = &census.certificate().structural_capture;
    let current_links = current
        .links()
        .iter()
        .filter(|link| {
            link.artifact == artifact
                && matches!(&link.target, TransientLinkTarget::Clause(body)
            if canonical_clause(body) == canonical_clause(&raw))
        })
        .collect::<Vec<_>>();
    assert_eq!(current_links.len(), 1);
    assert!(current_links.iter().all(|link| matches!(
        current.introductions()[link.record],
        IntroductionRecipe::Theory(_)
    )));
    drop(capture);
    let completion = census.seal_retirement().unwrap();
    let (mut native, activation) = solver
        .retire_after_replay(&second, &control, completion)
        .unwrap();
    native
        .recapture_retired_context(&control, |sink, actual, registry| {
            assert!(sink.recapture_local_context(actual, actual, registry)?);
            Ok(())
        })
        .unwrap();
    assert!(matches!(
        native.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    native.transient_backtrack_for_test();
    assert!(native.delete_one_matching_long_for_test(&raw));
    let mut owner = RetainedEngine::from_solver(native, truth);
    owner.funcs = funcs;
    owner.next_func = next_func;
    owner.bool_atoms = bool_atoms;
    owner.theory_atom = theory_atom;
    owner.equalities = equalities;
    let mut sink = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    sink.control = Some(&control);
    let retired = crate::engine::encode::retained_continuation::continue_checked(
        owner, sink, &second, &control,
    )
    .unwrap_or_else(|refusal| match refusal {
        crate::engine::encode::retained_continuation::ContinuationRefusal::Reusable {
            reason,
            ..
        } => panic!("later check refuses {reason:?}"),
        crate::engine::encode::retained_continuation::ContinuationRefusal::Consumed(reason) => {
            panic!("later check consumes {reason:?}")
        }
    });
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let result = crate::engine::encode::retained_continuation::search_pop(
        retired,
        &third,
        &control,
        &mut EngineStats::default(),
    )
    .unwrap_or_else(|_| panic!("later check refuses current replay authority"));
    assert!(matches!(
        result.answer,
        crate::engine::encode::retained_continuation::UnsealedAnswer::Sat(_)
    ));
    assert!(!result
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .links()
        .iter()
        .any(|link| {
            link.artifact == artifact
                && matches!(&link.target, TransientLinkTarget::Clause(body)
            if canonical_clause(body) == canonical_clause(&raw))
        }));
    assert!(matches!(
        solve(&third, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

#[test]
fn real_mixed_theory_replay_selects_checked_proof_then_deletes_and_pops() {
    replay_natural_mixed_theory(MixedTheoryDamage::None);
}

#[test]
fn real_mixed_theory_replay_missing_term_refuses_without_using_trusted_duplicate() {
    replay_natural_mixed_theory(MixedTheoryDamage::MissingTerm);
}

#[test]
fn real_mixed_theory_replay_invalid_proof_closes_stream_and_fresh_solve_succeeds() {
    replay_natural_mixed_theory(MixedTheoryDamage::InvalidProof);
}

fn record_actual_context(
    solver: &mut sat::transport::PurgedRetainedSolver<
        '_,
        TheoryHub<UfOnly>,
        RetainedCheckingCertificate<'_>,
    >,
) {
    solver
        .recapture_context(|sink, actual, registry| {
            assert!(sink.recapture_local_context(actual, actual, registry)?);
            Ok(())
        })
        .unwrap();
}

#[test]
fn recapture_needed_tables_audit_current_labels_and_zero_sat_mutations() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let storage = solver.replay_storage_for_test();
    sat::observe::reset_replay_mutations_for_test();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(plan.records.len() < capture.graph().introductions().len());
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
    let rebuilt = census.plan_recapture_for_test().unwrap();
    assert_eq!(rebuilt.occurrences.len(), plan.occurrences.len());
    census
        .replay_capture_operation(|sink, registry| {
            let graph = &sink.structural_capture;
            graph.audit_structure(&second, &control).unwrap();
            assert_eq!(graph.introductions().len(), plan.records.len());
            assert!(graph.capture_binding().unwrap().matches_snapshot(&second));
            assert!(sink.builder.binding().matches_snapshot(&second));
            assert!(!graph.capture_binding().unwrap().matches_snapshot(&first));
            assert_eq!(graph.local_context(), Some(ArtifactId::LOCAL));
            assert_eq!(
                graph.metadata().len(),
                capture
                    .graph()
                    .metadata()
                    .keys()
                    .filter(|record| plan.records.contains(record))
                    .count()
            );
            assert!(!graph.artifacts().is_empty());
            for artifact in graph.artifacts() {
                assert_eq!(artifact.metadata, registry.metadata(artifact.id).unwrap());
                assert!(registry
                    .matches_ancestry(&artifact.ancestry, &mut || control.poll())
                    .unwrap());
            }
            assert!(!graph.links().is_empty());
            assert!(!graph.normalizations().is_empty());
            let old = capture.graph().recapture_labels_for_test();
            let current = graph.recapture_labels_for_test();
            assert!(current.0.iter().all(|handle| !old.0.contains(handle)));
            for (new, &original) in plan.records.iter().enumerate() {
                let new_handle = graph.step_of_record(new).unwrap();
                assert_ne!(
                    new_handle,
                    capture.graph().step_of_record(original).unwrap()
                );
                if let Some(metadata) = capture.graph().metadata().get(&original) {
                    assert_eq!(graph.metadata().get(&new), Some(metadata));
                }
            }
            for row in graph.clauses() {
                let original = plan.records[row.record];
                assert!(capture
                    .graph()
                    .clauses()
                    .iter()
                    .any(|old| old.record == original
                        && old.ordinal == row.ordinal
                        && old.artifact == row.artifact
                        && old.source == row.source));
            }
            assert!(graph.pending_links().is_empty());
            Ok(())
        })
        .unwrap();
    drop(census);
    assert_eq!(solver.replay_storage_for_test(), storage);
}

#[test]
fn recapture_omits_wrong_link() {
    for damage in 0..3 {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let ordinal = plan
            .discoveries
            .iter()
            .position(|discovery| *discovery == ClauseDiscovery::Transient)
            .unwrap();
        let origin = plan.occurrences[ordinal].unwrap();
        let index = capture
            .graph()
            .links()
            .iter()
            .position(|link| link.record == origin.record)
            .unwrap();
        let artifact = capture.graph().links()[index].artifact;
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        let link = &mut capture.graph_mut_for_test().links_mut_for_test()[index];
        match damage {
            0 => link.artifact = ArtifactId::LOCAL,
            1 => match &mut link.target {
                TransientLinkTarget::Clause(body) => body[0] = !body[0],
                TransientLinkTarget::RootUnit(lit) => *lit = !*lit,
            },
            2 => link.record = usize::MAX,
            _ => unreachable!(),
        }
        recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
        assert!(!census
            .certificate()
            .structural_capture
            .links()
            .iter()
            .any(|link| link.artifact == artifact));
        assert!(matches!(
            census.plan_recapture_for_test(),
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
            ))
        ));
    }
}

/// The second check re-emits the first check's transient records through
/// `record_approved_link`: every stored link names its record by index, the record is a
/// Theory or TrustedLearned introduction of the replayed recipe, and the capture audits.
#[test]
fn replayed_links_name_their_replayed_records() {
    use crate::engine::sat::certificate::AttachmentSink;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let ordinal = plan
        .discoveries
        .iter()
        .position(|discovery| *discovery == ClauseDiscovery::Transient)
        .unwrap();
    let origin = plan.occurrences[ordinal].unwrap();
    assert!(matches!(
        capture.graph().introductions()[origin.record],
        IntroductionRecipe::TrustedLearned { .. }
    ));
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    let graph = &census.certificate().structural_capture;
    let introductions = graph.introductions();
    let links = graph.links();
    assert!(
        !links.is_empty(),
        "the replayed transient clauses must link"
    );
    for link in links {
        assert!(
            link.record < introductions.len(),
            "link record {} is out of range over {} introductions",
            link.record,
            introductions.len()
        );
        assert!(
            matches!(
                &introductions[link.record],
                IntroductionRecipe::Theory(_) | IntroductionRecipe::TrustedLearned { .. }
            ),
            "link record {} names a non-transient recipe {:?}",
            link.record,
            &introductions[link.record]
        );
    }
    census
        .certificate()
        .audit_structural_capture(&second, &control)
        .unwrap();
    census.seal_retirement().unwrap();
}

#[test]
fn recapture_omits_wrong_normalization() {
    for damage in 0..5 {
        let (mut session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        let source_artifact = capture.graph().local_context().unwrap();
        assert!(!source_artifact.is_local());
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let ordinal = census
            .planning_records()
            .enumerate()
            .position(|(index, (role, _, _))| {
                matches!(role, sat::retained::CheckedOccurrenceSource::Long { .. })
                    && plan.discoveries[index] == ClauseDiscovery::Local
            })
            .unwrap();
        let origin = plan.occurrences[ordinal].unwrap();
        let body = match &capture.graph().introductions()[origin.record] {
            IntroductionRecipe::DefaultEncoding { clauses, .. } => {
                clauses[origin.ordinal as usize].to_vec()
            }
            other => panic!("default gate expected: {other:?}"),
        };
        let matches: Vec<_> = capture
            .graph()
            .normalizations()
            .iter()
            .enumerate()
            .filter_map(|(index, event)| {
                let mut a = event.source.to_vec();
                a.sort_unstable();
                let mut b = body.clone();
                b.sort_unstable();
                (a == b && event.source_artifact == source_artifact).then_some(index)
            })
            .collect();
        assert_eq!(matches.len(), 1);
        let event = &mut capture.graph_mut_for_test().normalizations_mut_for_test()[matches[0]];
        match damage {
            0 => {}
            1 => event.source[0] = !event.source[0],
            2 => event.output[0] = !event.output[0],
            3 => event.reasons = Box::new([(body[0], ArtifactId::LOCAL)]),
            4 => event.outcome = RootNormalizationOutcome::Simplified(ArtifactId::LOCAL),
            _ => unreachable!(),
        }
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
        let recorded = census
            .certificate()
            .structural_capture
            .normalizations()
            .iter()
            .any(|event| {
                let mut a = event.source.to_vec();
                a.sort_unstable();
                let mut b = body.clone();
                b.sort_unstable();
                a == b
            });
        assert_eq!(recorded, damage == 0);
        if damage == 0 {
            census.plan_recapture_for_test().unwrap();
        } else {
            assert!(matches!(
                census.plan_recapture_for_test(),
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
                ))
            ));
        }
    }
}

#[test]
fn recapture_binding_precedes_first_acceptance_and_rejects_stale_same_owner() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let sink = solver.certificate();
    sink.begin_recapture().unwrap();
    assert!(sink.structural_capture.introductions().is_empty());
    assert!(sink
        .structural_capture
        .capture_binding()
        .unwrap()
        .matches_snapshot(&second));
    assert!(sink.builder.binding().matches_snapshot(&second));
    sink.structural_capture
        .set_capture_binding_for_test(capture.graph().capture_binding().unwrap().clone());
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    assert!(!sink
        .structural_capture
        .capture_binding()
        .unwrap()
        .matches_snapshot(&second));
}

#[test]
fn recapture_omits_wrong_local_context() {
    for damaged in [false, true] {
        let (_session, first, control) = prepared_script(XOR_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_sat_owner(&first, &control, &dag);
        let actual = owner
            .solver
            .certificate
            .structural_capture
            .local_context()
            .unwrap();
        let old_valid = ArtifactId::LOCAL;
        assert_ne!(actual, old_valid);
        owner
            .solver
            .set_artifact_context(actual, ArtifactId::LOCAL)
            .unwrap();
        owner
            .solver
            .certificate
            .structural_capture
            .clear_normalizations_for_test();
        let (capture, mut solver) = replay_pair(owner, &first, &control);
        solver.set_recapture_context_for_test(actual);
        solver.bind_certificate_map(&first).unwrap();
        solver
            .recapture_context(|sink, current, registry| {
                assert_eq!(current, actual);
                assert!(old_valid.is_local() || registry.metadata(old_valid).is_ok());
                assert_eq!(
                    sink.structural_capture.local_context(),
                    Some(ArtifactId::LOCAL)
                );
                assert_eq!(
                    sink.recapture_local_context(
                        if damaged { old_valid } else { actual },
                        current,
                        registry
                    )?,
                    !damaged
                );
                Ok(())
            })
            .unwrap();
        let mut census = solver.checked_occurrences(&first).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &first, &control).unwrap();
        recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
        assert_eq!(
            census.certificate().structural_capture.local_context(),
            (!damaged).then_some(actual)
        );
        if damaged {
            assert!(matches!(
                census.plan_recapture_for_test(),
                Err(RetainedPreparationError::Rejected(
                    ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
                ))
            ));
        } else {
            census.plan_recapture_for_test().unwrap();
        }
    }
}

#[test]
fn recapture_current_scope_and_receipt_handles_match_committed_records() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_owner_with_unused_prefix(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let expected_handles = census.certificate().recapture_handles_for_test();
    let accepted_handles: Vec<_> = (0..plan.records.len())
        .map(|record| {
            census
                .certificate()
                .checker
                .accepted_handle_for_test(record as u32)
                .unwrap()
        })
        .collect();
    let graph = &census.certificate().structural_capture;
    for (record, handle) in accepted_handles.into_iter().enumerate() {
        assert_eq!(graph.step_of_record(record), Some(handle));
    }
    for (original, handle) in expected_handles {
        let record = plan
            .records
            .iter()
            .position(|record| *record == original)
            .unwrap();
        assert_eq!(graph.step_of_record(record), Some(handle));
    }
    let scoped = |recipe: &IntroductionRecipe| match recipe {
        IntroductionRecipe::Definition { scope, .. }
        | IntroductionRecipe::DefaultEncoding { scope, .. }
        | IntroductionRecipe::Rewrite { scope, .. }
        | IntroductionRecipe::Proxy { scope, .. }
        | IntroductionRecipe::TermIte { scope, .. }
        | IntroductionRecipe::ImpliedEquality { scope, .. } => Some(*scope),
        IntroductionRecipe::TrustedLearned { scope, .. } => *scope,
        IntroductionRecipe::Theory(witness) => witness.scope,
        _ => None,
    };
    let mut changed = 0;
    for (record, &original) in plan.records.iter().enumerate() {
        let old = scoped(&capture.graph().introductions()[original]);
        let new = scoped(&graph.introductions()[record]);
        let committed = old.map(|old| {
            plan.records
                .iter()
                .position(|record| *record == old)
                .unwrap()
        });
        assert_eq!(new, committed);
        if let Some(new) = new {
            assert!(matches!(
                graph.introductions()[new],
                IntroductionRecipe::Scope { .. }
            ));
            changed += usize::from(Some(new) != old);
        }
    }
    assert!(changed > 0);
    let mut old_labels = capture.graph().recapture_labels_for_test();
    let mut new_labels = graph.recapture_labels_for_test();
    old_labels.1.sort_unstable();
    new_labels.1.sort_unstable();
    old_labels.2.sort_unstable();
    new_labels.2.sort_unstable();
    assert!(!new_labels.1.is_empty() && !new_labels.2.is_empty());
    assert_ne!(old_labels.1[1], new_labels.1[0]);
    assert_ne!(old_labels.2[1], new_labels.2[0]);
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    let expected_transient: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter(|(ordinal, _)| plan.discoveries[*ordinal] == ClauseDiscovery::Transient)
        .map(|(_, (_, emission, _))| (emission.artifact(), emission.raw().to_vec()))
        .collect();
    let graph = &census.certificate().structural_capture;
    assert!(expected_transient.len() >= 2);
    assert_eq!(graph.links().len(), expected_transient.len());
    for (index, link) in graph.links().iter().enumerate() {
        assert!(!graph.links()[index + 1..].contains(link));
        let raw = match &link.target {
            TransientLinkTarget::Clause(body) => body.to_vec(),
            TransientLinkTarget::RootUnit(lit) => vec![*lit],
        };
        assert!(expected_transient.contains(&(link.artifact, raw)));
    }
    assert_eq!(
        census
            .certificate()
            .replay_receipt_approvals_for_test()
            .iter()
            .map(|(_, _, count)| *count)
            .sum::<usize>(),
        plan.occurrences.iter().flatten().count()
    );
}

#[test]
fn recapture_unused_emission_keeps_source_without_inventing_target() {
    let (mut session, first, control) = prepared_script(XOR_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let reference = owner
        .solver
        .consumers_for_test()
        .iter()
        .find(|consumer| {
            consumer.location.0 == "original"
                && consumer.artifact.is_local()
                && consumer.lits.len() >= 3
        })
        .unwrap()
        .location
        .1 as u32;
    owner.solver.delete_clause_for_test(reference);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let unused: Vec<_> = receipts
        .iter()
        .filter(|(origin, _)| !plan.occurrences.contains(&Some(*origin)))
        .map(|(origin, _)| *origin)
        .collect();
    assert!(!unused.is_empty());
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    let graph = &census.certificate().structural_capture;
    for origin in unused {
        let record = plan
            .records
            .iter()
            .position(|record| *record == origin.record)
            .unwrap();
        let old: Vec<_> = capture
            .graph()
            .clauses()
            .iter()
            .filter(|row| row.record == origin.record && row.ordinal == origin.ordinal)
            .map(|row| row.artifact)
            .collect();
        let new: Vec<_> = graph
            .clauses()
            .iter()
            .filter(|row| row.record == record && row.ordinal == origin.ordinal)
            .map(|row| row.artifact)
            .collect();
        assert_eq!(new, old);
        assert!(!graph.links().iter().any(|link| link.record == record));
    }
}

#[test]
fn recapture_selected_later_orbit_uses_current_block_identity() {
    use crate::engine::encode::replay_plan::NeededRecords;
    let (_session, first, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const f V)(declare-const y V)(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (distinct d e f))(assert (or (= y d) (= y e) (= y f)))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 1);
    encoder.bind_certificate_nodes();
    let true_lit = encoder.true_lit;
    let mut owner: RetainedEngine<RetainedCheckingCertificate<'_>> =
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let transaction = owner.solver.consuming_retained_transaction_for_test();
    let view = owner
        .solver
        .checked_selector_view(&first, &transaction)
        .unwrap();
    let capture = owner.solver.certificate.structural_capture.seal().unwrap();
    let mut fresh = RetainedCheckingCertificate::with_level(&first, UnsatEvidenceLevel::Lemma);
    fresh.control = Some(&control);
    fresh.bind_current_map(view).unwrap();
    owner.solver.certificate = fresh;
    let (seed, later) = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| match recipe {
            IntroductionRecipe::Orbit(orbit) => Some((index, orbit.block)),
            _ => None,
        })
        .next_back()
        .unwrap();
    assert!(later > 0);
    let plan = ReplayPlan {
        records: NeededRecords::close_for_test(&capture, &first, &control, &[seed]).unwrap(),
        occurrences: Vec::new(),
        discoveries: Vec::new(),
    };
    assert!(plan.records.iter().all(|&index| !matches!(&capture.introductions()[index], IntroductionRecipe::Orbit(orbit) if orbit.block != later)));
    let old = capture.recapture_orbit_label_for_test(later).unwrap();
    let mut census = owner
        .solver
        .checked_occurrences(&first, &transaction, &control)
        .unwrap();
    let receipts = recapture_records(&mut census, &capture, &plan, &first, &control).unwrap();
    recapture_approvals(&mut census, &capture, &plan, &receipts).unwrap();
    let graph = &census.certificate().structural_capture;
    graph.audit_structure(&first, &control).unwrap();
    assert_eq!(graph.recapture_labels_for_test().3.len(), 1);
    assert_ne!(graph.recapture_orbit_label_for_test(0).unwrap(), old);
    assert!(graph
        .introductions()
        .iter()
        .filter_map(|recipe| match recipe {
            IntroductionRecipe::Orbit(orbit) => Some(orbit.block),
            _ => None,
        })
        .all(|block| block == 0));
}

#[test]
fn recapture_handle_corruption_is_independent_of_stream_membership() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_owner_with_unused_prefix(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let sink = census.certificate();
    let expected = sink.checker.accepted_handle_for_test(0).unwrap();
    let old = capture.graph().step_of_record(plan.records[0]).unwrap();
    sink.structural_capture
        .replace_handle_for_test(expected, old);
    assert_ne!(sink.structural_capture.step_of_record(0), Some(expected));
    sink.structural_capture
        .replace_handle_for_test(old, expected);
    sink.structural_capture.swap_handles_for_test(0, 1);
    assert_ne!(sink.structural_capture.step_of_record(0), Some(expected));
    assert_ne!(
        sink.structural_capture.step_of_record(1),
        sink.checker.accepted_handle_for_test(1)
    );
    sink.structural_capture.swap_handles_for_test(0, 1);
    assert_eq!(sink.structural_capture.step_of_record(0), Some(expected));
}

#[test]
fn recapture_transient_mirrors_keep_physical_order_and_deduplicate_associations() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let selected: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter_map(|(ordinal, (source, _, _))| {
            (plan.discoveries[ordinal] == ClauseDiscovery::Transient
                && matches!(
                    source,
                    sat::retained::CheckedOccurrenceSource::Binary { .. }
                ))
            .then_some(ordinal)
        })
        .collect();
    assert_eq!(selected.len(), 2);
    assert_eq!(plan.occurrences[selected[0]], plan.occurrences[selected[1]]);
    let origin = plan.occurrences[selected[0]].unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let receipt = &receipts
        .iter()
        .find(|(emitted, _)| *emitted == origin)
        .unwrap()
        .1;
    for ordinal in selected {
        let token = census.occurrence(ordinal).unwrap();
        census
            .approve_replay_and_capture(token, receipt, |sink, source, emission, registry| {
                for link in capture
                    .graph()
                    .links()
                    .iter()
                    .filter(|link| link.record == origin.record)
                {
                    assert!(sink.recapture_link(
                        receipt,
                        source,
                        emission,
                        link,
                        super::replay_approval::owns_physical_store(source, emission.raw()),
                        registry
                    )?);
                    let count = sink.structural_capture.links().len();
                    assert!(sink.recapture_link(receipt, source, emission, link, false, registry)?);
                    assert_eq!(sink.structural_capture.links().len(), count);
                }
                Ok(())
            })
            .unwrap();
    }
    let links = census.certificate().structural_capture.links();
    assert_eq!(links.len(), 2);
    let (TransientLinkTarget::Clause(a), TransientLinkTarget::Clause(b)) =
        (&links[0].target, &links[1].target)
    else {
        panic!("binary transient mirrors")
    };
    assert_ne!(a, b);
    assert_eq!(canonical_clause(a), canonical_clause(b));
    assert_eq!(links[0].artifact, links[1].artifact);
    assert_eq!(
        census
            .certificate()
            .replay_receipt_approvals_for_test()
            .iter()
            .map(|(_, _, count)| *count)
            .sum::<usize>(),
        2
    );
}

fn checked_owner_with_unused_prefix<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut certificate =
        RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(control);
    let mut solver = Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let (_, step) = solver.certificate.builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(false),
        Box::new([]),
    );
    solver.certificate.submit(step).unwrap();
    let (_, step) = solver
        .certificate
        .builder
        .guarded_scope(Box::new([snapshot.assertions()[0].id]), Box::new([]));
    solver.certificate.submit(step).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|_| panic!("unused-prefix encoder accepted"));
    encoder.encode(control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.assert_implied_equalities().unwrap() > 0);
    encoder.bind_certificate_nodes();
    let not_p = dag.args(dag.assertions[6])[0];
    let p = dag.args(not_p)[0];
    let p_lit = encoder.lit(p);
    let activation = encoder.solver.certificate.activation_prefix();
    encoder.solver.learn_decision_for_test(&activation, p_lit);
    let mut assumptions = activation;
    assumptions.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Sat
    ));
    let true_lit = encoder.true_lit;
    RetainedEngine::from_solver(encoder.engine.0.solver, true_lit)
}

#[test]
fn approval_index_matches_the_linear_scan_at_every_occurrence() {
    use crate::engine::encode::replay_approval::build_approval_indexes;
    for script in [COMBINED_FIRST] {
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        let index = build_approval_indexes(capture.graph(), &receipts, || Ok(())).unwrap();
        for origin in plan.occurrences.iter().flatten() {
            let indexed = index.receipts.get(origin).copied();
            let reference = receipts.iter().position(|(emitted, _)| emitted == origin);
            assert_eq!(
                indexed, reference,
                "receipt lookup for {origin:?} diverges from the linear scan"
            );
        }
        let records: crate::engine::hash::FxHashSet<_> = plan
            .occurrences
            .iter()
            .flatten()
            .map(|origin| origin.record)
            .collect();
        for record in records {
            let indexed = index.links.get(&record).cloned().unwrap_or_default();
            let reference = capture
                .graph()
                .links()
                .iter()
                .enumerate()
                .filter_map(|(position, link)| (link.record == record).then_some(position))
                .collect::<Vec<_>>();
            assert_eq!(
                indexed, reference,
                "link lookup for record {record} diverges from the linear scan"
            );
        }
    }
}

#[test]
fn replay_receipt_origins_are_unique_so_the_index_maps_one_to_one() {
    for script in [COMBINED_FIRST] {
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
        let mut seen = crate::engine::hash::FxHashSet::default();
        for (origin, _) in &receipts {
            assert!(
                seen.insert(*origin),
                "two receipts share origin {origin:?} in {script}"
            );
        }
    }
}

#[test]
fn approval_index_links_keep_capture_order() {
    use crate::engine::encode::replay_approval::build_approval_indexes;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    assert!(
        capture.graph().links().len() >= 2,
        "at least two links are needed for the order check: {:?}",
        capture.graph().links()
    );
    let target_record = capture.graph().links()[0].record;
    {
        let links = capture.graph_mut_for_test().links_mut_for_test();
        links[1].record = target_record;
    }
    assert_eq!(
        capture
            .graph()
            .links()
            .iter()
            .filter(|link| link.record == target_record)
            .count(),
        2,
        "the target record must have two links"
    );
    let index = build_approval_indexes(capture.graph(), &receipts, || Ok(())).unwrap();
    let positions = index.links.get(&target_record).cloned().unwrap_or_default();
    assert_eq!(
        positions.len(),
        2,
        "both links must be indexed for record {target_record}"
    );
    assert!(
        positions.windows(2).all(|window| window[0] < window[1]),
        "link positions for record {target_record} must increase in capture order: {positions:?}"
    );
    assert_eq!(
        positions,
        vec![0, 1],
        "the two links must keep capture order"
    );
}

#[test]
fn approval_missing_receipt_refuses_at_its_ordinal_after_the_earlier_approvals() {
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    use crate::engine::sat::transport::RetainedTransportError;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    // Count how many ordinals share each origin; pick the last ordinal whose origin
    // is shared only by it, so removing its receipt refuses at that ordinal and the
    // earlier occurrences are approved first.
    let mut origin_counts = crate::engine::hash::FxHashMap::default();
    for origin in plan.occurrences.iter().flatten() {
        *origin_counts.entry(*origin).or_insert(0) += 1;
    }
    let (target_ordinal, target_origin) = plan
        .occurrences
        .iter()
        .enumerate()
        .rev()
        .find_map(|(ordinal, origin)| {
            origin.and_then(|origin| (origin_counts[&origin] == 1).then_some((ordinal, origin)))
        })
        .expect("an occurrence with a uniquely-owned origin is present");
    let mut receipts = receipts;
    let removed = receipts
        .iter()
        .position(|(origin, _)| *origin == target_origin)
        .expect("the target receipt is present");
    receipts.remove(removed);
    let result = recapture_approvals(&mut census, capture.graph(), &plan, &receipts);
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::MissingRecipe
                ))
            ))
        ),
        "a missing receipt must refuse with MissingRecipe at ordinal {target_ordinal}: {result:?}"
    );
    let approved = census
        .certificate()
        .replay_approval
        .approval_count_for_test();
    assert!(
        approved > 0,
        "the occurrences before ordinal {target_ordinal} must be approved before the refusal"
    );
}

#[test]
fn approval_reports_a_stop_latched_inside_the_index_build() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (mut session, first, _) = prepared_script(COMBINED_FIRST);
    let stop_at = Rc::new(Cell::new(None));
    let stop_cell = Rc::clone(&stop_at);
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = crate::check_control::CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        if stop_cell.get().is_some_and(|at| n >= at) {
            Duration::from_secs(1)
        } else {
            Duration::ZERO
        }
    });
    let dag = Dag::build(&first, &counting).unwrap();
    let owner = combined_checked_owner(&first, &counting, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &counting).unwrap();
    let base = ticks.get();
    let build_elements = receipts.len() + capture.graph().links().len();
    assert!(
        build_elements >= 2,
        "the index build needs at least two elements to latch mid-build: {build_elements}"
    );
    stop_at.set(Some(base + build_elements / 2));
    let result = recapture_approvals(&mut census, capture.graph(), &plan, &receipts);
    let delta = ticks.get() - base;
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
            ))
        ),
        "a stop latched inside the index build must be reported as that stop: {result:?}"
    );
    assert!(
        delta < build_elements,
        "the stop must latch inside the build, before its last element (delta={} elements={build_elements})",
        delta
    );
    let approved = census
        .certificate()
        .replay_approval
        .approval_count_for_test();
    assert_eq!(
        approved, 0,
        "nothing must be approved when the stop latches in the build"
    );
}

#[test]
fn approval_index_build_meter_counts_one_index_per_element() {
    use crate::engine::encode::replay_approval::build_meter;
    build_meter::reset();
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    build_meter::reset();
    recapture_approvals(&mut census, capture.graph(), &plan, &receipts).unwrap();
    assert_eq!(
        build_meter::builds(),
        2,
        "one receipt index and one link index must be built per recapture_approvals"
    );
    let expected = receipts.len() as u64 + capture.graph().links().len() as u64;
    assert_eq!(
        build_meter::elements(),
        expected,
        "the build meter must count the receipts and links elements"
    );
}

#[test]
fn approval_index_keeps_the_first_receipt_when_two_share_an_origin() {
    use crate::engine::encode::replay_approval::build_approval_indexes;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let target = receipts[0].0;
    let mut doubled = receipts;
    doubled.push((target, doubled[0].1.duplicate_for_test()));
    let index = build_approval_indexes(capture.graph(), &doubled, || Ok(())).unwrap();
    assert_eq!(
        doubled.iter().position(|(emitted, _)| *emitted == target),
        Some(0),
        "the linear scan's first match for the shared origin is position 0"
    );
    assert_eq!(
        index.receipts.get(&target).copied(),
        Some(0),
        "the index must keep the FIRST receipt for a shared origin, matching the linear scan"
    );
}

#[test]
fn approval_stop_latches_in_the_build_before_the_missing_first_receipt() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (mut session, first, _) = prepared_script(COMBINED_FIRST);
    let stop_at = Rc::new(Cell::new(None));
    let stop_cell = Rc::clone(&stop_at);
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = crate::check_control::CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        if stop_cell.get().is_some_and(|at| n >= at) {
            Duration::from_secs(1)
        } else {
            Duration::ZERO
        }
    });
    let dag = Dag::build(&first, &counting).unwrap();
    let owner = combined_checked_owner(&first, &counting, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts =
        recapture_records(&mut census, capture.graph(), &plan, &second, &counting).unwrap();
    let first_origin_ordinal = plan
        .occurrences
        .iter()
        .position(|origin| origin.is_some())
        .expect("an occurrence naming a receipt is present");
    let first_origin = plan.occurrences[first_origin_ordinal].unwrap();
    let mut receipts = receipts;
    receipts.retain(|(origin, _)| *origin != first_origin);
    assert!(
        !receipts.is_empty(),
        "other receipts must remain so the build window exists"
    );
    // The base linear scan refuses at that ordinal before its first poll (the find
    // runs before any occurrence poll), so this stop is unreachable on the base.
    let build_elements = receipts.len() + capture.graph().links().len();
    assert!(
        first_origin_ordinal < build_elements,
        "the latch tick must fall inside the index build window (ordinal={first_origin_ordinal}, build={build_elements})"
    );
    let base = ticks.get();
    stop_at.set(Some(base + first_origin_ordinal + 1));
    let result = recapture_approvals(&mut census, capture.graph(), &plan, &receipts);
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
            ))
        ),
        "the stop latching inside the index build must be reported before the missing receipt is examined: {result:?}"
    );
    assert_eq!(
        census
            .certificate()
            .replay_approval
            .approval_count_for_test(),
        0,
        "nothing must be approved when the stop latches in the build"
    );
}

#[test]
fn approval_stop_latch_sweep_across_the_index_build_window() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let stop_at = Rc::new(Cell::new(None));
    let ticks = Rc::new(Cell::new(0usize));
    let mut clean_exit = false;
    let mut clean_exit_k = None;
    for k in 1..=200 {
        stop_at.set(None);
        let (mut session, first, _) = prepared_script(COMBINED_FIRST);
        let stop_cell = Rc::clone(&stop_at);
        let counter = Rc::clone(&ticks);
        let counting = crate::check_control::CheckControl::with_test_clock(&limits, move || {
            let n = counter.get() + 1;
            counter.set(n);
            if stop_cell.get().is_some_and(|at| n >= at) {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        });
        let dag = Dag::build(&first, &counting).unwrap();
        let owner = combined_checked_owner(&first, &counting, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &counting);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts =
            recapture_records(&mut census, capture.graph(), &plan, &second, &counting).unwrap();
        let build_elements = receipts.len() + capture.graph().links().len();
        let base = ticks.get();
        stop_at.set(Some(base + k));
        let result = recapture_approvals(&mut census, capture.graph(), &plan, &receipts);
        let approved = census
            .certificate()
            .replay_approval
            .approval_count_for_test();
        let stopped = matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
            ))
        );
        let outcome = if result.is_ok() {
            "ok"
        } else if stopped {
            "stopped"
        } else {
            "other"
        };
        eprintln!(
            "stop-sweep k={k} build_elements={build_elements} outcome={outcome} approved={approved}"
        );
        if k <= build_elements {
            assert!(
                stopped && approved == 0,
                "a stop latching inside the build window must report the stop with nothing approved (k={k}, approved={approved})"
            );
        }
        if result.is_ok() {
            clean_exit = true;
            clean_exit_k = Some(k);
            break;
        }
    }
    assert!(
        clean_exit,
        "some latch tick past the pass's total polls must exit cleanly (clean_exit_k={clean_exit_k:?})"
    );
}

/// The searched theory chain approves an origin whose record carries two links in
/// every approval pass. A pass recaptures every link of every approved origin, once
/// each, in capture order.
#[test]
fn approval_recaptures_every_link_of_a_multi_link_origin_in_capture_order() {
    use crate::engine::encode::replay_approval::recapture_meter;
    recapture_meter::reset();
    super::retirement_continuation_tests::searched_theory_duplicate_origins_retire_and_replay_third_chain();
    let passes = recapture_meter::passes();
    assert!(!passes.is_empty(), "the driver must drive approval passes");
    let mut multi_checked = 0;
    for pass in &passes {
        let sum: usize = pass.record_links.iter().map(|item| item.1.len()).sum();
        assert_eq!(
            pass.calls.len(),
            sum,
            "every link of every approved origin must be recaptured exactly once: calls={} sum_of_link_counts={sum}",
            pass.calls.len()
        );
        let mut records: Vec<usize> = pass.record_links.iter().map(|item| item.0).collect();
        records.sort_unstable();
        records.dedup();
        for record in records {
            let entries: Vec<&Vec<usize>> = pass
                .record_links
                .iter()
                .filter(|item| item.0 == record)
                .map(|item| &item.1)
                .collect();
            let links = entries[0].len();
            let expected: Vec<usize> = entries
                .iter()
                .flat_map(|positions| positions.iter().copied())
                .collect();
            let actual: Vec<usize> = pass
                .calls
                .iter()
                .filter(|&&(record_of, _)| record_of == record)
                .map(|&(_, position)| position)
                .collect();
            assert_eq!(
                actual,
                expected,
                "record {record} must be recaptured in capture order, once per approved origin: actual={actual:?} expected={expected:?}"
            );
            if links >= 2 {
                multi_checked += 1;
            }
        }
    }
    assert!(
        multi_checked >= 1,
        "at least one approved origin must have two or more links (multi_checked={multi_checked})"
    );
}

#[test]
fn records_index_matches_the_linear_scan_at_every_lookup() {
    use crate::engine::encode::replay_approval::records_meter;
    records_meter::reset();
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let passes = records_meter::passes();
    assert_eq!(passes.len(), 1, "one records pass must be metered");
    let pass = &passes[0];
    assert_eq!(
        pass.records,
        plan.records.len(),
        "the meter must count the pass's records"
    );
    assert_eq!(
        pass.source_notes.len(),
        plan.records.len(),
        "the source lookup must run once per record"
    );
    let clauses = capture.graph().clauses();
    for (record, first_row) in &pass.source_notes {
        let reference = clauses.iter().position(|row| row.record == *record);
        assert_eq!(
            *first_row, reference,
            "the source lookup for record {record} must keep the scan's first row"
        );
    }
    for (record, ordinal, positions) in &pass.clause_notes {
        let reference: Vec<usize> = clauses
            .iter()
            .enumerate()
            .filter_map(|(position, row)| {
                (row.record == *record && row.ordinal as usize == *ordinal).then_some(position)
            })
            .collect();
        assert_eq!(
            positions, &reference,
            "the clause rows indexed for ({record}, {ordinal}) must equal the linear scan"
        );
    }
    let events = capture.graph().normalizations();
    for (artifact, positions) in &pass.norm_notes {
        let mut last = 0usize;
        for &position in positions {
            assert!(
                position >= last,
                "the meter's events for {artifact:?} must be in capture order: {positions:?}"
            );
            last = position + 1;
            assert_eq!(
                events[position].source_artifact, *artifact,
                "the meter's event {position} must be one of {artifact:?}'s own events"
            );
        }
    }
    let expected_calls: Vec<(usize, usize, usize)> = pass
        .clause_notes
        .iter()
        .flat_map(|(record, ordinal, positions)| {
            positions
                .iter()
                .map(|&position| (*record, *ordinal, position))
        })
        .collect();
    assert_eq!(
        pass.clause_calls, expected_calls,
        "every indexed clause row must be consumed once, in capture order"
    );
    let expected_norm_calls: Vec<(ArtifactId, usize)> = pass
        .norm_notes
        .iter()
        .flat_map(|(artifact, positions)| positions.iter().map(|&position| (*artifact, position)))
        .collect();
    assert_eq!(
        pass.norm_calls, expected_norm_calls,
        "every indexed normalization event must be consumed once, in capture order"
    );
}

#[test]
fn records_index_matches_the_linear_scan_at_every_key() {
    use crate::engine::encode::replay_approval::{build_records_indexes, records_meter};
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let index = build_records_indexes(capture.graph(), || Ok(())).unwrap();
    let clauses = capture.graph().clauses();
    for ((record, ordinal), positions) in &index.clauses {
        let reference: Vec<usize> = clauses
            .iter()
            .enumerate()
            .filter_map(|(position, row)| {
                (row.record == *record && row.ordinal == *ordinal).then_some(position)
            })
            .collect();
        assert_eq!(
            positions,
            &reference,
            "the clause rows indexed for record {record}, ordinal {ordinal} must equal the linear scan in capture order"
        );
    }
    for row in clauses {
        assert!(
            index.clauses.contains_key(&(row.record, row.ordinal)),
            "record {} ordinal {} with clause rows must be indexed",
            row.record,
            row.ordinal
        );
    }
    let max_ordinal = clauses.iter().map(|row| row.ordinal).max().unwrap_or(0);
    for record in 0..capture.graph().introductions().len() {
        for ordinal in 0..=(max_ordinal + 1) {
            let indexed = index.clauses.contains_key(&(record, ordinal));
            let reference = clauses
                .iter()
                .any(|row| row.record == record && row.ordinal == ordinal);
            assert_eq!(
                indexed, reference,
                "record {record}, ordinal {ordinal} must match the scan"
            );
        }
    }
    for ((artifact, clause), positions) in &index.normalizations {
        let reference: Vec<usize> = capture
            .graph()
            .normalizations()
            .iter()
            .enumerate()
            .filter_map(|(position, event)| {
                (event.source_artifact == *artifact && canonical_clause(&event.source) == *clause)
                    .then_some(position)
            })
            .collect();
        assert_eq!(
            positions,
            &reference,
            "the normalization events indexed for {artifact:?}, {clause:?} must equal the clause-keyed scan in capture order"
        );
    }
    let pass = records_meter::passes().pop().unwrap();
    for (record, first_row) in &pass.source_notes {
        let reference = clauses.iter().position(|row| row.record == *record);
        assert_eq!(
            first_row,
            &reference,
            "the source row of record {record} must be the first row the scan finds in capture order"
        );
    }
}

#[test]
fn records_index_rows_keep_capture_order() {
    use crate::engine::encode::replay_approval::build_records_indexes;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    assert!(
        capture.graph().clauses().len() >= 2,
        "two clause rows are needed for the order check: {:?}",
        capture.graph().clauses()
    );
    let key_record = capture.graph().clauses()[0].record;
    let key_ordinal = capture.graph().clauses()[0].ordinal;
    {
        let rows = capture.graph_mut_for_test().clauses_mut_for_test();
        rows[1].record = key_record;
        rows[1].ordinal = key_ordinal;
    }
    assert_eq!(
        capture
            .graph()
            .clauses()
            .iter()
            .filter(|row| row.record == key_record && row.ordinal == key_ordinal)
            .count(),
        2,
        "the target key must have two rows"
    );
    let index = build_records_indexes(capture.graph(), || Ok(())).unwrap();
    let positions = index
        .clauses
        .get(&(key_record, key_ordinal))
        .cloned()
        .expect("the tampered key must be indexed");
    assert!(
        positions.windows(2).all(|window| window[0] < window[1]),
        "clause positions for record {} ordinal {} must increase in capture order: {positions:?}",
        key_record,
        key_ordinal
    );
    assert_eq!(
        positions,
        vec![0, 1],
        "the two rows of the key must keep capture order"
    );
}

/// A records pass over the searched theory chain recaptures a record that
/// carries multiple clause rows; every row of every indexed key is consumed
/// once each, in capture order.
#[test]
fn records_recapture_pass_consumes_every_row_of_a_multi_row_record_in_capture_order() {
    use crate::engine::encode::replay_approval::records_meter;
    records_meter::reset();
    super::retirement_continuation_tests::searched_theory_duplicate_origins_retire_and_replay_third_chain();
    let passes = records_meter::passes();
    assert!(!passes.is_empty(), "the driver must drive records passes");
    for pass in &passes {
        let expected_calls: Vec<(usize, usize, usize)> = pass
            .clause_notes
            .iter()
            .flat_map(|(record, ordinal, positions)| {
                positions
                    .iter()
                    .map(|&position| (*record, *ordinal, position))
            })
            .collect();
        assert_eq!(
            pass.clause_calls, expected_calls,
            "every row of every indexed key must be recaptured exactly once, in capture order"
        );
        let expected_norm_calls: Vec<(ArtifactId, usize)> = pass
            .norm_notes
            .iter()
            .flat_map(|(artifact, positions)| {
                positions.iter().map(|&position| (*artifact, position))
            })
            .collect();
        assert_eq!(
            pass.norm_calls,
            expected_norm_calls,
            "every normalization event of every indexed artifact must be recaptured exactly once, in capture order"
        );
    }
    // The multi-row witness: real drivers never duplicate a row under one
    // (record, ordinal) key, so the multiplicity lives across a record's
    // ordinals. The per-pass equality above shows every such row is
    // recaptured exactly once in capture order; this pins that a multi-row
    // record actually occurs.
    let mut rows_by_record: FxHashMap<usize, usize> = FxHashMap::default();
    for pass in &passes {
        for (record, _, positions) in &pass.clause_notes {
            *rows_by_record.entry(*record).or_default() += positions.len();
        }
    }
    assert!(
        rows_by_record.values().any(|&rows| rows >= 2),
        "some record must carry two or more clause rows, each recaptured in capture order"
    );
}

#[test]
fn records_missing_row_refuses_at_its_record_after_the_earlier_records() {
    use crate::engine::encode::replay_approval::records_meter;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    // The last plan record, among those without an expansion, whose clause
    // rows span two or more ordinals: removing only the rows of its top
    // ordinal leaves an earlier row, so the record's source stays Some and
    // the missing-row refusal fires at the record's own top ordinal.
    let target = {
        let clauses = capture.graph().clauses();
        let mut groups: FxHashMap<usize, Vec<u32>> = FxHashMap::default();
        for row in clauses {
            groups.entry(row.record).or_default().push(row.ordinal);
        }
        plan.records
            .iter()
            .rev()
            .find(|&&record| {
                plan.records.contains(&record)
                    && !matches!(
                        &capture.graph().introductions()[record],
                        IntroductionRecipe::DefaultEncoding { .. }
                    )
                    && groups.get(&record).is_some_and(|ordinals| {
                        ordinals
                            .iter()
                            .collect::<std::collections::HashSet<_>>()
                            .len()
                            >= 2
                    })
            })
            .copied()
            .expect("a non-expanded plan record with clause rows at two ordinals is present")
    };
    let ordinal = capture
        .graph()
        .clauses()
        .iter()
        .filter(|row| row.record == target)
        .map(|row| row.ordinal)
        .max()
        .expect("the record's clause rows carry an ordinal");
    capture
        .graph_mut_for_test()
        .clauses_mut_for_test()
        .iter_mut()
        .filter(|row| row.record == target && row.ordinal == ordinal)
        .for_each(|row| row.record = usize::MAX);
    records_meter::reset();
    let result = recapture_records(&mut census, capture.graph(), &plan, &second, &control);
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
            ))
        ),
        "a missing row must refuse the pass at record {target} ordinal {ordinal}"
    );
    let pass = records_meter::passes().pop().unwrap();
    assert!(
        pass.clause_notes
            .iter()
            .any(|(note_record, note_ordinal, rows)| {
                *note_record == target && *note_ordinal == ordinal as usize && rows.is_empty()
            }),
        "the refusal must fire at the row check of record {target} ordinal {ordinal}"
    );
    assert!(
        pass.clause_calls.iter().any(|(r, _, _)| *r < target),
        "the earlier records must be recaptured before the refusal"
    );
    let target_position = plan
        .records
        .iter()
        .position(|&record| record == target)
        .expect("the target is a plan record");
    let later: std::collections::HashSet<usize> = plan
        .records
        .iter()
        .copied()
        .skip(target_position + 1)
        .collect();
    assert!(
        pass.source_notes.iter().all(|(r, _)| !later.contains(r))
            && pass.clause_notes.iter().all(|(r, _, _)| !later.contains(r))
            && pass.clause_calls.iter().all(|(r, _, _)| !later.contains(r)),
        "no record after {target} may be visited once the refusal fires"
    );
}

#[test]
fn records_reports_a_stop_latched_inside_the_index_build() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (mut session, first, _) = prepared_script(COMBINED_FIRST);
    let stop_at = Rc::new(Cell::new(None));
    let stop_cell = Rc::clone(&stop_at);
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = crate::check_control::CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        if stop_cell.get().is_some_and(|at| n >= at) {
            Duration::from_secs(1)
        } else {
            Duration::ZERO
        }
    });
    let dag = Dag::build(&first, &counting).unwrap();
    let owner = combined_checked_owner(&first, &counting, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &counting).unwrap();
    let base = ticks.get();
    let build_elements = capture.graph().clauses().len() + capture.graph().normalizations().len();
    assert!(
        build_elements >= 2,
        "the index build needs at least two elements to latch mid-build: {build_elements}"
    );
    stop_at.set(Some(base + build_elements / 2));
    let steps_before = census.certificate().checker.emitted_step_count();
    let result = recapture_records(&mut census, capture.graph(), &plan, &second, &counting);
    let delta = ticks.get() - base;
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
            ))
        ),
        "a stop latched inside the index build must be reported as that stop"
    );
    assert!(
        delta < build_elements,
        "the stop must latch inside the build, before its last element (delta={} elements={build_elements})",
        delta
    );
    assert!(
        census.certificate().checker.emitted_step_count() == steps_before,
        "nothing must be recaptured when the stop latches in the build"
    );
}

#[test]
fn records_index_build_meter_counts_one_index_per_element() {
    use crate::engine::encode::replay_approval::build_meter;
    build_meter::reset();
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    assert_eq!(
        build_meter::builds(),
        2,
        "one clause index and one normalization index must be built per recapture_records"
    );
    assert_eq!(
        build_meter::elements(),
        capture.graph().clauses().len() as u64 + capture.graph().normalizations().len() as u64,
        "the build meter must count the clause rows and normalization events"
    );
}

#[test]
fn records_index_build_reports_a_stop_latched_in_the_normalization_loop() {
    use crate::check_control::StopReason;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let limits = crate::query::CheckLimits {
        timeout: Some(Duration::from_millis(500)),
        ..Default::default()
    };
    let (mut session, first, _) = prepared_script(COMBINED_FIRST);
    let stop_at = Rc::new(Cell::new(None));
    let stop_cell = Rc::clone(&stop_at);
    let ticks = Rc::new(Cell::new(0usize));
    let counter = Rc::clone(&ticks);
    let counting = crate::check_control::CheckControl::with_test_clock(&limits, move || {
        let n = counter.get() + 1;
        counter.set(n);
        if stop_cell.get().is_some_and(|at| n >= at) {
            Duration::from_secs(1)
        } else {
            Duration::ZERO
        }
    });
    let dag = Dag::build(&first, &counting).unwrap();
    let owner = combined_checked_owner(&first, &counting, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &counting);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &counting).unwrap();
    let base = ticks.get();
    let clause_rows = capture.graph().clauses().len();
    let events = capture.graph().normalizations().len();
    assert!(
        events >= 2,
        "the driver must carry at least two normalization events so the stop can latch before the last one: {events}"
    );
    let steps_before = census.certificate().checker.emitted_step_count();
    // The stop latches at the first normalization-loop poll, one past the clause loop's last poll.
    stop_at.set(Some(base + clause_rows + 1));
    let result =
        crate::engine::encode::replay_approval::build_records_indexes(capture.graph(), || {
            counting.poll().map_err(|reason| {
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::Stopped(reason),
                ))
            })
        });
    let delta = ticks.get() - base;
    assert!(
        matches!(
            result,
            Err(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(StopReason::TimedOut))
            ))
        ),
        "a stop latched in the normalization loop must be reported as that stop"
    );
    assert!(
        clause_rows < delta && delta < clause_rows + events,
        "the stop must latch after the last clause row and before the last normalization event (delta={delta} clauses={clause_rows} events={events})"
    );
    assert!(
        census.certificate().checker.emitted_step_count() == steps_before,
        "nothing must be recaptured when the stop latches in the index build"
    );
}

#[test]
fn records_event_index_rows_match_the_source_scan_for_rewriting_normalizations() {
    use crate::engine::encode::replay_approval::build_records_indexes;
    use crate::engine::sat::certificate::{RootNormalization, RootNormalizationOutcome};
    const POP_GATE_ONE: &str = "(and p (and (or (not p) q) (or (not p) (not q))))";
    const POP_GATE_TWO: &str = "(and u (and (or (not u) v) (or (not u) (not v))))";
    const POP_GATE_THREE: &str = "(and x (and (or (not x) y) (or (not x) (not y))))";
    let script = format!(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const x Bool)(declare-const y Bool)(declare-const escape2 Bool)(declare-const escape Bool)(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(push 1)(check-sat)"
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut certificate = CheckingCertificate::with_level(&first, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut solver = crate::engine::sat::Solver::new_with_certificate(
        crate::engine::theory::TheoryHub::new_uf_only(),
        certificate,
    );
    let transaction = solver.initialize_empty_retained_for_test(&first).unwrap();
    while solver.num_vars() < 17 {
        let var = solver.new_var();
        solver.freeze_var(var);
    }
    let view = solver.checked_selector_view(&first, &transaction).unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = crate::engine::encode::Encoder::new_with_solver(&first, &dag, solver)
        .unwrap_or_else(|certificate| panic!("{:?}", certificate.failure));
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder
            .solver
            .set_phase(crate::engine::lit::Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        crate::engine::sat::SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
    let original = encoder.engine.0;
    let mut owner =
        crate::engine::retained::RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    let (second, _) = append_prepared(
        &mut session,
        &format!(
            "(pop 1)(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (or escape2 {POP_GATE_THREE}))(push 1)(assert escape)(check-sat)"
        ),
    );
    let mut fresh_sink =
        RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    fresh_sink.control = Some(&control);
    let retired = match crate::engine::encode::retained_continuation::continue_checked(
        owner, fresh_sink, &second, &control,
    ) {
        Ok(retired) => retired,
        Err(crate::engine::encode::retained_continuation::ContinuationRefusal::Reusable {
            reason,
            ..
        }) => panic!("first retirement {reason:?}"),
        Err(crate::engine::encode::retained_continuation::ContinuationRefusal::Consumed(cause)) => {
            panic!("first retirement {cause:?}")
        }
    };
    let added = second
        .term(second.assertions()[second.assertions().len() - 2].term)
        .unwrap();
    let phase_terms = added
        .arguments
        .iter()
        .enumerate()
        .map(|(index, &term)| (crate::certify::TermRef::Original(term), index != 0))
        .collect::<Vec<_>>();
    crate::engine::encode::retained_continuation::SEARCH_PHASES
        .with(|phases| *phases.borrow_mut() = phase_terms);
    let result = crate::engine::encode::retained_continuation::search_append(
        retired,
        &second,
        &control,
        &mut crate::engine::encode::EngineStats::default(),
    )
    .unwrap();
    crate::engine::encode::retained_continuation::SEARCH_PHASES.with(|phases| {
        phases.borrow_mut().clear();
    });
    let capture = &result.retired.owner().solver.certificate.structural_capture;
    let index = build_records_indexes(capture, || Ok(())).unwrap();
    let events = capture.normalizations();
    let out_id = |event: &RootNormalization| -> Option<crate::engine::artifact::ArtifactId> {
        match &event.outcome {
            RootNormalizationOutcome::Simplified(id) => Some(*id),
            _ => None,
        }
    };
    let mut distinct: Vec<crate::engine::artifact::ArtifactId> = Vec::new();
    for event in events {
        if !distinct.contains(&event.source_artifact) {
            distinct.push(event.source_artifact);
        }
        if let Some(output) = out_id(event) {
            if !distinct.contains(&output) {
                distinct.push(output);
            }
        }
    }
    let differing = distinct
        .iter()
        .filter(|artifact| {
            let source_positions: Vec<usize> = events
                .iter()
                .enumerate()
                .filter(|(_, event)| event.source_artifact == **artifact)
                .map(|(position, _)| position)
                .collect();
            let output_positions: Vec<usize> = events
                .iter()
                .enumerate()
                .filter(|(_, event)| out_id(event) == Some(**artifact))
                .map(|(position, _)| position)
                .collect();
            source_positions != output_positions
        })
        .count();
    assert!(
        differing >= 1,
        "the driven chain must rewrite a clause so some artifact's source and output event sets differ: {differing}"
    );
    for ((artifact, clause), indexed) in &index.normalizations {
        let clause_scan: Vec<usize> = events
            .iter()
            .enumerate()
            .filter(|(_, event)| {
                event.source_artifact == *artifact && canonical_clause(&event.source) == *clause
            })
            .map(|(position, _)| position)
            .collect();
        assert_eq!(
            indexed,
            &clause_scan,
            "the normalization events indexed for {artifact:?}, {clause:?} must equal the clause-keyed source scan"
        );
    }
    for artifact in &distinct {
        let mut union: Vec<usize> = index
            .normalizations
            .iter()
            .filter(|((a, _), _)| *a == *artifact)
            .flat_map(|(_, positions)| positions.iter().copied())
            .collect();
        union.sort_unstable();
        let source_scan: Vec<usize> = events
            .iter()
            .enumerate()
            .filter(|(_, event)| event.source_artifact == *artifact)
            .map(|(position, _)| position)
            .collect();
        assert_eq!(
            union, source_scan,
            "every source event of {artifact:?} must be indexed under some clause key"
        );
    }
}

#[test]
fn records_event_index_matches_the_filtered_per_artifact_scan() {
    use crate::engine::encode::replay_approval::build_records_indexes;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let index = build_records_indexes(capture.graph(), || Ok(())).unwrap();
    let events = capture.graph().normalizations();
    let mut keys = 0usize;
    let mut mismatches = 0usize;
    for ((artifact, clause), positions) in &index.normalizations {
        keys += 1;
        let per_artifact: Vec<usize> = events
            .iter()
            .enumerate()
            .filter_map(|(position, event)| {
                (event.source_artifact == *artifact).then_some(position)
            })
            .collect();
        let filtered: Vec<usize> = per_artifact
            .iter()
            .filter_map(|&position| {
                (canonical_clause(&events[position].source) == *clause).then_some(position)
            })
            .collect();
        if positions != &filtered {
            mismatches += 1;
        }
        assert_eq!(
            positions,
            &filtered,
            "the events indexed for ({artifact:?}, {clause:?}) must equal the per-artifact list filtered by the body comparison, in capture order"
        );
    }
    assert!(
        keys >= 1,
        "the index must hold at least one (artifact, clause) key: {keys}"
    );
    assert_eq!(
        mismatches, 0,
        "no key may mismatch the filtered per-artifact scan: {mismatches} of {keys}"
    );
}

#[test]
fn records_row_gets_two_concerning_events_in_capture_order() {
    use crate::engine::encode::replay_approval::records_meter;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    assert!(
        capture.graph().normalizations().len() >= 2,
        "two events are needed for the capture-order check: {}",
        capture.graph().normalizations().len()
    );
    // Event 1 becomes an exact copy of event 0, so the row that concerns event 0 now
    // concerns both; event 0's row is the only row handed two events, in capture order.
    let artifact = capture.graph().normalizations()[0].source_artifact;
    let source = capture.graph().normalizations()[0].source.clone();
    let output = capture.graph().normalizations()[0].output.clone();
    let outcome = match &capture.graph().normalizations()[0].outcome {
        RootNormalizationOutcome::Simplified(id) => RootNormalizationOutcome::Simplified(*id),
        RootNormalizationOutcome::Tautology => RootNormalizationOutcome::Tautology,
        RootNormalizationOutcome::Satisfied(lit) => RootNormalizationOutcome::Satisfied(*lit),
    };
    let reasons = capture.graph().normalizations()[0].reasons.clone();
    let event1 = &mut capture.graph_mut_for_test().normalizations_mut_for_test()[1];
    event1.source_artifact = artifact;
    event1.source = source;
    event1.output = output;
    event1.outcome = outcome;
    event1.reasons = reasons;
    records_meter::reset();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let pass = records_meter::passes().pop().unwrap();
    assert!(
        pass.norm_notes
            .iter()
            .any(|(a, events)| { *a == artifact && events.len() == 2 && events[0] < events[1] }),
        "the row that concerns two events must be handed both, in capture order: {:?}",
        pass.norm_notes
    );
}

#[test]
fn records_row_with_no_matching_events_still_notes_empty_events() {
    use crate::engine::encode::replay_approval::records_meter;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    // Event 0's row concerns exactly event 0 at first; tampering event 0's source
    // makes no event of that row match, while the row's artifact still has events.
    let artifact = capture.graph().normalizations()[0].source_artifact;
    let lit = capture.graph().normalizations()[0].source[0];
    capture.graph_mut_for_test().normalizations_mut_for_test()[0].source[0] = !lit;
    records_meter::reset();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let pass = records_meter::passes().pop().unwrap();
    assert!(
        pass
            .norm_notes
            .iter()
            .any(|(a, events)| *a == artifact && events.is_empty()),
        "the row whose artifact has events but none matching must still be noted with empty events: {:?}",
        pass.norm_notes
    );
    assert!(
        pass.norm_calls
            .iter()
            .all(|(a, position)| *a != artifact || *position != 0),
        "the non-concerning event must not be visited: {:?}",
        pass.norm_calls
    );
}

#[test]
fn records_pass_recaptures_both_rows_of_one_ordinal() {
    use super::super::super::structural_capture::CaptureStorage;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let row = capture
        .graph()
        .clauses()
        .iter()
        .find(|row| plan.records.contains(&row.record))
        .unwrap();
    let (record, ordinal, source, artifact) = (row.record, row.ordinal, row.source, row.artifact);
    let handle = crate::certify::AcceptedClauseId::new(
        capture.graph().accepted_step(record).unwrap(),
        ordinal,
    );
    let before = capture
        .graph()
        .clauses()
        .iter()
        .filter(|row| row.record == record && row.ordinal == ordinal)
        .count();
    assert_eq!(before, 1);
    capture
        .graph_mut_for_test()
        .record_clause(handle, source, artifact)
        .unwrap();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let current_record = plan.records.iter().position(|&old| old == record).unwrap();
    let rows: Vec<_> = census
        .certificate()
        .structural_capture
        .clauses()
        .iter()
        .filter(|row| row.record == current_record && row.ordinal == ordinal)
        .collect();
    assert_eq!(rows.len(), 2);
    assert!(rows
        .iter()
        .all(|row| row.source == source && row.artifact == artifact));
}

fn copy_records_event(
    event: &sat::certificate::RootNormalization,
) -> sat::certificate::RootNormalization {
    sat::certificate::RootNormalization {
        source_artifact: event.source_artifact,
        source: event.source.clone(),
        output: event.output.clone(),
        outcome: match event.outcome {
            RootNormalizationOutcome::Simplified(id) => RootNormalizationOutcome::Simplified(id),
            RootNormalizationOutcome::Tautology => RootNormalizationOutcome::Tautology,
            RootNormalizationOutcome::Satisfied(lit) => RootNormalizationOutcome::Satisfied(lit),
        },
        reasons: event.reasons.clone(),
    }
}

#[test]
fn records_pass_recaptures_both_distinct_events_in_capture_order() {
    use super::super::super::structural_capture::CaptureStorage;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let event = capture
        .graph()
        .normalizations()
        .iter()
        .find(|event| {
            event.source.len() >= 2
                && event.source[0] != event.source[1]
                && capture.graph().clauses().iter().any(|row| {
                    row.artifact == event.source_artifact && plan.records.contains(&row.record)
                })
        })
        .unwrap();
    let original = copy_records_event(event);
    let mut other = copy_records_event(event);
    other.source.swap(0, 1);
    let other_source = other.source.clone();
    capture.graph_mut_for_test().record_normalization(other);
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    let written = census.certificate().structural_capture.normalizations();
    let positions: Vec<_> = written
        .iter()
        .enumerate()
        .filter_map(|(position, event)| {
            (event.source_artifact == original.source_artifact
                && (event.source == original.source || event.source == other_source))
                .then_some(position)
        })
        .collect();
    assert_eq!(
        positions.len(),
        2,
        "both distinct normalization events must be written: {written:?}"
    );
    assert_eq!(written[positions[0]].source, original.source);
    assert_eq!(written[positions[1]].source, other_source);
}

#[test]
fn records_pass_nonconcerning_local_output_refuses_at_its_record() {
    use super::super::super::structural_capture::CaptureStorage;
    use crate::engine::encode::replay_approval::records_meter;
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    use crate::engine::sat::transport::RetainedTransportError;
    for after in [false, true] {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (mut capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        record_actual_context(&mut solver);
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let row = capture
            .graph()
            .clauses()
            .iter()
            .find(|row| {
                row.source == ClauseSource::OriginalAssertion
                    && plan.records.contains(&row.record)
                    && capture
                        .graph()
                        .normalizations()
                        .iter()
                        .any(|event| event.source_artifact == row.artifact)
            })
            .unwrap();
        let (record, artifact) = (row.record, row.artifact);
        let target = plan.records.iter().position(|&old| old == record).unwrap();
        let original = capture
            .graph()
            .normalizations()
            .iter()
            .find(|event| event.source_artifact == artifact)
            .unwrap();
        let mut unrelated = copy_records_event(original);
        unrelated.source[0] = !unrelated.source[0];
        let missing = ArtifactId::from_raw(u32::MAX - 1);
        unrelated.outcome = RootNormalizationOutcome::Simplified(missing);
        capture.graph_mut_for_test().record_local_context(missing);
        capture
            .graph_mut_for_test()
            .record_normalization(copy_records_event(&unrelated));
        capture.graph_mut_for_test().record_normalization(unrelated);
        if !after {
            let events = capture.graph_mut_for_test().normalizations_mut_for_test();
            let first_unrelated = events.len() - 2;
            events.swap(0, first_unrelated);
        }
        records_meter::reset();
        let result = recapture_records(&mut census, capture.graph(), &plan, &second, &control);
        let error = result.err();
        assert!(
            matches!(error, Some(RetainedTransportError::Preparation(RetainedPreparationError::Aborted(RetainedAbort::Artifact(crate::engine::artifact::ArtifactError::UnknownArtifactId(id))))) if id == missing.raw()),
            "missing local output must refuse: {error:?}"
        );
        let pass = records_meter::passes().pop().unwrap();
        assert_eq!(
            pass.source_notes
                .iter()
                .map(|&(old, _)| old)
                .collect::<Vec<_>>(),
            plan.records[..=target]
        );
        let written: Vec<_> = census
            .certificate()
            .structural_capture
            .normalizations()
            .iter()
            .filter(|event| event.source_artifact == artifact)
            .collect();
        assert_eq!(
            written.len(),
            usize::from(after),
            "events before the refusal keep their writes: {written:?}"
        );
    }
}

#[test]
fn records_pass_all_three_lookups_match_scans_through_searched_chains() {
    use crate::engine::encode::replay_approval::records_meter;
    records_meter::reset();
    records_meter::with_scan_checks(|| {
        records_index_matches_the_linear_scan_at_every_lookup();
        super::retirement_continuation_tests::searched_theory_duplicate_origins_retire_and_replay_third_chain();
        records_event_index_rows_match_the_source_scan_for_rewriting_normalizations();
        records_pass_recaptures_both_rows_of_one_ordinal();
        records_pass_recaptures_both_distinct_events_in_capture_order();
    });
    let passes = records_meter::passes();
    assert!(passes.len() >= 5);
    for pass in passes {
        assert_eq!(
            pass.scan_checks,
            (
                pass.source_notes.len(),
                pass.clause_notes.len(),
                pass.norm_notes.len()
            )
        );
        assert_eq!(pass.scan_checks.0, pass.records);
        assert!(pass.scan_checks.1 > 0 && pass.scan_checks.2 > 0);
    }
}

#[test]
fn records_pass_compares_destination_normalization_membership_and_keeps_one_exact_event() {
    use super::super::super::structural_capture::CaptureStorage;
    use crate::engine::recompute_switch;
    let _switch = recompute_switch::set_off_for_test(false);
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    record_actual_context(&mut solver);
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let original = copy_records_event(&capture.graph().normalizations()[0]);
    capture
        .graph_mut_for_test()
        .record_normalization(copy_records_event(&original));
    let before = recompute_switch::normalization_memberships();
    recapture_records(&mut census, capture.graph(), &plan, &second, &control).unwrap();
    assert!(recompute_switch::normalization_memberships() > before);
    let written = census.certificate().structural_capture.normalizations();
    assert_eq!(
        written
            .iter()
            .filter(|event| {
                event.source_artifact == original.source_artifact && event.source == original.source
            })
            .count(),
        1
    );
}
