use super::replay_plan_tests::*;
use super::*;
use crate::engine::encode::replay::ReplayBindings;
use crate::engine::encode::replay_approval::ReplayReceipt;
use crate::engine::encode::replay_plan::{ClauseOrigin, ReplayPlan};
use crate::engine::encode::structural_capture::StructuralCapture;
use crate::engine::sat::certificate::AttachmentSink;

type Census<'s, 'a> = sat::retained::CheckedOccurrenceSnapshot<'s, RetainedCheckingCertificate<'a>>;

pub(in super::super) fn accept_census_atoms(
    census: &mut Census<'_, '_>,
    capture: &super::super::super::structural_transfer::CaptureCarrier,
    snapshot: &QuerySnapshot,
) -> usize {
    let plan = ReplayPlan::build(capture, census).unwrap();
    let mut bindings = ReplayBindings::default();
    let mut atoms = 0;
    for &record in &plan.records {
        let recipe = &capture.graph().introductions()[record];
        if !matches!(
            recipe,
            IntroductionRecipe::Term { .. } | IntroductionRecipe::Atom { .. }
        ) {
            continue;
        }
        let prepared = bindings
            .prepare(recipe, snapshot, &mut census.certificate().builder)
            .unwrap();
        let handle = census
            .replay_operation(|sink| {
                sink.submit(prepared.step.clone()).ok_or_else(|| {
                    sat::transport::RetainedTransportError::Certificate(
                        crate::certify::TransientCertificateFailure::rejected(
                            crate::certify::CertificateError::InvalidDefinition,
                        ),
                    )
                })
            })
            .unwrap();
        if let IntroductionRecipe::Atom { variable, .. } = recipe {
            assert_eq!(
                census.certificate().schedule_current_variable(*variable),
                Ok(atoms)
            );
            atoms += 1;
        }
        prepared.commit(record, handle, &mut bindings);
    }
    atoms as usize
}

fn rebuild_receipts(
    census: &mut Census<'_, '_>,
    capture: &StructuralCapture,
    plan: &ReplayPlan,
    snapshot: &QuerySnapshot,
) -> Vec<(ClauseOrigin, ReplayReceipt)> {
    rebuild_receipts_with_source(census, capture, plan, snapshot, false).unwrap()
}

fn rebuild_receipts_with_source(
    census: &mut Census<'_, '_>,
    capture: &StructuralCapture,
    plan: &ReplayPlan,
    snapshot: &QuerySnapshot,
    wrong_orbit_source: bool,
) -> Result<
    Vec<(ClauseOrigin, ReplayReceipt)>,
    sat::transport::RetainedTransportError<crate::certify::TransientCertificateFailure>,
> {
    let mut bindings = ReplayBindings::default();
    let mut receipts = Vec::new();
    for &record in &plan.records {
        let recipe = &capture.introductions()[record];
        let prepared = bindings
            .prepare(recipe, snapshot, &mut census.certificate().builder)
            .unwrap();
        let source = capture
            .clauses()
            .iter()
            .find(|clause| clause.record == record)
            .map(|clause| clause.source)
            .or(match &prepared.step.rule {
                CertificateRule::SatRoot { .. } | CertificateRule::SatRootLowering { .. } => {
                    Some(ClauseSource::OriginalAssertion)
                }
                CertificateRule::SatDefinition { .. }
                | CertificateRule::SatDefaultEncoding { .. } => {
                    Some(ClauseSource::BooleanDefinition)
                }
                CertificateRule::SatImpliedEquality { .. } => Some(ClauseSource::EqualityLearning),
                CertificateRule::SatProxy { .. } => Some(ClauseSource::ProxyDefinition),
                CertificateRule::SatTermIte { .. } => Some(ClauseSource::TermIteDefinition),
                CertificateRule::QfUfOrbitRestrictionV1 { .. } => Some(ClauseSource::Symmetry),
                _ => None,
            });
        if wrong_orbit_source && matches!(recipe, IntroductionRecipe::Orbit(_)) {
            let before = census.certificate().checker.emitted_step_count();
            let refusal = census.replay_operation(|sink| {
                sink.submit_replay(
                    record,
                    prepared.step.clone(),
                    Some(ClauseSource::BooleanDefinition),
                )
            });
            assert_eq!(census.certificate().checker.emitted_step_count(), before);
            assert_revoked(census);
            let Err(refusal) = refusal else {
                panic!("wrong orbit source must refuse");
            };
            return Err(refusal);
        }
        let (handle, emitted) = census
            .replay_operation(|sink| sink.submit_replay(record, prepared.step.clone(), source))
            .unwrap_or_else(|error| panic!("record {record} {recipe:?}: {error:?}"));
        receipts.extend(emitted.into_iter().enumerate().map(|(ordinal, receipt)| {
            (
                ClauseOrigin {
                    record,
                    ordinal: ordinal as u32,
                },
                receipt,
            )
        }));
        prepared.commit(record, handle, &mut bindings);
    }
    Ok(receipts)
}

fn approve_all(
    census: &mut Census<'_, '_>,
    plan: &ReplayPlan,
    receipts: &[(ClauseOrigin, ReplayReceipt)],
) {
    for (index, origin) in plan.occurrences.iter().enumerate() {
        let token = census.occurrence(index).unwrap();
        if let Some(origin) = origin {
            let receipt = &receipts
                .iter()
                .find(|(emitted, _)| emitted == origin)
                .expect("current receipt for resolved producer")
                .1;
            census.approve_replay(token, receipt).unwrap();
        } else {
            census.approve(token).unwrap();
        }
    }
    for (_, receipt) in receipts {
        census
            .replay_operation(|sink| sink.finish_replay_receipt(receipt))
            .unwrap();
    }
}

#[test]
fn replay_receipt_real_queue_second_mirror() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let storage = solver.replay_storage_for_test();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let pairs: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter_map(|(i, (source, _, _))| {
            matches!(
                source,
                sat::retained::CheckedOccurrenceSource::Binary { .. }
            )
            .then_some(i)
        })
        .collect();
    assert!(pairs.iter().any(|&a| {
        pairs
            .iter()
            .any(|&b| a != b && plan.occurrences[a] == plan.occurrences[b])
    }));
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    approve_all(&mut census, &plan, &receipts);
    census.seal_retirement().unwrap();
    assert_eq!(
        solver.replay_storage_for_test(),
        storage,
        "approval inserts no SAT clauses"
    );
}

#[test]
fn retained_retirement_validation_reuses_exact_current_ancestry() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    approve_all(&mut census, &plan, &receipts);
    let seal = census.seal_retirement().unwrap();
    let mut actual = solver.checked_occurrences(&second).unwrap();
    assert!(actual.planning_records().any(|(_, emission, _)| {
        matches!(
            emission.ancestry(),
            crate::engine::artifact::ArtifactAncestry::Shared { .. }
        ) && emission.ancestry_ids().next().is_some()
    }));
    let visits = crate::engine::artifact::count_node_visits_for_test(|| {
        assert_eq!(seal.validate_for_test(&mut actual), Ok(()));
    });
    assert_eq!(visits, 0);
}

#[test]
fn replay_receipt_mirrors_approve_once_each_and_count_exactly_two() {
    // Two mirror occurrences approved through one receipt count exactly two
    // approvals on that receipt's entry, and an approved receipt leaves no
    // unused discharge record.
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let mut mirror = None;
    for (a, origin) in plan.occurrences.iter().enumerate() {
        for b in (a + 1)..plan.occurrences.len() {
            if let (Some(o), Some(m)) = (origin, plan.occurrences[b]) {
                if o == &m {
                    mirror = Some((a, b, *o));
                    break;
                }
            }
        }
        if mirror.is_some() {
            break;
        }
    }
    let (a, b, origin) = mirror.expect("mirrors share one receipt");
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    let receipt = &receipts
        .iter()
        .find(|(emitted, _)| *emitted == origin)
        .expect("current receipt for the mirror origin")
        .1;
    let token_a = census.occurrence(a).unwrap();
    census.approve_replay(token_a, receipt).unwrap();
    let token_b = census.occurrence(b).unwrap();
    census.approve_replay(token_b, receipt).unwrap();
    let uses = census.certificate().replay_receipt_approvals_for_test();
    let approved: Vec<_> = uses.iter().filter(|(_, _, count)| *count > 0).collect();
    assert_eq!(approved.len(), 1, "only the mirror receipt saw approvals");
    let (mirror_record, mirror_index, count) = approved[0];
    assert_eq!(*count, 2, "both mirrors approved through one receipt");
    assert_eq!(*mirror_record, origin.record);
    for (_, done) in &receipts {
        census
            .replay_operation(|sink| sink.finish_replay_receipt(done))
            .unwrap();
    }
    assert!(
        census
            .certificate()
            .replay_discharges()
            .iter()
            .all(|(record, index)| (*record, *index) != (*mirror_record, *mirror_index)),
        "an approved receipt is not reported unused"
    );
}

#[test]
fn replay_receipt_real_queue_unused_emission() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let reference = owner
        .solver
        .consumers_for_test()
        .iter()
        .find(|c| c.location.0 == "original")
        .unwrap()
        .location
        .1 as u32;
    owner.solver.delete_clause_for_test(reference);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let mut plan = ReplayPlan::build(&capture, &census).unwrap();
    plan.records = (0..capture.graph().introductions().len()).collect();
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    let unused: Vec<_> = receipts
        .iter()
        .filter(|(origin, _)| !plan.occurrences.contains(&Some(*origin)))
        .map(|(origin, _)| (origin.record, origin.ordinal))
        .collect();
    assert!(!unused.is_empty(), "actual deleted clause emitted again");
    approve_all(&mut census, &plan, &receipts);
    assert_eq!(census.certificate().replay_discharges(), unused);
    assert!(census.certificate().ready_for_search());
    census.seal_retirement().unwrap();
}

#[test]
fn replay_receipt_real_queue_transient() {
    for theory in [false, true] {
        let (mut session, first, control) = prepared_script(if theory {
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)"
        } else {
            COMBINED_FIRST
        });
        let dag = Dag::build(&first, &control).unwrap();
        let owner = if theory {
            checked_search_owner(&first, &control, &dag, false)
        } else {
            combined_checked_owner(&first, &control, &dag)
        };
        let (second, _) = append_prepared(
            &mut session,
            if theory {
                "(check-sat)"
            } else {
                "(pop 1)(check-sat)"
            },
        );
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        assert!(plan.occurrences.iter().flatten().any(|origin| if theory {
            matches!(
                capture.graph().introductions()[origin.record],
                IntroductionRecipe::Theory(_)
            )
        } else {
            matches!(
                capture.graph().introductions()[origin.record],
                IntroductionRecipe::TrustedLearned { .. }
            )
        }));
        let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
        assert!(census.certificate().raw_pending.is_none());
        assert!(census.certificate().pending.is_empty());
        assert!(census
            .certificate()
            .structural_capture
            .introductions()
            .iter()
            .any(|recipe| if theory {
                matches!(recipe, IntroductionRecipe::Theory(_))
            } else {
                matches!(recipe, IntroductionRecipe::TrustedLearned { .. })
            }));
        approve_all(&mut census, &plan, &receipts);
        census.seal_retirement().unwrap();
    }
}

const RECEIPT_SCRIPT: &str =
    "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(check-sat)";
type BaseCensus<'s, 'a> = sat::retained::CheckedOccurrenceSnapshot<'s, CheckingCertificate<'a>>;

fn definition_step(
    sink: &mut CheckingCertificate<'_>,
    snapshot: &QuerySnapshot,
) -> crate::certify::CertificateStep {
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let scope = sink.scope(snapshot, &metadata).unwrap();
    sink.builder.step(CertificateRule::SatDefinition {
        term: TermRef::Original(snapshot.assertions()[0].term),
        variable: 0,
        direction: DefinitionDirection::Forward,
        auxiliaries: Box::new([]),
        clauses: Box::new([sat_clause(&[Var(0).neg(), Var(1).pos(), Var(2).pos()])]),
        scope,
    })
}

fn base_receipt(census: &mut BaseCensus<'_, '_>, snapshot: &QuerySnapshot) -> ReplayReceipt {
    let step = definition_step(census.certificate(), snapshot);
    census
        .replay_operation(|sink| sink.submit_replay(7, step, Some(ClauseSource::BooleanDefinition)))
        .unwrap()
        .1
        .remove(0)
}

fn assert_revoked<C: AttachmentSink>(census: &mut sat::retained::CheckedOccurrenceSnapshot<'_, C>) {
    assert!(
        !census.replay_owner_ok_for_test(),
        "owner authority remains revoked"
    );
    assert!(
        census.certificate().attachment_latched_failure().is_some()
            || census.certificate().attachment_stop().is_some(),
        "sink authority remains revoked"
    );
    let mut ran = false;
    assert!(census
        .replay_operation(|_| {
            ran = true;
            Ok(())
        })
        .is_err());
    assert!(!ran, "failed owner cannot execute another operation");
}

#[test]
fn replay_receipt_refuses_subset_superset_and_sign_difference() {
    for change in 0..3 {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let token = census.occurrence(0).unwrap();
        let mut body = census.emission(&token).unwrap().semantic().to_vec();
        match change {
            0 => {
                body.pop();
            }
            1 => body.push(!body[0]),
            2 => body[0] = !body[0],
            _ => unreachable!(),
        }
        let clause = body
            .iter()
            .map(|lit| crate::certify::Literal {
                atom: crate::certify::AtomRef::SatVariable(lit.var().0),
                positive: !lit.is_negated(),
            })
            .collect();
        let step = census
            .certificate()
            .builder
            .trusted_learned_clause(clause, ScopeId::FULL);
        let receipts = census
            .replay_operation(|sink| sink.submit_replay(11, step, None))
            .unwrap()
            .1;
        assert!(
            census.approve_replay(token, &receipts[0]).is_err(),
            "change {change} must refuse"
        );
        assert_eq!(
            census.certificate().attachment_latched_failure(),
            Some(crate::certify::TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidDefinition
            ))
        );
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_accepts_order_and_duplicate_multiplicity_only_on_replay() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let token = census.occurrence(0).unwrap();
    let mut body = census.emission(&token).unwrap().semantic().to_vec();
    body.reverse();
    body.push(body[0]);
    let clause = body
        .iter()
        .map(|lit| crate::certify::Literal {
            atom: crate::certify::AtomRef::SatVariable(lit.var().0),
            positive: !lit.is_negated(),
        })
        .collect();
    let step = census
        .certificate()
        .builder
        .trusted_learned_clause(clause, ScopeId::FULL);
    let receipt = census
        .replay_operation(|sink| sink.submit_replay(11, step, None))
        .unwrap()
        .1
        .remove(0);
    for i in 0..census.len() {
        let token = census.occurrence(i).unwrap();
        census.approve_replay(token, &receipt).unwrap();
    }
    census
        .replay_operation(|sink| sink.finish_replay_receipt(&receipt))
        .unwrap();
    census.seal_retirement().unwrap();

    let (mut ordinary, artifact) = retirement_barrier_fixture(&snapshot, &control);
    let step = definition_step(ordinary.certificate(), &snapshot);
    assert!(ordinary
        .certificate()
        .submit_clauses(step, ClauseSource::BooleanDefinition)
        .is_some());
    assert!(
        !ordinary
            .certificate()
            .before_clause(&body, ClauseSource::BooleanDefinition, artifact),
        "ordinary ordered admission remains exact"
    );
}

#[test]
fn replay_receipt_requires_current_stream_revision_and_unique_token() {
    for change in 0..5 {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let (mut foreign, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut other = foreign.checked_occurrences(&snapshot).unwrap();
        let foreign_receipt = base_receipt(&mut other, &snapshot);
        let stale_token = other.occurrence(0).unwrap();
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let mut receipt = base_receipt(&mut census, &snapshot);
        let token = census.occurrence(0).unwrap();
        let result = match change {
            0 => census.approve_replay(token, &foreign_receipt),
            1 => census.approve_replay(stale_token, &receipt),
            2 => {
                let duplicate = census.occurrence(0).unwrap();
                census.approve_replay(token, &receipt).unwrap();
                census.approve_replay(duplicate, &receipt)
            }
            3 => {
                census.damage_replay_emission_for_test(0, 3);
                census.approve_replay(token, &receipt)
            }
            4 => {
                receipt.damage_slot_for_test();
                census.approve_replay(token, &receipt)
            }
            _ => unreachable!(),
        };
        assert!(result.is_err(), "change {change}");
        if change == 1 {
            assert!(matches!(
                result,
                Err(sat::retained::CheckedOccurrenceError::Preparation(
                    crate::engine::retained::RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Artifact(_)
                    )
                ))
            ));
        }
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_authenticates_artifact_guard_and_raw_projection() {
    for change in 0..3 {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = combined_checked_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let (capture, mut solver) = replay_pair(owner, &second, &control);
        solver.bind_certificate_map(&second).unwrap();
        let mut census = solver.checked_occurrences(&second).unwrap();
        let plan = ReplayPlan::build(&capture, &census).unwrap();
        let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
        let index = census
            .planning_records()
            .position(|(_, emission, _)| {
                emission.raw().len() > emission.semantic().len() && emission.semantic().len() > 1
            })
            .unwrap();
        let origin = plan.occurrences[index].unwrap();
        let receipt = &receipts.iter().find(|(o, _)| *o == origin).unwrap().1;
        census.damage_replay_emission_for_test(index, change);
        let token = census.occurrence(index).unwrap();
        let result = census.approve_replay(token, receipt);
        assert!(result.is_err());
        if change == 0 {
            assert!(matches!(
                result,
                Err(sat::retained::CheckedOccurrenceError::Preparation(
                    crate::engine::retained::RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Artifact(_)
                    )
                ))
            ));
        }
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_seal_requires_exact_coverage_and_explicit_disposition() {
    for missing_disposition in [false, true] {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let receipt = base_receipt(&mut census, &snapshot);
        if missing_disposition {
            for i in 0..census.len() {
                let token = census.occurrence(i).unwrap();
                census.approve_replay(token, &receipt).unwrap();
            }
        } else {
            census
                .replay_operation(|sink| sink.finish_replay_receipt(&receipt))
                .unwrap();
            assert_eq!(census.certificate().replay_discharges(), [(7, 0)]);
        }
        assert!(census.seal_retirement().is_err());
        assert!(solver.certificate().failed());
    }
}

#[test]
fn replay_receipt_discharge_is_terminal_and_counted_once() {
    for repeat_finish in [false, true] {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let receipt = base_receipt(&mut census, &snapshot);
        census
            .replay_operation(|sink| sink.finish_replay_receipt(&receipt))
            .unwrap();
        assert_eq!(census.certificate().replay_discharges(), [(7, 0)]);
        if repeat_finish {
            assert!(census
                .replay_operation(|sink| sink.finish_replay_receipt(&receipt))
                .is_err());
        } else {
            let token = census.occurrence(0).unwrap();
            assert!(census.approve_replay(token, &receipt).is_err());
        }
        assert_revoked(&mut census);
        // A single approval counts exactly once on the receipt's entry, and an
        // approved receipt leaves no unused discharge record.
        let (mut counted, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = counted.checked_occurrences(&snapshot).unwrap();
        let receipt = base_receipt(&mut census, &snapshot);
        let token = census.occurrence(0).unwrap();
        census.approve_replay(token, &receipt).unwrap();
        assert_eq!(
            census.certificate().replay_receipt_approvals_for_test(),
            vec![(7, 0, 1)]
        );
        census
            .replay_operation(|sink| sink.finish_replay_receipt(&receipt))
            .unwrap();
        assert!(census.certificate().replay_discharges().is_empty());
    }
}

#[test]
fn replay_receipt_queue_requires_acceptance_source_handle_and_no_raw_pending() {
    for change in 0..6 {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let step = definition_step(census.certificate(), &snapshot);
        let handle = if change == 0 {
            census.certificate().submit(step).unwrap()
        } else {
            census
                .certificate()
                .submit_clauses(
                    step,
                    if change == 4 {
                        ClauseSource::Encoding
                    } else {
                        ClauseSource::BooleanDefinition
                    },
                )
                .unwrap()
        };
        let mut expected = AcceptedClauseId::new(handle, if change == 2 { 1 } else { 0 });
        let source = if change == 1 {
            ClauseSource::OriginalAssertion
        } else if change == 4 {
            ClauseSource::Encoding
        } else {
            ClauseSource::BooleanDefinition
        };
        if change == 3 {
            assert!(census.certificate().before_clause(
                &[Var(0).neg(), Var(1).pos(), Var(2).pos()],
                ClauseSource::BooleanDefinition,
                ArtifactId::LOCAL
            ));
        }
        if change == 3 {
            let step = definition_step(census.certificate(), &snapshot);
            let handle = census
                .certificate()
                .submit_clauses(step, ClauseSource::BooleanDefinition)
                .unwrap();
            expected = AcceptedClauseId::new(handle, 0);
        }
        if change == 5 {
            census.certificate().replay_stream = None;
        }
        let pending = census.certificate().pending.len();
        let raw = census.certificate().raw_pending.clone();
        assert!(census
            .replay_operation(|sink| sink.drain_replay_clause(1, expected, source))
            .is_err());
        assert_eq!(census.certificate().pending.len(), pending);
        assert_eq!(census.certificate().raw_pending, raw);
        assert!(census.certificate().replay_discharges().is_empty());
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_unsupported_policy_precedes_submission_and_queue_consumption() {
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    for level in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Full] {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let step = CertificateBuilder::new(&snapshot)
            .unwrap()
            .trusted_learned_clause(Box::new([]), ScopeId::FULL);
        if level == UnsatEvidenceLevel::Trusted {
            let mut sink =
                CheckingCertificate::<sat::certificate::NoLrat>::with_level(&snapshot, level);
            sink.control = Some(&control);
            assert_eq!(
                sink.preflight_replay_policy(),
                Err(ReplayIncompatibility::UnsupportedPolicy)
            );
            assert!(!sink.failed());
            let before = sink.checker.emitted_step_count();
            assert!(matches!(
                sink.submit_replay(0, step, None),
                Err(sat::transport::RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        ReplayIncompatibility::UnsupportedPolicy
                    ))
                ))
            ));
            assert_eq!(sink.checker.emitted_step_count(), before);
            assert!(sink.pending.is_empty());
            assert!(sink.failed());
        } else {
            let mut sink =
                CheckingCertificate::<sat::certificate::ProofIds>::with_level(&snapshot, level);
            sink.control = Some(&control);
            assert_eq!(
                sink.preflight_replay_policy(),
                Err(ReplayIncompatibility::UnsupportedPolicy)
            );
            assert!(!sink.failed());
            assert!(matches!(
                sink.submit_replay(0, step, None),
                Err(sat::transport::RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                        ReplayIncompatibility::UnsupportedPolicy
                    ))
                ))
            ));
            assert_eq!(sink.checker.emitted_step_count(), 0);
            assert!(sink.pending.is_empty());
            assert!(sink.failed());
        }
    }
}

#[test]
fn replay_receipt_rejected_rule_creates_no_receipt_and_revokes_both() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let _previous = base_receipt(&mut census, &snapshot);
    let mut step = definition_step(census.certificate(), &snapshot);
    if let CertificateRule::SatDefinition { clauses, .. } = &mut step.rule {
        clauses[0][0].positive = !clauses[0][0].positive;
    }
    assert!(census
        .replay_operation(|sink| sink.submit_replay(0, step, Some(ClauseSource::BooleanDefinition)))
        .is_err());
    assert!(census.certificate().replay_discharges().is_empty());
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_guard_preserves_failed_unbound_and_stopped_sinks() {
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
    for change in 0..4 {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let receipt = base_receipt(&mut census, &snapshot);
        match change {
            0 => census.certificate().reject(),
            1 => census.certificate().current_map = None,
            2 => census.certificate().replay_stream = None,
            3 => {
                let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
            }
            _ => unreachable!(),
        }
        let result = census.certificate().finish_replay_receipt(&receipt);
        assert!(result.is_err());
        if change == 3 {
            assert!(matches!(
                result,
                Err(sat::transport::RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
                ))
            ));
        }
        assert!(census.certificate().replay_discharges().is_empty());
        assert!(census.replay_operation(|_| result).is_err());
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_submission_requires_empty_queue_and_correct_source_before_acceptance() {
    for change in 0..4 {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        if change == 3 {
            let pending = definition_step(census.certificate(), &snapshot);
            assert!(census
                .certificate()
                .submit_clauses(pending, ClauseSource::BooleanDefinition)
                .is_some());
        }
        let step = if change == 2 {
            census
                .certificate()
                .builder
                .fresh_term(
                    snapshot.bool_sort(),
                    Operator::BoolConst(false),
                    Box::new([]),
                )
                .1
        } else {
            definition_step(census.certificate(), &snapshot)
        };
        let source = match change {
            0 => None,
            1 => Some(ClauseSource::Encoding),
            _ => Some(ClauseSource::BooleanDefinition),
        };
        let before = census.certificate().checker.emitted_step_count();
        let pending = census.certificate().pending.len();
        assert!(census
            .replay_operation(|sink| sink.submit_replay(11, step, source))
            .is_err());
        assert_eq!(census.certificate().checker.emitted_step_count(), before);
        assert_eq!(census.certificate().pending.len(), pending);
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_checker_veto_keeps_original_latched_failure() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let receipt = base_receipt(&mut census, &snapshot);
    let token = census.occurrence(0).unwrap();
    let raw: Vec<SatLiteral> = census
        .emission(&token)
        .unwrap()
        .raw()
        .iter()
        .copied()
        .map(Into::into)
        .collect();
    let semantic: Vec<SatLiteral> = census
        .emission(&token)
        .unwrap()
        .semantic()
        .iter()
        .copied()
        .map(Into::into)
        .collect();
    let view = census.planning_context().3.clone();
    let step = census
        .certificate()
        .builder
        .step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
            term: TermRef::Original(
                snapshot
                    .term(snapshot.assertions()[0].term)
                    .unwrap()
                    .arguments[0],
            ),
        });
    let result = census.replay_operation(|sink| sink.submit_replay(9, step, None));
    let Err(sat::transport::RetainedTransportError::Certificate(error)) = result else {
        panic!("checker must veto duplicate Atom")
    };
    let mut ran = false;
    assert!(matches!(
        census.replay_operation(|_| { ran = true; Ok(()) }),
        Err(sat::transport::RetainedTransportError::Certificate(latched)) if latched == error
    ));
    assert!(!ran);
    assert_eq!(
        census
            .certificate()
            .check_replay_receipt(&receipt, &view, &raw, &semantic),
        Err(error)
    );

    assert_eq!(
        census.certificate().attachment_latched_failure(),
        Some(error)
    );
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_trusted_transport_policy_is_rejected_before_issue_or_reset() {
    use crate::engine::retained::{
        ReplayIncompatibility, RetainedPreparationError, ReuseRejection,
    };
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let mut certificate = CheckingCertificate::<sat::certificate::NoLrat>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Trusted,
    );
    certificate.control = Some(&control);
    let solver = Solver::new_with_certificate(crate::engine::theory::NoTheory, certificate);
    let result = solver.detach_retained_for_check(&snapshot, &control, &[]);
    assert!(
        matches!(
            result,
            Err(sat::transport::RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::UnsupportedPolicy
                ))
            ))
        ),
        "Trusted policy must refuse before retained issue/reset"
    );
    let step = CertificateBuilder::new(&snapshot)
        .unwrap()
        .trusted_learned_clause(Box::new([]), ScopeId::FULL);
    let mut issue_certificate = CheckingCertificate::<sat::certificate::NoLrat>::with_level(
        &snapshot,
        UnsatEvidenceLevel::Trusted,
    );
    issue_certificate.control = Some(&control);
    let before = issue_certificate.checker.emitted_step_count();
    assert!(
        matches!(
            issue_certificate.submit_replay(0, step, None),
            Err(sat::transport::RetainedTransportError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::UnsupportedPolicy
                ))
            ))
        ),
        "Trusted policy must refuse replay issue before acceptance"
    );
    assert_eq!(issue_certificate.checker.emitted_step_count(), before);
    assert!(issue_certificate.pending.is_empty());
}

#[test]
fn replay_receipt_consumed_refusals_keep_aborted_transport_semantics() {
    use crate::engine::retained::{RetainedAbort, RetainedPreparationError, ReuseRejection};
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let (mut foreign, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut other = foreign.checked_occurrences(&snapshot).unwrap();
    let stale_token = other.occurrence(0).unwrap();
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let receipt = base_receipt(&mut census, &snapshot);
    let result = census.approve_replay(stale_token, &receipt);
    assert!(matches!(
        result,
        Err(sat::retained::CheckedOccurrenceError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::Artifact(
                crate::engine::artifact::ArtifactError::InvalidRetainedContext
            ))
        ))
    ));
    assert_revoked(&mut census);
    drop(census);
    let (mut fresh, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = fresh.checked_occurrences(&snapshot).unwrap();
    let result: Result<
        (),
        sat::transport::RetainedTransportError<crate::certify::TransientCertificateFailure>,
    > = census.replay_operation(|_| {
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::InvalidRoot),
        ))
    });
    assert!(matches!(
        result,
        Err(sat::transport::RetainedTransportError::Preparation(
            RetainedPreparationError::Aborted(RetainedAbort::FailedOwner)
        ))
    ));
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_current_orbit_and_signed_aliases_use_checker_acceptance() {
    for wrong_source in [false, true] {
        let (_session, snapshot, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let owner = combined_checked_owner(&snapshot, &control, &dag);
        let (capture, mut solver) = replay_pair(owner, &snapshot, &control);
        solver.bind_certificate_map(&snapshot).unwrap();
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let mut plan = ReplayPlan::build(&capture, &census).unwrap();
        plan.records = (0..capture.graph().introductions().len()).collect();
        assert!(plan.records.iter().any(|&index| matches!(
            capture.graph().introductions()[index],
            IntroductionRecipe::Orbit(_)
        )));
        let rebuilt = rebuild_receipts_with_source(
            &mut census,
            capture.graph(),
            &plan,
            &snapshot,
            wrong_source,
        );
        if wrong_source {
            let Err(refusal) = rebuilt else {
                panic!("wrong orbit source must refuse");
            };
            assert!(
                matches!(
                    refusal,
                    sat::transport::RetainedTransportError::Certificate(failure)
                        if failure
                            == crate::certify::TransientCertificateFailure::rejected(
                                crate::certify::CertificateError::InvalidDefinition
                            )
                ),
                "wrong orbit source must refuse before acceptance"
            );
        } else {
            let receipts = rebuilt.unwrap();
            approve_all(&mut census, &plan, &receipts);
            census.seal_retirement().unwrap();
        }
    }
}

#[test]
fn replay_receipt_refuses_unbound_term_and_fresh_literal_before_acceptance() {
    for fresh in [false, true] {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let atom = if fresh {
            crate::certify::AtomRef::Fresh(
                CertificateBuilder::new(&snapshot)
                    .unwrap()
                    .definitional_cnf(
                        TermRef::Original(snapshot.assertions()[0].term),
                        DefinitionDirection::Forward,
                        Box::new([]),
                        ScopeId::FULL,
                    )
                    .0,
            )
        } else {
            crate::certify::AtomRef::Term(TermRef::Original(snapshot.assertions()[0].term))
        };
        let step = census.certificate().builder.trusted_learned_clause(
            Box::new([crate::certify::Literal {
                atom,
                positive: true,
            }]),
            ScopeId::FULL,
        );
        let before = census.certificate().checker.emitted_step_count();
        assert!(census
            .replay_operation(|sink| sink.submit_replay(0, step, None))
            .is_err());
        assert_eq!(census.certificate().checker.emitted_step_count(), before);
        assert_eq!(
            census.certificate().failure,
            Some(CertificateOutcome::Rejected(
                crate::certify::CertificateError::InvalidDefinition
            ))
        );
        assert_revoked(&mut census);
    }
}

#[test]
fn replay_receipt_stop_inside_certificate_preserves_exact_stop_in_census() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let late_control = CheckControl::new(&crate::query::CheckLimits::default());
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let receipt = base_receipt(&mut census, &snapshot);
    let stop = late_control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    census.certificate().control = Some(&late_control);
    let token = census.occurrence(0).unwrap();
    assert!(matches!(census.approve_replay(token, &receipt),
        Err(sat::retained::CheckedOccurrenceError::Preparation(crate::engine::retained::RetainedPreparationError::Aborted(crate::engine::retained::RetainedAbort::Stopped(reason)))) if reason == stop));
    assert_eq!(census.certificate().attachment_stop(), Some(stop));
    assert_revoked(&mut census);
}

#[test]
fn raw_approval_maps_certificate_stop_to_aborted_without_latched_failure() {
    // A stop latched inside the certificate without a latched failure maps a
    // receipt-less raw approval to the exact stop, not a consumption error.
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let late_control = CheckControl::new(&crate::query::CheckLimits::default());
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let receipt = base_receipt(&mut census, &snapshot);
    let stop = late_control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    census.certificate().control = Some(&late_control);
    assert!(census
        .certificate()
        .finish_replay_receipt(&receipt)
        .is_err());
    assert!(census.certificate().attachment_latched_failure().is_none());
    assert_eq!(census.certificate().attachment_stop(), Some(stop));
    let token = census.occurrence(0).unwrap();
    assert!(
        matches!(
            census.approve(token),
            Err(sat::retained::CheckedOccurrenceError::Preparation(
                crate::engine::retained::RetainedPreparationError::Aborted(
                    crate::engine::retained::RetainedAbort::Stopped(reason)
                )
            ))
            if reason == stop
        ),
        "raw approval must surface the certificate's exact stop"
    );
    assert_revoked(&mut census);
}

#[test]
fn raw_approval_with_latched_failure_keeps_consumption_error() {
    // A latched certificate failure without a stop keeps a receipt-less raw
    // approval a consumption error carrying the latch.
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    census.damage_replay_emission_for_test(0, 2);
    let token = census.occurrence(0).unwrap();
    let result = census.approve(token);
    assert!(census.certificate().attachment_stop().is_none());
    assert!(
        matches!(
            result,
            Err(sat::retained::CheckedOccurrenceError::Consumption(failure))
                if failure == sat::certificate::ConsumptionError::Certificate(
                    census.certificate().attachment_latched_failure().unwrap()
                )
        ),
        "a latched failure without a stop must stay a consumption error"
    );
    assert_revoked(&mut census);
}
#[test]
fn raw_approval_with_latched_failure_and_stop_keeps_consumption_error() {
    // A latched certificate failure together with a latched stop keeps a
    // receipt-less raw approval a consumption error carrying the latch;
    // the stop does not win while the failure is latched.
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let late_control = CheckControl::new(&crate::query::CheckLimits::default());
    let stop = late_control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    // An unbound-term replay submission latches the certificate failure
    // without a stop.
    let atom = crate::certify::AtomRef::Term(TermRef::Original(snapshot.assertions()[0].term));
    let step = census.certificate().builder.trusted_learned_clause(
        Box::new([crate::certify::Literal {
            atom,
            positive: true,
        }]),
        ScopeId::FULL,
    );
    assert!(
        census
            .replay_operation(|sink| sink.submit_replay(0, step, None))
            .is_err(),
        "an unbound-term replay submission must be refused"
    );
    assert_eq!(
        census.certificate().attachment_latched_failure(),
        Some(crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition
        ))
    );
    assert!(census.certificate().attachment_stop().is_none());
    // Reopen only the failed flag so the replay guard can reach the stop
    // control; the latched failure stays latched.
    census.certificate().failed.set(false);
    census.certificate().control = Some(&late_control);
    let step = census.certificate().builder.trusted_learned_clause(
        Box::new([crate::certify::Literal {
            atom,
            positive: true,
        }]),
        ScopeId::FULL,
    );
    assert!(
        census.certificate().submit_replay(0, step, None).is_err(),
        "the exhausted stop control must refuse the replay submission"
    );
    assert_eq!(census.certificate().attachment_stop(), Some(stop));
    assert_eq!(
        census.certificate().attachment_latched_failure(),
        Some(crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition
        ))
    );
    // Both latches are present: the receipt-less raw approval must stay a
    // consumption error carrying the latch.
    let token = census.occurrence(0).unwrap();
    let result = census.approve(token);
    assert!(
        matches!(
            result,
            Err(sat::retained::CheckedOccurrenceError::Consumption(failure))
                if failure == sat::certificate::ConsumptionError::Certificate(
                    census.certificate().attachment_latched_failure().unwrap()
                )
        ),
        "a latched failure must keep the raw approval a consumption error while a stop is also latched"
    );
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_operation_guards_precede_callback() {
    for stopped in [false, true] {
        let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
        let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
        let mut census = solver.checked_occurrences(&snapshot).unwrap();
        let stop = if stopped {
            Some(
                control
                    .exhaust(crate::check_control::ResourceKind::Steps)
                    .unwrap_err(),
            )
        } else {
            let token = census.invalid_occurrence_for_test();
            assert!(census.approve(token).is_err());
            // Isolate failed owner authority from the independent sink latch.
            census.certificate().failed.set(false);
            census.certificate().failure = None;
            assert!(census.certificate().attachment_latched_failure().is_none());
            None
        };
        let mut ran = false;
        let result = census.replay_operation(|_| {
            ran = true;
            Ok(())
        });
        assert!(!ran, "refused operation must not call its callback");
        match stop {
            Some(stop) => assert!(matches!(result,
                Err(sat::transport::RetainedTransportError::Preparation(crate::engine::retained::RetainedPreparationError::Aborted(crate::engine::retained::RetainedAbort::Stopped(reason)))) if reason == stop)),
            None => assert!(matches!(
                result,
                Err(sat::transport::RetainedTransportError::Preparation(
                    crate::engine::retained::RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::FailedOwner
                    )
                ))
            )),
        }
        assert_revoked(&mut census);
    }
}

#[test]
fn borrowed_replay_access_polls_its_bound_control_before_callback() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let stop = census
        .replay_control_for_test()
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    assert!(census.certificate().attachment_latched_failure().is_none());
    {
        let (rows, mut access) = census.split_replay_records();
        assert!(rows.len() > 0);
        let mut ran = false;
        let result = access.replay_operation(|_| {
            ran = true;
            Ok(())
        });
        assert!(!ran, "stopped borrowed replay called its callback");
        assert!(matches!(result,
            Err(sat::transport::RetainedTransportError::Preparation(
                crate::engine::retained::RetainedPreparationError::Aborted(
                    crate::engine::retained::RetainedAbort::Stopped(reason)
                )
            )) if reason == stop));
    }
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_equal_current_roots_substitute_and_discharge_actual_emitter() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert (or p q))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let storage = solver.replay_storage_for_test();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let roots: Vec<_> = plan
        .occurrences
        .iter()
        .flatten()
        .copied()
        .filter(|origin| {
            matches!(
                capture.graph().introductions()[origin.record],
                IntroductionRecipe::Root { .. }
            )
        })
        .collect();
    assert_eq!(roots.len(), 2, "both duplicate original roots survive");
    assert_ne!(roots[0].record, roots[1].record);
    let bodies: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter_map(|(i, (_, emission, _))| {
            plan.occurrences[i]
                .filter(|origin| roots.contains(origin))
                .map(|_| canonical_clause(emission.semantic()))
        })
        .collect();
    assert_eq!(bodies[0], bodies[1]);
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    for (i, origin) in plan.occurrences.iter().enumerate() {
        let token = census.occurrence(i).unwrap();
        if let Some(origin) = origin {
            let actual = if roots.contains(origin) {
                roots[0]
            } else {
                *origin
            };
            let receipt = &receipts
                .iter()
                .find(|(emitted, _)| *emitted == actual)
                .unwrap()
                .1;
            census.approve_replay(token, receipt).unwrap();
        } else {
            census.approve(token).unwrap();
        }
    }
    for (_, receipt) in &receipts {
        census
            .replay_operation(|sink| sink.finish_replay_receipt(receipt))
            .unwrap();
    }
    assert_eq!(
        census.certificate().replay_discharges(),
        vec![(roots[1].record, roots[1].ordinal)]
    );
    census.seal_retirement().unwrap();
    assert_eq!(solver.replay_storage_for_test(), storage);
}

#[test]
fn replay_receipt_different_current_root_cannot_authorize_the_survivor() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q))(assert (or q r))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let roots: Vec<_> = plan
        .occurrences
        .iter()
        .enumerate()
        .filter_map(|(i, origin)| {
            origin
                .filter(|origin| {
                    matches!(
                        capture.graph().introductions()[origin.record],
                        IntroductionRecipe::Root { .. }
                    )
                })
                .map(|origin| (i, origin))
        })
        .collect();
    assert_eq!(roots.len(), 2);
    assert_ne!(roots[0].1.record, roots[1].1.record);
    let bodies: Vec<_> = census
        .planning_records()
        .enumerate()
        .filter(|(i, _)| roots.iter().any(|(index, _)| index == i))
        .map(|(_, (_, emission, _))| canonical_clause(emission.semantic()))
        .collect();
    assert_ne!(bodies[0], bodies[1]);
    let receipts = rebuild_receipts(&mut census, capture.graph(), &plan, &second);
    let receipt = &receipts
        .iter()
        .find(|(origin, _)| *origin == roots[0].1)
        .unwrap()
        .1;
    let token = census.occurrence(roots[1].0).unwrap();
    assert!(census.approve_replay(token, receipt).is_err());
    assert_eq!(
        census.certificate().attachment_latched_failure(),
        Some(crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition
        ))
    );
    assert_revoked(&mut census);
}

#[test]
fn replay_receipt_default_sink_hook_refuses_receipt() {
    let (_session, snapshot, control) = prepared_script(RECEIPT_SCRIPT);
    let (mut solver, _) = retirement_barrier_fixture(&snapshot, &control);
    let mut census = solver.checked_occurrences(&snapshot).unwrap();
    let receipt = base_receipt(&mut census, &snapshot);
    let view = census.planning_context().3.clone();
    assert_eq!(
        crate::certify::DisabledCertificateSink.check_retained_replay(&receipt, &view, &[], &[]),
        Err(crate::engine::artifact::ArtifactError::InvalidRetainedContext),
        "default check_retained_replay hook must refuse any receipt"
    );
}

#[test]
fn recapture_records_every_selected_emitted_ordinal() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (capture, mut solver) = replay_pair(owner, &second, &control);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver.checked_occurrences(&second).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let expected = capture
        .graph()
        .clauses()
        .iter()
        .filter(|row| plan.records.contains(&row.record))
        .count();
    assert!(expected > 0);
    super::super::super::replay_approval::recapture_records(
        &mut census,
        capture.graph(),
        &plan,
        &second,
        &control,
    )
    .unwrap();
    assert_eq!(
        census.certificate().structural_capture.clauses().len(),
        expected
    );
}
