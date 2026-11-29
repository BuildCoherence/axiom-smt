use super::super::super::retained_continuation::{
    continue_checked, ContinuationRefusal, OBSERVATION,
};
use super::replay_plan_tests::*;
use super::*;
use crate::certify::{CheckBinding, TransientCertificateFailure};
use crate::engine::retained::{PayloadDropProbe, ReplayIncompatibility, ReuseRejection};
use crate::engine::retained::{RetainedAbort, RetainedPreparationError};
use crate::engine::sat::certificate::{AttachmentSink, NoLrat};
use crate::engine::sat::transport::{RetainedTransportError, TRANSPORT_MOVES};

fn cut46_introduction_refusal(fault: super::super::super::retained_continuation::Fault) {
    use super::super::super::retained_continuation::{Fault, CARRIER_PROBE, FAULT};
    let script = if fault == Fault::SparseIntroduction {
        COMBINED_FIRST
    } else {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(assert (or p q r))(check-sat)"
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = if fault == Fault::SparseIntroduction {
        combined_checked_owner(&first, &control, &dag)
    } else {
        checked_sat_owner(&first, &control, &dag)
    };
    let count = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    let old_steps = owner.solver.certificate.checker.emitted_step_count();
    let (second, _) = append_prepared(
        &mut session,
        if fault == Fault::SparseIntroduction {
            "(pop 1)(check-sat)"
        } else {
            "(check-sat)"
        },
    );
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    CARRIER_PROBE
        .with(|probe| *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "carrier")));
    let causes = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    crate::engine::sat::transport::DISPOSAL_CAUSES
        .with(|probe| *probe.borrow_mut() = Some(causes.clone()));
    FAULT.with(|selected| *selected.borrow_mut() = Some(fault));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|selected| *selected.borrow_mut() = None);
    let expected = RetainedTransportError::Certificate(TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    ));
    match result {
        Err(ContinuationRefusal::Consumed(error)) => assert_eq!(error, expected),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("{fault:?} reusable {reason:?}")
        }
        Ok(_) => panic!("{fault:?} accepted"),
    }
    crate::check_control::finish_disposal();
    crate::engine::sat::transport::DISPOSAL_CAUSES.with(|probe| *probe.borrow_mut() = None);
    assert!(
        causes
            .lock()
            .unwrap()
            .iter()
            .filter(|cause| **cause == format!("{expected:?}"))
            .count()
            >= 2
    );
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit, "{fault:?} not reached");
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.phase, "records");
        assert_eq!(state.revoked_sinks.len(), 1);
        assert!(state.revoked_sinks.iter().all(|(revoked, _)| *revoked));
        let (variable, before, after, steps_before, steps_after) = state.introduction_damage.unwrap();
        assert_eq!(before, after, "{fault:?} {variable:?} map grew");
        assert_eq!(steps_before, steps_after, "{fault:?} {variable:?} wrong introduction accepted");
        if fault == Fault::SparseIntroduction {
            assert_eq!(variable, Var(4));
            assert_eq!(before, (0, 0, 0, false, false));
        } else { assert!(before.3 && before.4); }
        eprintln!("fault {fault:?} variable={} before={before:?} after={after:?} steps={steps_before}->{steps_after} cause={expected:?} retry=0", variable.0);
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 4, "{events:?}");
    assert_eq!(
        events
            .iter()
            .find(|e| e.label == "carrier")
            .unwrap()
            .introductions,
        count
    );
    assert_eq!(
        events.iter().find(|e| e.label == "old").unwrap().steps,
        old_steps as usize
    );
    for label in ["old", "new"] {
        let event = events.iter().find(|e| e.label == label).unwrap();
        assert_eq!(event.failed, Some(true), "{event:?}");
    }
    assert_eq!(
        events.iter().find(|e| e.label == "old").unwrap().cause,
        Some(format!("{expected:?}"))
    );
}

#[test]
fn cut46_sparse_introduction_consumes_invalid_definition() {
    cut46_introduction_refusal(
        super::super::super::retained_continuation::Fault::SparseIntroduction,
    );
}

#[test]
fn cut46_wrong_introduction_sign_consumes_invalid_definition() {
    cut46_introduction_refusal(
        super::super::super::retained_continuation::Fault::WrongIntroductionSign,
    );
}

fn cut46_dense(owner: &RetainedEngine<RetainedCheckingCertificate<'_>>) -> FxHashMap<Var, u32> {
    let map = owner.solver.certificate.current_map.as_ref().unwrap();
    (0..owner.solver.num_vars())
        .map(Var)
        .filter_map(|v| map.accepted_variable(v, map.stream()).ok().map(|d| (v, d)))
        .collect()
}

fn cut46_shift(family: &str, variable: Var, first: u32, sink: &RetainedCheckingCertificate<'_>) {
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.storage_preserved, "{family} raw SAT storage changed");
        assert_eq!(
            state.replay_only_mutations,
            (0, 0),
            "{family} replay inserted storage"
        );
    });
    let map = sink.current_map.as_ref().unwrap();
    let second = map.accepted_variable(variable, map.stream()).unwrap();
    let message = format!(
        "family={family} physical={} first_dense={first} second_dense={second}",
        variable.0
    );
    eprintln!("message {message}");
    assert_ne!(variable.0, first, "{message}");
    assert_ne!(variable.0, second, "{message}");
    assert_ne!(first, second, "{message}");
    for positive in [false, true] {
        assert_eq!(
            map.project(SatLiteral {
                variable: variable.0,
                positive
            }),
            Ok(Some(SatLiteral {
                variable: second,
                positive
            })),
            "{message}"
        );
    }
}

#[test]
fn cut46_combined_pop_holes_and_shifted_equalities() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let prior = cut46_dense(&owner);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let retired = cut45_retire(owner, &second, &control);
    let sink = &retired.owner().solver.certificate;
    let map = sink.current_map.as_ref().unwrap();
    for variable in [0, 1, 2, 3, 33].map(Var) {
        assert!(
            map.accepted_variable(variable, map.stream()).is_err(),
            "hole {variable:?} mapped"
        );
        assert!(
            !sink
                .structural_capture
                .introductions()
                .iter()
                .any(|r| matches!(r, IntroductionRecipe::Atom { variable: v, .. } if *v==variable)),
            "hole {variable:?} Atom accepted"
        );
    }
    let mut offsets = std::collections::BTreeSet::new();
    for (variable, dense) in cut46_dense(retired.owner()) {
        offsets.insert(i64::from(variable.0) - i64::from(dense));
    }
    assert!(offsets.len() >= 2, "offsets {offsets:?}");
    for variable in [34, 35, 36].map(Var) {
        assert!(sink.structural_capture.introductions().iter().any(|r| matches!(r, IntroductionRecipe::EqualityAtom { variable: v, .. } if *v==variable)), "EqualityAtom {variable:?} not reached");
        cut46_shift("EqualityAtom", variable, prior[&variable], sink);
    }
    assert!(sink
        .structural_capture
        .audit_structure(&second, &control)
        .is_ok());
}

const FIRST: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or p q r))(push 1)(assert p)(check-sat)";

fn cut46_unused_atom(
    encoder: &mut Encoder<'_, RetainedCheckingCertificate<'_>>,
    snapshot: &QuerySnapshot,
) -> Var {
    let variable = encoder.new_var();
    let term = encoder
        .solver
        .certificate
        .fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(false),
            Box::new([]),
        )
        .unwrap();
    assert!(encoder.solver.certificate.atom(term, variable.pos()));
    variable
}

fn cut46_root(
    encoder: &mut Encoder<'_, RetainedCheckingCertificate<'_>>,
    snapshot: &QuerySnapshot,
    index: usize,
    literal: Lit,
) {
    let root = &snapshot.assertions()[index];
    let step = encoder
        .solver
        .certificate
        .builder
        .step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(root.id),
            term: TermRef::Original(root.term),
        });
    assert!(encoder.solver.certificate.submit(step).is_some());
    let artifact = encoder.assertion_artifacts[index];
    let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
    let mut body = vec![literal];
    assert!(
        encoder.solver.certificate.original_root(
            snapshot,
            InputOccurrence::Assertion(root.id),
            root.term,
            &mut body,
            &metadata
        ),
        "{:?}",
        encoder.solver.certificate.failure
    );
    encoder.add_clause_slice(&body, ClauseSource::OriginalAssertion, artifact);
}

#[test]
fn cut46_shifted_positive_alias_retires() {
    let (mut session, first, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert (not (not p)))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    let unused = cut46_unused_atom(&mut encoder, &first);
    let root = first.assertions()[0].term;
    let negative = first.term(root).unwrap().arguments[0];
    let p = first.term(negative).unwrap().arguments[0];
    let variable = encoder.new_var();
    assert!(encoder
        .solver
        .certificate
        .atom(TermRef::Original(p), variable.pos()));
    assert!(encoder
        .solver
        .certificate
        .alias(TermRef::Original(negative), variable.neg()));
    assert!(encoder
        .solver
        .certificate
        .alias(TermRef::Original(root), variable.pos()));
    cut46_root(&mut encoder, &first, 0, variable.pos());
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let prior = cut46_dense(&owner);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let retired = cut45_retire(owner, &second, &control);
    let sink = &retired.owner().solver.certificate;
    assert!(sink
        .current_map
        .as_ref()
        .unwrap()
        .accepted_variable(unused, sink.current_map.as_ref().unwrap().stream())
        .is_err());
    for (family, literal) in [
        ("Alias-positive", variable.pos()),
        ("Alias-negative", variable.neg()),
    ] {
        assert!(
            sink.structural_capture.introductions().iter().any(
                |r| matches!(r, IntroductionRecipe::Alias { literal: l, .. } if *l == literal)
            ),
            "{family} not reached"
        );
        cut46_shift(family, variable, prior[&variable], sink);
    }
    assert!(sink
        .structural_capture
        .audit_structure(&second, &control)
        .is_ok());
}

#[test]
fn cut46_shifted_definition_output_retires() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (xor p q))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    let unused = cut46_unused_atom(&mut encoder, &first);
    let root = first.assertions()[0].term;
    let args = first.term(root).unwrap().arguments.clone();
    assert_eq!(args.len(), 2);
    let pool: Vec<_> = args.iter().map(|_| encoder.new_var()).collect();
    for (&term, &variable) in args.iter().zip(&pool) {
        assert!(encoder
            .solver
            .certificate
            .atom(TermRef::Original(term), variable.pos()));
    }
    let output = encoder.new_var();
    assert!(encoder
        .solver
        .certificate
        .atom(TermRef::Original(root), output.pos()));
    let [p, q] = pool.as_slice() else {
        unreachable!()
    };
    let clauses = [
        vec![output.neg(), p.pos(), q.pos()],
        vec![output.neg(), p.neg(), q.neg()],
        vec![output.pos(), p.pos(), q.neg()],
        vec![output.pos(), p.neg(), q.pos()],
    ];
    let artifact = encoder.assertion_artifacts[0];
    let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
    let scope = encoder.solver.certificate.scope(&first, &metadata).unwrap();
    let step = encoder
        .solver
        .certificate
        .builder
        .step(CertificateRule::SatDefinition {
            variable: output.0,
            term: TermRef::Original(root),
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: clauses.iter().map(|c| sat_clause(c)).collect(),
            scope,
        });
    assert!(
        encoder
            .solver
            .certificate
            .submit_clauses_metadata(step, ClauseSource::BooleanDefinition, &metadata)
            .is_some(),
        "{:?}",
        encoder.solver.certificate.failure
    );
    for clause in &clauses {
        encoder.add_clause_slice(clause, ClauseSource::BooleanDefinition, artifact);
    }
    cut46_root(&mut encoder, &first, 0, output.pos());
    assert!(
        encoder.solver.certificate.ready_for_search(),
        "{:?}",
        encoder.solver.certificate.failure
    );
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let prior = cut46_dense(&owner);
    let record = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .position(
            |r| matches!(r, IntroductionRecipe::Definition { variable, .. } if *variable==output),
        )
        .expect("Definition output not produced");
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let retired = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| {
        assert!(
            state.borrow().needed.contains(&record),
            "Definition record {record} not needed"
        )
    });
    let sink = &retired.owner().solver.certificate;
    assert!(
        sink.structural_capture.introductions().iter().any(
            |r| matches!(r, IntroductionRecipe::Definition { variable, .. } if *variable==output)
        ),
        "Definition output not recaptured"
    );
    let map = sink.current_map.as_ref().unwrap();
    assert!(map.accepted_variable(unused, map.stream()).is_err());
    cut46_shift("Definition-output", output, prior[&output], sink);
    assert!(sink
        .structural_capture
        .audit_structure(&second, &control)
        .is_ok());
}

pub(super) fn reset_observation() {
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    TRANSPORT_MOVES.with(|moves| *moves.borrow_mut() = (0, 0));
    sat::observe::reset_replay_mutations_for_test();
}

fn sink_state(sink: &RetainedCheckingCertificate<'_>) -> String {
    format!(
        "{:?}",
        (
            (
                sink.checker.emitted_step_count(),
                sink.failed.get(),
                sink.stopped,
                sink.current_map.is_some(),
                sink.replay_stream.is_some(),
                sink.raw_pending.clone()
            ),
            sink.structural_capture.capture_binding(),
            sink.structural_capture.introductions(),
            sink.structural_capture.clauses(),
            sink.structural_capture.metadata(),
            sink.structural_capture.normalizations(),
            sink.structural_capture.links(),
            sink.structural_capture.record_counts(),
        )
    )
}

#[test]
fn continuation_returns_only_recipe_refusals_with_unchanged_owner_and_unused_sink() {
    for damage in 0..3 {
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let sink = fresh(&second, &control);
        let graph = &mut owner.solver.certificate.structural_capture;
        let expected = match damage {
            0 => {
                for record in graph.introductions_mut_for_test() {
                    if let IntroductionRecipe::Atom { variable, .. } = record {
                        *variable = Var(u32::MAX);
                    }
                }
                ReplayIncompatibility::MissingRecipe
            }
            1 => {
                let (index, recipe) = graph
                    .introductions_mut_for_test()
                    .iter_mut()
                    .enumerate()
                    .find(|(_, record)| matches!(record, IntroductionRecipe::Atom { .. }))
                    .unwrap();
                if let IntroductionRecipe::Atom { term, .. } = recipe {
                    *term = CapturedTerm::Derived(index);
                }
                ReplayIncompatibility::CyclicRecipe
            }
            2 => {
                graph.set_capture_binding_for_test(CheckBinding::for_snapshot(&second).unwrap());
                ReplayIncompatibility::AlienRecipe
            }
            _ => unreachable!(),
        };
        let storage = owner.solver.preview_readback_for_test();
        let previous = sink_state(&owner.solver.certificate);
        let unused = sink_state(&sink);
        reset_observation();
        match continue_checked(owner, sink, &second, &control) {
            Err(ContinuationRefusal::Reusable {
                owner,
                sink,
                reason,
            }) => {
                assert_eq!(reason, expected);
                assert_eq!(owner.solver.preview_readback_for_test(), storage);
                assert_eq!(sink_state(&owner.solver.certificate), previous);
                assert_eq!(sink_state(&sink), unused);
                assert!(sink.compatibility_sink_unused());
                assert!(!owner.solver.certificate.failed.get());
                assert!(!sink.failed.get());
                assert!(
                    owner
                        .solver
                        .certificate
                        .structural_capture
                        .introductions()
                        .len()
                        > 1
                );
            }
            _ => panic!("recipe class did not return reusable ownership"),
        }
        TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
        assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
        OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 1));
    }
}

#[test]
fn continuation_terminal_compatibility_revokes_both_payloads_inline_without_reset() {
    for damage in 0..4 {
        let (mut session, first, control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_sat_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let mut sink = fresh(&second, &control);
        let cause = match damage {
            0 => {
                sink.evidence_level = UnsatEvidenceLevel::Full;
                ReuseRejection::CheckedReplay(ReplayIncompatibility::UnsupportedPolicy)
            }
            1 => {
                sink.evidence_level = UnsatEvidenceLevel::Trusted;
                ReuseRejection::CheckedReplay(ReplayIncompatibility::UnsupportedPolicy)
            }
            2 => {
                owner.solver.preview_mark_root_theory_for_test();
                ReuseRejection::UnsupportedRoot
            }
            3 => {
                owner
                    .solver
                    .certificate
                    .structural_capture
                    .duplicate_root_origin_for_test();
                ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe)
            }
            _ => unreachable!(),
        };
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
        owner.solver.certificate.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "old"));
        sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
        reset_observation();
        assert!(matches!(
            continue_checked(owner, sink, &second, &control),
            Err(ContinuationRefusal::Consumed(
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner
                ))
            ))
        ));
        TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
        assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 3);
        for label in ["old", "new"] {
            let event = events.iter().find(|event| event.label == label).unwrap();
            assert_eq!(event.failed, Some(true));
            assert_eq!(event.thread, std::thread::current().id());
        }
        let old = events.iter().find(|event| event.label == "old").unwrap();
        assert!(old.steps > 0 && old.introductions > 0);
        assert_eq!(
            events
                .iter()
                .find(|event| event.label == "new")
                .unwrap()
                .cause,
            Some(format!(
                "{:?}",
                RetainedTransportError::<TransientCertificateFailure>::Preparation(
                    RetainedPreparationError::Rejected(cause)
                )
            ))
        );
        OBSERVATION.with(|state| {
            assert!(state.borrow().revoked_sinks.iter().any(|(_, error)| *error
                == Some(RetainedTransportError::Preparation(
                    RetainedPreparationError::Rejected(cause)
                ))))
        });
    }
}

#[test]
fn continuation_plan_difference_consumes_without_second_compatibility_pass() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::PlanDifference));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        ))
    ));
    OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 1));
    for event in events
        .lock()
        .unwrap()
        .iter()
        .filter(|event| event.failed.is_some())
    {
        assert_eq!(event.failed, Some(true));
    }
    let events = events.lock().unwrap();
    assert_eq!(
        events
            .iter()
            .find(|event| event.label == "new")
            .unwrap()
            .steps,
        0
    );
    assert_eq!(events.len(), 3);
}

#[test]
fn continuation_every_poll_preserves_exact_stop_and_defers_owned_payloads() {
    use std::{cell::Cell, rc::Rc};
    for stop_at in 1.. {
        let (mut session, first, initial_control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &initial_control).unwrap();
        let mut owner = checked_sat_owner(&first, &initial_control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let ticks = Rc::new(Cell::new(0usize));
        let count = ticks.clone();
        let stopped = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_state = stopped.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..CheckLimits::default()
            },
            move || {
                let tick = count.get() + 1;
                count.set(tick);
                if tick >= stop_at {
                    stop_state.store(true, std::sync::atomic::Ordering::SeqCst);
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(
            PayloadDropProbe::new(events.clone(), "encoding").with_stop_state(stopped.clone()),
        );
        owner.solver.certificate.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "old").with_stop_state(stopped.clone()));
        let mut sink = fresh(&second, &control);
        sink.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "new").with_stop_state(stopped));
        reset_observation();
        let result = continue_checked(owner, sink, &second, &control);
        if let Ok(result) = result {
            assert_eq!(ticks.get() + 1, stop_at);
            eprintln!("continuation poll sweep {stop_at} ticks");
            drop(result);
            break;
        }
        if let Err(ContinuationRefusal::Consumed(error)) = &result {
            if !matches!(
                error,
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::Stopped(_)
                ))
            ) {
                eprintln!("continuation stop at {stop_at}: {error:?}");
                OBSERVATION.with(|state| eprintln!("phase {}", state.borrow().phase));
            }
        }
        assert!(matches!(
            result,
            Err(ContinuationRefusal::Consumed(
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::Stopped(StopReason::TimedOut)
                ))
            ))
        ));
        assert_eq!(control.poll(), Err(StopReason::TimedOut));
        crate::check_control::finish_disposal();
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 3, "tick {stop_at}: {events:?}");
        for event in events.iter() {
            assert_eq!(
                event.thread != std::thread::current().id(),
                event.stopped.unwrap(),
                "tick {stop_at}: {event:?}"
            );
            if event.failed.is_some() {
                assert_eq!(event.failed, Some(true), "tick {stop_at}: {event:?}");
            }
        }
        if stop_at == 1 {
            assert_eq!(ticks.get(), 1);
            TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
            OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 0));
        }
    }
}

fn fresh<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> RetainedCheckingCertificate<'a> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    sink
}

#[test]
fn continuation_retires_combined_populated_owner_and_audits_final_capture() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let old = owner
        .solver
        .certificate
        .structural_capture
        .recapture_labels_for_test();
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    let result = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(result) => result,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("reusable: {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("consumed: {error:?}"),
    };
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.roles, [1, 18, 8, 1]);
        assert_eq!(state.replay_mutations, (0, 0));
        assert!(state.storage_preserved);
        eprintln!(
            "retirement canonical administration {:?}",
            state.retirement_mutations
        );
        assert!(state.revoked_sinks.is_empty());
    });
    let sink = &result.owner().solver.certificate;
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    assert!(sink
        .structural_capture
        .capture_binding()
        .unwrap()
        .matches_snapshot(&second));
    let current = sink.structural_capture.recapture_labels_for_test();
    assert!(current.0.iter().all(|handle| !old.0.contains(handle)));
    assert!(!sink.structural_capture.local_context().unwrap().is_local());
    assert_eq!(result.deficits().len(), 17);
    assert!(!result.activation().is_empty());
}

#[test]
fn checked_populated_begin_remains_failed_owner() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let result = owner.solver.begin_retained_check(&second, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
}

fn cached_combined_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(encoder.assert_symmetry_breaking() > 0);
    assert!(encoder.assert_implied_equalities().unwrap() > 0);
    assert!(encoder.solver.certificate.ready_for_search());
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.theory().certificate_node_count_for_test() > 0);
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    assert!(owner.bool_atoms.iter().any(|lit| *lit != NO_LIT));
    assert!(!owner.equalities.is_empty());
    owner
}

#[test]
fn continuation_deficits_describe_real_caches_and_cached_use_refuses() {
    use super::super::super::retained_continuation::{DeficitState::*, SearchDeficit::*};
    let script = COMBINED_FIRST
        .replace(
            "(declare-fun f (V) V)",
            "(declare-fun f (V) V)(declare-fun h (V) Bool)",
        )
        .replace(
            "(push 1)(assert w)",
            "(assert (or (h d) (h e) t))(push 1)(assert w)",
        );
    for cache in 0..3 {
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = cached_combined_owner(&first, &control, &dag);
        let boolean = *owner.bool_atoms.iter().find(|lit| **lit != NO_LIT).unwrap();
        let equality = owner.equalities.values().next().unwrap().lit;
        let variables = owner.solver.num_vars();
        let nodes = owner.solver.theory().num_nodes();
        let truth = owner.true_lit;
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let mut result = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(result) => result,
            Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("reusable: {reason:?}"),
            Err(ContinuationRefusal::Consumed(error)) => panic!("consumed: {error:?}"),
        };
        assert_eq!(
            result.deficits(),
            &[
                (TheoryCertificateNodes, Absent),
                (SatTerms, Absent),
                (EqualityLiterals, Absent),
                (Scopes, Absent),
                (Roots, Absent),
                (AcceptedClauses, Absent),
                (AcceptedClauseKeys, Absent),
                (BooleanAtoms, Incomplete),
                (Equalities, Incomplete),
                (Truth, Incomplete),
                (QueryDirections, Absent),
                (Providers, Absent),
                (Assumptions, Absent),
                (ReadinessSeal, Absent),
                (TerminalEvidence, Absent),
                (ExportEvidence, Absent),
                (CompletionEvidence, Absent),
            ]
        );
        let owner = result.owner_mut();
        assert_eq!(owner.solver.num_vars(), variables + 1);
        assert_eq!(owner.solver.theory().num_nodes(), nodes);
        assert_eq!(owner.true_lit, truth);
        assert!(owner.bool_atoms.contains(&boolean));
        assert!(owner.equalities.values().any(|entry| entry.lit == equality));
        assert_eq!(owner.solver.theory().certificate_node_count_for_test(), 0);
        let actual = owner.solver.local_context_for_test();
        let sink = &mut owner.solver.certificate;
        assert_eq!(sink.structural_capture.local_context(), Some(actual));
        assert!(sink
            .structural_capture
            .capture_binding()
            .unwrap()
            .same_check(sink.builder.binding()));
        assert!(sink.ready_for_search());
        if cache == 2 {
            owner.true_lit = Var(u32::MAX).pos();
        }
        let before = sink.checker.emitted_step_count();
        match cache {
            0 => assert_eq!(sink.literal_term(&second, boolean), None),
            1 => assert_eq!(sink.literal_term(&second, equality), None),
            2 => assert!(sink
                .schedule_retained_variable(owner.true_lit.var())
                .is_err()),
            _ => unreachable!(),
        }
        assert!(sink.failed.get());
        assert_eq!(sink.checker.emitted_step_count(), before);
    }
}

#[test]
fn continuation_later_unwind_revokes_both_and_preserves_payloads() {
    use super::super::super::retained_continuation::{Fault, CARRIER_PROBE, FAULT};
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let first_introductions = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    CARRIER_PROBE.with(|probe| {
        *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "first capture"))
    });
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::UnwindAtRetiredOwner));
    let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = continue_checked(owner, sink, &second, &control);
    }));
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(unwind.is_err());
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 4);
    assert_eq!(
        events
            .iter()
            .find(|event| event.label == "first capture")
            .unwrap()
            .introductions,
        first_introductions
    );
    for event in events.iter() {
        assert_eq!(event.thread, std::thread::current().id());
        if event.failed.is_some() {
            assert_eq!(event.failed, Some(true));
        }
        if event.label == "old" {
            assert!(event.steps > 0);
            assert_eq!(event.introductions, 0);
        }
        if event.label == "new" {
            assert!(event.steps > 0 && event.introductions > 0);
        }
    }
}

#[test]
fn continuation_success_drops_first_carrier_and_old_checker_before_handback() {
    use super::super::super::retained_continuation::CARRIER_PROBE;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let first_introductions = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .len();
    let old_steps = owner.solver.certificate.checker.emitted_step_count();
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    CARRIER_PROBE.with(|probe| {
        *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "first capture"))
    });
    let result = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(result) => result,
        _ => panic!("retirement refused"),
    };
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 2);
    let old = events.iter().find(|event| event.label == "old").unwrap();
    assert_eq!(old.failed, Some(true));
    assert_eq!(old.steps as u32, old_steps);
    assert_eq!(old.introductions, 0);
    assert_eq!(
        events
            .iter()
            .find(|event| event.label == "first capture")
            .unwrap()
            .introductions,
        first_introductions
    );
    assert!(events
        .iter()
        .all(|event| event.thread == std::thread::current().id()));
    let sink = &result.owner().solver.certificate;
    assert!(!sink.failed.get());
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
}

#[test]
fn continuation_semantic_shortening_hook_is_reusable_missing_recipe() {
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (before, after) = owner.solver.shorten_semantic_set_for_test();
    let mut before_set = before.clone();
    before_set.sort_unstable();
    before_set.dedup();
    let mut after_set = after.clone();
    after_set.sort_unstable();
    after_set.dedup();
    assert!(after_set.len() < before_set.len());
    assert!(after_set.iter().all(|lit| before_set.contains(lit)));
    let storage = owner.solver.preview_readback_for_test();
    let original = sink_state(&owner.solver.certificate);
    let sink = fresh(&second, &control);
    let unused = sink_state(&sink);
    reset_observation();
    match continue_checked(owner, sink, &second, &control) {
        Err(ContinuationRefusal::Reusable {
            owner,
            sink,
            reason,
        }) => {
            assert_eq!(reason, ReplayIncompatibility::MissingRecipe);
            assert_eq!(owner.solver.preview_readback_for_test(), storage);
            assert_eq!(sink_state(&owner.solver.certificate), original);
            assert_eq!(sink_state(&sink), unused);
        }
        Err(ContinuationRefusal::Consumed(error)) => panic!("consumed: {error:?}"),
        Ok(_) => panic!("semantic shortening retired"),
    }
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
    OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 1));
}

#[test]
fn continuation_rup_policy_revokes_before_compatibility_or_reset() {
    use crate::engine::sat::certificate::ProofIds;
    let (mut session, first, control) = prepared_script(FIRST);
    let mut old = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
        &first,
        UnsatEvidenceLevel::Full,
    );
    old.control = Some(&control);
    let mut solver = sat::Solver::new_with_certificate(TheoryHub::new_uf_only(), old);
    let true_lit = solver.new_var().pos();
    let mut owner = RetainedEngine::from_solver(solver, true_lit);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut sink = CheckingCertificate::<ProofIds, RetainedTables>::with_level(
        &second,
        UnsatEvidenceLevel::Full,
    );
    sink.control = Some(&control);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    assert!(matches!(
        continue_checked(owner, sink, &second, &control),
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        ))
    ));
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    assert_eq!(sat::observe::replay_mutations_for_test(), (0, 0));
    OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 0));
    for event in events
        .lock()
        .unwrap()
        .iter()
        .filter(|event| event.failed.is_some())
    {
        assert_eq!(event.failed, Some(true));
    }
    assert_eq!(events.lock().unwrap().len(), 3);
}

#[test]
fn continuation_omissions_and_late_parent_loss_consume_and_revoke_both() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    for fault in [
        Fault::OmitProvider,
        Fault::LoseParentAfterAcceptance,
        Fault::OmitApproval(0),
        Fault::OmitApproval(1),
        Fault::OmitApproval(17),
        Fault::OmitApproval(25),
        Fault::DuplicateApproval(1),
        Fault::OmitZeroApprovalFinish,
    ] {
        let unused = fault == Fault::OmitZeroApprovalFinish;
        let script = if unused {
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)"
        } else {
            COMBINED_FIRST
        };
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = if unused {
            checked_sat_owner(&first, &control, &dag)
        } else {
            combined_checked_owner(&first, &control, &dag)
        };
        if unused {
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
        }
        let (second, _) = append_prepared(
            &mut session,
            if unused {
                "(check-sat)"
            } else {
                "(pop 1)(check-sat)"
            },
        );
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
        owner.solver.certificate.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "old"));
        let mut sink = fresh(&second, &control);
        sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
        reset_observation();
        FAULT.with(|selected| *selected.borrow_mut() = Some(fault));
        let result = continue_checked(owner, sink, &second, &control);
        FAULT.with(|selected| *selected.borrow_mut() = None);
        let error = match result {
            Err(ContinuationRefusal::Consumed(error)) => error,
            _ => panic!("{fault:?} returned usable ownership"),
        };
        eprintln!("{fault:?}: {error:?}");
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert!(state.fault_hit, "{fault:?} was not reached");
            assert_eq!(state.compatibility_passes, 1);
            assert_eq!(state.retirement_mutations, (0, 0));
            if fault == Fault::LoseParentAfterAcceptance {
                assert!(state.accepted_before_damage > 0);
            }
            if fault == Fault::OmitZeroApprovalFinish {
                assert_eq!(state.omitted_receipt_approvals, Some(0));
            }
        });
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 3);
        for event in events.iter().filter(|event| event.failed.is_some()) {
            assert_eq!(event.failed, Some(true), "{fault:?}: {event:?}");
        }
        let new = events.iter().find(|event| event.label == "new").unwrap();
        assert!(new.steps > 0);
        if fault == Fault::LoseParentAfterAcceptance {
            OBSERVATION
                .with(|state| assert!(new.steps as u64 >= state.borrow().accepted_before_damage));
            assert!(matches!(
                error,
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner
                ))
            ));
        }
    }
}

#[test]
fn ordinary_fresh_and_disabled_checks_do_not_enter_the_continuation() {
    let (_session, snapshot, control) = prepared_script(FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    reset_observation();
    let mut certificate =
        CheckingCertificate::<NoLrat>::with_level(&snapshot, UnsatEvidenceLevel::Lemma);
    certificate.control = Some(&control);
    let mut checked = Encoder::new_with_certificate(&snapshot, &dag, certificate)
        .unwrap_or_else(|_| panic!("fresh certificate rejected construction"));
    checked.encode(&control).unwrap();
    assert!(checked.solver.certificate.current_map.is_none());
    assert!(matches!(
        checked.solver.solve(&[], &mut || false),
        SolveResult::Sat
    ));
    let mut disabled = Encoder::new(&snapshot, &dag);
    disabled.encode(&control).unwrap();
    assert!(matches!(
        disabled.solver.solve(&[], &mut || false),
        SolveResult::Sat
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.compatibility_passes, 0);
        assert!(state.needed.is_empty());
        assert_eq!(state.replay_mutations, (0, 0));
    });
}

#[test]
fn continuation_prints_needed_shifted_families_and_keeps_holes_out_of_atoms() {
    use super::super::super::structural_capture::CapturedAtom;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let first_map = owner.solver.certificate.current_map.as_ref().unwrap();
    let first_dense: FxHashMap<_, _> = (0..owner.solver.num_vars() as u32)
        .map(Var)
        .filter_map(|variable| {
            first_map
                .accepted_variable(variable, first_map.stream())
                .ok()
                .map(|dense| (variable, dense))
        })
        .collect();
    let graph = &owner.solver.certificate.structural_capture;
    let mut providers = FxHashMap::default();
    for recipe in graph.introductions() {
        match recipe {
            IntroductionRecipe::Atom { variable, term } => {
                providers.insert(*term, *variable);
            }
            IntroductionRecipe::Alias { term, literal }
            | IntroductionRecipe::DefaultEncoding { term, literal, .. } => {
                providers.insert(*term, literal.var());
            }
            _ => {}
        }
    }
    let mut rows = Vec::new();
    let logical = |clause: &[super::super::super::structural_capture::CapturedLiteral]| {
        clause
            .iter()
            .filter_map(|literal| match literal.atom {
                CapturedAtom::SatVariable(variable) => Some(variable),
                CapturedAtom::Term(term) => providers.get(&term).copied(),
            })
            .collect::<Vec<_>>()
    };
    for (record, recipe) in graph.introductions().iter().enumerate() {
        let (family, variables) = match recipe {
            IntroductionRecipe::Alias { literal, .. } => (
                if literal.is_negated() {
                    "Alias-negative"
                } else {
                    "Alias-positive"
                },
                vec![literal.var()],
            ),
            IntroductionRecipe::Definition {
                variable,
                auxiliaries,
                ..
            } => {
                rows.push((
                    record,
                    "Definition-auxiliary",
                    auxiliaries.iter().map(|(var, _)| *var).collect(),
                ));
                ("Definition", vec![*variable])
            }
            IntroductionRecipe::DefaultEncoding {
                literal,
                auxiliaries,
                ..
            } => {
                rows.push((
                    record,
                    "Default-auxiliary",
                    auxiliaries.iter().map(|(var, _)| *var).collect(),
                ));
                ("Default", vec![literal.var()])
            }
            IntroductionRecipe::EqualityAtom { variable, .. } => ("EqualityAtom", vec![*variable]),
            IntroductionRecipe::Orbit(orbit) => ("Orbit", logical(&orbit.clause)),
            IntroductionRecipe::Theory(theory) => ("Theory", logical(&theory.clause)),
            IntroductionRecipe::TrustedLearned { clause, .. } => {
                ("TrustedLearned", logical(clause))
            }
            IntroductionRecipe::Atom { variable, .. } => ("Atom", vec![*variable]),
            _ => continue,
        };
        rows.push((record, family, variables));
    }
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(result) => result,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("reusable: {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("consumed: {error:?}"),
    };
    let sink = &result.owner().solver.certificate;
    let map = sink.current_map.as_ref().unwrap();
    let needed = OBSERVATION.with(|state| state.borrow().needed.clone());
    let mut shifted = std::collections::BTreeSet::new();
    let mut offsets = std::collections::BTreeSet::new();
    for (record, family, variables) in rows {
        if !needed.contains(&record) {
            continue;
        }
        for variable in variables {
            let dense = map.accepted_variable(variable, map.stream()).unwrap();
            let prior = first_dense[&variable];
            eprintln!("family {family} record {record} physical {} first_dense {prior} current_dense {dense}", variable.0);
            if prior != dense {
                shifted.insert(family);
            }
            offsets.insert(i64::from(variable.0) - i64::from(dense));
            for positive in [false, true] {
                assert_eq!(
                    map.project(SatLiteral {
                        variable: variable.0,
                        positive
                    })
                    .unwrap(),
                    Some(SatLiteral {
                        variable: dense,
                        positive
                    })
                );
            }
        }
    }
    assert!(offsets.len() >= 2, "offsets {offsets:?}");
    assert!(shifted.contains("EqualityAtom"));
    for family in [
        "Alias-positive",
        "Alias-negative",
        "Definition",
        "Definition-auxiliary",
        "Default",
        "Default-auxiliary",
        "EqualityAtom",
        "Orbit",
        "Theory",
        "TrustedLearned",
    ] {
        if !shifted.contains(family) {
            eprintln!("NOT COVERED shifted {family}");
        }
    }
    let atoms: std::collections::BTreeSet<_> = sink
        .structural_capture
        .introductions()
        .iter()
        .filter_map(|recipe| {
            if let IntroductionRecipe::Atom { variable, .. } = recipe {
                Some(*variable)
            } else {
                None
            }
        })
        .collect();
    let mut holes = 0;
    for variable in (0..result.owner().solver.num_vars() as u32).map(Var) {
        if map.accepted_variable(variable, map.stream()).is_err() {
            holes += 1;
            assert!(!atoms.contains(&variable));
        }
    }
    assert!(holes >= 2);
}

#[test]
fn continuation_seal_unwind_defers_old_checker_under_the_current_control() {
    use crate::engine::retained::SEAL_UNWIND_PROBE;
    let (mut session, first, initial_control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &initial_control).unwrap();
    let mut owner = checked_sat_owner(&first, &initial_control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let control = CheckControl::new(&CheckLimits::default());
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    SEAL_UNWIND_PROBE.with(|probe| probe.set(true));
    let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = continue_checked(owner, sink, &second, &control);
    }));
    SEAL_UNWIND_PROBE.with(|probe| probe.set(false));
    assert!(unwind.is_err());
    assert_eq!(initial_control.poll(), Ok(()));
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Steps
        ))
    );
    crate::check_control::finish_disposal();
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 3);
    for event in events.iter() {
        assert_ne!(event.thread, std::thread::current().id(), "{event:?}");
        if event.failed.is_some() {
            assert_eq!(event.failed, Some(true));
        }
        if event.label == "old" {
            assert!(event.steps > 0 && event.introductions > 0);
        }
    }
}

#[test]
fn continuation_attach_refusal_defers_new_checker_under_the_current_control() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let (mut session, first, initial_control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &initial_control).unwrap();
    let mut owner = checked_sat_owner(&first, &initial_control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let control = CheckControl::new(&CheckLimits::default());
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::WrongAttachControlStopped));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::Stopped(StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Steps
                ))
            ))
        ))
    ));
    assert_eq!(initial_control.poll(), Ok(()));
    crate::check_control::finish_disposal();
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 3);
    for event in events.iter() {
        assert_ne!(event.thread, std::thread::current().id(), "{event:?}");
        if event.failed.is_some() {
            assert_eq!(event.failed, Some(true));
        }
    }
    OBSERVATION.with(|state| assert_eq!(state.borrow().compatibility_passes, 1));
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (1, 1)));
}

#[test]
fn continuation_healthy_current_control_disposes_inline_despite_a_stopped_old_control() {
    for success in [false, true] {
        let (mut session, first, initial_control) = prepared_script(FIRST);
        let dag = Dag::build(&first, &initial_control).unwrap();
        let mut owner = checked_sat_owner(&first, &initial_control, &dag);
        let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
        let control = CheckControl::new(&CheckLimits::default());
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "encoding"));
        owner.solver.certificate.continuation_probe =
            Some(PayloadDropProbe::new(events.clone(), "old"));
        let mut sink = fresh(&second, &control);
        sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
        if !success {
            sink.evidence_level = UnsatEvidenceLevel::Trusted;
        }
        assert_eq!(
            initial_control.exhaust(crate::check_control::ResourceKind::Steps),
            Err(StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Steps
            ))
        );
        reset_observation();
        let result = continue_checked(owner, sink, &second, &control);
        if success {
            assert!(result.is_ok());
        } else {
            assert!(matches!(result, Err(ContinuationRefusal::Consumed(_))));
            TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
        }
        drop(result);
        assert_eq!(control.poll(), Ok(()));
        crate::check_control::finish_disposal();
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 3);
        for event in events.iter() {
            assert_eq!(
                event.thread,
                std::thread::current().id(),
                "success={success} {event:?}"
            );
            if event.label == "old" || (!success && event.label == "new") {
                assert_eq!(event.failed, Some(true));
            }
        }
    }
}

mod failure_matrix_tests {
    include!("retirement_failure_matrix_tests.rs");
}

fn cut45_retire<'old, 'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'old>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> super::super::super::retained_continuation::RetiredEngine<'a, NoLrat> {
    match continue_checked(owner, fresh(snapshot, control), snapshot, control) {
        Ok(result) => result,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("reusable: {reason:?}"),
        Err(ContinuationRefusal::Consumed(error)) => panic!("consumed: {error:?}"),
    }
}

fn cut45_third_chain(same_snapshot: bool) {
    use super::super::super::retained_continuation::CARRIER_PROBE;
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let first_storage = owner.solver.consumers_for_test();
    let first_binding = owner.solver.certificate.builder.binding().clone();
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "first checker"));
    CARRIER_PROBE.with(|probe| {
        *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "first capture"));
    });
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let mut result = cut45_retire(owner, &second, &control);
    let (first_raw, second_stamp) = OBSERVATION.with(|state| {
        let state = state.borrow();
        (state.raw.clone(), state.issued.as_ref().unwrap().clone())
    });
    for (artifact, raw, admin) in &first_raw {
        if !admin {
            let mut expected = raw.clone();
            expected.sort_unstable();
            assert!(first_storage.iter().any(|consumer| {
                let mut body = consumer.lits.clone();
                body.sort_unstable();
                consumer.artifact == *artifact && body == expected
            }));
        }
    }
    {
        let events = events.lock().unwrap();
        assert_eq!(events.len(), 2);
        let capture = events
            .iter()
            .find(|event| event.label == "first capture")
            .unwrap();
        assert!(capture.introductions > 0);
        let checker = events
            .iter()
            .find(|event| event.label == "first checker")
            .unwrap();
        assert!(checker.steps > 0);
        assert_eq!(checker.introductions, 0);
        assert_eq!(checker.failed, Some(true));
    }
    let sink = &result.owner().solver.certificate;
    let second_binding = sink.builder.binding().clone();
    assert!(!first_binding.same_check(&second_binding));
    let counts = sink.structural_capture.record_counts();
    let second_stream = sink.replay_stream.as_ref().unwrap().clone();
    assert!(counts.introductions > 0 && counts.clauses > 0);
    let labels = sink.structural_capture.recapture_labels_for_test();
    assert!(!labels.0.is_empty() && !labels.1.is_empty() && !labels.2.is_empty());
    assert_eq!(
        sink.structural_capture.local_context(),
        Some(result.owner().solver.local_context_for_test())
    );
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    result.owner_mut().solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "second checker"));
    CARRIER_PROBE.with(|probe| {
        *probe.borrow_mut() = Some(PayloadDropProbe::new(events.clone(), "second capture"));
    });
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    let target = if same_snapshot { &second } else { &third };
    reset_observation();
    let third_result = cut45_retire(result.into_owner(), target, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        let stamp = state.carrier_stamp.as_ref().unwrap();
        let issued = state.issued.as_ref().unwrap();
        assert_eq!((stamp.owner, stamp.incarnation, stamp.ordinal), (issued.owner, issued.incarnation, issued.ordinal));
        assert_eq!(issued.ordinal, second_stamp.ordinal + 1);
        assert!(stamp.capture.same_identity(&issued.capture));
        assert_eq!(state.carrier_counts, Some(counts));
        assert!(state.carrier_binding.as_ref().unwrap().same_check(&second_binding));
        assert!(!state.carrier_binding.as_ref().unwrap().same_check(&first_binding));
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.replay_mutations, (0, 0));
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved);
        assert!(state.revoked_sinks.is_empty());
        for (artifact, raw, admin) in &first_raw {
            if !admin {
                assert!(state.raw.iter().any(|(current, body, _)| current == artifact && body == raw));
            }
        }
        eprintln!("third same_snapshot={same_snapshot} ordinal={} carrier_counts={counts:?} roles={:?} replay={:?}", issued.ordinal, state.roles, state.replay_mutations);
    });
    let sink = &third_result.owner().solver.certificate;
    let current = sink.structural_capture.recapture_labels_for_test();
    assert!(current.0.iter().all(|id| !labels.0.contains(id)));
    assert!(!std::sync::Arc::ptr_eq(
        &second_stream,
        sink.replay_stream.as_ref().unwrap()
    ));
    assert!(!current.1.is_empty() && !current.2.is_empty());
    assert!(sink
        .structural_capture
        .capture_binding()
        .unwrap()
        .same_check(sink.builder.binding()));
    assert_eq!(
        sink.structural_capture.local_context(),
        Some(third_result.owner().solver.local_context_for_test())
    );
    sink.structural_capture
        .audit_structure(target, &control)
        .unwrap();
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 4);
    assert!(events.iter().any(
        |event| event.label == "second capture" && event.introductions == counts.introductions
    ));
    assert!(events.iter().any(|event| event.label == "second checker"
        && event.introductions == 0
        && event.steps > 0));
}

#[test]
fn third_replay_owns_second_stream() {
    cut45_third_chain(false);
}

#[test]
fn cut45_same_snapshot_third_transaction_records_context() {
    cut45_third_chain(true);
}

#[test]
fn cut45_same_transaction_repeat_skips_context_hook_and_recaptures_actual_context() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let first_context = owner
        .solver
        .certificate
        .structural_capture
        .local_context()
        .unwrap();
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut result = cut45_retire(owner, &second, &control);
    let activation = result.activation().to_vec();
    let solver = &mut result.owner_mut().solver;
    solver
        .set_artifact_context(ArtifactId::LOCAL, ArtifactId::LOCAL)
        .unwrap();
    let actual = solver.local_context_for_test();
    assert_ne!(actual, first_context);
    let storage = solver.replay_storage_for_test();
    let counts = solver.certificate.structural_capture.record_counts();
    solver.certificate.structural_capture.omit_local_context();
    assert_eq!(solver.certificate.structural_capture.local_context(), None);
    let repeated = solver.repeat_checked_transaction_for_test(&second, &control);
    assert_eq!(repeated, activation);
    assert_eq!(solver.certificate.structural_capture.local_context(), None);
    solver
        .recapture_retired_context(&control, |sink, current, registry| {
            assert_eq!(current, actual);
            assert!(sink.recapture_local_context(current, current, registry)?);
            Ok(())
        })
        .unwrap();
    assert_eq!(
        solver.certificate.structural_capture.local_context(),
        Some(actual)
    );
    assert_eq!(
        solver.certificate.structural_capture.record_counts(),
        counts
    );
    assert_eq!(solver.replay_storage_for_test(), storage);
    solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
}

#[test]
fn cut45_theory_pop_recipe_refusal_exposes_ordinary_check_fence() {
    use super::super::super::replay_plan::{NeededRecords, ReplayPlan};
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let diagnostic = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (carrier, mut solver) = replay_pair(diagnostic, &second, &control);
    let census = solver.checked_occurrences(&second).unwrap();
    ReplayPlan::build(&carrier, &census).expect("obsolete theory witnesses were retired");
    let (snapshot, check_control, _, view) = census.planning_context();
    for (source, emission, admin) in census.planning_records() {
        if admin {
            continue;
        }
        let (origin, _, _) = NeededRecords::resolve_for_test(
            carrier.graph(),
            snapshot,
            check_control,
            source,
            emission,
            view,
        )
        .unwrap()
        .unwrap();
        assert!(!matches!(
            &carrier.graph().introductions()[origin.record],
            IntroductionRecipe::Theory(_)
        ));
    }
    drop(census);
    drop(solver);
    drop(carrier);
    reset_observation();
    let mut result = cut45_retire(owner, &second, &control);
    assert!(!result.owner().solver.certificate.failed.get());
    assert!(matches!(
        result
            .owner_mut()
            .solver
            .begin_retained_check(&second, &control),
        Err(RetainedPreparationError::Aborted(
            RetainedAbort::FailedOwner
        ))
    ));
    let (answer, certificate) = solve_with_certificate(
        &second,
        &control,
        &mut EngineStats::default(),
        fresh(&second, &control),
    );
    assert!(matches!(answer, EngineAnswer::Sat(_)));
    assert!(!certificate.failed.get());
}

#[test]
fn retained_theory_needed_by_a_retained_root_still_refuses_read_only() {
    super::pop_original_lifetime_tests::protected_absent_original_refusal(false, true);
}

#[test]
fn cut45_typed_reverse_allocation_retires_twice() {
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert p)(assert q)(assert r)(check-sat)");
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    let pool: Vec<_> = (0..3).map(|_| encoder.new_var()).collect();
    assert!(pool.windows(2).all(|pair| pair[0] < pair[1]));
    let arguments: Vec<_> = (0..dag.len() as u32)
        .filter(|&node| matches!(dag.node(node).operator, Operator::Apply(_)))
        .collect();
    assert_eq!(arguments.len(), pool.len());
    for (&node, &physical) in arguments.iter().zip(pool.iter().rev()) {
        let term = first.ir_term(dag.ir_id(node)).unwrap();
        assert!(encoder
            .solver
            .certificate
            .atom(TermRef::Original(term), physical.pos()));
        encoder.lits[node as usize] = physical.pos();
    }
    for (dense, &physical) in pool.iter().rev().enumerate() {
        assert_eq!(
            encoder
                .solver
                .certificate
                .project_literal(physical.pos().into())
                .unwrap()
                .unwrap()
                .variable,
            dense as u32 + 1
        );
    }
    for (index, &physical) in pool.iter().rev().enumerate() {
        let root = &first.assertions()[index];
        let step = encoder
            .solver
            .certificate
            .builder
            .step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(root.id),
                term: TermRef::Original(root.term),
            });
        assert!(encoder.solver.certificate.submit(step).is_some());
        let artifact = encoder.assertion_artifacts[index];
        let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
        let mut body = vec![physical.pos()];
        assert!(
            encoder.solver.certificate.original_root(
                &first,
                InputOccurrence::Assertion(root.id),
                root.term,
                &mut body,
                &metadata
            ),
            "{:?}",
            encoder.solver.certificate.failure
        );
        encoder.add_clause_slice(&body, ClauseSource::OriginalAssertion, artifact);
    }
    assert!(encoder.solver.certificate.ready_for_search());
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    for physical in &pool {
        assert!(owner
            .solver
            .consumers_for_test()
            .iter()
            .any(|consumer| consumer.lits.iter().any(|lit| lit.var() == *physical)));
    }
    let result = cut45_retire(owner, &second, &control);
    for (dense, &physical) in pool.iter().rev().enumerate() {
        assert_eq!(
            result
                .owner()
                .solver
                .certificate
                .project_literal(physical.pos().into())
                .unwrap()
                .unwrap()
                .variable,
            dense as u32 + 1
        );
    }
    let result = cut45_retire(result.into_owner(), &third, &control);
    for (dense, &physical) in pool.iter().rev().enumerate() {
        assert_eq!(
            result
                .owner()
                .solver
                .certificate
                .project_literal(physical.pos().into())
                .unwrap()
                .unwrap()
                .variable,
            dense as u32 + 1
        );
    }
    result
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&third, &control)
        .unwrap();
}

#[test]
fn cut45_replays_after_construction_indexes_and_mirrors_are_dropped() {
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let sink = &mut owner.solver.certificate;
    let counts = sink.structural_capture.record_counts();
    let labels = sink.structural_capture.recapture_labels_for_test();
    assert!(
        labels.0.len() > 1 && !labels.1.is_empty() && !labels.2.is_empty() && !labels.3.is_empty()
    );
    assert!(sink.sat_terms.iter().any(Option::is_some));
    assert!(!sink.equality_lits.is_empty());
    eprintln!(
        "mirrors sat_terms={} equalities={} accepted_clauses={}",
        sink.sat_terms.len(),
        sink.equality_lits.len(),
        sink.accepted_clauses.len()
    );
    sink.structural_capture.discard_fresh_index_for_test();
    sink.sat_terms.clear();
    sink.equality_lits.clear();
    sink.scopes.clear();
    sink.roots.clear();
    sink.accepted_clauses.clear();
    sink.accepted_clause_keys.clear();
    let dropped = sink.structural_capture.recapture_labels_for_test();
    assert!(
        dropped.0.is_empty()
            && dropped.1.is_empty()
            && dropped.2.is_empty()
            && dropped.3.is_empty()
    );
    assert_eq!(sink.structural_capture.record_counts(), counts);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.replay_mutations, (0, 0));
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved);
        assert_eq!(state.compatibility_passes, 1);
    });
    result
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
}

#[test]
fn cut45_dependency_providers_refuse_compatibility_before_detach() {
    for family in [
        "Scope",
        "Term",
        "Atom",
        "Alias",
        "Definition",
        "EqualityAtom",
        "DefaultEncoding",
    ] {
        let combined = !matches!(family, "Alias" | "DefaultEncoding");
        let script = if combined {
            COMBINED_FIRST
        } else {
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(check-sat)"
        };
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = if combined {
            combined_checked_owner(&first, &control, &dag)
        } else {
            checked_sat_owner(&first, &control, &dag)
        };
        let (second, _) = append_prepared(
            &mut session,
            if combined {
                "(pop 1)(check-sat)"
            } else {
                "(check-sat)"
            },
        );
        let sink = fresh(&second, &control);
        let evidence = owner
            .preview_compatibility(&sink, &second, &control)
            .unwrap();
        let graph = &mut owner.solver.certificate.structural_capture;
        graph.discard_fresh_index_for_test();
        let record = evidence.records.iter().copied().find(|&record| {
            let recipe = &graph.introductions()[record];
            match family {
                "Scope" | "Definition" => matches!(recipe, IntroductionRecipe::Definition { .. }),
                "Term" => matches!(recipe, IntroductionRecipe::Term { arguments, .. } if !arguments.is_empty()),
                "Atom" => matches!(recipe, IntroductionRecipe::Atom { .. }),
                "Alias" => matches!(recipe, IntroductionRecipe::Alias { .. }),
                "DefaultEncoding" => matches!(recipe, IntroductionRecipe::DefaultEncoding { .. }),
                "EqualityAtom" => matches!(recipe, IntroductionRecipe::EqualityAtom { .. }),
                _ => unreachable!(),
            }
        }).unwrap_or_else(|| panic!("needed {family} provider absent"));
        assert!(evidence.records.contains(&record));
        match &mut graph.introductions_mut_for_test()[record] {
            IntroductionRecipe::Definition { scope, .. } if family == "Scope" => {
                *scope = usize::MAX
            }
            IntroductionRecipe::Term { arguments, .. } => {
                arguments[0] = CapturedTerm::Derived(usize::MAX)
            }
            IntroductionRecipe::Atom { variable, .. } => *variable = Var(u32::MAX),
            IntroductionRecipe::Alias { term, .. } => *term = CapturedTerm::Derived(usize::MAX),
            IntroductionRecipe::Definition { term, .. } => {
                *term = CapturedTerm::Derived(usize::MAX)
            }
            IntroductionRecipe::DefaultEncoding { term, .. } => {
                *term = CapturedTerm::Derived(usize::MAX)
            }
            IntroductionRecipe::EqualityAtom { left, .. } => {
                *left = CapturedTerm::Derived(usize::MAX)
            }
            _ => unreachable!(),
        }
        let storage = owner.solver.preview_readback_for_test();
        reset_observation();
        match continue_checked(owner, sink, &second, &control) {
            Err(ContinuationRefusal::Reusable {
                owner,
                sink,
                reason,
            }) => {
                assert_eq!(
                    reason,
                    ReplayIncompatibility::MissingRecipe,
                    "{family} record {record}"
                );
                assert_eq!(owner.solver.preview_readback_for_test(), storage);
                assert!(sink.compatibility_sink_unused());
                assert!(!owner.solver.certificate.failed.get());
                eprintln!("omitted {family} provider={record}: Reusable(MissingRecipe)");
            }
            Err(ContinuationRefusal::Consumed(error)) => {
                panic!("{family} record {record}: consumed {error:?}")
            }
            Ok(_) => panic!("missing {family} provider replayed"),
        }
        TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    }
}

#[test]
fn cut45_administrative_unit_omission_on_previously_retired_owner() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let script =
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(assert (not p))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_search_owner(&first, &control, &dag, false);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = cut45_retire(owner, &second, &control);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    retired.owner_mut().solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&third, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::OmitRole(8)));
    let result = continue_checked(retired.into_owner(), sink, &third, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        ))
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        let (ordinal, source, body, admin) = state.omitted_role.as_ref().unwrap();
        assert!(*admin && source.starts_with("Unit"));
        assert_eq!(body.len(), 1);
        assert!(body[0].is_negated());
        assert!(!state.approved_ordinals.contains(ordinal));
        assert_eq!(state.phase, "seal");
        eprintln!("administrative unit omission ordinal={ordinal} source={source} raw={body:?}");
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 2);
    assert!(events.iter().all(|event| event.failed == Some(true)));
}

fn cut45_omit_root_source(long: bool) {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let script = if long {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (not p) (not q) r))(assert p)(assert q)(check-sat)"
    } else {
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert (or (not p) q))(assert p)(check-sat)"
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    for (index, root) in first.assertions().iter().enumerate() {
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_snapshot([root.id], &first).unwrap(),
            ValidityContext::Local,
        )
        .unwrap();
        encoder.assertion_artifacts[index] =
            RetainedCheckingCertificate::admit_metadata(&mut encoder.solver, &first, metadata)
                .unwrap();
    }
    encoder.encode(&control).unwrap();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let name = if long { "r" } else { "q" };
    let node = (0..dag.len() as u32).find(|&node| matches!(dag.node(node).operator, Operator::Apply(declaration) if first.declaration(declaration).unwrap().name == name)).unwrap();
    let root = encoder.lit(node).var();
    let source = encoder
        .solver
        .root_sources_for_test()
        .into_iter()
        .find(|(lit, _, _)| *lit == root.pos())
        .unwrap();
    assert_eq!(source.2.len(), if long { 3 } else { 2 });
    assert!(encoder.solver.consumers_for_test().iter().any(|consumer| {
        let mut body = consumer.lits.clone();
        let mut expected = source.2.clone();
        body.sort_unstable();
        expected.sort_unstable();
        body == expected && consumer.location.0 == if long { "original" } else { "binary" }
    }));
    let true_lit = encoder.true_lit;
    let mut owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    let role = if long { 10 } else { 9 };
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::OmitRole(role)));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        ))
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        let (ordinal, location, raw, admin) = state.omitted_role.as_ref().unwrap();
        assert!(!admin && location.starts_with("Reason"));
        assert_eq!(raw, &source.2);
        assert!(!state.approved_ordinals.contains(ordinal));
        assert_eq!(state.phase, "seal");
        eprintln!("root_source long={long} source={source:?} omitted={ordinal} raw={raw:?}");
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 2);
    assert!(events.iter().all(|event| event.failed == Some(true)));
}

#[test]
fn cut45_omits_root_reason_from_real_binary_source() {
    cut45_omit_root_source(false);
}

#[test]
fn cut45_omits_root_reason_from_real_long_source() {
    cut45_omit_root_source(true);
}

#[test]
fn cut45_shifted_negative_alias_and_default_retire_twice() {
    let script = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor (not p) q r))(assert (or p q r))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    let unused = encoder.new_var();
    let unused_term = encoder
        .solver
        .certificate
        .fresh_term(first.bool_sort(), Operator::BoolConst(false), Box::new([]))
        .unwrap();
    assert!(encoder.solver.certificate.atom(unused_term, unused.pos()));
    encoder.encode(&control).unwrap();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let map = encoder.solver.certificate.current_map.as_ref().unwrap();
    let prior: FxHashMap<_, _> = (0..encoder.solver.num_vars() as u32)
        .map(Var)
        .filter_map(|variable| {
            map.accepted_variable(variable, map.stream())
                .ok()
                .map(|dense| (variable, dense))
        })
        .collect();
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    let retired = cut45_retire(owner, &second, &control);
    let mut observed = std::collections::BTreeSet::new();
    let assert_families =
        |owner: &RetainedEngine<RetainedCheckingCertificate<'_>>,
         observed: &mut std::collections::BTreeSet<&'static str>| {
            let sink = &owner.solver.certificate;
            let map = sink.current_map.as_ref().unwrap();
            assert!(map.accepted_variable(unused, map.stream()).is_err());
            for recipe in sink.structural_capture.introductions() {
                let (family, variables) = match recipe {
                    IntroductionRecipe::Alias { literal, .. } => (
                        if literal.is_negated() {
                            "Alias-negative"
                        } else {
                            "Alias-positive"
                        },
                        vec![literal.var()],
                    ),
                    IntroductionRecipe::Definition {
                        variable,
                        auxiliaries,
                        ..
                    } => {
                        for (auxiliary, _) in auxiliaries {
                            let dense = map.accepted_variable(*auxiliary, map.stream()).unwrap();
                            assert!(prior[auxiliary] > dense);
                            observed.insert("Definition-auxiliary");
                        }
                        ("Definition", vec![*variable])
                    }
                    IntroductionRecipe::DefaultEncoding {
                        literal,
                        auxiliaries,
                        ..
                    } => {
                        for (auxiliary, _) in auxiliaries {
                            let dense = map.accepted_variable(*auxiliary, map.stream()).unwrap();
                            assert!(prior[auxiliary] > dense);
                            observed.insert("Default-auxiliary");
                        }
                        ("Default", vec![literal.var()])
                    }
                    _ => continue,
                };
                for variable in variables {
                    let dense = map.accepted_variable(variable, map.stream()).unwrap();
                    if prior[&variable] == dense {
                        continue;
                    }
                    assert!(prior[&variable] > dense, "{family} physical {variable:?}");
                    observed.insert(family);
                    for positive in [false, true] {
                        assert_eq!(
                            map.project(SatLiteral {
                                variable: variable.0,
                                positive
                            })
                            .unwrap(),
                            Some(SatLiteral {
                                variable: dense,
                                positive
                            })
                        );
                    }
                }
            }
        };
    assert_families(retired.owner(), &mut observed);
    let retired = cut45_retire(retired.into_owner(), &third, &control);
    assert_families(retired.owner(), &mut observed);
    for family in ["Alias-negative", "Default", "Default-auxiliary"] {
        assert!(observed.contains(family), "{observed:?}");
    }
    eprintln!("shifted families {observed:?}");
    assert!(retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&third, &control)
        .is_ok());
}

#[test]
fn cut45_detach_rejection_is_returned_as_consuming_abort() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::DetachRejected));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        ))
    ));
    assert_eq!(control.poll(), Ok(()));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.compatibility_passes, 1);
        assert!(state.issued.is_none());
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 2);
    assert!(events.iter().all(|event| event.failed == Some(true)));
    assert!(events
        .iter()
        .any(|event| event.cause.as_deref() == Some("Preparation(Rejected(InvalidTransaction))")));
}

#[test]
fn cut45_retirement_latched_stop_precedes_healthy_control_transition_abort() {
    use super::super::super::retained_continuation::{Fault, FAULT};
    let (mut session, first, control) = prepared_script(FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.solver.certificate.continuation_probe =
        Some(PayloadDropProbe::new(events.clone(), "old"));
    let mut sink = fresh(&second, &control);
    sink.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "new"));
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::RetirementLatchedStop));
    let result = continue_checked(owner, sink, &second, &control);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::Stopped(StopReason::Cancelled)
            ))
        ))
    ));
    assert_eq!(control.poll(), Ok(()));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.phase, "retire");
    });
    let events = events.lock().unwrap();
    assert_eq!(events.len(), 2);
    assert!(events.iter().all(|event| event.failed == Some(true)));
    assert!(events
        .iter()
        .any(|event| event.cause.as_deref() == Some("Preparation(Aborted(Stopped(Cancelled)))")));
}
const ORBIT_SCRIPT: &str = concat!(
    "(set-logic QF_UF)",
    "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-const u U)",
    "(declare-sort V 0)(declare-const d V)(declare-const e V)(declare-const f V)(declare-const y V)(declare-const z V)",
    "(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))(assert (or (= u a) (= u b) (= u c)))",
    "(assert (distinct d e f))(assert (or (= y d) (= y e) (= y f)))(assert (or (= z d) (= z e) (= z f)))",
    "(push 1)(assert true)(check-sat)",
);

fn cut47_orbit_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    scoped_later: bool,
) -> (RetainedEngine<RetainedCheckingCertificate<'a>>, Var) {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    let unused = cut46_unused_atom(&mut encoder, snapshot);
    encoder.encode(control).unwrap();
    let (breaking, witnesses) =
        symmetry::symmetry_breaking_with_witnesses(dag, &SymmetryBudget::default());
    assert!(encoder
        .solver
        .certificate
        .symmetry_available(snapshot, dag, &witnesses));
    let mut blocks = 0;
    for (index, clause) in breaking.clauses.into_iter().enumerate() {
        let witness = witnesses[index].as_ref().unwrap();
        blocks += usize::from(witness.position == 0);
        let (pairs, metadata) = clause.into_parts();
        let body: Vec<_> = pairs
            .iter()
            .map(|&(term, constant)| {
                encoder.equality(
                    encoder.node_cell(term),
                    encoder.node_cell(constant),
                    term,
                    constant,
                )
            })
            .collect();
        assert!(encoder
            .solver
            .certificate
            .symmetry_clause(snapshot, dag, witness, &pairs, &body));
        // Scoped retention is a typed fixture: the producer uses SingleQuery metadata.
        let metadata = if scoped_later && blocks == 2 {
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                metadata.provenance().clone(),
                ValidityContext::Scoped(
                    ScopeToken::for_assertion(snapshot, snapshot.assertions()[0].id).unwrap(),
                ),
            )
            .unwrap()
        } else {
            metadata
        };
        let artifact =
            RetainedCheckingCertificate::admit_metadata(&mut encoder.solver, snapshot, metadata)
                .unwrap();
        encoder.add_clause_slice(&body, ClauseSource::Symmetry, artifact);
    }
    assert_eq!(blocks, 2, "two accepted Orbit blocks required");
    encoder.bind_certificate_nodes();
    assert!(
        encoder.solver.certificate.ready_for_search(),
        "{:?}",
        encoder.solver.certificate.failure
    );
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    let true_lit = encoder.true_lit;
    (
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit),
        unused,
    )
}

type Cut47Orbit = (usize, usize, u32, usize, Vec<Lit>);

fn cut47_orbits(
    capture: &super::super::super::structural_capture::StructuralCapture,
) -> Vec<Cut47Orbit> {
    use super::super::super::structural_capture::CapturedAtom;
    capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| {
            let IntroductionRecipe::Orbit(orbit) = recipe else {
                return None;
            };
            let literals = orbit
                .clause
                .iter()
                .map(|literal| {
                    assert!(literal.positive, "accepted Orbit uses positive term atoms");
                    let CapturedAtom::Term(term) = literal.atom else {
                        panic!("Orbit must be term-backed")
                    };
                    let binding = capture.introductions()[..index]
                        .iter()
                        .rev()
                        .find_map(|provider| match provider {
                            IntroductionRecipe::Alias { term: t, literal }
                            | IntroductionRecipe::DefaultEncoding {
                                term: t, literal, ..
                            } if *t == term => Some(*literal),
                            IntroductionRecipe::Atom { term: t, variable } if *t == term => {
                                Some(variable.pos())
                            }
                            _ => None,
                        })
                        .expect("Orbit term binding required");
                    if literal.positive {
                        binding
                    } else {
                        !binding
                    }
                })
                .collect();
            Some((
                index,
                orbit.block,
                orbit.position,
                orbit.range_premise,
                literals,
            ))
        })
        .collect()
}

#[test]
fn cut47_real_single_query_orbits_retire() {
    let (mut session, first, control) = prepared_script(ORBIT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let (owner, _) = cut47_orbit_owner(&first, &control, &dag, false);
    let old = cut47_orbits(&owner.solver.certificate.structural_capture);
    assert!(old.len() >= 4 && old.iter().any(|r| r.2 > 0));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| assert!(old.iter().all(|r| !state.borrow().needed.contains(&r.0))));
    assert!(cut47_orbits(&result.owner().solver.certificate.structural_capture).is_empty());
    eprintln!("real SingleQuery first_orbits={} second_needed_orbits=0 outer_assertions={} live_assertions={}", old.len(), first.assertions().len()-1, second.assertions().len());
}

#[test]
fn cut47_shifted_needed_orbit_third_chain() {
    let (mut session, first, control) = prepared_script(ORBIT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let (owner, unused) = cut47_orbit_owner(&first, &control, &dag, true);
    let prior = cut46_dense(&owner);
    let first_binding = owner.solver.certificate.builder.binding().clone();
    let old_capture = &owner.solver.certificate.structural_capture;
    let old = cut47_orbits(old_capture);
    let first_block = old_capture.recapture_orbit_label_for_test(1).unwrap();
    assert!(old.iter().filter(|r| r.1 == 1).any(|r| r.2 > 0));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        for record in &old {
            assert_eq!(
                state.needed.contains(&record.0),
                record.1 == 1,
                "Orbit record {} block {} not selected as expected",
                record.0,
                record.1
            );
            if record.1 == 1 {
                assert!(
                    state.needed.contains(&record.3),
                    "Orbit range premise not needed"
                );
            }
        }
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved);
    });
    let sink = &result.owner().solver.certificate;
    let second_binding = sink.builder.binding().clone();
    assert!(!first_binding.same_check(&second_binding));
    let second_stream = sink.replay_stream.as_ref().unwrap().clone();
    let current = cut47_orbits(&sink.structural_capture);
    let second_block = sink
        .structural_capture
        .recapture_orbit_label_for_test(0)
        .unwrap();
    assert_ne!(first_block, second_block);
    assert_eq!(
        sink.structural_capture.recapture_labels_for_test().3,
        vec![second_block]
    );
    let later: Vec<_> = old.iter().filter(|r| r.1 == 1).collect();
    assert_eq!(current.len(), later.len());
    for (source, recaptured) in later.iter().zip(&current) {
        assert_eq!((recaptured.1, recaptured.2), (0, source.2));
        assert_eq!(
            recaptured.4, source.4,
            "Orbit signs or physical bindings changed"
        );
        assert!(matches!(
            sink.structural_capture.introductions()[recaptured.0],
            IntroductionRecipe::Orbit(_)
        ));
        assert!(matches!(
            sink.structural_capture.introductions()[recaptured.3],
            IntroductionRecipe::OriginalRoot { .. } | IntroductionRecipe::Conjunct { .. }
        ));
        assert!(sink
            .structural_capture
            .clauses()
            .iter()
            .any(|row| row.record == recaptured.0 && row.source == ClauseSource::Symmetry));
        eprintln!("Orbit first_record={} second_record={} first_block_local={} second_block_local={} first_block={first_block:?} second_block={second_block:?} position={} first_range={} second_range={} signed_physical={:?}", source.0, recaptured.0, source.1, recaptured.1, recaptured.2, source.3, recaptured.3, recaptured.4);
        for literal in &recaptured.4 {
            cut46_shift("Orbit-term", literal.var(), prior[&literal.var()], sink);
        }
    }
    let map = sink.current_map.as_ref().unwrap();
    assert!(map.accepted_variable(unused, map.stream()).is_err());
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    let counts = sink.structural_capture.record_counts();
    let second_stamp = OBSERVATION.with(|state| state.borrow().issued.as_ref().unwrap().clone());
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let third_result = cut45_retire(result.into_owner(), &third, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(
            current.iter().all(|r| state.needed.contains(&r.0)),
            "recaptured Orbit not needed by third chain"
        );
        assert_eq!(state.carrier_counts, Some(counts));
        assert!(state
            .carrier_binding
            .as_ref()
            .unwrap()
            .same_check(&second_binding));
        assert!(!state
            .carrier_binding
            .as_ref()
            .unwrap()
            .same_check(&first_binding));
        assert_eq!(
            state.issued.as_ref().unwrap().ordinal,
            second_stamp.ordinal + 1
        );
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved);
    });
    let third_sink = &third_result.owner().solver.certificate;
    assert!(!std::sync::Arc::ptr_eq(
        &second_stream,
        third_sink.replay_stream.as_ref().unwrap()
    ));
    let third_orbits = cut47_orbits(&third_sink.structural_capture);
    assert_eq!(third_orbits.len(), current.len());
    let third_block = third_sink
        .structural_capture
        .recapture_orbit_label_for_test(0)
        .unwrap();
    assert_eq!(third_block, second_block);
    assert!(!third_sink.builder.binding().same_check(&second_binding));
    for (second, third) in current.iter().zip(&third_orbits) {
        assert_eq!((third.1, third.2, &third.4), (0, second.2, &second.4));
        eprintln!(
            "Orbit third_record={} third_block={third_block:?} position={} range={}",
            third.0, third.2, third.3
        );
    }
    third_sink
        .structural_capture
        .audit_structure(&third, &control)
        .unwrap();
}

#[test]
fn cut47_missing_orbit_term_provider_is_reusable_before_detach() {
    use super::super::super::structural_capture::CapturedAtom;
    let (mut session, first, control) = prepared_script(ORBIT_SCRIPT);
    let dag = Dag::build(&first, &control).unwrap();
    let (mut owner, _) = cut47_orbit_owner(&first, &control, &dag, true);
    let capture = &mut owner.solver.certificate.structural_capture;
    let (orbit_index, term) = capture
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(index, recipe)| {
            let IntroductionRecipe::Orbit(orbit) = recipe else {
                return None;
            };
            if orbit.block != 1 {
                return None;
            }
            let CapturedAtom::Term(term) = orbit.clause[0].atom else {
                unreachable!()
            };
            Some((index, term))
        })
        .unwrap();
    let provider = capture.introductions()[..orbit_index]
        .iter()
        .position(|r| matches!(r, IntroductionRecipe::Alias { term: t, .. } if *t == term))
        .unwrap();
    let IntroductionRecipe::Alias { term: binding, .. } =
        &mut capture.introductions_mut_for_test()[provider]
    else {
        unreachable!()
    };
    *binding = CapturedTerm::Original(dag.ir_id(*dag.assertions.last().unwrap()));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    capture.audit_structure(&second, &control).unwrap();
    let storage = owner.solver.consumers_for_test();
    let steps = owner.solver.certificate.checker.emitted_step_count();
    let counts = owner.solver.certificate.structural_capture.record_counts();
    let dense = cut46_dense(&owner);
    reset_observation();
    TRANSPORT_MOVES.with(|moves| *moves.borrow_mut() = (0, 0));
    match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Err(ContinuationRefusal::Reusable {
            owner,
            sink,
            reason,
        }) => {
            assert_eq!(reason, ReplayIncompatibility::MissingRecipe);
            assert_eq!(owner.solver.consumers_for_test(), storage);
            assert_eq!(owner.solver.certificate.checker.emitted_step_count(), steps);
            assert_eq!(
                owner.solver.certificate.structural_capture.record_counts(),
                counts
            );
            assert_eq!(cut46_dense(&owner), dense);
            assert_eq!(sink.checker.emitted_step_count(), 0);
            assert!(sink.failure.is_none());
            eprintln!("Orbit missing_provider={provider} orbit={orbit_index} typed=Reusable(MissingRecipe) detach=0 old_steps={steps} new_steps=0");
        }
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("Orbit provider omission consumed: {error:?}")
        }
        Ok(_) => panic!("missing Orbit provider accepted"),
    }
    TRANSPORT_MOVES.with(|moves| assert_eq!(*moves.borrow(), (0, 0)));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.compatibility_passes, 1);
        assert!(state.issued.is_none());
        assert!(state.revoked_sinks.is_empty());
    });
}

// ROOTS-C2 keeps the original search control; the second case adds a SAT EUF gate.
fn roots_c2_search_script(theory: bool) -> String {
    let mut script = String::from("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(declare-fun f (U) U)(assert (= (f a) b))(assert (= (f b) c))(assert (= (f c) a))(assert (not (= a c)))");
    for prefix in ["P", "Q", "R", "S"] {
        for pigeon in 0..8 {
            for hole in 0..7 {
                script.push_str(&format!("(declare-const {prefix}{pigeon}_{hole} Bool)"));
            }
        }
        for pigeon in 0..8 {
            let row: Vec<_> = (0..7)
                .map(|hole| format!("{prefix}{pigeon}_{hole}"))
                .collect();
            script.push_str(&format!("(assert (or {}))", row.join(" ")));
            for left in 0..7 {
                for right in left + 1..7 {
                    script.push_str(&format!("(assert (or (not {prefix}{pigeon}_{left}) (not {prefix}{pigeon}_{right})))"));
                }
            }
        }
        for hole in 0..7 {
            for left in 0..8 {
                for right in left + 1..8 {
                    if hole == 0 && left == 0 && right == 1 {
                        continue;
                    }
                    script.push_str(&format!(
                        "(assert (or (not {prefix}{left}_{hole}) (not {prefix}{right}_{hole})))"
                    ));
                }
            }
        }
    }
    if theory {
        script.push_str("(declare-const aa U)(declare-const bb U)(declare-const cc U)(declare-const escape Bool)(assert (or escape (= aa bb)))(assert (or escape (= bb cc)))(assert (or escape (not (= aa cc))))(declare-const launch Bool)(assert (or launch (not escape)))(assert (or (not launch) escape))");
    }
    script.push_str("(check-sat)");
    script
}

#[test]
fn roots_c2_needed_theory_artifacts_survive_reduction_and_purge() {
    for theory in [false, true] {
        let script = roots_c2_search_script(theory);
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let probe = sat::observe::ReductionProbe::start();
        let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        assert_eq!(
            encoder.solver.solve(&assumptions, &mut || false),
            SolveResult::Sat
        );
        let true_lit = encoder.true_lit;
        let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
        let deletions = probe.take();
        let stats = owner.solver.stats();
        let graph = &owner.solver.certificate.structural_capture;
        let theory_records: Vec<_> = graph
            .introductions()
            .iter()
            .enumerate()
            .filter_map(|(record, recipe)| {
                matches!(recipe, IntroductionRecipe::Theory(_)).then_some(record)
            })
            .collect();
        eprintln!("ROOTS-C2 theory={theory} conflicts={} reductions={} theory_conflicts={} explanations={} theory_lemmas={} theory_records={} learned_deletions={} explanation_deletions={} root_satisfied_deletions={}", stats.conflicts, stats.reductions, stats.theory_conflicts, stats.explanations, stats.theory_lemmas, theory_records.len(), deletions.iter().filter(|d| d.lane == "learned").count(), deletions.iter().filter(|d| d.lane == "explanation").count(), deletions.iter().filter(|d| d.lane == "root-satisfied").count());
        for deletion in &deletions {
            eprintln!(
                "ROOTS-C2 deletion theory={theory} lane={} artifact={:?} clause={:?}",
                deletion.lane, deletion.artifact, deletion.clause
            );
        }
        assert!(stats.reductions > 0, "NOT COVERED: no real reduction");
        assert!(
            !deletions.is_empty(),
            "NOT COVERED: reduction deleted nothing"
        );
        if !theory {
            assert_eq!(
                (
                    stats.theory_conflicts,
                    stats.explanations,
                    stats.theory_lemmas,
                    theory_records.len()
                ),
                (0, 0, 0, 0),
                "old C2 search never asked EUF for a lemma"
            );
            assert!(deletions.iter().all(|d| d.lane == "learned"));
            continue;
        }
        assert!(
            stats.theory_conflicts > 0,
            "NOT COVERED: no theory conflict"
        );
        assert!(
            !theory_records.is_empty(),
            "NOT COVERED: no accepted Theory record"
        );
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let sink = fresh(&second, &control);
        let evidence = owner
            .preview_compatibility(&sink, &second, &control)
            .unwrap();
        let needed_theory: Vec<_> = evidence
            .records
            .iter()
            .filter(|record| theory_records.contains(record))
            .map(|&record| {
                let links: Vec<_> = graph
                    .links()
                    .iter()
                    .filter(|link| link.record == record)
                    .collect();
                assert_eq!(
                    links.len(),
                    1,
                    "ROOTS-C2 needed Theory must have one storage artifact: record={record}"
                );
                (record, links[0].artifact)
            })
            .collect();
        assert!(
            !needed_theory.is_empty(),
            "NOT COVERED: no needed Theory record"
        );
        for &(record, artifact) in &needed_theory {
            let roots: Vec<_> = evidence
                .seed
                .survivors
                .iter()
                .filter(|(_, emission, _)| {
                    emission.artifact() == artifact || emission.ancestry_contains(artifact)
                })
                .map(|(source, emission, _)| (*source, emission.artifact()))
                .collect();
            assert!(!roots.is_empty(), "ROOTS-C2 needed Theory has no live census ancestor: record={record} artifact={artifact:?}");
            eprintln!("ROOTS-C2 needed record={record} artifact={artifact:?} reduced={} census_roots={roots:?}", deletions.iter().any(|d| d.artifact == artifact));
        }
        reset_observation();
        let retired = match continue_checked(owner, sink, &second, &control) {
            Ok(retired) => retired,
            Err(ContinuationRefusal::Reusable { reason, .. }) => {
                panic!("ROOTS-C2 reusable: {reason:?}")
            }
            Err(ContinuationRefusal::Consumed(error)) => {
                panic!("ROOTS-C2 consuming failure: {error:?}")
            }
        };
        for &(record, artifact) in &needed_theory {
            assert!(retired.owner().solver.metadata_for_test(artifact).is_some(), "ROOTS-C2 purge pruned needed Theory artifact: record={record} artifact={artifact:?}");
        }
        eprintln!(
            "ROOTS-C2 needed_theory={} after_purge_readable={} outcome=retired",
            needed_theory.len(),
            needed_theory.len()
        );
    }
}

fn diag15_script(holes: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)(declare-sort U 0)");
    for pigeon in 0..=holes {
        script.push_str(&format!("(declare-const Pp{pigeon} U)"));
    }
    for hole in 0..holes {
        script.push_str(&format!("(declare-const Ph{hole} U)"));
    }
    script.push_str("(declare-const escape Bool)");
    for pigeon in 0..=holes {
        let row: Vec<_> = (0..holes)
            .map(|hole| format!("(= Pp{pigeon} Ph{hole})"))
            .collect();
        script.push_str(&format!("(assert (or {}))", row.join(" ")));
    }
    let pairs: Vec<_> = (0..=holes)
        .flat_map(|left| {
            (left + 1..=holes).map(move |right| format!("(not (= Pp{left} Pp{right}))"))
        })
        .collect();
    script.push_str(&format!(
        "(assert (or (and {}) escape))(check-sat)",
        pairs.join(" ")
    ));
    script
}

fn diag15_body(body: &[Lit]) -> Vec<Lit> {
    let mut body = body.to_vec();
    body.sort_unstable();
    body
}

#[test]
pub(super) fn searched_theory_duplicate_origins_retire_and_replay_third_chain() {
    let _recording = super::super::super::enable_history_recording();
    use crate::certify::TransientSite;
    use crate::engine::sat::observe::{Event, Observation};
    use crate::engine::sat::retained::CheckedOccurrenceSource;
    let (mut session, first, control) = prepared_script(&diag15_script(3));
    let dag = Dag::build(&first, &control).unwrap();
    let observation = Observation::start();
    // The duplicate origins are an explanation's two submissions of one body, which the search
    // makes only while second checks are kept.
    observation.keep_repeated_checks();
    let owner = checked_sat_owner(&first, &control, &dag);
    let events = observation.take();
    drop(observation);
    let stats = owner.solver.stats();
    assert!(stats.conflicts > 0 && stats.theory_conflicts > 0 && stats.explanations > 0);
    assert_eq!((stats.reductions, stats.restarts), (0, 0));
    let graph = &owner.solver.certificate.structural_capture;
    graph.audit_structure(&first, &control).unwrap();
    let theories = graph
        .introductions()
        .iter()
        .filter(|r| matches!(r, IntroductionRecipe::Theory(_)))
        .count();
    let emitted_theories = graph
        .observed_introductions()
        .filter(|recipe| matches!(recipe, IntroductionRecipe::Theory(_)))
        .count();
    let released_theories = graph
        .dead_recipes()
        .iter()
        .filter(|entry| matches!(entry.recipe, IntroductionRecipe::Theory(_)))
        .count();
    let never_stored_theories = graph.never_stored_theories();
    // 42 before repeat removal, less one repeat of its caller's check per theory conflict.
    assert_eq!(emitted_theories + stats.theory_conflicts as usize, 42);
    assert_eq!(
        theories + released_theories + never_stored_theories,
        emitted_theories
    );
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    graph.audit_structure(&second, &control).unwrap();
    let seed = owner
        .solver
        .preview_compatibility_seed(&second, &control, &[])
        .unwrap();
    let (source, emission, _) = seed
        .survivors
        .iter()
        .find(|(source, _, _)| {
            matches!(
                source,
                CheckedOccurrenceSource::Long {
                    role: 1,
                    reference: 139
                }
            )
        })
        .expect("real stored cached explanation must survive");
    let resolved = super::super::super::replay_plan::NeededRecords::resolve_inspected_for_test(
        graph,
        &second,
        &control,
        *source,
        emission,
        &seed.projection,
    )
    .unwrap()
    .unwrap();
    assert!(matches!(
        source,
        CheckedOccurrenceSource::Long {
            role: 1,
            reference: 139
        }
    ));
    assert_eq!(emission.artifact(), ArtifactId::LOCAL);
    let body = diag15_body(emission.raw());
    let mut records: Vec<_> = graph.links().iter().filter(|link| {
        link.artifact == emission.artifact() && matches!(&link.target, super::super::super::structural_capture::TransientLinkTarget::Clause(raw) if diag15_body(raw) == body)
    }).map(|link| link.record).collect();
    records.sort_unstable();
    assert_eq!(records.len(), 2);
    assert_eq!(
        (resolved.0.record, resolved.1),
        (
            records[0],
            super::super::super::replay_plan::ClauseDiscovery::Transient
        )
    );
    for &record in &records {
        assert!(matches!(
            graph.introductions()[record],
            IntroductionRecipe::Theory(_)
        ));
        assert!(graph.step_of_record(record).is_some());
        eprintln!(
            "DIAG15 origin={record} step={:?} recipe={:?}",
            graph.step_of_record(record),
            graph.introductions()[record]
        );
    }
    let sites: Vec<_> = owner
        .solver
        .certificate
        .transient_raw()
        .iter()
        .filter_map(|(site, raw, _)| {
            let raw: Vec<_> = raw
                .iter()
                .map(|literal| {
                    if literal.positive {
                        Var(literal.variable).pos()
                    } else {
                        Var(literal.variable).neg()
                    }
                })
                .collect();
            (diag15_body(&raw) == body).then_some(*site)
        })
        .collect();
    assert_eq!(
        sites,
        [
            TransientSite::CachedExplanation,
            TransientSite::CachedExplanation
        ]
    );
    for event in &events {
        if matches!(event, Event::Explained(_, _, raw, _) if diag15_body(raw) == body)
            || matches!(event, Event::ExplanationStored(_, reason) if diag15_body(&reason.lits) == body)
        {
            eprintln!("DIAG15 producer_event={event:?}");
        }
    }
    assert!(events.iter().any(|event| matches!(event, Event::Explained(_, artifact, raw, true) if *artifact == owner.solver.local_context_for_test() && diag15_body(raw) == body)));
    assert!(events.iter().any(|event| matches!(event, Event::ExplanationStored(_, reason) if reason.location == ("learned", 139) && reason.artifact == emission.artifact() && diag15_body(&reason.lits) == body)));
    eprintln!("DIAG15 holes=3 conflicts={} theory_conflicts={} explanations={} theories={theories} reductions={} restarts={} occurrence={source:?} artifact={:?} raw={:?} origins={records:?} sites={sites:?}", stats.conflicts, stats.theory_conflicts, stats.explanations, stats.reductions, stats.restarts, emission.artifact(), emission.raw());
    let payload = |record: usize| match &graph.introductions()[record] {
        IntroductionRecipe::Theory(theory) => theory.literals.to_vec(),
        _ => unreachable!(),
    };
    let chosen_payload = payload(records[0]);
    let unchosen_payload = payload(records[1]);
    assert_ne!(chosen_payload, unchosen_payload);
    let old_steps = owner.solver.certificate.checker.emitted_step_count();
    let preview = owner
        .preview_compatibility(&fresh(&second, &control), &second, &control)
        .unwrap();
    assert_eq!(
        records
            .iter()
            .copied()
            .filter(|record| preview.records.contains(record))
            .collect::<Vec<_>>(),
        [records[0]]
    );
    assert_eq!(
        owner.solver.certificate.checker.emitted_step_count(),
        old_steps
    );
    assert!(owner.solver.certificate.ready_for_search());
    reset_observation();
    let result = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(
            records
                .iter()
                .copied()
                .filter(|record| state.needed.contains(record))
                .collect::<Vec<_>>(),
            [records[0]]
        );
        assert_eq!(state.compatibility_passes, 1);
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert_eq!(state.replay_mutations, (0, 0));
        assert!(state.storage_preserved && state.revoked_sinks.is_empty());
        eprintln!(
            "duplicate origin preview chose={} excluded={} replay={:?}",
            records[0], records[1], state.replay_only_mutations
        );
    });
    let capture = &result.owner().solver.certificate.structural_capture;
    capture.audit_structure(&second, &control).unwrap();
    let recaptured: Vec<_> = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| match recipe {
            IntroductionRecipe::Theory(theory) if theory.literals.as_ref() == chosen_payload => {
                Some(index)
            }
            _ => None,
        })
        .collect();
    assert_eq!(recaptured.len(), 1);
    assert!(capture.introductions().iter().all(|recipe| !matches!(recipe, IntroductionRecipe::Theory(theory) if theory.literals.as_ref() == unchosen_payload)));
    let links: Vec<_> = capture.links().iter().filter(|link| link.artifact == ArtifactId::LOCAL && matches!(&link.target, super::super::super::structural_capture::TransientLinkTarget::Clause(raw) if diag15_body(raw) == body)).collect();
    assert!(!links.is_empty() && links.iter().all(|link| link.record == recaptured[0]));
    eprintln!(
        "ORIGIN15 second chosen_record={} matching_links={} loser_payload_absent=true audit=passed",
        recaptured[0],
        links.len()
    );
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let result = cut45_retire(result.into_owner(), &third, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.needed.contains(&recaptured[0]));
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert_eq!(state.replay_mutations, (0, 0));
        assert!(state.storage_preserved && state.revoked_sinks.is_empty());
        eprintln!(
            "ORIGIN15 third replayed_record={} replay={:?}",
            recaptured[0], state.replay_only_mutations
        );
    });
    let capture = &result.owner().solver.certificate.structural_capture;
    capture.audit_structure(&third, &control).unwrap();
    assert_eq!(capture.introductions().iter().filter(|recipe| matches!(recipe, IntroductionRecipe::Theory(theory) if theory.literals.as_ref() == chosen_payload)).count(), 1);
    assert!(capture.introductions().iter().all(|recipe| !matches!(recipe, IntroductionRecipe::Theory(theory) if theory.literals.as_ref() == unchosen_payload)));
}

#[test]
fn diag15_two_hole_searched_theory_retires_and_replays_third_chain() {
    let (mut session, first, control) = prepared_script(&diag15_script(2));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let stats = owner.solver.stats();
    assert!(stats.conflicts > 0 && stats.theory_conflicts > 0 && stats.explanations > 0);
    let first_theories: Vec<_> = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, r)| matches!(r, IntroductionRecipe::Theory(_)).then_some(index))
        .collect();
    assert!(!first_theories.is_empty());
    eprintln!("DIAG15 control holes=2 conflicts={} theory_conflicts={} explanations={} theories={} reductions={} restarts={}", stats.conflicts, stats.theory_conflicts, stats.explanations, first_theories.len(), stats.reductions, stats.restarts);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let result = cut45_retire(owner, &second, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(first_theories
            .iter()
            .any(|record| state.needed.contains(record)));
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved && state.revoked_sinks.is_empty());
        eprintln!(
            "DIAG15 control second needed_theory={:?} insertions={:?}",
            first_theories
                .iter()
                .filter(|record| state.needed.contains(record))
                .collect::<Vec<_>>(),
            state.replay_only_mutations
        );
    });
    let capture = &result.owner().solver.certificate.structural_capture;
    capture.audit_structure(&second, &control).unwrap();
    let second_theories: Vec<_> = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, r)| matches!(r, IntroductionRecipe::Theory(_)).then_some(index))
        .collect();
    assert!(!second_theories.is_empty());
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    reset_observation();
    let result = cut45_retire(result.into_owner(), &third, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(second_theories
            .iter()
            .any(|record| state.needed.contains(record)));
        assert_eq!(state.replay_only_mutations, (0, 0));
        assert!(state.storage_preserved && state.revoked_sinks.is_empty());
        eprintln!(
            "DIAG15 control third needed_theory={:?} insertions={:?}",
            second_theories
                .iter()
                .filter(|record| state.needed.contains(record))
                .collect::<Vec<_>>(),
            state.replay_only_mutations
        );
    });
    result
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&third, &control)
        .unwrap();
}

fn warm_repeat_model(script: &str, combined: bool, reduce: bool) {
    use super::super::super::retained_continuation::{search_repeat, UnsealedAnswer};
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = if combined {
        combined_checked_owner(&first, &control, &dag)
    } else if reduce {
        let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.bind_certificate_nodes();
        encoder.solver.reduction_interval_for_test(100);
        let activation = encoder.solver.certificate.activation_prefix();
        assert!(matches!(
            encoder.solver.solve(&activation, &mut || false),
            SolveResult::Sat
        ));
        let truth = encoder.true_lit;
        RetainedEngine::from_solver(encoder.engine.0.solver, truth)
    } else {
        checked_sat_owner(&first, &control, &dag)
    };
    let before = owner.solver.stats().clone();
    assert!(before.conflicts > 0);
    if reduce {
        assert_eq!((before.conflicts, before.reductions), (401, 2));
    }
    let nodes = owner.solver.theory().num_nodes();
    let variables = owner.solver.num_vars();
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("warm repeat retirement failed"),
    };
    OBSERVATION.with(|state| {
        assert!(state.borrow().storage_preserved);
        assert_eq!(state.borrow().replay_mutations, (0, 0));
    });
    let answer = search_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert_eq!(answer.retired.owner().solver.theory().num_nodes(), nodes);
    assert_eq!(answer.retired.owner().solver.num_vars(), variables + 1);
    assert!(
        answer
            .retired
            .owner()
            .solver
            .theory()
            .certificate_node_count_for_test()
            > 0
    );
    let after = answer.retired.owner().solver.stats();
    assert!(
        after.decisions > before.decisions,
        "second search must decide"
    );
    eprintln!("warm repeat combined={combined} conflicts={} theories={} explanations={} decisions={} first_conflicts={} first_reductions={}", after.conflicts-before.conflicts, after.theory_conflicts-before.theory_conflicts, after.explanations-before.explanations, after.decisions-before.decisions, before.conflicts, before.reductions);
    answer
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    let UnsealedAnswer::Sat(candidate) = answer.answer else {
        panic!("repeat must be SAT")
    };
    retained_driver_model(&second, *candidate);
    let (_, independent, independent_control) = prepared_script(script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("independent original script must be SAT")
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn warm_repeat_searched_theory_uses_current_checker() {
    warm_repeat_model(&diag15_script(3), false, false);
}

#[test]
fn warm_repeat_combined_populated_storage_reconstructs_originals() {
    warm_repeat_model(COMBINED_FIRST, true, false);
}

#[test]
fn warm_repeat_original_searched_theory_reconstructs_originals() {
    warm_repeat_model(include_str!("searched_theory_original.smt2"), false, true);
}

fn warm_repeat_refusal_case(case: u8) {
    use super::super::super::retained_continuation::{search_repeat, RepeatFailure, SearchDeficit};
    let script = if case == 5 {
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (distinct a b))(check-sat)"
    } else if case == 9 {
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat-assuming (p p))"
    } else {
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)"
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_sat_owner(&first, &control, &dag);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "repeat"));
    let next = match case {
        0 => "(assert true)(check-sat)",
        1 => "(check-sat-assuming (p p))",
        _ => "(check-sat)",
    };
    let (second, _) = append_prepared(&mut session, next);
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("refusal fixture must retire first"),
    };
    if case == 2 {
        retired
            .owner_mut()
            .solver
            .certificate
            .replay_approval
            .omit_search_bindings_for_test();
    }
    if case == 3 {
        let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
    }
    if case == 5 {
        retired
            .owner_mut()
            .solver
            .theory_mut()
            .omit_term_for_test(dag.ir_id(0));
    }
    if case == 6 {
        retired
            .owner_mut()
            .solver
            .theory_mut()
            .omit_atoms_for_test();
    }
    if case == 7 {
        retired
            .owner_mut()
            .solver
            .certificate
            .structural_capture
            .omit_local_context();
    }
    let alien = CheckControl::new(&CheckLimits::default());
    let (third, _) = append_prepared(&mut session, "(check-sat)");
    let mut stats = EngineStats::default();
    let result = search_repeat(
        retired,
        if case == 8 { &third } else { &second },
        if case == 4 { &alien } else { &control },
        &mut stats,
    );
    let Err(error) = result else {
        panic!("unsupported warm repeat accepted case {case}")
    };
    match (case, error) {
        (0 | 4 | 8, RepeatFailure::ChangedQuery)
        | (1 | 9, RepeatFailure::UserAssumptions)
        | (2, RepeatFailure::MissingBinding(SearchDeficit::SatTerms))
        | (5, RepeatFailure::MissingBinding(SearchDeficit::TheoryCertificateNodes))
        | (6, RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
        | (7, RepeatFailure::MissingBinding(SearchDeficit::Truth)) => {}
        (
            3,
            RepeatFailure::Execution(RetainedTransportError::Preparation(
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(_)),
            )),
        ) => {}
        (_, error) => panic!("wrong consuming failure {case}: {error:?}"),
    }
    crate::check_control::finish_disposal();
    assert_eq!(stats.search_time, Duration::ZERO);
    assert_eq!(
        events.lock().unwrap().len(),
        1,
        "consumed owner must be disposed exactly once"
    );
}

#[test]
fn warm_repeat_changed_query_is_consumed_without_search() {
    warm_repeat_refusal_case(0);
}
#[test]
fn warm_repeat_user_assumptions_are_consumed_without_search() {
    warm_repeat_refusal_case(1);
}
#[test]
fn warm_repeat_missing_current_binding_is_consumed() {
    warm_repeat_refusal_case(2);
}
#[test]
fn warm_repeat_bound_stop_is_consumed() {
    warm_repeat_refusal_case(3);
}
#[test]
fn warm_repeat_alien_control_is_consumed_without_search() {
    warm_repeat_refusal_case(4);
}
#[test]
fn warm_repeat_missing_hub_term_is_consumed_without_search() {
    warm_repeat_refusal_case(5);
}
#[test]
fn warm_repeat_missing_hub_atom_is_consumed_without_search() {
    warm_repeat_refusal_case(6);
}
#[test]
fn warm_repeat_missing_local_context_is_consumed_without_search() {
    warm_repeat_refusal_case(7);
}
#[test]
fn warm_repeat_stale_capture_is_consumed_without_search() {
    warm_repeat_refusal_case(8);
}

#[test]
fn warm_repeat_prior_assumptions_are_consumed_without_search() {
    warm_repeat_refusal_case(9);
}

#[cfg(feature = "certify")]
#[test]
fn warm_append_stop_inside_transient_submit_reports_stop() {
    use super::super::super::retained_continuation::{search_append, RepeatFailure};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "append"));
    let (second, _) = append_prepared(
        &mut session,
        "(assert (distinct (f true) (f false) (f p)))(check-sat)",
    );
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("warm append fixture must retire"),
    };
    super::super::super::set_certificate_fault("stop-transient");
    let mut stats = EngineStats::default();
    let result = search_append(retired, &second, &control, &mut stats);
    let Err(RepeatFailure::Execution(RetainedTransportError::Preparation(
        RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)),
    ))) = result
    else {
        panic!("a stop inside a transient submit must refuse the warm append");
    };
    assert!(
        matches!(
            reason,
            crate::check_control::StopReason::ResourceExhausted(
                crate::check_control::ResourceKind::Steps
            )
        ),
        "the stop is the exhausted step budget: {reason:?}"
    );
    assert!(
        stats.search_time > Duration::ZERO,
        "the append search must run before the transient submit stops"
    );
    crate::check_control::finish_disposal();
    assert_eq!(
        events.lock().unwrap().len(),
        1,
        "the stopped owner is consumed exactly once"
    );
}

#[test]
fn warm_append_genuine_transient_missing_payload() {
    use super::super::super::retained_continuation::{search_append, RepeatFailure};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(assert (distinct (f true) (f false) (f p)))(check-sat)",
    );
    let mut sink = fresh(&second, &control);
    sink.transient_mode = super::super::super::TransientMode::Missing;
    let retired = match continue_checked(owner, sink, &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("warm append fixture must retire"),
    };
    let mut stats = EngineStats::default();
    let result = search_append(retired, &second, &control, &mut stats);
    let Err(RepeatFailure::Execution(RetainedTransportError::Certificate(failure))) = result else {
        panic!("a genuinely missing payload must refuse the warm append");
    };
    assert_eq!(
        failure,
        TransientCertificateFailure::MISSING_PAYLOAD,
        "a genuine missing payload stays MissingPayload"
    );
    crate::check_control::finish_disposal();
}

/// A first check through the retained checked producer, then a repeat through the
/// continuation: the first answer, the preview's outcome and the continuation's outcome.
/// A terminal UNSAT leaves `ok` false and a permanent unit negating the last live scope
/// selector, so a repeat in that scope is refused and consumed; after a pop, or from SAT,
/// the owner retires.
fn repeat_after_first_check(script: &str, tail: &str) -> (SolveResult, String, String) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    let answer = encoder.solver.solve(&assumptions, &mut || false);
    let true_lit = encoder.true_lit;
    let owner = RetainedEngine::from_solver(encoder.engine.0.solver, true_lit);
    let (second, _second_control) = append_prepared(&mut session, tail);
    let mut fresh = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    fresh.control = Some(&control);
    let preview = owner.preview_compatibility(&fresh, &second, &control);
    let preview = match preview {
        Ok(_) => "ACCEPT".to_string(),
        Err(error) => format!("{error:?}"),
    };
    let continuation = match continue_checked(owner, fresh, &second, &control) {
        Ok(_) => "RETIRED".to_string(),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            format!("Reusable({reason:?})")
        }
        Err(ContinuationRefusal::Consumed(error)) => format!("Consumed({error:?})"),
    };
    (answer, preview, continuation)
}

#[test]
fn terminal_unsat_first_check_consumes_the_retained_continuation_in_a_live_scope() {
    let unsat_root = repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= a b)))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(unsat_root.0, SolveResult::Unsat));
    assert_eq!(unsat_root.1, "Preparation(Rejected(InvalidSelector))");
    assert_eq!(unsat_root.2, "Consumed(Preparation(Aborted(FailedOwner)))");
    let unsat_push_pop = repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(push 1)(assert (= a b))(assert (not (= a b)))(check-sat)",
        "(pop 1)(check-sat)",
    );
    assert!(matches!(unsat_push_pop.0, SolveResult::Unsat));
    assert_eq!(unsat_push_pop.1, "ACCEPT");
    assert_eq!(unsat_push_pop.2, "RETIRED");
    let sat_root = repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(assert (= a b))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(sat_root.0, SolveResult::Sat));
    assert_eq!(sat_root.1, "ACCEPT");
    assert_eq!(sat_root.2, "RETIRED");
    let eq_diamond1 = repeat_after_first_check(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun x0 () U)(declare-fun y0 () U)(declare-fun z0 () U)(assert (not (= x0 x0)))(check-sat)",
        "(check-sat)",
    );
    assert!(matches!(eq_diamond1.0, SolveResult::Unsat));
    assert_eq!(eq_diamond1.1, "Preparation(Rejected(InvalidSelector))");
    assert_eq!(eq_diamond1.2, "Consumed(Preparation(Aborted(FailedOwner)))");
}

#[test]
fn current_readiness_mutating_repeat_reaches_real_learning_and_deletion() {
    current_readiness_mutating_repeat(None);
}

fn current_readiness_mutating_repeat(fault: Option<usize>) {
    use super::super::super::retained_continuation::{
        search_repeat, Fault, ReadinessFailure, RepeatFailure, UnsealedAnswer, FAULT,
    };
    use crate::engine::sat::observe::{Event, Observation, ReductionProbe};
    let mut script = String::from("(set-logic QF_UF)(declare-const escape Bool)(declare-const a Bool)(declare-const b Bool)(declare-const p Bool)(assert (or escape a))(assert (or escape b))(assert (or (not a) (not b) p))");
    for pigeon in 0..8 {
        for hole in 0..7 {
            script.push_str(&format!("(declare-const p{pigeon}h{hole} Bool)"));
        }
        script.push_str("(assert (or");
        for hole in 0..7 {
            script.push_str(&format!(" p{pigeon}h{hole}"));
        }
        script.push_str(" escape))");
    }
    for hole in 0..7 {
        for first in 0..8 {
            for second in first + 1..8 {
                script.push_str(&format!(
                    "(assert (or (not p{first}h{hole}) (not p{second}h{hole}) escape))"
                ));
            }
        }
    }
    script.push_str("(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    reset_observation();
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    let escape = encoder.lit(dag.args(dag.assertions[0])[0]);
    let guard = encoder.lit(*dag.args(dag.assertions[2]).last().unwrap());
    let activation = encoder.solver.certificate.activation_prefix();
    let learned = encoder
        .solver
        .learn_decisions_for_test(&activation, &[!guard, !escape]);
    assert!(!learned.is_local());
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    encoder.solver.set_phase(escape.var(), !escape.is_negated());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    let truth = encoder.true_lit;
    let mut owner = RetainedEngine::from_solver(encoder.engine.0.solver, truth);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "mutating-repeat"));
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("mutating repeat must retire"),
    };
    let before = retired.owner().solver.stats().clone();
    for index in 0..retired.owner().solver.num_vars() {
        retired.owner_mut().solver.set_phase(Var(index), false);
    }
    retired
        .owner_mut()
        .solver
        .set_phase(guard.var(), !guard.is_negated());
    retired
        .owner_mut()
        .solver
        .set_phase(escape.var(), escape.is_negated());
    retired
        .owner_mut()
        .solver
        .reduction_interval_for_test(before.conflicts + 1);
    let events = Observation::start();
    let reductions = ReductionProbe::start();
    FAULT.with(|selected| {
        *selected.borrow_mut() =
            fault.map(|case| Fault::CurrentReady(usize::from(case < 100), case % 100))
    });
    let mut stats = EngineStats::default();
    let result = search_repeat(retired, &second, &control, &mut stats);
    FAULT.with(|selected| *selected.borrow_mut() = None);
    let learned = events
        .take()
        .iter()
        .filter(|event| matches!(event, Event::Learned(..)))
        .count();
    let deleted = reductions.take();
    if fault.is_none_or(|case| case < 100) {
        assert!(
            learned > 0,
            "real second search must admit a learned clause"
        );
        assert!(
            !deleted.is_empty(),
            "real second search must delete stored clauses"
        );
    } else {
        assert_eq!((learned, deleted.len()), (0, 0));
        assert_eq!(stats.search_time, Duration::ZERO);
        assert_eq!(
            before.conflicts, 1,
            "real first search conflict populates the warm fixture"
        );
    }
    if let Some(case) = fault {
        let case = case % 100;
        let expected = match case {
            0..=3 | 10 => ReadinessFailure::Consumers,
            4 => ReadinessFailure::Originals,
            5 => ReadinessFailure::Providers,
            6 | 11 | 12 => ReadinessFailure::Epoch,
            _ => ReadinessFailure::Manifest,
        };
        assert!(
            matches!(result, Err(RepeatFailure::Readiness(reason)) if reason == expected),
            "wrong post-search consumed readiness failure"
        );
        OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
        crate::check_control::finish_disposal();
        assert_eq!(
            disposals.lock().unwrap().len(),
            1,
            "mutating refusal consumes once"
        );
        eprintln!(
            "mutating readiness fault={case} learned={learned} deleted={} outcome={expected:?}",
            deleted.len()
        );
        return;
    }
    let answer = result.unwrap();
    let after = answer.retired.owner().solver.stats();
    eprintln!("mutating repeat: first_conflicts={} new_conflicts={} new_reductions={} learned={} deleted={}", before.conflicts, after.conflicts-before.conflicts, after.reductions-before.reductions, learned, deleted.len());
    answer
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    let UnsealedAnswer::Sat(candidate) = answer.answer else {
        panic!("same-query repeat must be SAT")
    };
    retained_driver_model(&second, *candidate);
    let (_, independent, independent_control) = prepared_script(&script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh solve must be SAT")
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn current_readiness_epoch_changes_on_real_admission() {
    let (_, snapshot, control) = prepared_script(COMBINED_FIRST);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    let before = encoder
        .solver
        .certificate
        .structural_capture
        .mutation_epoch();
    encoder.encode(&control).unwrap();
    assert!(
        encoder
            .solver
            .certificate
            .structural_capture
            .mutation_epoch()
            > before,
        "actual clause admissions must change the mutation epoch"
    );
}

#[test]
fn current_readiness_rejects_duplicate_zero_clause_original_omission() {
    use super::super::super::retained_continuation::search_repeat;
    use super::super::super::retained_continuation::{
        Fault, ReadinessFailure, RepeatFailure, FAULT,
    };
    use super::super::super::structural_capture::IntroductionRecipe;
    let script = COMBINED_FIRST.replace("(check-sat)", "(assert true)(assert true)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = combined_checked_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("original omission fixture must retire"),
    };
    let roots: Vec<_> = retired.owner().solver.certificate.structural_capture.introductions()
        .iter().enumerate().filter_map(|(index, recipe)| match recipe {
            IntroductionRecipe::OriginalRoot { occurrence, .. } | IntroductionRecipe::Root { occurrence, .. }
                if matches!(occurrence, InputOccurrence::Assertion(id) if second.assertions().iter().find(|a| a.id == *id).is_some_and(|a| second.term(a.term).unwrap().operator == Operator::BoolConst(true))) => Some((index, *occurrence)),
            _ => None,
        }).collect();
    assert_eq!(
        roots.len(),
        2,
        "two distinct zero-clause originals must be reached"
    );
    retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    FAULT.with(|selected| *selected.borrow_mut() = Some(Fault::CurrentOriginal));
    assert!(
        matches!(
            search_repeat(retired, &second, &control, &mut EngineStats::default()),
            Err(RepeatFailure::Readiness(ReadinessFailure::Originals))
        ),
        "empty queues cannot authorize an omitted current original"
    );
    FAULT.with(|selected| *selected.borrow_mut() = None);
    OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
}

fn current_readiness_quiet_refusal(stage: usize, case: usize) {
    use super::super::super::retained_continuation::{
        search_repeat, Fault, ReadinessFailure, RepeatFailure, FAULT,
    };
    let (mut session, first, control) = prepared_script(COMBINED_FIRST);
    reset_observation();
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = combined_checked_owner(&first, &control, &dag);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "current-repeat"));
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("current-readiness fixture must retire populated storage"),
    };
    FAULT.with(|selected| {
        *selected.borrow_mut() = Some(if case == 25 {
            Fault::CurrentEquality(stage)
        } else if case == 24 {
            Fault::CurrentUnboundTheory(stage)
        } else if case >= 22 {
            Fault::CurrentSemantic(stage, case == 23)
        } else if case >= 20 {
            Fault::CurrentProvider(stage, case == 21)
        } else {
            Fault::CurrentReady(stage, case)
        })
    });
    let mut stats = EngineStats::default();
    let result = search_repeat(retired, &second, &control, &mut stats);
    FAULT.with(|selected| *selected.borrow_mut() = None);
    let expected = match case {
        0..=3 | 10 => ReadinessFailure::Consumers,
        4 => ReadinessFailure::Originals,
        5 | 15 | 20 | 21 | 22 | 23 | 24 | 25 => ReadinessFailure::Providers,
        6 => ReadinessFailure::Epoch,
        _ => ReadinessFailure::Manifest,
    };
    match result {
        Err(RepeatFailure::Readiness(reason)) => assert_eq!(reason, expected),
        Err(error) => panic!("wrong consumed readiness failure: {error:?}"),
        Ok(_) => panic!("current readiness omission accepted: stage={stage} case={case}"),
    }
    OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
    if stage == 0 {
        assert_eq!(stats.search_time, Duration::ZERO);
    } else {
        assert_ne!(stats.search_time, Duration::ZERO);
    }
    crate::check_control::finish_disposal();
    assert_eq!(
        events.lock().unwrap().len(),
        1,
        "consumed owner is disposed once; no retry authority escapes"
    );
    eprintln!("quiet readiness stage={stage} case={case} outcome={expected:?}");
}

#[test]
fn current_readiness_t2_t3_census_omissions_are_consumed() {
    for stage in 0..2 {
        for case in 0..4 {
            current_readiness_quiet_refusal(stage, case);
        }
    }
}
#[test]
fn current_readiness_t2_t3_original_and_provider_omissions_are_consumed() {
    for stage in 0..2 {
        for case in [4, 5, 15, 20, 21, 22, 23, 24, 25] {
            current_readiness_quiet_refusal(stage, case);
        }
    }
}
#[test]
fn current_readiness_t2_t3_epoch_and_manifest_are_current() {
    for stage in 0..2 {
        for case in [6, 7, 8, 9, 13, 14] {
            current_readiness_quiet_refusal(stage, case);
        }
    }
}
#[test]
fn current_readiness_same_body_different_physical_occurrence_refuses() {
    for stage in 0..2 {
        current_readiness_quiet_refusal(stage, 10);
    }
}
#[test]
fn current_readiness_mutating_t2_t3_omissions_and_stale_epoch_are_consumed() {
    for case in [102, 104, 105, 109, 2, 4, 5, 9, 11] {
        current_readiness_mutating_repeat(Some(case));
    }
}

#[test]
fn current_readiness_epoch_exhaustion_is_latched_without_wrapping() {
    use super::super::super::structural_capture::StructuralCapture;
    let mut capture = StructuralCapture::default();
    capture.exhaust_mutation_epoch_for_test();
    capture.record_storage_mutation();
    assert_eq!(capture.mutation_epoch(), u64::MAX);
    assert_eq!(
        capture.failure(),
        Some(ReplayIncompatibility::InvalidRecipe)
    );
    capture.record_storage_mutation();
    assert_eq!(
        capture.failure(),
        Some(ReplayIncompatibility::InvalidRecipe)
    );
}

const SCOPED_PROVIDER_FIRST: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)",
    "(declare-const escape Bool)",
    "(assert (or (or (and (= a c) (= c b)) (and (= a d) (= d b))) escape))",
    "(push 1)(assert (or (and (= a c) (= c b)) (and (= a d) (= d b))))",
    "(check-sat)"
);

fn checked_equality_provider_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert_eq!(encoder.assert_implied_equalities().unwrap(), 1);
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    );
    assert!(encoder.solver.certificate.ready_for_search());
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    owner
}

#[test]
fn current_readiness_reissues_missing_runtime_theory_producer_with_real_checker() {
    use super::super::super::retained_continuation::bind_search_producers_for_test;
    use super::super::super::structural_capture::IntroductionRecipe;
    let (mut session, first, control) = prepared_script(SCOPED_PROVIDER_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_equality_provider_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("runtime producer fixture must retire"),
    };
    let variables = retired.owner().solver.num_vars();
    // Inspect accepted current bindings after the same restoration used by the driver.
    let mut retired = retired;
    retired
        .owner_mut()
        .solver
        .certificate
        .restore_search_terms()
        .unwrap();
    let missing: Vec<_> = retired
        .owner()
        .solver
        .current_theory_variables()
        .filter(|variable| {
            retired
                .owner()
                .solver
                .certificate
                .sat_terms
                .get(variable.index())
                .copied()
                .flatten()
                .is_none()
        })
        .collect();
    assert_eq!(
        missing.len(),
        1,
        "one runtime equality provider survives retirement of its scoped unit"
    );
    let variable = missing[0];
    crate::engine::sat::observe::reset_replay_mutations_for_test();
    bind_search_producers_for_test(retired.owner_mut(), &second, &control).unwrap();
    assert_eq!(retired.owner().solver.num_vars(), variables);
    assert_eq!(
        crate::engine::sat::observe::replay_mutations_for_test(),
        (0, 0)
    );
    let sink = &retired.owner().solver.certificate;
    let slot = sink.sat_terms[variable.index()].expect("current checked semantic slot is rebuilt");
    assert!(slot.1);
    assert!(sink
        .structural_capture
        .introductions()
        .iter()
        .any(|recipe| matches!(
            recipe,
            IntroductionRecipe::EqualityAtom {
                variable: found,
                ..
            } if *found == variable
        )));
    sink.structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    assert!(sink.ready_for_search());
    assert!(!sink.failed.get());
    assert!(sink.symmetry_failure().is_none());
    eprintln!("runtime producer: physical={variable:?} missing-before=true current-term={:?} checker-health={} insertions=0 store-hooks=0", slot.0, sink.ready_for_search());
}

#[test]
fn current_readiness_missing_search_epoch_is_caught_across_real_mutations() {
    current_readiness_mutating_repeat(Some(12));
}

#[test]
fn current_readiness_across_search_keeps_static_authority_and_producers() {
    use super::super::super::retained_continuation::{
        search_repeat, Fault, ReadinessFailure, RepeatFailure, FAULT,
    };
    for field in 0..7 {
        let (mut session, first, control) = prepared_script(COMBINED_FIRST);
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = combined_checked_owner(&first, &control, &dag);
        let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "across-search"));
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("span fixture must retire"),
        };
        reset_observation();
        FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AcrossSearch(field)));
        let mut stats = EngineStats::default();
        let result = search_repeat(retired, &second, &control, &mut stats);
        FAULT.with(|fault| *fault.borrow_mut() = None);
        let expected = match field {
            0..=3 => ReadinessFailure::Manifest,
            4 => ReadinessFailure::Originals,
            _ => ReadinessFailure::Providers,
        };
        assert!(
            matches!(result, Err(RepeatFailure::Readiness(reason)) if reason == expected),
            "field={field}"
        );
        assert!(stats.search_time > Duration::ZERO);
        OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
        crate::check_control::finish_disposal();
        assert_eq!(events.lock().unwrap().len(), 1);
    }
}

#[test]
fn current_readiness_sink_epoch_exhaustion_latches_failure() {
    let (_, snapshot, control) = prepared_script("(set-logic QF_UF)(assert true)(check-sat)");
    let mut sink = fresh(&snapshot, &control);
    assert!(!sink.failed.get());
    sink.structural_capture.exhaust_mutation_epoch_for_test();
    crate::engine::sat::certificate::ProofPolicy::record_storage_mutation(&mut sink);
    assert!(sink.failed.get());
    assert!(!sink.ready_for_search());
    assert_eq!(sink.structural_capture.mutation_epoch(), u64::MAX);
    assert_eq!(
        sink.structural_capture.failure(),
        Some(ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn current_readiness_foreign_original_is_a_typed_refusal() {
    use super::super::super::retained_continuation::{
        captured_original, ReadinessFailure, RepeatFailure,
    };
    let (_, local, _) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let (_, foreign, _) =
        prepared_script("(set-logic QF_UF)(declare-const q Bool)(assert q)(check-sat)");
    let term = foreign.assertions()[0].term;
    assert!(local.ir_id(term).is_none());
    assert!(matches!(
        captured_original(&local, term),
        Err(RepeatFailure::Readiness(ReadinessFailure::Originals))
    ));
    assert!(captured_original(&local, local.assertions()[0].term).is_ok());
}

#[test]
fn current_readiness_negated_missing_producer_refuses_before_checker_submission() {
    use super::super::super::retained_continuation::{
        bind_search_producers_for_test, ReadinessFailure, RepeatFailure,
    };
    let (mut session, first, control) = prepared_script(SCOPED_PROVIDER_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_equality_provider_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("producer fixture must retire"),
    };
    retired
        .owner_mut()
        .solver
        .certificate
        .restore_search_terms()
        .unwrap();
    let missing: Vec<_> = retired
        .owner()
        .solver
        .current_theory_variables()
        .filter(|v| {
            retired
                .owner()
                .solver
                .certificate
                .sat_terms
                .get(v.index())
                .copied()
                .flatten()
                .is_none()
        })
        .collect();
    assert_eq!(missing.len(), 1);
    let variable = missing[0];
    let (kind, literal) = retired
        .owner()
        .solver
        .theory()
        .producer_for_variable(variable)
        .unwrap();
    assert!(!literal.is_negated());
    let AtomKind::Equality(left, right) = kind else {
        panic!("reached missing equality producer");
    };
    let atom = AtomProjection::new(&second).equality_atom(left, right).0;
    retired
        .owner_mut()
        .solver
        .theory_mut()
        .reverse_atom_for_test(atom);
    assert_eq!(
        retired
            .owner()
            .solver
            .theory()
            .producer_for_variable(variable)
            .unwrap()
            .1,
        !literal
    );
    let sink = &retired.owner().solver.certificate;
    let steps = sink.checker.emitted_step_count();
    assert!(sink.ready_for_search());
    let outcome = bind_search_producers_for_test(retired.owner_mut(), &second, &control);
    assert!(matches!(
        outcome,
        Err(RepeatFailure::Readiness(ReadinessFailure::Providers))
    ));
    let sink = &retired.owner().solver.certificate;
    assert_eq!(sink.checker.emitted_step_count(), steps);
    assert!(sink.ready_for_search());
    assert!(!sink.failed.get());
}

fn checked_append_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.certificate.ready_for_search());
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    owner
}

const APPEND_DELTA_FIRST: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const c U)",
    "(declare-fun f (U) U)(declare-fun g (U) U)",
    "(declare-const p Bool)(declare-const q Bool)",
    "(assert (distinct a b))(assert (= (f a) c))(assert (or p q))(check-sat)"
);

#[test]
fn checked_append_new_term_and_old_term_equality_answers() {
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let nodes = owner.solver.theory().num_nodes();
    let (second, _) = append_prepared(
        &mut session,
        "(assert (= (g a) b))(assert (= a (f a)))(check-sat)",
    );
    assert_eq!(second.assertions().len(), first.assertions().len() + 2);
    let new_equality = second
        .term(second.assertions()[first.assertions().len()].term)
        .unwrap();
    let new_term = *new_equality.arguments.first().unwrap();
    assert!(first.ir_id(new_term).is_none());
    let old_equality = second
        .term(second.assertions()[first.assertions().len() + 1].term)
        .unwrap();
    let old_terms: Vec<_> = old_equality.arguments.to_vec();
    assert_eq!(old_terms.len(), 2);
    assert!(old_terms.iter().all(|term| first.ir_id(*term).is_some()));
    reset_observation();
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => panic!("append replay consumed: {error:?}"),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("append replay reusable: {reason:?}")
        }
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(result.retired.owner().solver.theory().num_nodes() > nodes);
    let sink = &result.retired.owner().solver.certificate;
    assert!(sink.ready_for_search());
    assert!(result
        .retired
        .owner()
        .solver
        .theory()
        .term_node(second.ir_id(new_term).unwrap())
        .is_some());
    let left = super::super::super::structural_capture::CapturedTerm::Original(
        second.ir_id(old_terms[0]).unwrap(),
    );
    let right = super::super::super::structural_capture::CapturedTerm::Original(
        second.ir_id(old_terms[1]).unwrap(),
    );
    assert!(sink.structural_capture.introductions().iter().any(|recipe| matches!(recipe,
        super::super::super::structural_capture::IntroductionRecipe::EqualityAtom { left: a, right: b, .. }
        | super::super::super::structural_capture::IntroductionRecipe::EqualityAlias { left: a, right: b, .. }
            if (*a,*b) == (left,right) || (*a,*b) == (right,left))));
    OBSERVATION.with(|state| assert_eq!(state.borrow().replay_only_mutations, (0, 0)));
    eprintln!("append delta: new_term={new_term:?} old_terms={old_terms:?} nodes-before={nodes} nodes-after={}", result.retired.owner().solver.theory().num_nodes());

    result
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("append must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let mut fresh_script = APPEND_DELTA_FIRST.replace("(check-sat)", "");
    fresh_script.push_str("(assert (= (g a) b))(assert (= a (f a)))(check-sat)");
    let (_, independent, independent_control) = prepared_script(&fresh_script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh append must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn checked_append_opposite_direction_reaches_needed_forward_definition() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert (or (and p q) r))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let graph = &owner.solver.certificate.structural_capture;
    let (record, variable) = graph
        .introductions()
        .iter()
        .enumerate()
        .find_map(|(record, recipe)| match recipe {
            IntroductionRecipe::DefaultEncoding {
                term: CapturedTerm::Original(term),
                literal,
                direction: crate::certify::DefinitionDirection::Forward,
                clauses,
                ..
            } if first
                .ir_term(*term)
                .is_some_and(|id| first.term(id).unwrap().operator == Operator::And) =>
            {
                assert_eq!(clauses.len(), 2);
                Some((record, literal.var()))
            }
            _ => None,
        })
        .expect("real first Forward AND definition reached");
    let (second, _) = append_prepared(&mut session, "(assert (or (not (and p q)) s))(check-sat)");
    reset_observation();
    let result = continue_checked(owner, fresh(&second, &control), &second, &control);
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.needed.contains(&record));
        eprintln!(
            "opposite needed record={record} physical={} stage={}",
            variable.0, state.phase
        );
    });
    let retired = match result {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => panic!("opposite replay consumed: {error:?}"),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("opposite replay reusable: {reason:?}")
        }
    };
    OBSERVATION.with(|state| assert_eq!(state.borrow().replay_only_mutations, (0, 0)));
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let graph = &result.retired.owner().solver.certificate.structural_capture;
    graph.audit_structure(&second, &control).unwrap();
    assert!(graph.introductions().iter().any(|recipe| matches!(recipe,
        IntroductionRecipe::DefaultEncoding { literal, direction: DefinitionDirection::Both, clauses, .. }
            if literal.var() == variable && clauses.len() == 3)));
    let reverse = graph
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            IntroductionRecipe::DefaultEncoding {
                literal,
                clauses,
                direction: DefinitionDirection::Both,
                ..
            } if literal.var() == variable => Some(clauses[2].to_vec()),
            _ => None,
        })
        .unwrap();
    let (_, consumers, _) = result
        .retired
        .owner()
        .solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    let canonical = |body: &[Lit]| {
        let mut body = body.to_vec();
        body.sort_unstable();
        body.dedup();
        body
    };
    assert!(
        consumers
            .iter()
            .any(|(_, emission, admin)| !admin
                && canonical(emission.semantic()) == canonical(&reverse)),
        "new reverse clause must reach native stored census"
    );
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("opposite append must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let (_, independent, independent_control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(assert (or (and p q) r))(assert (or (not (and p q)) s))(check-sat)");
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh opposite must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn checked_append_ordered_duplicate_assumptions_answers() {
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p p (not q)))");
    assert_eq!(second.assumptions().len(), 3);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("assumption replay consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("assumption replay reusable: {reason:?}")
        }
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert!(!result
        .retired
        .deficits()
        .iter()
        .any(|(deficit, _)| matches!(
            deficit,
            super::super::super::retained_continuation::SearchDeficit::Assumptions
        )));

    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("assumptions must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let independent_script =
        APPEND_DELTA_FIRST.replace("(check-sat)", "") + "(check-sat-assuming (p p (not q)))";
    let (_, independent, independent_control) = prepared_script(&independent_script);
    assert_eq!(independent.assumptions().len(), 3);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh assumptions must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn checked_append_searched_theory_unsat_returns_current_terminal() {
    use super::super::super::retained_continuation::search_append;
    let mut script = diag15_script(3);
    script = script.replace(
        "(check-sat)",
        "(declare-const a U)(declare-const b U)(declare-fun f (U) U)(check-sat)",
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "append-unsat"));
    let before = owner.solver.stats().clone();
    assert!(before.conflicts > 0 && before.theory_conflicts > 0);
    let suffix = "(assert (= a b))(assert (distinct (f a) (f b)))(check-sat)";
    let (second, _) = append_prepared(&mut session, suffix);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("theory UNSAT replay consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("theory UNSAT replay reusable: {reason:?}")
        }
    };
    reset_observation();
    let result = search_append(retired, &second, &control, &mut EngineStats::default());
    let answer = result
        .unwrap_or_else(|error| panic!("current searched terminal must return UNSAT: {error:?}"));
    assert!(matches!(
        answer.answer,
        super::super::super::retained_continuation::UnsealedAnswer::Unsat
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        let after = state.search_stats.as_ref().expect("real second search reached");
        assert_eq!(state.search_result, Some("UNSAT"));
        assert_eq!(state.phase, "current readiness after search");
        assert!(!state.search_inactive_activation.is_empty());
        assert!(after.conflicts > before.conflicts && after.theory_conflicts > before.theory_conflicts && after.learned_clauses > before.learned_clauses);
        eprintln!("theory UNSAT conflicts={} theory_conflicts={} explanations={} decisions={} inactive_activation={:?}", after.conflicts-before.conflicts, after.theory_conflicts-before.theory_conflicts, after.explanations-before.explanations, after.decisions-before.decisions, state.search_inactive_activation);
    });
    let mut independent_script = script.replace("(check-sat)", "");
    independent_script.push_str(suffix);
    let (_, independent, independent_control) = prepared_script(&independent_script);
    assert!(matches!(
        solve(
            &independent,
            &independent_control,
            &mut EngineStats::default()
        ),
        EngineAnswer::Unsat(_)
    ));
}

#[test]
fn checked_append_assumption_omissions_order_and_sign_are_consumed_at_both_boundaries() {
    use super::super::super::retained_continuation::{
        search_append, Fault, ReadinessFailure, RepeatFailure, FAULT,
    };
    for stage in 0..2 {
        for case in 0..6 {
            let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
            let dag = Dag::build(&first, &control).unwrap();
            let mut owner = checked_append_owner(&first, &control, &dag);
            let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "append"));
            let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p p (not q)))");
            let retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
            {
                Ok(retired) => retired,
                Err(_) => panic!("assumption omission fixture must retire"),
            };
            reset_observation();
            FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AppendAssumptions(stage, case)));
            let mut stats = EngineStats::default();
            let result = search_append(retired, &second, &control, &mut stats);
            FAULT.with(|fault| *fault.borrow_mut() = None);
            assert!(
                matches!(
                    result,
                    Err(RepeatFailure::Readiness(ReadinessFailure::Assumptions))
                ),
                "stage={stage} case={case}"
            );
            OBSERVATION.with(|state| {
                let state = state.borrow();
                assert!(state.fault_hit);
                assert_eq!(state.search_result.is_some(), stage == 1);
            });
            if stage == 0 {
                assert_eq!(stats.search_time, Duration::ZERO);
            } else {
                assert!(stats.search_time > Duration::ZERO);
            }
            crate::check_control::finish_disposal();
            assert_eq!(
                events.lock().unwrap().len(),
                1,
                "no owner returned; one disposal"
            );
            eprintln!("assumptions stage={stage} case={case} consuming=Assumptions retry=0");
        }
    }
}

#[test]
fn checked_append_pop_is_consumed_without_search() {
    use super::super::super::retained_continuation::{search_append, RepeatFailure};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(push 1)(assert true)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(events.clone(), "append"));
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert_eq!(second.assertions().len() + 1, first.assertions().len());
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("pop fixture must retire"),
    };
    let mut stats = EngineStats::default();
    assert!(matches!(
        search_append(retired, &second, &control, &mut stats),
        Err(RepeatFailure::ChangedQuery)
    ));
    assert_eq!(stats.search_time, Duration::ZERO);
    crate::check_control::finish_disposal();
    assert_eq!(events.lock().unwrap().len(), 1);
}

#[test]
fn checked_append_changes_ordered_assumptions_without_appended_assertions() {
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let script = APPEND_DELTA_FIRST.replace("(check-sat)", "(check-sat-assuming (p p (not q)))");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    assert_eq!(first.assumptions().len(), 3);
    let suffix = "(check-sat-assuming (q q (not p)))";
    let (second, _) = append_prepared(&mut session, suffix);
    assert_ne!(first.assumptions()[0].term, second.assumptions()[0].term);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("changed assumptions consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("changed assumptions reusable: {reason:?}")
        }
    };
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    result
        .retired
        .owner()
        .solver
        .certificate
        .structural_capture
        .audit_structure(&second, &control)
        .unwrap();
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("changed assumptions must be SAT");
    };
    retained_driver_model(&second, *candidate);
    let independent_script = APPEND_DELTA_FIRST.replace("(check-sat)", "") + suffix;
    let (_, independent, independent_control) = prepared_script(&independent_script);
    let EngineAnswer::Sat(candidate) = solve(
        &independent,
        &independent_control,
        &mut EngineStats::default(),
    ) else {
        panic!("fresh changed assumptions must be SAT");
    };
    retained_driver_model(&independent, candidate);
}

#[test]
fn checked_append_opposite_boolean_families_use_current_receipts() {
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    use super::super::super::structural_capture::IntroductionRecipe;
    for (family, expression, negative) in [
        ("reverse-and", "(and p q)", true),
        ("xor", "(xor p q)", false),
        ("ite", "(ite p q t)", false),
    ] {
        let declarations = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const t Bool)(declare-const r Bool)(declare-const s Bool)";
        let signed = if negative {
            format!("(not {expression})")
        } else {
            expression.to_owned()
        };
        let prefix = format!("{declarations}(assert (or {signed} r))");
        let (mut session, first, control) = prepared_script(&(prefix.clone() + "(check-sat)"));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let directional: Vec<_> = owner
            .solver
            .certificate
            .structural_capture
            .introductions()
            .iter()
            .enumerate()
            .filter_map(|(i, r)| match r {
                IntroductionRecipe::DefaultEncoding {
                    direction,
                    literal,
                    clauses,
                    ..
                } if *direction != DefinitionDirection::Both => {
                    Some((i, *direction, *literal, clauses.len()))
                }
                _ => None,
            })
            .collect();
        assert!(
            !directional.is_empty(),
            "{family}: real directional definition required"
        );
        let signed = if negative {
            expression.to_owned()
        } else {
            format!("(not {expression})")
        };
        let suffix = format!("(assert (or {signed} s))(check-sat)");
        let (second, _) = append_prepared(&mut session, &suffix);
        reset_observation();
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(ContinuationRefusal::Consumed(error)) => panic!("{family} consumed: {error:?}"),
            Err(ContinuationRefusal::Reusable { reason, .. }) => {
                panic!("{family} reusable: {reason:?}")
            }
        };
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert!(
                directional
                    .iter()
                    .any(|(record, ..)| state.needed.contains(record)),
                "{family}: directional record needed"
            );
            assert_eq!(state.replay_only_mutations, (0, 0));
        });
        let result =
            search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
        let sink = &result.retired.owner().solver.certificate;
        sink.structural_capture
            .audit_structure(&second, &control)
            .unwrap();
        assert!(sink.structural_capture.introductions().iter().any(|r| matches!(r, IntroductionRecipe::DefaultEncoding { direction: DefinitionDirection::Both, literal, .. } if directional.iter().any(|(_,_,old,_)| literal == old))));
        let UnsealedAnswer::Sat(candidate) = result.answer else {
            panic!("{family}: SAT required");
        };
        retained_driver_model(&second, *candidate);
        let (_, independent, independent_control) = prepared_script(&(prefix + &suffix));
        assert_eq!(independent.assertions().len(), second.assertions().len());
        let EngineAnswer::Sat(candidate) = solve(
            &independent,
            &independent_control,
            &mut EngineStats::default(),
        ) else {
            panic!("{family}: fresh SAT required");
        };
        retained_driver_model(&independent, candidate);
        eprintln!("append opposite family={family} first={directional:?} replay-insertions=0 store-hooks=0");
    }
}

#[test]
fn checked_append_direction_expansion_rejects_damaged_parent_recipes() {
    use super::super::super::replay_approval::expanded_default_for_test;
    use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
    for case in 0..6 {
        let (_, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and p q) r))(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let graph = &mut owner.solver.certificate.structural_capture;
        graph.audit_structure(&first, &control).unwrap();
        let record = graph.introductions().iter().position(|recipe| matches!(recipe,
            IntroductionRecipe::DefaultEncoding { direction: DefinitionDirection::Forward, auxiliaries, clauses, .. }
                if !auxiliaries.is_empty() && clauses.len() == 2)).unwrap();
        let atom = graph
            .introductions()
            .iter()
            .position(|recipe| matches!(recipe, IntroductionRecipe::Atom { .. }))
            .unwrap();
        let original = match &graph.introductions()[atom] {
            IntroductionRecipe::Atom { term, .. } => *term,
            _ => unreachable!(),
        };
        assert!(matches!(
            original,
            CapturedTerm::Original(_) | CapturedTerm::Derived(_)
        ));
        let auxiliary = match &graph.introductions()[record] {
            IntroductionRecipe::DefaultEncoding { auxiliaries, .. } => auxiliaries[0].1,
            _ => unreachable!(),
        };
        let CapturedTerm::Derived(term_index) = auxiliary else {
            panic!("accepted auxiliary term");
        };
        assert!(expanded_default_for_test(graph, record).unwrap().is_some());
        match case {
            0..=2 => {
                let replacement = match case {
                    0 => CapturedTerm::Original(first.ir_id(dag.node(0).term).unwrap()),
                    1 => CapturedTerm::Derived(usize::MAX),
                    _ => CapturedTerm::Derived(atom),
                };
                let IntroductionRecipe::DefaultEncoding { auxiliaries, .. } =
                    &mut graph.introductions_mut_for_test()[record]
                else {
                    unreachable!();
                };
                auxiliaries[0].1 = replacement;
            }
            3 | 4 => {
                let IntroductionRecipe::Term {
                    operator,
                    arguments,
                    ..
                } = &mut graph.introductions_mut_for_test()[term_index]
                else {
                    unreachable!();
                };
                if case == 3 {
                    arguments[0] = CapturedTerm::Derived(usize::MAX);
                } else {
                    *operator = Operator::BoolConst(true);
                }
            }
            5 => {
                let IntroductionRecipe::DefaultEncoding { clauses, .. } =
                    &mut graph.introductions_mut_for_test()[record]
                else {
                    unreachable!();
                };
                clauses[0] = vec![Var(1_000_000).pos()].into_boxed_slice();
            }
            _ => unreachable!(),
        }
        let expected = if case == 3 {
            ReplayIncompatibility::MissingRecipe
        } else {
            ReplayIncompatibility::InvalidRecipe
        };
        assert!(
            matches!(expanded_default_for_test(graph, record), Err(reason) if reason == expected),
            "direction damage case={case}"
        );
    }
}

#[test]
fn checked_append_encoding_stop_keeps_the_native_typed_cause() {
    use super::super::super::retained_continuation::{
        append_encoding_stopped_for_test, RepeatFailure,
    };
    let (_, snapshot, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)");
    let mut sink = fresh(&snapshot, &control);
    let reason = control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    assert!(!sink.atom(
        TermRef::Original(snapshot.assertions()[0].term),
        Var(0).pos()
    ));
    assert_eq!(sink.stopped, Some(reason));
    assert!(sink.failed.get());
    assert!(
        matches!(append_encoding_stopped_for_test(&sink), RepeatFailure::Execution(
        RetainedTransportError::Preparation(RetainedPreparationError::Aborted(RetainedAbort::Stopped(found)))
    ) if found == reason)
    );
}

#[test]
fn checked_append_assumption_authority_is_kept_across_search() {
    use super::super::super::retained_continuation::{
        search_append, Fault, ReadinessFailure, RepeatFailure, FAULT,
    };
    let (mut session, first, control) = prepared_script(APPEND_DELTA_FIRST);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = checked_append_owner(&first, &control, &dag);
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    owner.continuation_probe = Some(PayloadDropProbe::new(disposals.clone(), "assumption-span"));
    let (second, _) = append_prepared(&mut session, "(check-sat-assuming (p p (not q)))");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("assumption span must retire"),
    };
    reset_observation();
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AcrossSearch(7)));
    let mut stats = EngineStats::default();
    let result = search_append(retired, &second, &control, &mut stats);
    FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(RepeatFailure::Readiness(ReadinessFailure::Assumptions))
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.search_result, Some("SAT"));
    });
    assert!(stats.search_time > Duration::ZERO);
    crate::check_control::finish_disposal();
    assert_eq!(disposals.lock().unwrap().len(), 1);
}

#[test]
#[cfg(any(feature = "proofs", feature = "certify"))]
fn checked_append_direction_delta_requires_a_named_definition_artifact() {
    use super::super::super::replay_approval::direction_artifact_for_test;
    use super::super::super::structural_capture::IntroductionRecipe;
    use crate::engine::artifact::ArtifactRegistry;
    for case in 0..3 {
        let (_, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and p q) r))(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let mut owner = checked_append_owner(&first, &control, &dag);
        let graph = &mut owner.solver.certificate.structural_capture;
        graph.audit_structure(&first, &control).unwrap();
        let record = graph.introductions().iter().position(|recipe| matches!(recipe,
            IntroductionRecipe::DefaultEncoding { direction: DefinitionDirection::Forward, clauses, .. } if clauses.len() == 2)).unwrap();
        assert!(graph
            .clauses()
            .iter()
            .any(|row| row.record == record && row.source == ClauseSource::BooleanDefinition));
        if case == 0 {
            for row in graph
                .clauses_mut_for_test()
                .iter_mut()
                .filter(|row| row.record == record)
            {
                row.source = ClauseSource::OriginalAssertion;
            }
        } else if case == 1 {
            for row in graph
                .clauses_mut_for_test()
                .iter_mut()
                .filter(|row| row.record == record)
            {
                row.artifact = ArtifactId::unowned_for_test();
            }
        }
        let expected = if case == 1 {
            ReplayIncompatibility::InvalidRecipe
        } else {
            ReplayIncompatibility::MissingRecipe
        };
        let query = if case == 2 { usize::MAX } else { record };
        assert!(
            matches!(direction_artifact_for_test(graph, query, &ArtifactRegistry::default(), &first, &control),
            Err(RetainedTransportError::Preparation(RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason)))) if reason == expected),
            "definition artifact case={case}"
        );
    }
}

const POP_GATE_ONE: &str = "(and p (and (or (not p) q) (or (not p) (not q))))";
const POP_GATE_TWO: &str = "(and u (and (or (not u) v) (or (not u) (not v))))";
const POP_GATE_THREE: &str = "(and x (and (or (not x) y) (or (not x) (not y))))";

#[test]
fn checked_pop_replays_reasoned_normalization_and_second_search_delta() {
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const x Bool)(declare-const y Bool)(declare-const escape2 Bool)(declare-const escape Bool)(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(push 1)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    let (second, _) = append_prepared(&mut session, &format!("(pop 1)(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (or escape2 {POP_GATE_THREE}))(push 1)(assert escape)(check-sat)"));
    reset_observation();
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("first retirement {reason:?}"),
        Err(ContinuationRefusal::Consumed(cause)) => panic!("first retirement {cause:?}"),
    };
    let before = retired.owner().solver.stats().clone();
    let added = second
        .term(second.assertions()[second.assertions().len() - 2].term)
        .unwrap();
    let phase_terms = added
        .arguments
        .iter()
        .enumerate()
        .map(|(index, &term)| (TermRef::Original(term), index != 0))
        .collect::<Vec<_>>();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| *phases.borrow_mut() = phase_terms);
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| phases.borrow_mut().clear());
    assert!(
        result.retired.owner().solver.stats().learned_clauses > before.learned_clauses,
        "check2 must genuinely learn"
    );
    let capture = &result.retired.owner().solver.certificate.structural_capture;
    capture.audit_structure(&second, &control).unwrap();
    let genuine: Vec<_> = capture
        .normalizations()
        .iter()
        .filter(|event| event.reasons.len() == 2)
        .collect();
    assert_eq!(genuine.len(), 2);
    assert!(genuine
        .iter()
        .all(|event| event.source.len() == event.output.len() + 2));
    assert!(!result.retired.owner().solver.certificate.roots.is_empty());
    assert!(result.retired.deficits().contains(&(
        super::super::super::retained_continuation::SearchDeficit::Roots,
        super::super::super::retained_continuation::DeficitState::Incomplete
    )));
    assert!(result.retired.owner().projections.is_empty());
    assert!(result.retired.owner().recipes.is_empty());
    assert!(result.retired.deficits().iter().any(|(deficit, _)| *deficit
        == super::super::super::retained_continuation::SearchDeficit::BooleanAtoms));
    let new_definitions: Vec<_> = capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(index, recipe)| {
            use super::super::super::structural_capture::{CapturedTerm, IntroductionRecipe};
            match recipe {
                IntroductionRecipe::Definition {
                    term: CapturedTerm::Original(id),
                    ..
                }
                | IntroductionRecipe::DefaultEncoding {
                    term: CapturedTerm::Original(id),
                    ..
                } if first.ir_term(*id).is_none() => Some(index),
                _ => None,
            }
        })
        .collect();
    assert!(!new_definitions.is_empty());
    let (_, consumers, _) = result
        .retired
        .owner()
        .solver
        .current_occurrence_records(&second, &control)
        .unwrap();
    let mut asserting_binaries = 0;
    for (source, reason, administrative) in &consumers {
        if *administrative
            || !matches!(
                source,
                sat::retained::CheckedOccurrenceSource::Reason { .. }
            )
        {
            continue;
        }
        for link in capture.links() {
            use super::super::super::structural_capture::{
                IntroductionRecipe, TransientLinkTarget,
            };
            let TransientLinkTarget::Clause(raw) = &link.target else {
                continue;
            };
            if !matches!(
                capture.introductions()[link.record],
                IntroductionRecipe::TrustedLearned { .. }
            ) || canonical_clause(raw) != canonical_clause(reason.raw())
            {
                continue;
            }
            if let Some((_, stored, _)) = consumers.iter().find(|(source, emission, _)| {
                matches!(
                    source,
                    sat::retained::CheckedOccurrenceSource::Binary { .. }
                ) && canonical_clause(emission.raw()) == canonical_clause(reason.raw())
            }) {
                assert_eq!(reason.artifact(), stored.artifact());
                assert_eq!(reason.artifact(), link.artifact);
                assert!(link.artifact.is_local());
                asserting_binaries += 1;
            }
        }
    }
    assert!(asserting_binaries > 0);
    let learned = result.retired.owner().solver.stats().learned_clauses;
    let decisions = result.retired.owner().solver.stats().decisions;
    eprintln!("pop chain check1=2 conflicts/2 learned check2={:?} genuine={genuine:?} delta-definitions={new_definitions:?}",result.retired.owner().solver.stats());
    let mut fresh_stats = EngineStats::default();
    let (fresh_answer, _) = solve_with_certificate(
        &second,
        &control,
        &mut fresh_stats,
        CheckingCertificate::<NoLrat>::with_level(&second, UnsatEvidenceLevel::Lemma),
    );
    let EngineAnswer::Sat(candidate) = fresh_answer else {
        panic!("fresh second SAT")
    };
    retained_driver_model(&second, candidate);
    assert!(capture
        .normalizations()
        .iter()
        .any(|event| !event.reasons.is_empty()));
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("SAT")
    };
    retained_driver_model(&second, *candidate);
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    reset_observation();
    let result = super::super::super::retained_continuation::search_pop(
        result.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    );
    match result {
        Ok(result) => {
            assert!(result.retired.owner().solver.stats().decisions > decisions);
            assert_eq!(
                result.retired.owner().solver.stats().learned_clauses,
                learned
            );
            result
                .retired
                .owner()
                .solver
                .certificate
                .structural_capture
                .audit_structure(&third, &control)
                .unwrap();
            OBSERVATION.with(|state| {
                let state = state.borrow();
                assert!(
                    new_definitions
                        .iter()
                        .all(|record| state.needed.contains(record)),
                    "current delta not replayed: {:?}",
                    state.needed
                );
                assert_eq!(state.replay_only_mutations, (0, 0));
            });
            eprintln!(
                "pop chain check3={:?} replay-insertions/store-hooks=0/0",
                result.retired.owner().solver.stats()
            );
            let UnsealedAnswer::Sat(candidate) = result.answer else {
                panic!("third SAT")
            };
            retained_driver_model(&third, *candidate);
            let (fresh_answer, _) = solve_with_certificate(
                &third,
                &control,
                &mut EngineStats::default(),
                CheckingCertificate::<NoLrat>::with_level(&third, UnsatEvidenceLevel::Lemma),
            );
            let EngineAnswer::Sat(candidate) = fresh_answer else {
                panic!("fresh third SAT")
            };
            retained_driver_model(&third, candidate);
        }
        Err(super::super::super::retained_continuation::PopFailure::Search(cause)) => {
            panic!("third search {cause:?}")
        }
        Err(super::super::super::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Reusable { reason, .. },
        )) => panic!("third reusable {reason:?}"),
        Err(super::super::super::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Consumed(cause),
        )) => panic!("third consumed {cause:?}"),
    }
}

mod append_assumption_tests {
    include!("append_assumption_tests.rs");
}

fn reasoned_normalization_pin(damage: usize) {
    let _recording = super::super::super::enable_history_recording();
    use super::super::super::replay_approval::recapture_records;
    use super::super::super::replay_plan::ReplayPlan;
    use super::super::super::retained_continuation::search_append;
    let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const x Bool)(declare-const y Bool)(declare-const escape2 Bool)(declare-const escape Bool)(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(push 1)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    let (second, _) = append_prepared(&mut session, &format!("(pop 1)(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (or escape2 {POP_GATE_THREE}))(push 1)(assert escape)(check-sat)"));
    reset_observation();
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("first retirement {reason:?}"),
        Err(ContinuationRefusal::Consumed(cause)) => panic!("first retirement {cause:?}"),
    };
    let added = second
        .term(second.assertions()[second.assertions().len() - 2].term)
        .unwrap();
    let phase_terms = added
        .arguments
        .iter()
        .enumerate()
        .map(|(index, &term)| (TermRef::Original(term), index != 0))
        .collect::<Vec<_>>();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| *phases.borrow_mut() = phase_terms);
    let third;
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| phases.borrow_mut().clear());

    if damage == 8 {
        use super::super::super::structural_capture::TransientLinkTarget;
        let graph = &mut result
            .retired
            .into_owner()
            .solver
            .certificate
            .structural_capture;
        let link = graph
            .links()
            .iter()
            .find(|link| {
                link.artifact != ArtifactId::LOCAL
                    && matches!(&link.target, TransientLinkTarget::Clause(body) if body.len() == 1)
                    && matches!(
                        graph.introductions()[link.record],
                        IntroductionRecipe::TrustedLearned { .. }
                    )
            })
            .unwrap();
        let handle = graph.accepted_step(link.record).unwrap();
        let TransientLinkTarget::Clause(body) = &link.target else {
            unreachable!()
        };
        let body = body.clone();
        let before = graph.live_store_events();
        assert!(graph
            .record_approved_link(
                handle,
                ArtifactId::LOCAL,
                TransientLinkTarget::Clause(body),
                false
            )
            .unwrap());
        assert_eq!(
            graph.live_store_events(),
            before,
            "a reason alias does not admit a physical store"
        );
        return;
    }

    if damage == 1 || damage == 2 {
        let mut retired = result.retired;
        drop(result.answer);
        let graph = &mut retired.owner_mut().solver.certificate.structural_capture;
        let index = graph
            .normalizations()
            .iter()
            .position(|event| event.reasons.len() == 2)
            .unwrap();
        let original = &graph.normalizations()[index];
        let alternate = graph
            .normalizations()
            .iter()
            .find(|other| {
                other.source_artifact != original.source_artifact
                    && other.reasons.len() == 2
                    && canonical_clause(&other.output) == canonical_clause(&original.output)
            })
            .unwrap();
        let sat::certificate::RootNormalizationOutcome::Simplified(alternate) = alternate.outcome
        else {
            panic!("alternate simplified");
        };
        let event = &mut graph.normalizations_mut_for_test()[index];
        if damage == 1 {
            event.outcome = sat::certificate::RootNormalizationOutcome::Simplified(alternate);
        } else {
            event.reasons = event.reasons[..1].into();
        }
        assert!(!event.reasons.is_empty());
        let third = append_prepared(&mut session, "(pop 1)(check-sat)").0;
        let mut owner = retired.into_owner();
        assert!(
            owner
                .preview_compatibility(&fresh(&third, &control), &third, &control)
                .is_ok(),
            "damage must reach consuming admission"
        );
        let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        owner.continuation_probe = Some(PayloadDropProbe::new(
            disposals.clone(),
            "normalization-recompute",
        ));
        reset_observation();
        assert!(matches!(
            continue_checked(owner, fresh(&third, &control), &third, &control),
            Err(ContinuationRefusal::Consumed(
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner
                ))
            ))
        ));
        OBSERVATION.with(|state| {
            let observed = state.borrow();
            eprintln!(
                "normalization admission damage={damage} phase={} revoked={:?}",
                observed.phase, observed.revoked_sinks
            );
            assert_eq!(observed.phase, "records");
            assert!(observed.revoked_sinks.iter().all(|(revoked, _)| *revoked));
        });
        crate::check_control::finish_disposal();
        assert_eq!(disposals.lock().unwrap().len(), 1);
        return;
    }

    if damage == 9 {
        use super::super::super::structural_capture::{CaptureStorage, TransientLinkTarget};
        use crate::engine::sat::retained::CheckedOccurrenceSource;
        let mut retired = result.retired;
        let solver = &mut retired.owner_mut().solver;
        let (_, records, _) = solver
            .current_occurrence_records(&second, &control)
            .unwrap();
        let graph = &solver.certificate.structural_capture;
        let (reference, artifact, body) = records.iter().find_map(|(source, emission, _)| {
            let CheckedOccurrenceSource::Long { role: 0, reference } = source else { return None; };
            let linked = graph.links().iter().any(|link| link.artifact == emission.artifact()
                && matches!(&link.target, TransientLinkTarget::Clause(raw) if canonical_clause(raw) == canonical_clause(emission.raw()))
                && matches!(graph.introductions()[link.record], IntroductionRecipe::TrustedLearned { .. }));
            (linked && graph.normalizations().iter().any(|event| event.reasons.len() == 2
                && canonical_clause(&event.output) == canonical_clause(emission.raw())))
                .then(|| (*reference, emission.artifact(), emission.raw().to_vec()))
        }).expect("actual normalized Original output");
        drop(records);
        solver.duplicate_transient_store_for_test(&body, artifact);
        // Recreate the pre-admission state: both actual outputs exist, while their source
        // normalization and encoding row are retained and the output has no linked receipt.
        solver
            .certificate
            .structural_capture
            .transient_clause_deleted(&body, artifact);
        assert!(!solver
            .certificate
            .structural_capture
            .links()
            .iter()
            .any(|link| link.artifact == artifact
                && matches!(&link.target, TransientLinkTarget::Clause(raw)
                if canonical_clause(raw) == canonical_clause(&body))));
        super::super::super::replay_approval::capture_current_normalizations(
            solver, &second, &control,
        )
        .unwrap();
        let graph = &solver.certificate.structural_capture;
        graph.audit_structure(&second, &control).unwrap();
        eprintln!(
            "normalization admission physical copies=2; events={:?}",
            graph.live_store_events_for_test(&body, artifact)
        );
        assert_eq!(graph.live_store_events_for_test(&body, artifact), Some(2));
        solver.delete_clause_for_test(reference);
        let (view, records, registry) = solver
            .current_occurrence_records(&second, &control)
            .unwrap();
        let count = records
            .iter()
            .filter(|(source, emission, _)| {
                matches!(source, CheckedOccurrenceSource::Long { .. })
                    && emission.artifact() == artifact
                    && canonical_clause(emission.raw()) == canonical_clause(&body)
            })
            .count();
        assert_eq!(count, 1);
        let graph = &solver.certificate.structural_capture;
        let plan = ReplayPlan::from_survivors(
            graph,
            &second,
            &control,
            &view,
            records
                .iter()
                .map(|(source, emission, admin)| (*source, emission, *admin)),
            |artifact| registry.contains(artifact),
        );
        eprintln!("normalization duplicate after one deletion: native copies={count}; events={:?}; next plan={:?}", graph.live_store_events_for_test(&body, artifact), plan.as_ref().err());
        assert_eq!(graph.live_store_events_for_test(&body, artifact), Some(1));
        assert!(
            plan.is_ok(),
            "surviving normalized duplicate needs its admitted producer"
        );
        return;
    }

    if damage == 4 {
        use super::super::super::structural_capture::TransientLinkTarget;
        use crate::engine::sat::retained::CheckedOccurrenceSource;
        let mut retired = result.retired;
        let solver = &mut retired.owner_mut().solver;
        let (_, records, _) = solver
            .current_occurrence_records(&second, &control)
            .unwrap();
        let graph = &solver.certificate.structural_capture;
        let (reference, record, artifact, body) = records.iter().find_map(|(source, emission, _)| {
            let CheckedOccurrenceSource::Long { role: 0, reference } = source else { return None; };
            let link = graph.links().iter().find(|link| link.artifact == emission.artifact()
                && matches!(&link.target, TransientLinkTarget::Clause(body) if canonical_clause(body) == canonical_clause(emission.raw()))
                && matches!(graph.introductions()[link.record], IntroductionRecipe::TrustedLearned { .. }))?;
            graph.normalizations().iter().any(|event| event.reasons.len() == 2 && canonical_clause(&event.output) == canonical_clause(emission.raw())).then(|| (*reference, link.record, emission.artifact(), emission.raw().to_vec()))
        }).expect("real reasoned normalization links an actual Original store");
        let before = (
            graph.live_store_events(),
            graph.dead_records(),
            graph.signals(),
        );
        drop(records);
        solver.transient_backtrack_for_test();
        solver.delete_clause_for_test(reference);
        let graph = &solver.certificate.structural_capture;
        assert_eq!(graph.live_store_events(), before.0 - 1);
        assert_eq!(graph.dead_records(), before.1 + 1);
        assert_eq!(graph.signals(), before.2 + 1);
        assert!(graph.dead_record_indices().contains(&record));
        eprintln!("Original physical deletion ref={reference} artifact={artifact:?} raw={body:?} record={record} stores={} -> {}", before.0, graph.live_store_events());
        return;
    }
    let graph = &result.retired.owner().solver.certificate.structural_capture;
    assert!(graph
        .normalizations()
        .iter()
        .any(|event| event.reasons.len() == 2));
    let super::super::super::retained_continuation::UnsealedRepeat {
        answer, retired, ..
    } = result;
    drop(answer);
    let owner = retired.into_owner();
    third = append_prepared(&mut session, "(pop 1)(check-sat)").0;
    let (capture, mut solver) = replay_pair(owner, &third, &control);
    solver.bind_certificate_map(&third).unwrap();
    solver
        .recapture_context(|sink, actual, registry| {
            assert!(sink.recapture_local_context(actual, actual, registry)?);
            Ok(())
        })
        .unwrap();
    let mut census = solver.checked_occurrences(&third).unwrap();
    let plan = ReplayPlan::build(&capture, &census).unwrap();
    let graph = capture.graph();
    if damage == 0 {
        use super::super::super::structural_capture::TransientLinkTarget;
        use crate::engine::hash::FxHashSet;
        let (_, _, registry, view) = census.planning_context();
        let names = std::cell::RefCell::new(FxHashSet::default());
        let measured = ReplayPlan::from_survivors(
            graph,
            &third,
            &control,
            view,
            census
                .planning_records()
                .map(|(source, emission, admin)| (source, &**emission, admin)),
            |artifact| {
                names.borrow_mut().insert(artifact);
                registry.contains(artifact)
            },
        )
        .unwrap();
        assert_eq!(measured.records, plan.records);
        let rows: Vec<_> = graph
            .clauses()
            .iter()
            .filter(|row| plan.records.contains(&row.record))
            .collect();
        let row_sources: FxHashSet<_> = rows.iter().map(|row| row.artifact).collect();
        let mut read = row_sources.clone();
        let needed_links: Vec<_> = graph
            .links()
            .iter()
            .filter(|link| plan.records.contains(&link.record))
            .collect();
        let mut selected_links = 0;
        let mut selected_link_keys = FxHashSet::default();
        for (index, origin) in plan.occurrences.iter().enumerate() {
            let Some(origin) = origin else {
                continue;
            };
            let (_, emission, _) = census.planning_records().nth(index).unwrap();
            for (link_index, link) in needed_links.iter().enumerate() {
                let raw = match &link.target {
                    TransientLinkTarget::Clause(raw) => raw.as_ref(),
                    TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
                };
                if link.record == origin.record
                    && link.artifact == emission.artifact()
                    && canonical_clause(raw) == canonical_clause(emission.raw())
                {
                    read.insert(link.artifact);
                    selected_links += 1;
                    selected_link_keys.insert(link_index);
                }
            }
        }
        let mut row_events = 0;
        let mut extra_events = 0;
        for event in graph.normalizations() {
            if row_sources.contains(&event.source_artifact) {
                row_events += 1;
                if let sat::certificate::RootNormalizationOutcome::Simplified(output) =
                    event.outcome
                {
                    read.insert(output);
                    read.extend(event.reasons.iter().map(|(_, artifact)| *artifact));
                }
            } else if names.borrow().contains(&event.source_artifact) {
                extra_events += 1;
            }
        }
        read.extend(graph.local_context());
        assert!(read
            .iter()
            .all(|artifact| names.borrow().contains(artifact)));
        let extras: Vec<_> = names.borrow().difference(&read).copied().collect();
        assert!(!needed_links.is_empty());
        assert!(row_events > 0);
        assert!(extra_events > 0);
        assert!(extras.is_empty());
        eprintln!("pop names rows={} needed-links={} selected-link-occurrences={selected_links} unselected-links={} row-events={row_events} link-only-events={extra_events} unique-named={} unique-read={} extra-artifacts={extras:?}", rows.len(), needed_links.len(), needed_links.len()-selected_link_keys.len(), names.borrow().len(), read.len());
    }
    let original_event = graph
        .normalizations()
        .iter()
        .find(|event| event.reasons.len() == 2)
        .unwrap();
    let sat::certificate::RootNormalizationOutcome::Simplified(artifact) = original_event.outcome
    else {
        panic!("genuine simplified event")
    };
    let mut event = sat::certificate::RootNormalization {
        source_artifact: original_event.source_artifact,
        source: original_event.source.clone(),
        output: original_event.output.clone(),
        outcome: sat::certificate::RootNormalizationOutcome::Simplified(artifact),
        reasons: original_event.reasons.clone(),
    };
    let row = graph
        .clauses()
        .iter()
        .find(|row| row.artifact == event.source_artifact && row.ordinal == 1)
        .unwrap();
    assert!(plan.records.contains(&row.record));
    let output = graph
        .normalizations()
        .iter()
        .find(|other| {
            other.source_artifact != event.source_artifact
                && other.reasons.len() == 2
                && canonical_clause(&other.output) == canonical_clause(&event.output)
        })
        .unwrap();
    let frozen: Vec<_> = census
        .planning_records()
        .filter(|(_, _, admin)| !admin)
        .map(|(source, emission, _)| (source, emission.artifact(), emission.raw().to_vec()))
        .collect();
    if damage == 1 {
        let sat::certificate::RootNormalizationOutcome::Simplified(artifact) = output.outcome
        else {
            panic!("other simplified")
        };
        event.outcome = sat::certificate::RootNormalizationOutcome::Simplified(artifact);
    }
    if damage == 2 {
        event.reasons = event.reasons[..1].into();
    }
    assert!(!event.reasons.is_empty());
    let receipts = recapture_records(&mut census, graph, &plan, &third, &control).unwrap();
    if damage == 5 {
        assert!(!event.output.is_empty());
        assert!(
            census
                .certificate()
                .structural_capture
                .normalizations()
                .iter()
                .any(|captured| captured.source_artifact == event.source_artifact
                    && canonical_clause(&captured.source) == canonical_clause(&event.source)
                    && canonical_clause(&captured.output) == canonical_clause(&event.output)),
            "replayed normalization lost its physical output body"
        );
        return;
    }
    let (_, receipt) = receipts
        .iter()
        .find(|(origin, _)| origin.record == row.record && origin.ordinal == row.ordinal)
        .unwrap();
    let accepted = census
        .replay_capture_operation(|sink, registry| {
            sink.recapture_normalization(receipt, &event, &frozen, graph.local_context(), registry)
        })
        .unwrap();
    assert_eq!(
        accepted,
        damage == 0,
        "genuine reasoned normalization damage={damage}"
    );
    eprintln!("normalization pin damage={damage} source-record={} ordinal={} reasons={:?} accepted={accepted}",row.record,row.ordinal,event.reasons);
}

#[test]
fn checked_pop_reasoned_normalization_metadata_composition_is_exact() {
    reasoned_normalization_pin(0);
    reasoned_normalization_pin(1);
}
#[test]
fn checked_pop_reasoned_normalization_recomputes_every_removed_literal() {
    reasoned_normalization_pin(0);
    reasoned_normalization_pin(2);
}

#[test]
fn borrowed_normalization_replay_preserves_the_physical_output_body() {
    reasoned_normalization_pin(5);
}

#[test]
fn checked_pop_requires_one_pop_and_no_new_assertion() {
    use super::super::super::retained_continuation::{search_pop, PopFailure};
    for suffix in [
        "(check-sat)",
        "(pop 1)(assert q)(check-sat)",
        "(pop 2)(check-sat)",
        "(pop 1)(push 1)(check-sat)",
    ] {
        let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 2)(check-sat)");
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("first retires"),
        };
        let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        retired.owner_mut().continuation_probe =
            Some(PayloadDropProbe::new(disposals.clone(), "invalid-pop"));
        let (third, _) = append_prepared(&mut session, suffix);
        reset_observation();
        let mut stats = EngineStats::default();
        let result = search_pop(retired, &third, &control, &mut stats);
        assert!(matches!(
            result,
            Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner
                ))
            )))
        ));
        assert_eq!(stats.search_time, Duration::ZERO);
        crate::check_control::finish_disposal();
        assert_eq!(disposals.lock().unwrap().len(), 1);
    }
}

#[test]
fn checked_pop_typed_semantic_root_undo_consumes_unsupported_root() {
    use super::super::super::retained_continuation::{search_pop, PopFailure};
    let (mut session, first, control) =
        prepared_script("(set-logic QF_UF)(declare-const p Bool)(assert p)(push 1)(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first retires"),
    };
    let truth = retired.owner().true_lit;
    assert!(retired
        .owner()
        .solver
        .root_reason_kinds_for_test()
        .iter()
        .any(|(_, literal)| *literal == truth));
    retired.owner_mut().solver.set_theory_var(truth.var());
    let disposals = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    retired.owner_mut().continuation_probe =
        Some(PayloadDropProbe::new(disposals.clone(), "semantic-root"));
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(matches!(
        retired
            .owner()
            .preview_compatibility(&fresh(&third, &control), &third, &control),
        Err(RetainedTransportError::Preparation(
            RetainedPreparationError::Rejected(ReuseRejection::UnsupportedRoot)
        ))
    ));
    let mut stats = EngineStats::default();
    assert!(matches!(
        search_pop(retired, &third, &control, &mut stats),
        Err(PopFailure::Continuation(ContinuationRefusal::Consumed(
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner
            ))
        )))
    ));
    assert_eq!(stats.search_time, Duration::ZERO);
    crate::check_control::finish_disposal();
    assert_eq!(disposals.lock().unwrap().len(), 1);
}

#[test]
fn checked_append_expands_multiple_definitions_with_one_literal_map() {
    use super::super::super::replay_approval::DEFAULT_MAP_PASSES;
    use super::super::super::retained_continuation::{search_append, UnsealedAnswer};
    let (mut session, first, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)(declare-const u Bool)(declare-const v Bool)(declare-const w Bool)(declare-const z Bool)(assert (or (and p q r) s))(assert (or (and u v w) z))(check-sat)");
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let definitions: Vec<_> = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .enumerate()
        .filter_map(|(record, recipe)| {
            matches!(
                recipe,
                IntroductionRecipe::DefaultEncoding {
                    direction: DefinitionDirection::Forward,
                    ..
                }
            )
            .then_some(record)
        })
        .collect();
    assert!(definitions.len() >= 2);
    let (second, _) = append_prepared(
        &mut session,
        "(assert (or (not (and p q r)) s))(assert (or (not (and u v w)) z))(check-sat)",
    );
    DEFAULT_MAP_PASSES.with(|passes| passes.set(0));
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("multiple expansion retires"),
    };
    OBSERVATION.with(|state| {
        assert!(definitions
            .iter()
            .all(|record| state.borrow().needed.contains(record)))
    });
    DEFAULT_MAP_PASSES.with(|passes| assert_eq!(passes.get(), 1));
    let result = search_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    DEFAULT_MAP_PASSES.with(|passes| assert_eq!(passes.get(), 1));
    let UnsealedAnswer::Sat(candidate) = result.answer else {
        panic!("multiple directions SAT")
    };
    retained_driver_model(&second, *candidate);
}

fn normalization_admission_refusal(case: u8) {
    use super::super::super::retained_continuation::{search_append, Fault, RepeatFailure, FAULT};
    let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const u Bool)(declare-const v Bool)(declare-const r Bool)(declare-const s Bool)(declare-const t Bool)(declare-const x Bool)(declare-const y Bool)(declare-const escape2 Bool)(declare-const escape Bool)(assert (or escape {POP_GATE_ONE}))(assert (or escape {POP_GATE_TWO}))(push 1)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&first, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.bind_certificate_nodes();
    for index in 0..encoder.solver.num_vars() {
        encoder.solver.set_phase(Var(index), true);
    }
    let activation = encoder.solver.certificate.activation_prefix();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert_eq!(encoder.solver.stats().conflicts, 2);
    assert_eq!(encoder.solver.stats().learned_clauses, 2);
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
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
    let (second, _) = append_prepared(&mut session, &format!("(pop 1)(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (and (or {POP_GATE_ONE} {POP_GATE_TWO} r s) t))(assert (or escape2 {POP_GATE_THREE}))(push 1)(assert escape)(check-sat)"));
    reset_observation();
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Reusable { reason, .. }) => panic!("first retirement {reason:?}"),
        Err(ContinuationRefusal::Consumed(cause)) => panic!("first retirement {cause:?}"),
    };

    let events = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    retired.owner_mut().continuation_probe = Some(PayloadDropProbe::new(
        events.clone(),
        "normalization-admission",
    ));
    let added = second
        .term(second.assertions()[second.assertions().len() - 2].term)
        .unwrap();
    super::super::super::retained_continuation::SEARCH_PHASES.with(|phases| {
        *phases.borrow_mut() = added
            .arguments
            .iter()
            .enumerate()
            .map(|(index, &term)| (TermRef::Original(term), index != 0))
            .collect()
    });
    FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::NormalizationAdmission(case)));
    let result = search_append(retired, &second, &control, &mut EngineStats::default());
    FAULT.with(|fault| *fault.borrow_mut() = None);
    super::super::super::retained_continuation::SEARCH_PHASES
        .with(|phases| phases.borrow_mut().clear());
    let expected = if case == 3 {
        RetainedTransportError::Certificate(TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition,
        ))
    } else {
        RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::InvalidRecipe),
        ))
    };
    assert!(
        matches!(result, Err(RepeatFailure::Execution(actual)) if actual == expected),
        "normalization admission case={case}"
    );
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.fault_hit);
        assert_eq!(state.phase, "delta");
        assert!(state.search_result.is_none());
        assert!(state.search_stats.is_none());
    });
    crate::check_control::finish_disposal();
    assert_eq!(events.lock().unwrap().len(), 1);
}
#[test]
fn checked_pop_normalization_admission_requires_current_scope() {
    normalization_admission_refusal(0);
}
#[test]
fn checked_pop_normalization_admission_requires_output_receipt() {
    normalization_admission_refusal(1);
}
#[test]
fn checked_pop_normalization_admission_requires_transient_origin() {
    normalization_admission_refusal(2);
}
#[test]
fn checked_pop_normalization_admission_requires_exact_current_receipt() {
    normalization_admission_refusal(3);
}

mod current_terminal_tests {
    include!("current_terminal_tests.rs");
}

mod pop_scope_tests {
    include!("pop_scope_tests.rs");
}

mod completion_tests {
    include!("completion_tests.rs");
}

mod inspection_chain_tests {
    include!("inspection_chain_tests.rs");
}

mod ancestry_memory_tests {
    use super::*;
    include!("ancestry_memory_tests.rs");
}

#[test]
#[ignore]
fn replay_index_cost_across_readiness_seals() {
    use super::super::super::replay_plan::build_meter;
    use super::super::super::retained_continuation::search_repeat;
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (or (and (= a b) p) (and (= a b) q)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_sat_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("repeat retirement must succeed"),
    };
    build_meter::reset_index_time();
    let start = std::time::Instant::now();
    let answer = search_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let check_ns = start.elapsed().as_nanos();
    let (builds, index_ns) = build_meter::index_time();
    let (plan_builds, plan_index_ns) = build_meter::plan_index_time();
    assert_eq!(
        plan_builds, 3,
        "each readiness seal builds one replay index"
    );
    assert_eq!(
        builds, 5,
        "two normalization bridges also build a body index"
    );
    assert!(matches!(
        answer.answer,
        super::super::super::retained_continuation::UnsealedAnswer::Sat(_)
    ));
    eprintln!("index rebuild: builds={builds} plan_builds={plan_builds} index_ns={index_ns} plan_index_ns={plan_index_ns} check_ns={check_ns} percent={:.3}", plan_index_ns as f64 * 100.0 / check_ns as f64);
}

mod equality_continuation_tests {
    include!("equality_continuation_tests.rs");
}

mod replay_duplicate_tests {
    include!("replay_root_clause_tests.rs");
}

mod scope_change_tests {
    include!("scope_change_tests.rs");
}

mod atom_lifetime_tests {
    include!("atom_lifetime_tests.rs");
}

mod held_definition_renewal_tests {
    include!("held_definition_renewal_tests.rs");
}

mod retained_lifetime_tests {
    include!("retained_lifetime_tests.rs");
}

mod post_unsat_owner_tests {
    include!("post_unsat_owner_tests.rs");
}
