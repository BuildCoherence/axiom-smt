use super::*;
use crate::engine::artifact::PassDiscipline;
use crate::engine::encode::retained_continuation::{
    complete_append, complete_pop, complete_repeat, Fault, ReadinessFailure, RepeatFailure,
    SearchDeficit, FAULT,
};
use crate::engine::encode::structural_capture::IntroductionRecipe;

const DECLARATIONS: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)",
    "(declare-const p Bool)"
);
const DIAMOND: &str = "(or (and (= a c) (= c b)) (and (= a d) (= d b)))";

fn equality_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    assert!(encoder.assert_implied_equalities().unwrap() > 0);
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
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

fn equality_artifacts(owner: &RetainedEngine<RetainedCheckingCertificate<'_>>) -> Vec<ArtifactId> {
    owner
        .solver
        .certificate
        .structural_capture
        .clauses()
        .iter()
        .filter(|clause| clause.source == ClauseSource::EqualityLearning)
        .map(|clause| clause.artifact)
        .collect()
}

#[test]
fn checked_append_learns_each_diamond_before_search_with_fresh_provenance() {
    let script = format!("{DECLARATIONS}(assert (= p (= a b)))(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let suffix = format!("(push 1)(assert {DIAMOND})(check-sat)");
    let (second, _) = append_prepared(&mut session, &suffix);
    let dag = Dag::build(&second, &control).unwrap();
    let source = second.assertions().last().unwrap().id;
    let expected: Vec<_> = eq_learn::implied_equalities(&dag)
        .into_iter()
        .filter(|unit| unit.metadata().provenance().as_slice() == [source])
        .collect();
    assert!(!expected.is_empty());
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("diamond append retires"),
    };
    RETAINED_PASS_EMISSIONS.with(|emitted| emitted.borrow_mut().clear());
    reset_observation();
    FAULT.with(|selected| *selected.borrow_mut() = Some(Fault::CurrentReady(0, 0)));
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &control, &mut stats);
    FAULT.with(|selected| *selected.borrow_mut() = None);
    assert!(matches!(
        result,
        Err(RepeatFailure::Readiness(ReadinessFailure::Consumers))
    ));
    assert_eq!(stats.search_time, Duration::ZERO);
    OBSERVATION.with(|state| assert!(state.borrow().fault_hit));
    RETAINED_PASS_EMISSIONS.with(|emitted| {
        let emitted = emitted.borrow();
        let units: Vec<_> = emitted
            .iter()
            .filter(|unit| unit.source == ClauseSource::EqualityLearning)
            .collect();
        assert_eq!(units.len(), expected.len());
        for (unit, fresh) in units.iter().zip(&expected) {
            assert_eq!(unit.original.provenance(), fresh.metadata().provenance());
            assert_eq!(unit.original.discipline(), PassDiscipline::SingleQuery);
            assert_eq!(unit.semantic.len(), 1);
        }
        eprintln!(
            "append units={} fresh_units={} provenance={source:?} before_search=true",
            units.len(),
            expected.len()
        );
    });
    crate::check_control::finish_disposal();
}

#[test]
fn checked_base_equalities_survive_repeat_without_producer_recomputation() {
    let script = format!("{DECLARATIONS}(assert {DIAMOND})(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = equality_owner(&first, &control, &dag);
    let initial_runs = eq_learn::take_runs_for_test();
    assert!(initial_runs.0 > 0);
    let units = equality_artifacts(&owner);
    assert!(!units.is_empty());
    let source = first.assertions()[0].id;
    for &unit in &units {
        let metadata = owner.solver.artifact_metadata(unit).unwrap();
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        assert_eq!(metadata.provenance().as_slice(), [source]);
    }
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    RETAINED_PASS_EMISSIONS.with(|emitted| emitted.borrow_mut().clear());
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("base equality repeat retires"),
    };
    assert_eq!(equality_artifacts(retired.owner()), units);
    let mut stats = EngineStats::default();
    let completed = complete_repeat(retired, &second, &control, &mut stats).unwrap();
    let repeat_runs = eq_learn::take_runs_for_test();
    assert_eq!(repeat_runs, (0, 0));
    assert_eq!(equality_artifacts(completed.retired.owner()), units);
    assert_eq!(
        completed
            .retired
            .owner()
            .solver
            .certificate
            .counts
            .implied_equalities,
        0
    );
    assert_eq!(stats.learned_equalities, 0);
    RETAINED_PASS_EMISSIONS.with(|emitted| {
        assert!(!emitted
            .borrow()
            .iter()
            .any(|unit| unit.source == ClauseSource::EqualityLearning));
    });
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed base equality repeat SAT");
    };
    retained_driver_model(&second, candidate);
    eprintln!(
        "base units={} preserved=true initial_learner_runs={initial_runs:?} repeat_learner_runs={repeat_runs:?} producer_recomputations=0",
        units.len()
    );
}

fn checked_three_check_chain(tamper: bool) {
    let independent = "(or (and (= u w) (= w v)) (and (= u z) (= z v)))";
    let script = format!(
        "{DECLARATIONS}(declare-const escape Bool)\
        (declare-const u U)(declare-const v U)(declare-const w U)(declare-const z U)\
        (assert (= p (= a b)))(assert (or {DIAMOND} escape))\
        (assert {independent})(check-sat)"
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = equality_owner(&first, &control, &dag);
    let base_units = equality_artifacts(&owner);
    let base_source = first.assertions()[2].id;
    assert_eq!(base_units.len(), 1);
    let suffix = format!("(push 1)(assert {DIAMOND})(check-sat)");
    let (second, _) = append_prepared(&mut session, &suffix);
    let source = second.assertions().last().unwrap().id;
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("scoped diamond append retires"),
    };
    let mut completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let units: Vec<_> = equality_artifacts(completed.retired.owner())
        .into_iter()
        .filter(|&unit| {
            completed
                .retired
                .owner()
                .solver
                .artifact_metadata(unit)
                .unwrap()
                .provenance()
                .as_slice()
                == [source]
        })
        .collect();
    assert!(!units.is_empty());
    for &unit in &units {
        let metadata = completed
            .retired
            .owner()
            .solver
            .artifact_metadata(unit)
            .unwrap();
        assert_eq!(metadata.discipline(), PassDiscipline::Scoped);
        assert_eq!(metadata.provenance().as_slice(), [source]);
    }
    assert!(completed
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("completed scoped diamond append SAT");
    };
    retained_driver_model(&second, candidate);
    if tamper {
        let capture = &mut completed
            .retired
            .owner_mut()
            .solver
            .certificate
            .structural_capture;
        let empty_scope = capture
            .introductions()
            .iter()
            .position(|recipe| matches!(recipe, IntroductionRecipe::Scope { support, assumptions } if support.is_empty() && assumptions.is_empty()))
            .expect("encoding creates a scope with no assertion support");
        let record = capture
            .introductions()
            .iter()
            .position(|recipe| matches!(recipe, IntroductionRecipe::ImpliedEquality { source: InputOccurrence::Assertion(id), .. } if *id == base_source))
            .expect("base diamond equality is replayed through the third check");
        let IntroductionRecipe::ImpliedEquality { scope, .. } =
            &mut capture.introductions_mut_for_test()[record]
        else {
            unreachable!();
        };
        assert_ne!(*scope, empty_scope);
        *scope = empty_scope;
        eprintln!("three-check base equality scope tamper record={record} scope={empty_scope}");
    }
    let (third, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming ((not p)))");
    let result = complete_pop(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    );
    if tamper {
        assert!(matches!(
            result,
            Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
                ContinuationRefusal::Consumed(RetainedTransportError::Certificate(error))
            )) if error == TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidImpliedEquality
            )
        ));
        crate::check_control::finish_disposal();
        eprintln!("three-check scope tamper rejected=InvalidImpliedEquality");
        return;
    }
    let completed = match result {
        Ok(completed) => completed,
        Err(crate::engine::encode::retained_continuation::PopFailure::Search(error)) => {
            panic!("scoped diamond pop search: {error:?}")
        }
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Consumed(error),
        )) => panic!("scoped diamond pop continuation consumed: {error:?}"),
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Reusable { reason, .. },
        )) => panic!("scoped diamond pop continuation reusable: {reason:?}"),
    };
    assert!(completed
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
    assert_eq!(equality_artifacts(completed.retired.owner()), base_units);
    for &unit in &units {
        assert!(completed
            .retired
            .owner()
            .solver
            .artifact_metadata(unit)
            .is_err());
    }
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("remainder after equality pop SAT");
    };
    let model = retained_driver_model(&third, candidate);
    let root = third.term(third.assertions()[0].term).unwrap();
    let equality = root.arguments[1];
    assert_eq!(model.value(equality), Some(model.boolean(false)));
    let sides = third.term(equality).unwrap();
    assert_ne!(
        model.value(sides.arguments[0]),
        model.value(sides.arguments[1])
    );
    let EngineAnswer::Sat(candidate) = solve(&third, &control, &mut EngineStats::default()) else {
        panic!("fresh remainder SAT");
    };
    retained_driver_model(&third, candidate);
    eprintln!("three checks accepted=true scoped_units={} pop_retired=true remainder_sat=true popped_equality=false base_units_preserved={}", units.len(), base_units.len());
}

#[test]
fn checked_scoped_equality_append_and_pop_complete_a_three_check_chain() {
    checked_three_check_chain(false);
}

#[test]
fn checked_implied_equality_scope_tamper_rejects_the_real_replay() {
    checked_three_check_chain(true);
}

#[test]
fn checked_equalities_with_assertion_units_survive_repeat_append_and_pop() {
    let script = format!(
        "{DECLARATIONS}(assert (and (= a c) (= c b)))\
        (assert (= p (= d b)))(check-sat)"
    );
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = equality_owner(&first, &control, &dag);
    let initial_runs = eq_learn::take_runs_for_test();
    assert!(initial_runs.0 > 0);
    let base_source = first.assertions()[0].id;
    let base_units = equality_artifacts(&owner);
    assert!(!base_units.is_empty());
    let capture = &owner.solver.certificate.structural_capture;
    let duplicate_units = capture
        .clauses()
        .iter()
        .filter(|unit| unit.source == ClauseSource::EqualityLearning)
        .filter(|unit| {
            let IntroductionRecipe::ImpliedEquality { clause, .. } =
                &capture.introductions()[unit.record]
            else {
                panic!("equality unit has an implied-equality recipe");
            };
            capture.clauses().iter().any(|root| {
                if root.source != ClauseSource::OriginalAssertion {
                    return false;
                }
                let IntroductionRecipe::Root {
                    occurrence: InputOccurrence::Assertion(source),
                    clauses,
                    ..
                } = &capture.introductions()[root.record]
                else {
                    return false;
                };
                *source == base_source && clauses[root.ordinal as usize] == *clause
            })
        })
        .count();
    assert!(duplicate_units > 0);
    for &unit in &base_units {
        assert_eq!(
            owner
                .solver
                .artifact_metadata(unit)
                .unwrap()
                .provenance()
                .as_slice(),
            [base_source]
        );
    }
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("duplicate assertion/equality unit repeat consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("duplicate assertion/equality unit repeat reusable: {reason:?}")
        }
    };
    let repeated =
        complete_repeat(retired, &second, &control, &mut EngineStats::default()).unwrap();
    assert_eq!(eq_learn::take_runs_for_test(), (0, 0));
    assert_eq!(equality_artifacts(repeated.retired.owner()), base_units);
    assert!(repeated
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
    let EngineAnswer::Sat(candidate) = repeated.answer else {
        panic!("duplicate assertion/equality unit repeat SAT");
    };
    retained_driver_model(&second, candidate);

    let (third, _) = append_prepared(
        &mut session,
        "(push 1)(assert (and (= c d) (= d b)))(check-sat)",
    );
    let child_source = third.assertions().last().unwrap().id;
    let retired = match continue_checked(
        repeated.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("duplicate assertion/equality unit append consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("duplicate assertion/equality unit append reusable: {reason:?}")
        }
    };
    let appended = complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    assert_eq!(eq_learn::take_runs_for_test(), (0, 1));
    let all_units = equality_artifacts(appended.retired.owner());
    assert!(base_units.iter().all(|unit| all_units.contains(unit)));
    let child_units: Vec<_> = all_units
        .into_iter()
        .filter(|&unit| {
            appended
                .retired
                .owner()
                .solver
                .artifact_metadata(unit)
                .unwrap()
                .provenance()
                .as_slice()
                == [child_source]
        })
        .collect();
    assert!(!child_units.is_empty());
    assert!(appended
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
    let EngineAnswer::Sat(candidate) = appended.answer else {
        panic!("duplicate assertion/equality unit append SAT");
    };
    retained_driver_model(&third, candidate);

    let (fourth, _) = append_prepared(&mut session, "(pop 1)(check-sat-assuming ((not p)))");
    let popped = match complete_pop(
        appended.retired,
        &fourth,
        &control,
        &mut EngineStats::default(),
    ) {
        Ok(completed) => completed,
        Err(crate::engine::encode::retained_continuation::PopFailure::Search(error)) => {
            panic!("duplicate assertion/equality unit pop search: {error:?}")
        }
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Consumed(error),
        )) => panic!("duplicate assertion/equality unit pop consumed: {error:?}"),
        Err(crate::engine::encode::retained_continuation::PopFailure::Continuation(
            ContinuationRefusal::Reusable { reason, .. },
        )) => panic!("duplicate assertion/equality unit pop reusable: {reason:?}"),
    };
    assert_eq!(eq_learn::take_runs_for_test(), (0, 0));
    assert_eq!(equality_artifacts(popped.retired.owner()), base_units);
    for &unit in &child_units {
        assert!(popped
            .retired
            .owner()
            .solver
            .artifact_metadata(unit)
            .is_err());
    }
    assert!(popped.retired.owner().solver.certificate.ready_for_search());
    let EngineAnswer::Sat(candidate) = popped.answer else {
        panic!("duplicate assertion/equality unit remainder SAT");
    };
    let model = retained_driver_model(&fourth, candidate);
    let root = fourth.term(fourth.assertions()[1].term).unwrap();
    let equality = root.arguments[1];
    assert_eq!(model.value(equality), Some(model.boolean(false)));
    let sides = fourth.term(equality).unwrap();
    assert_ne!(
        model.value(sides.arguments[0]),
        model.value(sides.arguments[1])
    );
    eprintln!(
        "duplicate assertion/equality units={duplicate_units} four checks accepted=true \
        base_units_preserved={} child_units_retired={} remainder_sat=true \
        popped_equality=false repeat_learner_runs=(0,0) append_learner_runs=(0,1) \
        pop_learner_runs=(0,0)",
        base_units.len(),
        child_units.len()
    );
}

#[test]
fn checked_append_equality_pass_preserves_the_first_producer_error() {
    let script = format!("{DECLARATIONS}(assert (= p (= a b)))(check-sat)");
    for fault in [
        PreprocessingFault::Rejected(ClauseSource::EqualityLearning),
        PreprocessingFault::Incomplete(ClauseSource::EqualityLearning),
    ] {
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let suffix = format!("(push 1)(assert {DIAMOND})(check-sat)");
        let (second, _) = append_prepared(&mut session, &suffix);
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("error-preservation append retires"),
        };
        retired.owner_mut().solver.certificate.producer_fault = Some(fault);
        let mut stats = EngineStats::default();
        let result = complete_append(retired, &second, &control, &mut stats);
        let Err(RepeatFailure::Execution(RetainedTransportError::Certificate(error))) = result
        else {
            panic!("append equality fault was lost: {fault:?}");
        };
        let expected = match fault {
            PreprocessingFault::Rejected(_) => TransientCertificateFailure::rejected(
                crate::certify::CertificateError::InvalidImpliedEquality,
            ),
            PreprocessingFault::Incomplete(_) => TransientCertificateFailure::incomplete(
                crate::certify::CertificateIncomplete::CertificationDisabled,
            ),
            _ => unreachable!("equality pass producer fault"),
        };
        assert_eq!(error, expected);
        assert_eq!(stats.search_time, Duration::ZERO);
        crate::check_control::finish_disposal();
        eprintln!("append equality error preserved={error:?} search_started=false");
    }
}

#[test]
fn checked_append_refuses_a_real_pass_result_with_multiple_sources() {
    let script = format!("{DECLARATIONS}(assert true)(check-sat)");
    let (mut session, first, control) = prepared_script(&script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let suffix = format!("(push 1)(assert {DIAMOND})(check-sat)");
    let (second, _) = append_prepared(&mut session, &suffix);
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("multi-source append retires"),
    };
    MULTIPLE_EQUALITY_SOURCES.with(|fault| fault.set(true));
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &control, &mut stats);
    MULTIPLE_EQUALITY_SOURCES.with(|fault| assert!(!fault.replace(false)));
    assert!(matches!(
        result,
        Err(RepeatFailure::MissingBinding(SearchDeficit::Providers))
    ));
    assert_eq!(stats.search_time, Duration::ZERO);
    crate::check_control::finish_disposal();
    eprintln!("real equality result with two live sources refused=true search_started=false");
}

#[test]
fn checked_append_equality_pass_observes_every_stop_without_search_retry() {
    use std::{cell::Cell, rc::Rc};
    let script = format!("{DECLARATIONS}(assert (= p (= a b)))(check-sat)");
    let suffix = format!("(push 1)(assert {DIAMOND})(check-sat)");
    let mut stopped_after_equality = false;
    // Partition traversal can change the number of parent-walk polls. Cover every
    // poll of an unstopped run; a shorter unlatched run covers no stop.
    let mut total = None;
    let mut stop_at = usize::MAX;
    let mut short_runs = 0;
    loop {
        let (mut session, first, initial_control) = prepared_script(&script);
        let dag = Dag::build(&first, &initial_control).unwrap();
        let owner = checked_append_owner(&first, &initial_control, &dag);
        let (second, _) = append_prepared(&mut session, &suffix);
        let ticks = Rc::new(Cell::new(0usize));
        let stop_tick = Rc::new(Cell::new(usize::MAX));
        let count = ticks.clone();
        let stopped = Rc::new(Cell::new(false));
        let stop_state = stopped.clone();
        let deadline = stop_tick.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_millis(500)),
                ..CheckLimits::default()
            },
            move || {
                let tick = count.get() + 1;
                count.set(tick);
                if tick >= deadline.get() {
                    stop_state.set(true);
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        );
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("stop sweep retires before the append"),
        };
        let before = ticks.get();
        stop_tick.set(before.saturating_add(stop_at));
        RETAINED_PASS_EMISSIONS.with(|emitted| emitted.borrow_mut().clear());
        reset_observation();
        let mut stats = EngineStats::default();
        let result = complete_append(retired, &second, &control, &mut stats);
        match result {
            Ok(completed) => {
                assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
                let polls = ticks.get() - before;
                assert!(polls < stop_at);
                assert!(!stopped.get());
                stop_tick.set(usize::MAX);
                if total.is_none() {
                    assert!(polls > 0);
                    total = Some(polls);
                    stop_at = 1;
                } else {
                    short_runs += 1;
                    assert!(
                        short_runs < 256,
                        "no stopped trace reached append poll {stop_at}"
                    );
                }
                drop(completed);
                continue;
            }
            Err(error) => {
                assert!(
                    matches!(
                        error,
                        RepeatFailure::Execution(RetainedTransportError::Preparation(
                            RetainedPreparationError::Aborted(RetainedAbort::Stopped(
                                StopReason::TimedOut
                            ))
                        ))
                    ),
                    "append stop={stop_at} error={error:?}"
                );
                assert_eq!(ticks.get() - before, stop_at);
                assert!(stopped.get());
                assert_eq!(control.poll(), Err(StopReason::TimedOut));
                RETAINED_PASS_EMISSIONS.with(|emitted| {
                    stopped_after_equality |= emitted
                        .borrow()
                        .iter()
                        .any(|unit| unit.source == ClauseSource::EqualityLearning);
                });
                crate::check_control::finish_disposal();
            }
        }
        if stop_at == total.expect("the unstopped append completes") {
            assert!(stopped_after_equality);
            eprintln!(
                "append stop sweep={stop_at} every_baseline_poll_observed=true stopped_after_equality=true"
            );
            break;
        }
        stop_at += 1;
        short_runs = 0;
    }
}
