use super::*;
use crate::engine::encode::retained_continuation::{
    continue_checked, search_append, UnsealedAnswer,
};
use crate::engine::retained::{EncodedEquality, RetainedTables};
use crate::engine::sat::certificate::NoLrat;
use retained_continuation::{complete_append, complete_pop, search_repeat};

const ORBIT: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const x U)",
    "(assert (distinct a b))(assert (or (= x a) (= x b)))",
);

const ORBIT_THREE: &str = concat!(
    "(set-logic QF_UF)(declare-sort U 0)",
    "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)",
    "(define-fun n1 () Bool (= x c))",
    "(assert (distinct a b c))(assert (or (= x a) (= x b) (= x c)))",
    "(assert (or n1 (= a a)))",
);

fn orbit_count(owner: &RetainedEngine<RetainedCheckingCertificate<'_>>) -> usize {
    owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .filter(|recipe| matches!(recipe, structural_capture::IntroductionRecipe::Orbit(_)))
        .count()
}

fn first_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut certificate = CheckingCertificate::<NoLrat, RetainedTables>::with_level(
        snapshot,
        UnsatEvidenceLevel::Lemma,
    );
    certificate.control = Some(control);
    let mut solver = sat::Solver::new_with_certificate(TheoryHub::new_uf_only(), certificate);
    let transaction = solver.initialize_empty_retained_for_test(snapshot).unwrap();
    while solver.num_vars() < 17 {
        let variable = solver.new_var();
        solver.freeze_var(variable);
    }
    let view = solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    solver.certificate.bind_current_map(view).unwrap();
    let mut encoder = Encoder::new_with_solver(snapshot, dag, solver)
        .unwrap_or_else(|_| panic!("first encoder refused"));
    encoder.encode(control).unwrap();
    encoder.assert_symmetry_breaking();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    assert_eq!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Sat
    );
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
                EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    owner
}

fn current<'a>(
    owner: RetainedEngine<RetainedCheckingCertificate<'_>>,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> retained_continuation::RetiredEngine<'a, NoLrat> {
    let mut sink = RetainedCheckingCertificate::with_level(snapshot, UnsatEvidenceLevel::Lemma);
    sink.control = Some(control);
    continue_checked(owner, sink, snapshot, control)
        .unwrap_or_else(|_| panic!("current replay refused"))
}

#[test]
fn scoped_current_query_gets_its_own_restriction() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) =
        append_prepared(&mut session, "(push 1)(assert true)(check-sat)");
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result = search_append(retired, &second, &second_control, &mut stats).unwrap();
    assert!(matches!(result.answer, UnsealedAnswer::Sat(_)));
    assert_eq!(stats.symmetry_clauses, 1);
}

#[test]
fn peq011_scoped_search_stays_below_conflict_bound() {
    let text = include_str!("../../../tests/fixtures/symmetry/PEQ011_size8.smt2");
    let assertion = text.find("(assert ").unwrap();
    let (mut session, first, control) =
        prepared_script(&format!("{}(check-sat)", &text[..assertion]));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) =
        append_prepared(&mut session, &format!("(push 1){}", &text[assertion..]));
    let retired = current(owner, &second, &second_control);
    let before = retired.owner().solver.stats().conflicts;
    let result = search_append(
        retired,
        &second,
        &second_control,
        &mut EngineStats::default(),
    )
    .unwrap();
    assert!(matches!(result.answer, UnsealedAnswer::Unsat));
    let conflicts = result.retired.owner().solver.stats().conflicts - before;
    assert!(
        conflicts < 10_000,
        "scoped PEQ011 used {conflicts} conflicts"
    );
}

#[test]
fn assumption_only_restriction_replays_without_origin_collision() {
    let script = concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-const a U)(declare-const b U)(declare-const x U)",
        "(define-fun range () Bool (or (= x a) (= x b)))",
        "(define-fun apart () Bool (distinct a b))",
        "(check-sat-assuming (range apart))",
    );
    let (_session, snapshot, control) = prepared_script(script);
    assert!(snapshot.assertions().is_empty());
    let dag = Dag::build(&snapshot, &control).unwrap();
    let owner = first_owner(&snapshot, &control, &dag);
    let count = owner
        .solver
        .certificate
        .structural_capture
        .introductions()
        .iter()
        .filter(|recipe| matches!(recipe, structural_capture::IntroductionRecipe::Orbit(_)))
        .count();
    assert_eq!(count, 1);
    let retired = current(owner, &snapshot, &control);
    assert!(!retired.owner().solver.certificate.failed());
}

#[test]
fn repeated_new_capture_recomputes_and_same_capture_does_not_duplicate() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) = append_prepared(&mut session, "(check-sat)");
    let retired = current(owner, &second, &second_control);
    assert_eq!(orbit_count(retired.owner()), 0);
    let mut stats = EngineStats::default();
    let result = search_repeat(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 1);
    assert_eq!(orbit_count(result.retired.owner()), 1);
    let mut stats = EngineStats::default();
    let result = search_repeat(result.retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    assert_eq!(orbit_count(result.retired.owner()), 1);
    let retired = current(result.retired.into_owner(), &second, &second_control);
    assert_eq!(orbit_count(retired.owner()), 0);
    let mut stats = EngineStats::default();
    let result = search_repeat(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 1);
    assert_eq!(orbit_count(result.retired.owner()), 1);
}

#[test]
fn asymmetric_append_then_pop_restores_current_symmetry() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) =
        append_prepared(&mut session, "(push 1)(assert (= x b))(check-sat)");
    let retired = current(owner, &second, &second_control);
    assert_eq!(orbit_count(retired.owner()), 0);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("asymmetric append must be SAT")
    };
    retained_driver_model(&second, candidate);
    let (third, third_control) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut stats = EngineStats::default();
    let result = complete_pop(result.retired, &third, &third_control, &mut stats)
        .unwrap_or_else(|_| panic!("pop refused"));
    assert_eq!(stats.symmetry_clauses, 1);
    assert_eq!(orbit_count(result.retired.owner()), 1);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("symmetric pop must be SAT")
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn changed_assumption_finds_model_excluded_by_previous_restriction() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT_THREE}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    assert_eq!(orbit_count(&owner), 1);
    let (second, second_control) =
        append_prepared(&mut session, "(push 1)(assert true)(check-sat)");
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 1);
    let (third, third_control) = append_prepared(&mut session, "(check-sat-assuming (n1))");
    let retired = current(result.retired.into_owner(), &third, &third_control);
    assert_eq!(orbit_count(retired.owner()), 0);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &third, &third_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("changed assumption must be SAT")
    };
    let model = retained_driver_model(&third, candidate);
    assert_eq!(
        model.value(third.assumptions()[0].term),
        Some(model.boolean(true))
    );
}

#[test]
fn assumption_only_later_query_has_an_accepted_restriction() {
    let (mut session, first, control) = prepared_script(concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-const a U)(declare-const b U)(declare-const x U)",
        "(define-fun range () Bool (or (= x a) (= x b)))",
        "(define-fun apart () Bool (distinct a b))(check-sat)",
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) =
        append_prepared(&mut session, "(check-sat-assuming (range apart))");
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 1);
    assert_eq!(orbit_count(result.retired.owner()), 1);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("assumption-only query must be SAT")
    };
    retained_driver_model(&second, candidate);
    let retired = current(result.retired.into_owner(), &second, &second_control);
    let mut stats = EngineStats::default();
    assert!(matches!(
        search_repeat(retired, &second, &second_control, &mut stats),
        Err(retained_continuation::RepeatFailure::UserAssumptions)
    ));
}

#[test]
fn previous_query_restriction_is_rejected_against_current_originals() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT_THREE}(check-sat)"));
    let old_dag = Dag::build(&first, &control).unwrap();
    let (breaking, witnesses) =
        symmetry::symmetry_breaking_with_witnesses(&old_dag, &SymmetryBudget::default());
    assert_eq!(breaking.clauses.len(), 1);
    let (second, second_control) = append_prepared(&mut session, "(assert n1)(check-sat)");
    let dag = Dag::build(&second, &second_control).unwrap();
    let mut encoder =
        checked_producer_with_retention::<RetainedTables>(&second, &second_control, &dag);
    encoder.encode(&second_control).unwrap();
    encoder.bind_certificate_nodes();
    let pairs = breaking.clauses[0].value();
    let mut clause = Vec::new();
    for &(term, constant) in pairs {
        let current = |old| {
            (0..dag.len() as u32)
                .find(|&id| dag.node(id).term == old_dag.node(old).term)
                .unwrap()
        };
        let (term, constant) = (current(term), current(constant));
        let (a, b) = (encoder.node_cell(term), encoder.node_cell(constant));
        clause.push(encoder.equality(a, b, term, constant));
    }
    assert!(!encoder.solver.certificate.symmetry_clause(
        &second,
        &old_dag,
        witnesses[0].as_ref().unwrap(),
        pairs,
        &clause
    ));
    assert!(encoder.solver.certificate.failed());
}

#[test]
fn symmetry_refusal_preserves_certificate_cause_and_disposes_owner() {
    for fault in [
        CertificateFault::SymmetryGenerator,
        CertificateFault::SymmetryClause,
        CertificateFault::SymmetryOccurrence,
    ] {
        let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = first_owner(&first, &control, &dag);
        let (second, second_control) =
            append_prepared(&mut session, "(push 1)(assert true)(check-sat)");
        let mut retired = current(owner, &second, &second_control);
        let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        retired.owner_mut().disposal_probe =
            Some(crate::engine::retained::DisposalProbe(drops.clone()));
        retired.owner_mut().solver.certificate.fault = fault;
        let result = search_append(
            retired,
            &second,
            &second_control,
            &mut EngineStats::default(),
        );
        assert!(matches!(
            result,
            Err(retained_continuation::RepeatFailure::Execution(
                sat::transport::RetainedTransportError::Certificate(_)
            ))
        ));
        retained_continuation::OBSERVATION
            .with(|state| assert_eq!(state.borrow().phase, "symmetry"));
        assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
    }
}

#[test]
fn stop_before_and_after_symmetry_preserves_reason_and_disposes_owner() {
    for stop_poll in [1, 2] {
        let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = first_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(push 1)(assert true)(check-sat)");
        retained_continuation::OBSERVATION.with(|state| state.borrow_mut().phase = "");
        let second_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let phase = if stop_poll == 1 {
                    "symmetry"
                } else {
                    "symmetry accepted"
                };
                let in_pass =
                    retained_continuation::OBSERVATION.with(|state| state.borrow().phase == phase);
                if in_pass {
                    return std::time::Duration::from_secs(2);
                }
                std::time::Duration::ZERO
            },
        );
        let mut retired = current(owner, &second, &second_control);
        let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        retired.owner_mut().disposal_probe =
            Some(crate::engine::retained::DisposalProbe(drops.clone()));
        let mut stats = EngineStats::default();
        let result = search_append(retired, &second, &second_control, &mut stats);
        assert!(matches!(
            result,
            Err(retained_continuation::RepeatFailure::Execution(
                sat::transport::RetainedTransportError::Preparation(
                    crate::engine::retained::RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Stopped(StopReason::TimedOut)
                    )
                )
            ))
        ));
        assert_eq!(stats.symmetry_clauses, u64::from(stop_poll == 2));
        crate::check_control::finish_disposal();
        assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
    }
}

#[test]
fn healthy_zero_restrictions_prepare_the_current_stream_once() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) = append_prepared(&mut session, "(check-sat)");
    let mut retired = current(owner, &second, &second_control);
    retired.owner_mut().solver.certificate.fault = CertificateFault::SymmetryMissing;
    let mut stats = EngineStats::default();
    let mut result = search_repeat(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    result.retired.owner_mut().solver.certificate.fault = CertificateFault::SymmetryGenerator;
    let result = search_repeat(
        result.retired,
        &second,
        &second_control,
        &mut EngineStats::default(),
    )
    .unwrap();
    assert_eq!(orbit_count(result.retired.owner()), 0);
    assert!(matches!(result.answer, UnsealedAnswer::Sat(_)));
}

#[test]
fn appended_source_equalities_still_run_after_symmetry_preparation() {
    let (mut session, first, control) = prepared_script(concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-const a U)(declare-const b U)(declare-const x U)(declare-const y U)(check-sat)",
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) = append_prepared(
        &mut session,
        "(assert (or (and (= a x) (= x b)) (and (= a y) (= y b))))(check-sat)",
    );
    let retired = current(owner, &second, &second_control);
    let result = search_append(
        retired,
        &second,
        &second_control,
        &mut EngineStats::default(),
    )
    .unwrap();
    assert_eq!(
        result
            .retired
            .owner()
            .solver
            .certificate
            .counts
            .implied_equalities,
        1
    );
    assert!(matches!(result.answer, UnsealedAnswer::Sat(_)));
}

#[test]
fn contradictory_assumption_only_query_keeps_producer_identity() {
    let (mut session, first, control) = prepared_script(concat!(
        "(set-logic QF_UF)(declare-sort U 0)",
        "(declare-const a U)(declare-const b U)(declare-const x U)",
        "(define-fun range () Bool (or (= x a) (= x b)))",
        "(define-fun apart () Bool (distinct a b))",
        "(define-fun n1 () Bool (= x a))(check-sat)",
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) = append_prepared(
        &mut session,
        "(check-sat-assuming (range apart n1 (not n1)))",
    );
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    assert!(matches!(result.answer, EngineAnswer::Unsat(_)));
}

#[test]
fn current_symmetry_reuses_hub_atoms_without_encoder_caches() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT_THREE}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let owner = RetainedEngine::from_solver(owner.solver, owner.true_lit);
    let (second, second_control) = append_prepared(&mut session, "(check-sat)");
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result =
        retained_continuation::complete_repeat(retired, &second, &second_control, &mut stats)
            .unwrap();
    assert_eq!(stats.symmetry_clauses, 1);
    assert_eq!(orbit_count(result.retired.owner()), 1);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("current query is satisfiable");
    };
    retained_driver_model(&second, candidate);
}

#[test]
fn symmetry_producer_restoration_refusal_preserves_cause_and_disposes_owner() {
    let (mut session, first, control) = prepared_script(&format!("{ORBIT}(check-sat)"));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let owner = RetainedEngine::from_solver(owner.solver, owner.true_lit);
    let (second, second_control) = append_prepared(&mut session, "(check-sat)");
    let mut retired = current(owner, &second, &second_control);
    let false_truth = retired
        .owner()
        .solver
        .theory()
        .producers_by_variable()
        .into_values()
        .next()
        .unwrap()
        .1;
    let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    retired.owner_mut().true_lit = false_truth;
    retired.owner_mut().disposal_probe =
        Some(crate::engine::retained::DisposalProbe(drops.clone()));
    let mut stats = EngineStats::default();
    let result = search_repeat(retired, &second, &second_control, &mut stats);
    assert!(matches!(
        result,
        Err(retained_continuation::RepeatFailure::Execution(
            sat::transport::RetainedTransportError::Certificate(error)
        )) if error == crate::certify::TransientCertificateFailure::rejected(
            crate::certify::CertificateError::InvalidDefinition
        )
    ));
    assert_eq!(stats.symmetry_clauses, 0);
    assert!(stats.symmetry_time.is_zero());
    assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
}

#[test]
fn symmetry_restoration_and_production_preserve_every_stop() {
    fn run(stop_poll: usize) -> usize {
        let (mut session, first, control) = prepared_script(&format!("{ORBIT_THREE}(check-sat)"));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = first_owner(&first, &control, &dag);
        let owner = RetainedEngine::from_solver(owner.solver, owner.true_lit);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        retained_continuation::OBSERVATION.with(|state| state.borrow_mut().phase = "");
        let polls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let counted = polls.clone();
        let second_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let in_pass = retained_continuation::OBSERVATION
                    .with(|state| state.borrow().phase == "symmetry");
                if in_pass {
                    let ordinal = counted.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
                    if ordinal >= stop_poll {
                        return std::time::Duration::from_secs(2);
                    }
                }
                std::time::Duration::ZERO
            },
        );
        let mut retired = current(owner, &second, &second_control);
        let drops = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        retired.owner_mut().disposal_probe =
            Some(crate::engine::retained::DisposalProbe(drops.clone()));
        let result = search_repeat(
            retired,
            &second,
            &second_control,
            &mut EngineStats::default(),
        );
        if stop_poll == usize::MAX {
            assert!(result.is_ok());
        } else {
            assert!(
                matches!(
                    result,
                    Err(retained_continuation::RepeatFailure::Execution(
                        sat::transport::RetainedTransportError::Preparation(
                            crate::engine::retained::RetainedPreparationError::Aborted(
                                crate::engine::retained::RetainedAbort::Stopped(
                                    StopReason::TimedOut
                                )
                            )
                        )
                    ))
                ),
                "stop poll {stop_poll}"
            );
            crate::check_control::finish_disposal();
            assert_eq!(drops.load(std::sync::atomic::Ordering::SeqCst), 1);
        }
        polls.load(std::sync::atomic::Ordering::SeqCst)
    }
    let polls = run(usize::MAX);
    eprintln!("symmetry stop polls={polls}");
    assert!(polls > 6);
    for stop_poll in 1..=polls {
        run(stop_poll);
    }
}

#[test]
fn cold_current_producer_restoration_preserves_every_stop() {
    fn run(boolean: bool, stop_poll: usize) -> usize {
        let (_session, snapshot, control) = prepared_script(concat!(
            "(set-logic QF_UF)(declare-sort U 0)",
            "(declare-const a U)(declare-const b U)(declare-const p Bool)",
            "(assert (or p (= a b)))(check-sat)",
        ));
        let dag = Dag::build(&snapshot, &control).unwrap();
        let polls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let counted = polls.clone();
        let binder_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let ordinal = counted.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1;
                if ordinal >= stop_poll {
                    std::time::Duration::from_secs(2)
                } else {
                    std::time::Duration::ZERO
                }
            },
        );
        let mut encoder =
            checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
        let root = snapshot.assertions()[0].term;
        let arguments = &snapshot.term(root).unwrap().arguments;
        let projection = AtomProjection::new(&snapshot);
        let (atom, kind) = if boolean {
            projection.boolean_atom(snapshot.ir_id(arguments[0]).unwrap())
        } else {
            let equality = snapshot.term(arguments[1]).unwrap();
            projection.equality_atom(
                snapshot.ir_id(equality.arguments[0]).unwrap(),
                snapshot.ir_id(equality.arguments[1]).unwrap(),
            )
        };
        let variable = Var(16);
        assert_eq!(
            encoder
                .solver
                .theory_mut()
                .claim_atom(atom, kind, variable.pos(), PluginId::EUF),
            Ok(variable.pos())
        );
        assert!(encoder
            .solver
            .certificate
            .current_map
            .as_ref()
            .unwrap()
            .accepted_variable(
                variable,
                encoder.solver.certificate.replay_stream.as_ref().unwrap()
            )
            .is_err());
        let original = encoder.engine.0;
        let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
        owner.solver.certificate.control = Some(&binder_control);
        let result = retained_continuation::bind_scope_change_atoms_for_test(
            &mut owner,
            &snapshot,
            &binder_control,
        );
        if stop_poll == usize::MAX {
            assert!(result.is_ok(), "cold producer {boolean}: {result:?}");
        } else {
            assert!(
                matches!(
                    result,
                    Err(retained_continuation::RepeatFailure::Execution(
                        sat::transport::RetainedTransportError::Preparation(
                            crate::engine::retained::RetainedPreparationError::Aborted(
                                crate::engine::retained::RetainedAbort::Stopped(
                                    StopReason::TimedOut
                                )
                            )
                        )
                    ))
                ),
                "cold producer {boolean}, stop poll {stop_poll}: {result:?}"
            );
        }
        polls.load(std::sync::atomic::Ordering::SeqCst)
    }
    for boolean in [false, true] {
        let polls = run(boolean, usize::MAX);
        assert!(polls > 2);
        eprintln!("cold producer boolean={boolean} stop polls={polls}");
        for stop_poll in 1..=polls {
            run(boolean, stop_poll);
        }
    }
}

fn symmetric_family(family: usize, size: usize) -> String {
    let mut text = String::from("(set-logic QF_UF)(declare-sort U 0)(declare-const p Bool)");
    for index in 0..size {
        text.push_str(&format!(
            "(declare-const c{index} U)(declare-const x{index} U)"
        ));
    }
    text.push_str("(declare-fun f (U) U)(declare-fun r (U U) Bool)(declare-fun mul (U U) U)");
    text.push_str(&format!("(define-fun pin () Bool (= x0 c{}))", size - 1));
    let constants: Vec<_> = (0..size).map(|i| format!("c{i}")).collect();
    text.push_str(&format!("(assert (distinct {}))", constants.join(" ")));
    for index in 0..size {
        let terms: Vec<_> = constants
            .iter()
            .map(|c| format!("(= x{index} {c})"))
            .collect();
        text.push_str(&format!("(assert (or {}))", terms.join(" ")));
    }
    text.push_str("(assert (or pin (= c0 c0)))(assert (or p (not p)))");
    match family {
        0 => {
            for c in &constants {
                text.push_str(&format!("(assert (= (f {c}) {c}))"));
            }
        }
        1 => {
            text.push_str(&format!(
                "(assert (distinct {}))",
                (0..size)
                    .map(|i| format!("x{i}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
        2 => {
            for a in &constants {
                for b in &constants {
                    text.push_str(&format!("(assert (= (r {a} {b}) (not (= {a} {b}))))"));
                }
            }
        }
        3 => {
            for a in &constants {
                for b in &constants {
                    let ranges: Vec<_> = constants
                        .iter()
                        .map(|c| format!("(= (mul {a} {b}) {c})"))
                        .collect();
                    text.push_str(&format!("(assert (or {}))", ranges.join(" ")));
                }
                let row: Vec<_> = constants.iter().map(|b| format!("(mul {a} {b})")).collect();
                let column: Vec<_> = constants.iter().map(|b| format!("(mul {b} {a})")).collect();
                text.push_str(&format!(
                    "(assert (distinct {}))(assert (distinct {}))",
                    row.join(" "),
                    column.join(" ")
                ));
            }
        }
        _ => unreachable!(),
    }
    text.push_str("(check-sat)");
    text
}

fn compare_current_answer(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    answer: EngineAnswer<crate::certify::TransientCertificateFailure>,
) {
    let fresh = solve(snapshot, control, &mut EngineStats::default());
    match (answer, fresh) {
        (EngineAnswer::Sat(candidate), EngineAnswer::Sat(fresh)) => {
            retained_driver_model(snapshot, candidate);
            retained_driver_model(snapshot, fresh);
        }
        (EngineAnswer::Unsat(artifacts), EngineAnswer::Unsat(fresh)) => {
            artifacts.validate_for(snapshot).unwrap();
            fresh.validate_for(snapshot).unwrap();
        }
        _ => panic!("retained answer differs from fresh"),
    }
}

fn symmetry_sequence_steps(
    retired: retained_continuation::RetiredEngine<'_, NoLrat>,
    session: &mut Session,
    commands: &[(String, bool)],
    counts: &mut [usize; 4],
    previous_orbit: bool,
) {
    if commands.is_empty() {
        return;
    }
    let (snapshot, control) = append_prepared(session, &commands[0].0);
    let mut stats = EngineStats::default();
    let result = if commands[0].1 {
        retained_continuation::complete_scope_change(retired, &snapshot, &control, &mut stats)
            .unwrap_or_else(|_| panic!("scope change refused: {}", commands[0].0))
    } else {
        let retired = current(retired.into_owner(), &snapshot, &control);
        complete_append(retired, &snapshot, &control, &mut stats)
            .unwrap_or_else(|error| panic!("current query refused: {}: {error:?}", commands[0].0))
    };
    counts[0] += 1;
    let accepted = orbit_count(result.retired.owner()) > 0;
    counts[1] += usize::from(accepted);
    counts[2] += usize::from(previous_orbit && !accepted);
    counts[3] += usize::from(snapshot.assumptions().iter().any(|a| a.negated));
    compare_current_answer(&snapshot, &control, result.answer);
    symmetry_sequence_steps(result.retired, session, &commands[1..], counts, accepted);
}

#[test]
fn randomized_symmetric_queries_match_fresh_after_scope_and_assumption_changes() {
    std::thread::Builder::new().stack_size(8 * 1024 * 1024).spawn(|| {
        let mut total = [0; 4];
        for family in 0..4 {
            for seed in 1..=32u64 {
                let mut state = seed * 0x9e3779b9 + family as u64;
                let mut next = || {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state
                };
                let size = 2 + (next() % 2) as usize;
                let script = symmetric_family(family, size);
                let (mut session, first, control) = prepared_script(&script);
                let dag = Dag::build(&first, &control).unwrap();
                let owner = first_owner(&first, &control, &dag);
                let first_orbit = orbit_count(&owner) > 0;
                let retired = current(owner, &first, &control);
                let initial = complete_append(retired, &first, &control, &mut EngineStats::default()).unwrap();
                compare_current_answer(&first, &control, initial.answer);
                total[0] += 1;
                total[1] += usize::from(first_orbit);
                let positive = next() & 1 == 0;
                let assumed = if positive { "pin" } else { "(not pin)" };
                let other = if positive { "(not pin)" } else { "pin" };
                let break_with_assertion = next() & 1 == 0;
                let marker = if break_with_assertion { format!("(assert {assumed})") } else { "(assert true)".to_owned() };
                let asymmetric_at = 1 + (next() % 2) as usize;
                let mut commands = vec![("(push 1)(assert true)(check-sat)".to_owned(), false)];
                for index in 1..=2 {
                    commands.push((if index == asymmetric_at { format!("{marker}(check-sat-assuming ({assumed}))") } else { "(assert (or p (not p)))(check-sat)".to_owned() }, false));
                }
                commands.push((format!("(push 1)(assert true)(check-sat-assuming ({other}))"), false));
                commands.push(("(pop 1)(check-sat)".to_owned(), true));
                commands.push(("(pop 1)(check-sat)".to_owned(), true));
                commands.push(("(check-sat)".to_owned(), false));
                symmetry_sequence_steps(initial.retired, &mut session, &commands, &mut total, first_orbit);
            }
        }
        assert_eq!(total[0], 128 * 8);
        assert!(total[1] > 0);
        assert!(total[2] > 0);
        assert!(total[3] > 0);
        println!("sequences=128 checks={} accepted_orbits={} after_broken_orbit={} negative_assumptions={}", total[0], total[1], total[2], total[3]);
    }).unwrap().join().unwrap();
}

#[test]
fn searched_orbit_descendants_expire_before_asymmetric_append() {
    let script = include_str!("../../../tests/fixtures/symmetry/SEQ035_size6.smt2");
    let split = script.find("(assert ").unwrap();
    let (mut session, first, control) =
        prepared_script(&format!("{}(check-sat)", &script[..split]));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    let (second, second_control) =
        append_prepared(&mut session, &format!("(push 1){}", &script[split..]));
    let retired = current(owner, &second, &second_control);
    let conflicts_before = retired.owner().solver.stats().conflicts;
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats);
    let result = result.unwrap();
    assert!(stats.symmetry_clauses > 0);
    assert!(
        result.retired.owner().solver.stats().conflicts > conflicts_before,
        "search must derive a clause"
    );
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("symmetric query must be SAT")
    };
    retained_driver_model(&second, candidate);
    let mut retired = result.retired;
    let (_, consumers, _) = retired
        .owner_mut()
        .solver
        .current_occurrence_records(&second, &second_control)
        .unwrap();
    let expired: Vec<_> = consumers
        .iter()
        .filter_map(|(_, emission, administrative)| {
            if *administrative {
                return None;
            }
            let metadata = retired
                .owner()
                .solver
                .artifact_metadata(emission.artifact())
                .unwrap();
            metadata.single_query_key().map(|_| emission.artifact())
        })
        .collect();
    assert!(!expired.is_empty());
    let graph = &retired.owner().solver.certificate.structural_capture;
    assert!(graph.introductions().iter().any(|recipe| matches!(
        recipe,
        structural_capture::IntroductionRecipe::TrustedLearned { .. }
    )));
    assert!(graph
        .links()
        .iter()
        .any(|link| expired.contains(&link.artifact)
            && matches!(
                graph.introductions()[link.record],
                structural_capture::IntroductionRecipe::TrustedLearned { .. }
            )));
    let orbit_artifacts: Vec<_> = graph
        .clauses()
        .iter()
        .filter(|clause| {
            matches!(
                graph.introductions()[clause.record],
                structural_capture::IntroductionRecipe::Orbit(_)
            )
        })
        .map(|clause| clause.artifact)
        .collect();
    assert!(!orbit_artifacts.is_empty());
    assert!(consumers.iter().any(|(_, emission, _)| {
        expired.contains(&emission.artifact())
            && graph.links().iter().any(|link| {
                link.artifact == emission.artifact()
                    && matches!(
                        graph.introductions()[link.record],
                        structural_capture::IntroductionRecipe::TrustedLearned { .. }
                    )
            })
            && emission
                .ancestry_ids()
                .any(|ancestor| orbit_artifacts.contains(&ancestor))
    }));
    println!(
        "searched orbit clauses={} learned={} expiring_consumers={}",
        stats.symmetry_clauses,
        retired.owner().solver.stats().learned_clauses,
        expired.len()
    );
    let orbit = graph
        .introductions()
        .iter()
        .find_map(|recipe| match recipe {
            structural_capture::IntroductionRecipe::Orbit(orbit) => Some(orbit),
            _ => None,
        })
        .unwrap();
    fn original_name(
        snapshot: &QuerySnapshot,
        captured: structural_capture::CapturedTerm,
    ) -> String {
        let structural_capture::CapturedTerm::Original(id) = captured else {
            panic!("orbit must name an original term")
        };
        let term = snapshot.term(snapshot.ir_term(id).unwrap()).unwrap();
        let Operator::Apply(decl) = term.operator else {
            panic!("orbit term must be a declaration")
        };
        assert!(term.arguments.is_empty());
        snapshot.declaration(decl).unwrap().name.to_string()
    }
    let candidate = original_name(&second, orbit.candidate);
    let member = original_name(&second, *orbit.members.last().unwrap());
    let (third, third_control) = append_prepared(
        &mut session,
        &format!("(assert (= {candidate} {member}))(check-sat)"),
    );
    let retired = current(retired.into_owner(), &third, &third_control);
    assert_eq!(orbit_count(retired.owner()), 0);
    for artifact in expired {
        assert!(retired.owner().solver.artifact_metadata(artifact).is_err());
    }
    let result =
        complete_append(retired, &third, &third_control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("asymmetric query must be SAT")
    };
    let model = retained_driver_model(&third, candidate);
    assert_eq!(
        model.value(third.assertions().last().unwrap().term),
        Some(model.boolean(true))
    );
    let EngineAnswer::Sat(fresh) = solve(&third, &third_control, &mut EngineStats::default())
    else {
        panic!("fresh asymmetric query must be SAT")
    };
    retained_driver_model(&third, fresh);
}

#[test]
fn negative_assumption_retires_the_previous_orbit() {
    let (mut session, first, control) = prepared_script(&format!(
        "{}(define-fun first () Bool (= x a))(check-sat)",
        ORBIT.trim_end_matches("(check-sat)")
    ));
    let dag = Dag::build(&first, &control).unwrap();
    let owner = first_owner(&first, &control, &dag);
    assert_eq!(orbit_count(&owner), 1);
    let (second, second_control) =
        append_prepared(&mut session, "(check-sat-assuming ((not first)))");
    let retired = current(owner, &second, &second_control);
    let mut stats = EngineStats::default();
    let result = complete_append(retired, &second, &second_control, &mut stats).unwrap();
    assert_eq!(stats.symmetry_clauses, 0);
    let EngineAnswer::Sat(candidate) = result.answer else {
        panic!("negative assumption must be SAT")
    };
    let model = retained_driver_model(&second, candidate);
    assert_eq!(
        model.value(second.assumptions()[0].term),
        Some(model.boolean(true))
    );
    assert!(second.assumptions()[0].negated);
    assert_eq!(
        model.value(second.assumptions()[0].atom),
        Some(model.boolean(false))
    );
}
