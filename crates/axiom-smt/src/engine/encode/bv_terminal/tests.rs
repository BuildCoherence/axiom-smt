use super::*;
use crate::certify::bitblast::{check_bit_blast, BitRoot, BitWire, WireLit};
use crate::query::CheckLimits;

fn literal(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

fn input(roots: Vec<BitRoot>) -> BitBlast<u32> {
    BitBlast {
        wires: vec![BitWire::Input],
        identities: vec![91],
        var_of: vec![0],
        clauses: roots
            .iter()
            .filter_map(|root| match root {
                BitRoot::True => None,
                BitRoot::False => Some(vec![]),
                BitRoot::Wire(wire) => Some(vec![literal(wire.wire, !wire.negated)]),
            })
            .collect(),
        roots,
        num_vars: 1,
    }
}

fn wire(negated: bool) -> BitRoot {
    BitRoot::Wire(WireLit { wire: 0, negated })
}

/// Four inconsistent binary clauses, represented by four negated AND roots.
fn learning_problem() -> BitBlast<u32> {
    let mut payload = BitBlast {
        wires: vec![BitWire::Input, BitWire::Input],
        identities: vec![10, 11],
        var_of: vec![0, 1],
        roots: vec![],
        clauses: vec![].into(),
        num_vars: 6,
    };
    for (left, right) in [(false, false), (false, true), (true, false), (true, true)] {
        let output = payload.wires.len() as u32;
        let a = WireLit {
            wire: 0,
            negated: left,
        };
        let b = WireLit {
            wire: 1,
            negated: right,
        };
        payload.wires.push(BitWire::And(a, b));
        payload.identities.push(10 + output);
        payload.var_of.push(output);
        let a = literal(0, !left);
        let b = literal(1, !right);
        payload.clauses.extend([
            vec![literal(output, false), a],
            vec![literal(output, false), b],
            vec![
                literal(output, true),
                SatLiteral {
                    positive: !a.positive,
                    ..a
                },
                SatLiteral {
                    positive: !b.positive,
                    ..b
                },
            ],
            vec![literal(output, false)],
        ]);
        payload.roots.push(BitRoot::Wire(WireLit {
            wire: output,
            negated: true,
        }));
    }
    payload
}

fn run(payload: &BitBlast<u32>, fault: Fault) -> TerminalResult {
    let accepted = check_bit_blast(payload).unwrap();
    solve_with_fault(
        &accepted,
        payload,
        &[],
        &CheckControl::new(&CheckLimits::default()),
        fault,
        |_| {},
    )
}

#[test]
fn exact_accepted_cnf_returns_checked_unsat_and_sat_model() {
    let unsat = input(vec![wire(false), wire(true)]);
    assert_eq!(run(&unsat, Fault::None).outcome, Outcome::CheckedUnsat);
    let sat = input(vec![wire(false)]);
    assert_eq!(
        run(&sat, Fault::None).outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn model_proposal_has_values_but_no_refutation_for_any_elimination_policy() {
    let control = CheckControl::new(&CheckLimits::default());
    let sat = input(vec![wire(false)]);
    let unsat = learning_problem();
    for elimination in [Elimination::Skip, Elimination::Run, Elimination::Bounded] {
        assert_eq!(
            propose(
                &check_bit_blast(&sat).unwrap(),
                &sat,
                &[],
                elimination,
                &control
            )
            .unwrap(),
            Some(vec![LBool::True])
        );
        assert_eq!(
            propose(
                &check_bit_blast(&unsat).unwrap(),
                &unsat,
                &[Var(0), Var(1)],
                elimination,
                &control
            )
            .unwrap(),
            None
        );
    }
    assert_eq!(run(&unsat, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn model_proposal_reconstructs_without_a_prefix_proof_and_checks_original_clauses() {
    let payload = input(vec![wire(false)]);
    let control = CheckControl::new(&CheckLimits::default());
    for fault in [
        BveFault::None,
        BveFault::MissingHint,
        BveFault::SkipReconstruction,
    ] {
        let result = solve_bve_using(
            &payload,
            &[],
            ELIMINATED_SEARCH_POLLS,
            &control,
            model::Search::Model,
            fault,
            |_| {},
        );
        assert!(result.accepted_unsat.is_none());
        match fault {
            BveFault::None | BveFault::MissingHint => {
                assert_eq!(result.outcome, Outcome::Sat(vec![LBool::True]));
                assert_eq!(result.bve_variables, 1);
                assert!(!result.bve_prefix_checked);
                assert!(!result.bve_fallback);
            }
            BveFault::SkipReconstruction => {
                assert_eq!(result.outcome, Outcome::Unknown(Reason::Incomplete));
            }
            _ => unreachable!(),
        }
    }
    let payload = learning_problem();
    let result = solve_bve_using(
        &payload,
        &[Var(0), Var(1)],
        ELIMINATED_SEARCH_POLLS,
        &control,
        model::Search::Model,
        BveFault::MissingHint,
        |_| {},
    );
    assert!(!result.bve_fallback);
    assert!(!result.bve_prefix_checked);
    assert_eq!(result.outcome, Outcome::Unknown(Reason::Incomplete));
    assert!(result.accepted_unsat.is_none());
}

#[test]
fn model_proposal_preserves_alternating_original_and_reduced_slices() {
    let payload = random_three_cnf(200, 1_000, 0x9e37_79b9_7f4a_7c15);
    let control = CheckControl::new(&CheckLimits::default());
    for (polls, fault, fallback) in [
        (ELIMINATED_SEARCH_POLLS, BveFault::SearchPolls(0), true),
        (0, BveFault::OriginalPolls(0), false),
    ] {
        let result = solve_bve_using(
            &payload,
            &[],
            polls,
            &control,
            model::Search::Model,
            fault,
            |_| {},
        );
        assert!(result.search_started);
        assert!(!result.capped);
        assert_eq!(result.bve_fallback, fallback);
        assert_eq!(result.outcome, Outcome::Unknown(Reason::Incomplete));
        assert!(result.accepted_unsat.is_none());
    }
}

#[test]
fn model_proposal_refuses_a_foreign_payload_and_preserves_bound_stops() {
    let sat = input(vec![wire(false)]);
    let other = input(vec![wire(true)]);
    let control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        propose(
            &check_bit_blast(&other).unwrap(),
            &sat,
            &[],
            Elimination::Run,
            &control
        ),
        Err(Reason::Certificate(_))
    ));
    control.exhaust(ResourceKind::Steps).unwrap_err();
    assert_eq!(
        propose(
            &check_bit_blast(&sat).unwrap(),
            &sat,
            &[],
            Elimination::Run,
            &control
        ),
        Err(Reason::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    );
}

#[test]
fn model_search_rejects_invalid_variables_and_frozen_exclusions_before_search() {
    let control = CheckControl::new(&CheckLimits::default());
    let invalid_clause = vec![vec![literal(1, true)]];
    let unit_clause = vec![vec![literal(0, true)]];
    for (clauses, frozen, excluded, certificate) in [
        (&invalid_clause, vec![], vec![], true),
        (&unit_clause, vec![Var(1)], vec![], true),
        (&unit_clause, vec![Var(0)], vec![Var(0)], false),
    ] {
        let result = model::Search::Model.solve(
            Cnf {
                num_vars: 1,
                clauses: crate::certify::bitblast::ClauseView::Rows(clauses),
                excluded: &excluded,
            },
            &frozen,
            &control,
            None,
            |_| {},
        );
        assert!(!result.search_started);
        assert!(result.accepted_unsat.is_none());
        if certificate {
            assert!(matches!(
                result.outcome,
                Outcome::Unknown(Reason::Certificate(_))
            ));
        } else {
            assert_eq!(result.outcome, Outcome::Unknown(Reason::Incomplete));
        }
    }
}

#[test]
fn boolean_capture_keeps_no_generic_ir_through_a_validated_unsat() {
    let control = CheckControl::new(&CheckLimits::default());
    let unsat = input(vec![wire(false), wire(true)]);
    let capture = boolean_input(&unsat, &control).unwrap();
    assert!(capture.snapshot.ir_arena().is_none());
    assert!(capture.snapshot.ir_assertions().is_none());
    let terminal = run(&unsat, Fault::None);
    assert_eq!(terminal.outcome, Outcome::CheckedUnsat);
    let receipt = terminal.accepted_unsat.as_ref().unwrap();
    assert!(receipt.snapshot.ir_arena().is_none());
    assert!(receipt.validates());
    let sat = input(vec![wire(false)]);
    assert_eq!(
        run(&sat, Fault::None).outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn bve_fresh_terminal_checks_prefix_and_restores_the_original_model() {
    let payload = input(vec![wire(false)]);
    let accepted = check_bit_blast(&payload).unwrap();
    let result = solve(
        &accepted,
        &payload,
        &[],
        Elimination::Run,
        &CheckControl::new(&CheckLimits::default()),
        |_| {},
    );
    assert_eq!(result.outcome, run(&payload, Fault::None).outcome);
    assert_eq!(result.bve_variables, 1);
    assert_eq!(result.decisions, 0);
    assert!(result.bve_prefix_checked);
    assert!(!result.bve_fallback);
}

#[test]
fn checked_reduced_preparation_selects_focused_search_after_exclusion() {
    let clauses = vec![vec![literal(0, true), literal(1, true)]].into();
    let control = CheckControl::new(&CheckLimits::default());
    for reduced in [false, true] {
        let payload = Cnf {
            num_vars: 3,
            clauses: crate::certify::bitblast::ClauseView::Flat(&clauses),
            excluded: if reduced { &[Var(2)] } else { &[] },
        };
        let input = capture_cnf(payload, &control).unwrap();
        let mut solver = prepare_cnf_solver(&input, payload, &[], &control, Fault::None).unwrap();
        assert_eq!(solver.solve(&[], &mut || false), SolveResult::Sat);
        assert_eq!(solver.model_value(Var(0).pos()), LBool::from_bool(reduced));
        assert_eq!(solver.model_value(Var(1).pos()), LBool::from_bool(!reduced));
        if reduced {
            assert_eq!(solver.model_value(Var(2).pos()), LBool::Undef);
        }
    }
}

#[test]
fn bve_checked_unsat_matches_the_no_pass_terminal_artifact() {
    let payload = learning_problem();
    let frozen = [Var(0), Var(1)];
    let result = solve(
        &check_bit_blast(&payload).unwrap(),
        &payload,
        &frozen,
        Elimination::Run,
        &CheckControl::new(&CheckLimits::default()),
        |_| {},
    );
    assert_eq!(result.outcome, run(&payload, Fault::None).outcome);
    assert_eq!(result.outcome, Outcome::CheckedUnsat);
    assert_eq!(result.bve_variables, 4);
    assert!(result.bve_prefix_checked);
    assert!(!result.bve_fallback);
}

fn clause_payload(variables: u32, clauses: &[Vec<SatLiteral>]) -> BitBlast<u32> {
    let mut payload = BitBlast {
        wires: vec![BitWire::Input; variables as usize],
        identities: (0..variables).collect(),
        var_of: (0..variables).collect(),
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: variables,
    };
    for clause in clauses {
        let mut negated = clause.iter().map(|literal| WireLit {
            wire: literal.variable,
            negated: literal.positive,
        });
        let mut root = negated.next().unwrap();
        for next in negated {
            let output = payload.wires.len() as u32;
            payload.wires.push(BitWire::And(root, next));
            payload.identities.push(output);
            payload.var_of.push(output);
            let left = literal(root.wire, !root.negated);
            let right = literal(next.wire, !next.negated);
            payload.clauses.extend([
                vec![literal(output, false), left],
                vec![literal(output, false), right],
                vec![
                    literal(output, true),
                    SatLiteral {
                        positive: !left.positive,
                        ..left
                    },
                    SatLiteral {
                        positive: !right.positive,
                        ..right
                    },
                ],
            ]);
            root = WireLit {
                wire: output,
                negated: false,
            };
        }
        payload.roots.push(BitRoot::Wire(WireLit {
            negated: !root.negated,
            ..root
        }));
        payload.clauses.push(vec![literal(root.wire, root.negated)]);
    }
    payload.num_vars = payload.wires.len() as u32;
    payload
}

#[test]
fn high_occurrence_elimination_publishes_checked_sat_and_unsat() {
    for unsat in [false, true] {
        for elimination in [Elimination::Run, Elimination::Bounded] {
            let mut clauses: Vec<_> = (1..=101)
                .map(|variable| vec![literal(0, true), literal(variable, true)])
                .collect();
            clauses.push(vec![literal(0, false), literal(102, true)]);
            if unsat {
                clauses.extend((1..=102).map(|variable| vec![literal(variable, false)]));
            }
            let payload = clause_payload(103, &clauses);
            let accepted = check_bit_blast(&payload).unwrap();
            let frozen: Vec<_> = (1..103).map(Var).collect();
            let control = CheckControl::new(&CheckLimits::default());
            let result =
                solve_certified(&accepted, &payload, &frozen, elimination, &control, |_| {});
            let plan = &result.remains.as_ref().unwrap().0;
            let pivot = plan.steps.iter().find(|step| step.pivot == Var(0)).unwrap();
            assert_eq!(pivot.removed.len(), 102);
            assert_eq!(
                pivot
                    .removed
                    .iter()
                    .filter(|&&id| plan.clauses[id].contains(&Var(0).pos()))
                    .count(),
                101
            );
            match result.outcome {
                CertifiedOutcome::Sat(model) => {
                    assert!(!unsat);
                    assert!(payload.clauses.iter().all(|clause| clause
                        .iter()
                        .any(|literal| model[literal.variable as usize]
                            == LBool::from_bool(literal.positive))));
                    assert!(plan.original_satisfied(&model, &control).unwrap());
                }
                CertifiedOutcome::Unsat(receipt) => {
                    assert!(unsat);
                    assert!(receipt.validates());
                }
                CertifiedOutcome::Unknown(_) => panic!("the finite clause problem must be decided"),
            }
        }
    }
}

fn tautological_pair_payload(count: u32) -> (BitBlast<u32>, Vec<Var>) {
    let mut clauses = Vec::new();
    for n in 0..count {
        clauses.push(vec![
            literal(0, true),
            literal(1, true),
            literal(2 + n, true),
        ]);
        clauses.push(vec![
            literal(0, false),
            literal(1, false),
            literal(2 + count + n, true),
        ]);
    }
    (
        clause_payload(2 + 2 * count, &clauses),
        (1..2 + 2 * count).map(Var).collect(),
    )
}

#[test]
fn exhausted_optional_elimination_still_publishes_a_checked_sat() {
    for count in [500, 2000] {
        let (payload, frozen) = tautological_pair_payload(count);
        let accepted = check_bit_blast(&payload).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let result = solve_certified(
            &accepted,
            &payload,
            &frozen,
            Elimination::Run,
            &control,
            |_| {},
        );
        let CertifiedOutcome::Sat(model) = result.outcome else {
            panic!("local preprocessing work cannot stop the solve");
        };
        assert!(payload.clauses.iter().all(|clause| {
            clause.iter().any(|literal| {
                model[literal.variable as usize] == LBool::from_bool(literal.positive)
            })
        }));
        assert!(result
            .remains
            .as_ref()
            .unwrap()
            .0
            .steps
            .iter()
            .all(|step| step.pivot != Var(0)));
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn a_caller_stop_during_a_large_elimination_product_never_refutes() {
    let (payload, frozen) = tautological_pair_payload(150);
    let accepted = check_bit_blast(&payload).unwrap();
    let control = CheckControl::new(&CheckLimits::default()).within_work(1_000);
    let result = solve_certified(
        &accepted,
        &payload,
        &frozen,
        Elimination::Run,
        &control,
        |_| {},
    );
    assert!(matches!(
        result.outcome,
        CertifiedOutcome::Unknown(Reason::Stopped(_))
    ));
    assert!(result.remains.is_none());

    let larger_control = CheckControl::new(&CheckLimits::default()).within_work(1_000_000);
    let result = solve_certified(
        &accepted,
        &payload,
        &frozen,
        Elimination::Run,
        &larger_control,
        |_| {},
    );
    assert!(matches!(result.outcome, CertifiedOutcome::Sat(_)));
    assert_eq!(larger_control.poll(), Ok(()));
}

#[test]
fn skipped_elimination_solves_the_exact_original_cnf() {
    let control = CheckControl::new(&CheckLimits::default());
    let sat = input(vec![wire(false)]);
    let result = solve(
        &check_bit_blast(&sat).unwrap(),
        &sat,
        &[],
        Elimination::Skip,
        &control,
        |_| {},
    );
    assert_eq!(result.outcome, Outcome::Sat(vec![LBool::True]));
    assert!(!result.bve_prefix_checked);
    assert_eq!(result.bve_variables, 0);
    let unsat = learning_problem();
    let frozen = [Var(0), Var(1)];
    let accepted = check_bit_blast(&unsat).unwrap();
    let baseline = solve_inner(&accepted, &unsat, &frozen, &control, Fault::None, |_| {});
    let result = solve(
        &accepted,
        &unsat,
        &frozen,
        Elimination::Skip,
        &control,
        |_| {},
    );
    assert_eq!(result.outcome, Outcome::CheckedUnsat);
    assert!(!result.bve_prefix_checked);
    assert!(!result.bve_fallback);
    assert_eq!(result.conflicts, baseline.conflicts);
    assert_eq!(result.decisions, baseline.decisions);
}

#[test]
fn bve_missing_lrat_justification_rebuilds_exact_originals() {
    let payload = learning_problem();
    let control = CheckControl::new(&CheckLimits::default());
    let frozen = [Var(0), Var(1)];
    let baseline = solve_inner(
        &check_bit_blast(&payload).unwrap(),
        &payload,
        &frozen,
        &control,
        Fault::None,
        |_| {},
    );
    let result = solve_bve(&payload, &frozen, &control, BveFault::MissingHint, |_| {});
    assert!(result.bve_fallback);
    assert!(!result.bve_prefix_checked);
    assert_eq!(result.bve_variables, 0);
    assert_eq!(result.outcome, baseline.outcome);
    assert_eq!(result.conflicts, baseline.conflicts);
    assert_eq!(result.decisions, baseline.decisions);
}

#[test]
fn bve_exclusion_refusal_rebuilds_originals_before_search() {
    let payload = learning_problem();
    let frozen = [Var(0), Var(1)];
    let control = CheckControl::new(&CheckLimits::default());
    let baseline = solve_inner(
        &check_bit_blast(&payload).unwrap(),
        &payload,
        &frozen,
        &control,
        Fault::None,
        |_| {},
    );
    let result = solve_bve(
        &payload,
        &frozen,
        &control,
        BveFault::InvalidExclusion,
        |_| {},
    );
    assert!(result.bve_fallback);
    assert!(!result.bve_prefix_checked);
    assert_eq!(result.outcome, baseline.outcome);
    assert_eq!(result.conflicts, baseline.conflicts);
    assert_eq!(result.decisions, baseline.decisions);
}

#[test]
fn bve_model_without_reconstruction_fails_exact_original_evaluation() {
    let payload = input(vec![wire(false)]);
    let result = solve_bve(
        &payload,
        &[],
        &CheckControl::new(&CheckLimits::default()),
        BveFault::SkipReconstruction,
        |_| {},
    );
    assert!(result.bve_prefix_checked);
    assert_eq!(result.bve_variables, 1);
    assert_eq!(result.outcome, Outcome::Unknown(Reason::Incomplete));
    assert_eq!(
        solve_bve(
            &payload,
            &[],
            &CheckControl::new(&CheckLimits::default()),
            BveFault::None,
            |_| {},
        )
        .outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn bve_bound_stop_does_not_restart_with_a_fresh_allowance() {
    let payload = input(vec![wire(false)]);
    let control = CheckControl::new(&CheckLimits::default());
    control.exhaust(ResourceKind::Steps).unwrap_err();
    let result = solve_bve(&payload, &[], &control, BveFault::None, |_| {});
    assert_eq!(
        result.outcome,
        Outcome::Unknown(Reason::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    );
    assert!(!result.bve_fallback);
    assert_eq!(result.decisions, 0);
}

/// A decided elimination check returns its remains for the caller to free after the answer; an
/// undecided, stopped, fallen-back or skipped one frees them before it returns.
#[test]
fn only_decided_elimination_checks_return_their_remains() {
    let sat = input(vec![wire(false)]);
    let unsat = learning_problem();
    let frozen = [Var(0), Var(1)];
    let control = || CheckControl::new(&CheckLimits::default());
    let decided = solve_bve(&sat, &[], &control(), BveFault::None, |_| {});
    assert_eq!(decided.outcome, Outcome::Sat(vec![LBool::True]));
    let (plan, reduced, excluded) = decided.remains.expect("a decided check keeps its remains");
    assert_eq!(plan.steps.len(), 1);
    assert_eq!(excluded.len(), plan.steps.len());
    assert_eq!(reduced.len(), plan.live_clauses().count());
    let refuted = solve_bve(&unsat, &frozen, &control(), BveFault::None, |_| {});
    assert_eq!(refuted.outcome, Outcome::CheckedUnsat);
    assert!(refuted.remains.is_some());
    let unlifted = solve_bve(&sat, &[], &control(), BveFault::SkipReconstruction, |_| {});
    assert_eq!(unlifted.outcome, Outcome::Unknown(Reason::Incomplete));
    assert!(unlifted.remains.is_none());
    let stopped = control();
    stopped.exhaust(ResourceKind::Steps).unwrap_err();
    assert!(solve_bve(&sat, &[], &stopped, BveFault::None, |_| {})
        .remains
        .is_none());
    let fallback = solve_bve(&unsat, &frozen, &control(), BveFault::MissingHint, |_| {});
    assert!(fallback.bve_fallback);
    assert!(fallback.remains.is_none());
    let skipped = solve(
        &check_bit_blast(&unsat).unwrap(),
        &unsat,
        &frozen,
        Elimination::Skip,
        &control(),
        |_| {},
    );
    assert_eq!(skipped.outcome, Outcome::CheckedUnsat);
    assert!(skipped.remains.is_none());
}

/// Each clause captures as one assertion of exactly its literals, whatever the clause before it
/// held.
#[test]
fn captured_clauses_hold_exactly_their_literals() {
    let literal = |variable, positive| SatLiteral { variable, positive };
    let clauses = vec![
        vec![literal(0, false), literal(1, true), literal(2, true)],
        vec![literal(1, true)],
        vec![],
        vec![literal(0, false), literal(0, false)],
        vec![literal(2, true), literal(1, false)],
    ];
    let cnf = Cnf {
        num_vars: 3,
        clauses: crate::certify::bitblast::ClauseView::Rows(&clauses),
        excluded: &[],
    };
    let input = capture_cnf(cnf, &CheckControl::new(&CheckLimits::default())).unwrap();
    let table = input.snapshot.term_table();
    let entry = |term| table.find(term).unwrap();
    let term_of = |literal: &SatLiteral| {
        let variable = literal.variable as usize;
        if literal.positive {
            input.atoms[variable]
        } else {
            input.negative[variable].unwrap()
        }
    };
    let assertions = input.snapshot.assertions();
    assert_eq!(assertions.len(), clauses.len());
    for (assertion, clause) in assertions.iter().zip(&clauses) {
        let id = entry(assertion.term);
        match clause.as_slice() {
            [] => assert_eq!(table.node(id).operator, Operator::BoolConst(false)),
            [only] => assert_eq!(id, entry(term_of(only))),
            _ => {
                assert_eq!(table.node(id).operator, Operator::Or);
                let expected: Vec<u32> = clause.iter().map(|l| entry(term_of(l))).collect();
                assert_eq!(table.args(id), expected.as_slice());
            }
        }
    }
}

#[test]
fn unused_native_variable_binds_without_extra_clause() {
    let payload = input(vec![]);
    let control = CheckControl::new(&CheckLimits::default());
    let derived = boolean_input(&payload, &control).unwrap();
    let solver = prepare_solver(&derived, &payload, &[], &control, Fault::None).unwrap();
    assert_eq!(solver.certificate.inner.sat_terms.len(), 1);
    assert!(matches!(
        solver.certificate.inner.sat_terms[0],
        Some((TermRef::Fresh(_), true))
    ));
    assert_eq!(
        solver
            .certificate
            .inner
            .checker
            .sat_binding_count_for_test(),
        1
    );
    let result = run(&payload, Fault::None);
    let Outcome::Sat(model) = result.outcome else {
        panic!("expected SAT")
    };
    assert_eq!(model.len(), 1);
    assert_ne!(model[0], LBool::Undef);
}

#[test]
fn lemma_terminal_policy_keeps_no_proof_ids_or_sat_clause_history() {
    assert_eq!(
        std::mem::size_of::<<BvSink<'_> as sat::certificate::ProofPolicy>::ProofClauses>(),
        0
    );
    let payload = learning_problem();
    let control = CheckControl::new(&CheckLimits::default());
    let derived = boolean_input(&payload, &control).unwrap();
    let mut solver = prepare_solver(&derived, &payload, &[], &control, Fault::None).unwrap();
    assert!(!solver.certificate.wants_rup());
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unsat);
    assert!(solver.certificate.inner.accepted_clauses.is_empty());
    assert!(solver.certificate.inner.accepted_clause_keys.is_empty());
    assert!(solver.certificate.inner.terminal.is_none());
}

#[test]
fn foreign_bitblast_token_is_unknown_before_search_and_retry_recovers() {
    let payload = input(vec![wire(false)]);
    let accepted = check_bit_blast(&payload).unwrap();
    let different = input(vec![wire(true)]);
    let result = solve(
        &accepted,
        &different,
        &[],
        Elimination::Run,
        &CheckControl::new(&CheckLimits::default()),
        |_| {},
    );
    assert_eq!(result.outcome, Outcome::Unknown(rejected()));
    assert_eq!(result.decisions, 0);
    assert_eq!(
        run(&payload, Fault::None).outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn changed_initial_clause_is_unknown_before_insertion_and_retry_recovers() {
    let payload = input(vec![wire(false)]);
    let result = run(&payload, Fault::EncodingOutOfSet);
    assert!(matches!(
        result.outcome,
        Outcome::Unknown(Reason::Certificate(_))
    ));
    assert_eq!(result.decisions, 0);
    assert_eq!(
        run(&payload, Fault::None).outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn missing_or_extra_derived_assertions_are_rejected_before_native_insertion() {
    let payload = input(vec![wire(false)]);
    for other in [input(vec![]), input(vec![wire(false), BitRoot::False])] {
        let control = CheckControl::new(&CheckLimits::default());
        let derived = boolean_input(&other, &control).unwrap();
        assert!(matches!(
            prepare_solver(&derived, &payload, &[], &control, Fault::None),
            Err(Reason::Certificate(_))
        ));
    }
    assert_eq!(
        run(&payload, Fault::None).outcome,
        Outcome::Sat(vec![LBool::True])
    );
}

#[test]
fn unfinished_clause_receipt_is_unknown_before_search_and_retry_recovers() {
    let payload = input(vec![wire(false), wire(true)]);
    let control = CheckControl::new(&CheckLimits::default());
    let derived = boolean_input(&payload, &control).unwrap();
    assert!(matches!(
        prepare_solver(&derived, &payload, &[], &control, Fault::UnfinishedEncoding),
        Err(Reason::Certificate(_))
    ));
    let result = run(&payload, Fault::UnfinishedEncoding);
    assert_eq!(
        result.outcome,
        Outcome::Unknown(Reason::Certificate(
            TransientCertificateFailure::MISSING_PAYLOAD
        ))
    );
    assert_eq!(result.decisions, 0);
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn missing_final_acceptance_vetoes_real_unsat_and_retry_recovers() {
    let payload = input(vec![BitRoot::False]);
    assert_eq!(
        run(&payload, Fault::SkipFinal).outcome,
        Outcome::Unknown(Reason::Certificate(
            TransientCertificateFailure::MISSING_PAYLOAD
        ))
    );
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn altered_well_bound_learned_handoff_is_unknown_and_retry_recovers() {
    let payload = learning_problem();
    let result = run(&payload, Fault::AlterLearned);
    assert_eq!(
        result.outcome,
        Outcome::Unknown(Reason::Certificate(TransientCertificateFailure::rejected(
            CertificateError::InvalidTrustedLearnedClause
        )))
    );
    assert!(result.conflicts > 0);
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn terminal_rejection_precedes_simultaneous_stop_and_retry_recovers() {
    let payload = learning_problem();
    let result = run(&payload, Fault::RejectAndStop);
    assert_eq!(
        result.outcome,
        Outcome::Unknown(Reason::Certificate(TransientCertificateFailure::rejected(
            CertificateError::InvalidTrustedLearnedClause
        )))
    );
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn stopped_certificate_check_is_reasoned_unknown_and_retry_recovers() {
    let payload = learning_problem();
    let result = run(&payload, Fault::StopDuringCheck);
    assert_eq!(
        result.outcome,
        Outcome::Unknown(Reason::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    );
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn terminal_rejection_never_publishes_unsat_and_retry_recovers() {
    let payload = learning_problem();
    assert_eq!(
        run(&payload, Fault::RejectTerminal).outcome,
        Outcome::Unknown(Reason::Certificate(TransientCertificateFailure::rejected(
            CertificateError::InvalidTrustedLearnedClause
        )))
    );
    assert_eq!(run(&payload, Fault::None).outcome, Outcome::CheckedUnsat);
}

#[test]
fn foreign_ledger_vetoes_sat_and_unsat_and_fresh_check_recovers() {
    let payloads = [input(vec![wire(false)]), learning_problem()];
    let actual: Vec<_> = payloads
        .iter()
        .map(|payload| run(payload, Fault::ForeignLedger).outcome)
        .collect();
    assert_eq!(
        actual,
        vec![
            Outcome::Unknown(Reason::Artifact(
                super::super::super::artifact::ArtifactError::AnswerContextMismatch
            ));
            2
        ]
    );
    for payload in payloads {
        let expected = if payload.roots.len() == 1 {
            Outcome::Sat(vec![LBool::True])
        } else {
            Outcome::CheckedUnsat
        };
        assert_eq!(run(&payload, Fault::None).outcome, expected);
    }
}

fn gate(payload: &mut BitBlast<u32>, a: WireLit, b: WireLit) -> u32 {
    let output = payload.wires.len() as u32;
    payload.wires.push(BitWire::And(a, b));
    payload.identities.push(1_000 + output);
    payload.var_of.push(output);
    payload.num_vars += 1;
    let a = literal(a.wire, !a.negated);
    let b = literal(b.wire, !b.negated);
    let flip = |l: SatLiteral| SatLiteral {
        positive: !l.positive,
        ..l
    };
    payload.clauses.extend([
        vec![literal(output, false), a],
        vec![literal(output, false), b],
        vec![literal(output, true), flip(a), flip(b)],
    ]);
    output
}

/// A seeded random 3-CNF over `inputs` variables: each clause is the negated root of the AND of
/// its literals' complements, so elimination finds the gates and the search needs conflicts.
fn random_three_cnf(inputs: u32, clauses: usize, mut seed: u64) -> BitBlast<u32> {
    let mut payload = BitBlast {
        wires: vec![BitWire::Input; inputs as usize],
        identities: (0..inputs).collect(),
        var_of: (0..inputs).collect(),
        roots: vec![],
        clauses: vec![].into(),
        num_vars: inputs,
    };
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..clauses {
        let mut variables: Vec<u32> = Vec::new();
        while variables.len() < 3 {
            let variable = (next() % u64::from(inputs)) as u32;
            if !variables.contains(&variable) {
                variables.push(variable);
            }
        }
        let complement: Vec<_> = variables
            .iter()
            .map(|&wire| WireLit {
                wire,
                negated: next() % 2 == 0,
            })
            .collect();
        let pair = gate(&mut payload, complement[0], complement[1]);
        let pair = WireLit {
            wire: pair,
            negated: false,
        };
        let all = gate(&mut payload, pair, complement[2]);
        payload.clauses.push(vec![literal(all, false)]);
        payload.roots.push(BitRoot::Wire(WireLit {
            wire: all,
            negated: true,
        }));
    }
    payload
}

fn searched(outcome: Outcome, search_started: bool, capped: bool) -> TerminalResult {
    let mut result = unknown_terminal(Reason::Incomplete, 0);
    result.outcome = outcome;
    result.search_started = search_started;
    result.capped = capped;
    result
}

#[test]
fn only_a_capped_or_unstarted_incomplete_search_falls_back_to_the_original_cnf() {
    let incomplete = || Outcome::Unknown(Reason::Incomplete);
    assert!(searches_the_original(&searched(incomplete(), true, true)));
    assert!(searches_the_original(&searched(incomplete(), false, false)));
    assert!(!searches_the_original(&searched(incomplete(), true, false)));
    let stopped = Outcome::Unknown(Reason::Stopped(StopReason::TimedOut));
    assert!(!searches_the_original(&searched(stopped, true, true)));
    assert!(!searches_the_original(&searched(
        Outcome::CheckedUnsat,
        true,
        true
    )));
}

#[test]
fn a_capped_eliminated_search_answers_as_the_exact_original_cnf_does() {
    let payload = random_three_cnf(200, 1_000, 0x9e37_79b9_7f4a_7c15);
    let control = CheckControl::new(&CheckLimits::default());
    let baseline = solve_inner(
        &check_bit_blast(&payload).unwrap(),
        &payload,
        &[],
        &control,
        Fault::None,
        |_| {},
    );
    assert_eq!(baseline.outcome, Outcome::CheckedUnsat);
    let capped = solve_bve(&payload, &[], &control, BveFault::SearchPolls(0), |_| {});
    assert!(capped.bve_fallback);
    assert!(capped.remains.is_none());
    assert_eq!(capped.outcome, baseline.outcome);
    assert_eq!(capped.conflicts, baseline.conflicts);
    assert_eq!(capped.decisions, baseline.decisions);
}

#[test]
fn a_later_eliminated_slice_answers_when_the_original_slices_are_spent() {
    let payload = random_three_cnf(200, 1_000, 0x9e37_79b9_7f4a_7c15);
    let control = CheckControl::new(&CheckLimits::default());
    let result = solve_bve_within(
        &payload,
        &[],
        0,
        &control,
        BveFault::OriginalPolls(0),
        |_| {},
    );
    assert_eq!(result.outcome, Outcome::CheckedUnsat);
    assert!(!result.bve_fallback);
    assert!(result.bve_prefix_checked);
    assert!(result.remains.is_some());
}

#[test]
fn slices_grow_from_an_empty_one() {
    assert_eq!(next_slice(0), 1);
    assert_eq!(next_slice(1), 2);
    assert_eq!(
        next_slice(ELIMINATED_SEARCH_POLLS),
        2 * ELIMINATED_SEARCH_POLLS
    );
    assert_eq!(next_slice(u64::MAX), u64::MAX);
}

#[test]
fn an_eliminated_search_within_its_cap_keeps_its_own_answer() {
    let payload = random_three_cnf(200, 1_000, 0x9e37_79b9_7f4a_7c15);
    let control = CheckControl::new(&CheckLimits::default());
    let result = solve_bve(&payload, &[], &control, BveFault::None, |_| {});
    assert_eq!(result.outcome, Outcome::CheckedUnsat);
    assert!(result.bve_prefix_checked);
    assert!(result.bve_variables > 0);
    assert!(!result.bve_fallback);
    assert!(!result.capped);
    assert!(result.remains.is_some());
}

#[test]
fn a_bounded_elimination_caps_its_search_below_a_single_query_one() {
    assert_eq!(
        eliminated_search_polls(Elimination::Run),
        ELIMINATED_SEARCH_POLLS
    );
    assert_eq!(
        eliminated_search_polls(Elimination::Bounded),
        CORE_ELIMINATED_SEARCH_POLLS
    );
    assert!(
        eliminated_search_polls(Elimination::Bounded) < eliminated_search_polls(Elimination::Run)
    );
    let payload = random_three_cnf(200, 1_000, 0x9e37_79b9_7f4a_7c15);
    let result = solve(
        &check_bit_blast(&payload).unwrap(),
        &payload,
        &[],
        Elimination::Bounded,
        &CheckControl::new(&CheckLimits::default()),
        |_| {},
    );
    assert_eq!(result.outcome, Outcome::CheckedUnsat);
    assert!(result.bve_prefix_checked);
}

#[test]
fn a_bounded_elimination_skips_a_cnf_above_its_clause_bound_and_only_then() {
    let above = CORE_ELIMINATION_CLAUSES + 1;
    assert_eq!(eliminates(Elimination::Bounded, above), Elimination::Skip);
    assert_eq!(
        eliminates(Elimination::Bounded, CORE_ELIMINATION_CLAUSES),
        Elimination::Bounded
    );
    assert_eq!(eliminates(Elimination::Run, above), Elimination::Run);
    assert_eq!(eliminates(Elimination::Skip, 0), Elimination::Skip);
}

/// With the composer's elimination freeze list, the terminal eliminates a manifest node edge of
/// `x = 5, y = x + 3`, and a model that skips reconstruction answers unknown instead of sat.
#[test]
fn an_eliminated_manifest_edge_without_reconstruction_is_never_sat() {
    use crate::engine::aig::AigBudget;
    use crate::engine::bv_compose::{compile_bv, terminal_frozen};
    use crate::engine::ir::IrArena;
    let mut context = crate::term::Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let sort = arena.intern_bv_sort(&mut context, 4).unwrap();
    let mut word = |name: &str| {
        let declaration = context.declare(name, &[], sort).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap()
    };
    let (x, y) = (word("x"), word("y"));
    let five = arena
        .intern_bv_constant(sort, &[true, false, true, false])
        .unwrap();
    let three = arena
        .intern_bv_constant(sort, &[true, true, false, false])
        .unwrap();
    let sum = arena.intern_bv_add(x, three).unwrap();
    let fixed = arena.intern_bv_equal(x, five).unwrap();
    let defined = arena.intern_bv_equal(y, sum).unwrap();
    let problem = arena.freeze_bv_problem(&[fixed, defined]).unwrap();
    let budget = AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    };
    let control = || CheckControl::new(&CheckLimits::default());
    let compiled = compile_bv(&problem, &budget, &control()).unwrap();
    let edges = terminal_frozen(&compiled, Elimination::Skip, true, &control()).unwrap();
    let frozen = terminal_frozen(&compiled, Elimination::Run, true, &control()).unwrap();
    let decided = solve_bve(
        &compiled.payload,
        &frozen,
        &control(),
        BveFault::None,
        |_| {},
    );
    assert!(matches!(decided.outcome, Outcome::Sat(_)));
    let (plan, _, _) = decided.remains.expect("a decided check keeps its remains");
    assert!(plan.steps.iter().any(|step| edges.contains(&step.pivot)));
    let unlifted = solve_bve(
        &compiled.payload,
        &frozen,
        &control(),
        BveFault::SkipReconstruction,
        |_| {},
    );
    assert_eq!(unlifted.outcome, Outcome::Unknown(Reason::Incomplete));
}
