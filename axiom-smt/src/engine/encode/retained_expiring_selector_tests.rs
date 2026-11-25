use super::*;

fn expiring_unsat_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    theory: bool,
) -> (RetainedEngine<RetainedCheckingCertificate<'a>>, Var) {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    if theory {
        encoder.bind_certificate_nodes();
    }
    let transaction = encoder.solver.consuming_retained_transaction_for_test();
    let view = encoder
        .solver
        .checked_selector_view(snapshot, &transaction)
        .unwrap();
    let selectors: Vec<_> = view.selector_variables().collect();
    let mut assumptions = encoder.solver.certificate.activation_prefix();
    assumptions.extend(encoder.assumption_lits());
    assert!(matches!(
        encoder.solver.solve(&assumptions, &mut || false),
        SolveResult::Unsat
    ));
    let falsified: Vec<_> = selectors
        .into_iter()
        .filter(|&var| {
            let (value, level, _, _) = encoder.solver.retired_selector_root_for_test(var);
            value == LBool::True && level == 0
        })
        .collect();
    assert_eq!(falsified.len(), 1);
    let true_lit = encoder.true_lit;
    (
        RetainedEngine::from_solver(encoder.engine.0.solver, true_lit),
        falsified[0],
    )
}

fn check_expiring_unsat_selector(script: &str, theory: bool) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let (owner, selector) = expiring_unsat_owner(&first, &control, &dag, theory);
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let (mut detached, _) = owner
        .detach_for_check(&second, &control)
        .expect("preflight accepts expiring selector");
    let capture = detached.take_structural_capture_for_test().unwrap();
    let mut next = RetainedCheckingCertificate::with_level(&second, UnsatEvidenceLevel::Lemma);
    next.control = Some(&control);
    let attached = detached
        .attach(next, &second, &control)
        .expect("attach accepts");
    let purged = attached.purge(&second, &control).expect("purge accepts");
    let mut solver = purged.into_solver_for_test();
    let state = solver.replay_storage_for_test();
    assert!(state.1.contains(&selector.neg()));
    assert_eq!(state.2[selector.index()], 0);
    assert_eq!(state.3[selector.index()].1, ArtifactId::LOCAL);
    solver.bind_certificate_map(&second).unwrap();
    let mut census = solver
        .checked_occurrences(&second)
        .expect("expiring falsified selector remains replayable");
    let plan = super::super::super::replay_plan::ReplayPlan::build(&capture, &census)
        .expect("expiring administrative unit has a replay plan");
    assert!(plan
        .discoveries
        .contains(&super::super::super::replay_plan::ClauseDiscovery::Administrative));
    for (index, (_, _, administrative)) in census.planning_records().enumerate() {
        assert_eq!(plan.occurrences[index].is_none(), administrative);
    }
    super::replay_approval_tests::accept_census_atoms(&mut census, &capture, &second);
    rebuild_selected_records::<crate::engine::sat::certificate::NoLrat>(
        &second,
        capture.graph(),
        &plan.records,
        UnsatEvidenceLevel::Lemma,
        true,
    );
    let mut seen = 0;
    for ordinal in 0..census.len() {
        let occurrence = census.occurrence(ordinal).unwrap();
        let raw = census.emission(&occurrence).unwrap().raw().to_vec();
        if raw == [selector.neg()] {
            assert!(census.administrative_for_test(&occurrence));
            assert!(census.emission(&occurrence).unwrap().semantic().is_empty());
            seen += 1;
        }
        if !census.administrative_for_test(&occurrence) {
            let semantic = census.emission(&occurrence).unwrap().semantic().to_vec();
            census.certificate().raw_pending = Some(semantic);
        }
        census.approve(occurrence).unwrap();
    }
    assert!(seen > 0);
    let completion = census.seal_retirement().unwrap();
    let (retired, activation) = solver
        .retire_after_replay(&second, &control, completion)
        .unwrap();
    assert!(!activation.contains(&selector.pos()));
    let (value, level, unit, artifact) = retired.retired_selector_root_for_test(selector);
    assert_eq!(value, LBool::True);
    assert_eq!(level, 0);
    assert!(unit);
    assert_eq!(artifact, ArtifactId::LOCAL);
}

#[test]
fn unsat_reuse_c3_pushed_scope_unsat_pop_retires_administrative_selector() {
    check_expiring_unsat_selector(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert p)(assert (not p))(check-sat)",
        false,
    );
}

#[test]
fn unsat_reuse_c6_euf_pushed_scope_unsat_pop_retires_administrative_selector() {
    check_expiring_unsat_selector(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(push 1)(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)",
        true,
    );
}
