use super::*;

#[test]
fn initial_scoped_user_assumption_answers_match_fresh() {
    for (shape, script) in [
        ("false_q", "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 1)(assert false)(check-sat-assuming (q))"),
        ("scoped_p_not_p", "(set-logic QF_UF)(declare-const p Bool)(push 1)(assert p)(check-sat-assuming ((not p)))"),
        ("or_not_p_not_q", "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(push 1)(assert (or p q))(check-sat-assuming ((not p) (not q)))"),
        ("false_not_p", "(set-logic QF_UF)(declare-const p Bool)(assert p)(push 1)(assert false)(check-sat-assuming ((not p)))"),
    ] {
        let (_, snapshot, control) = prepared_script(script);
        let checked = solve_checked(&snapshot, &control, &mut EngineStats::default()).0;
        let fresh = solve(&snapshot, &control, &mut EngineStats::default());
        assert!(matches!(checked, EngineAnswer::Unsat(_)), "{shape} checked solve failed");
        assert!(matches!(fresh, EngineAnswer::Unsat(_)), "{shape} fresh solve failed");
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
        encoder.encode(&control).unwrap();
        encoder.try_symmetry_breaking().unwrap();
        encoder.assert_implied_equalities().unwrap();
        encoder.bind_certificate_nodes();
        let mut assumptions = encoder.solver.certificate.activation_prefix();
        assumptions.extend(encoder.assumption_lits());
        let issuer = encoder.solver.consuming_retained_transaction_for_test();
        encoder
            .solver
            .certificate
            .structural_capture
            .arm_search_terminal(issuer, assumptions.clone());
        let result = encoder.solver.solve(&assumptions, &mut || false);
        assert!(matches!(result, SolveResult::Unsat), "{shape} retained solve failed");
        assert!(encoder.solver.certificate.final_conflict());
        assert_eq!(
            encoder.solver.certificate.checker.certified_level(),
            Some(UnsatEvidenceLevel::Lemma)
        );
    }
}
