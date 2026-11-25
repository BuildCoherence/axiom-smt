use super::*;

fn certified_retained_answer(script: &str) -> SolveResult {
    let (_session, snapshot, control) = prepared_script(script);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    let (answer, certificate) = solve_with_encoder(
        &snapshot,
        &control,
        &mut EngineStats::default(),
        encoder,
        &mut Instant::now(),
    );
    assert!(certificate.failure.is_none());
    assert!(certificate.ready_for_search());
    let (answer, level) = certificate.finish_answer(answer);
    match answer {
        EngineAnswer::Sat(candidate) => {
            retained_driver_model(&snapshot, candidate);
            SolveResult::Sat
        }
        EngineAnswer::Unsat(_) => {
            assert_eq!(level, Some(UnsatEvidenceLevel::Lemma));
            SolveResult::Unsat
        }
        _ => panic!("checked retained answer must be conclusive"),
    }
}

#[test]
fn refuted_scope_further_assertions_have_checked_unsat_evidence() {
    for count in [1, 2, 5] {
        let body = "(assert (= a b))".repeat(count);
        let script = format!("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(push 1)(assert (not (= a a))){body}(check-sat)");
        assert_eq!(certified_retained_answer(&script), SolveResult::Unsat);
    }
}

#[test]
fn refuted_inner_scope_pop_removes_only_inner_constraints() {
    let header = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)";
    assert_eq!(certified_retained_answer(&format!("{header}(push 1)(assert (not (= a b)))(push 1)(assert false)(assert (= a b))(check-sat)")), SolveResult::Unsat);
    assert_eq!(certified_retained_answer(&format!("{header}(push 1)(assert (not (= a b)))(push 1)(assert false)(assert (= a b))(pop 1)(check-sat)")), SolveResult::Sat);
    assert_eq!(certified_retained_answer(&format!("{header}(push 1)(assert (not (= a b)))(push 1)(assert false)(assert (= a b))(pop 1)(pop 1)(assert (= a b))(check-sat)")), SolveResult::Sat);
}

#[test]
fn refuted_scope_failed_assumption_names_its_selector() {
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-const p Bool)(push 1)(push 1)(assert false)(assert p)(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    );
    assert_eq!(encoder.solver.failed_assumptions(), [activation[2]]);
    assert!(encoder.solver.certificate.final_conflict());
    assert_eq!(
        encoder.solver.certificate.checker.certified_level(),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn retained_theory_conflict_keeps_both_scope_selectors() {
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(push 1)(assert (= a b))(push 1)(assert (not (= (f a) (f b))))(check-sat)");
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let activation = encoder.solver.certificate.activation_prefix();
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    );
    assert!(encoder.solver.failed_assumptions().contains(&activation[1]));
    assert!(encoder.solver.failed_assumptions().contains(&activation[2]));
    for &selector in &activation[..3] {
        assert!(!encoder
            .solver
            .root_sources_for_test()
            .iter()
            .any(|(literal, _, source)| *literal == !selector && source.as_slice() == [!selector]));
    }
    assert!(encoder.solver.certificate.final_conflict());
}

#[test]
fn retained_assumption_conflict_keeps_live_scope_selectors_unassigned_at_root() {
    let (_session, snapshot, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(push 1)(check-sat-assuming (p (not p)))",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = checked_producer_with_retention::<RetainedTables>(&snapshot, &control, &dag);
    encoder.encode(&control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let scopes = encoder.solver.certificate.activation_prefix();
    let mut activation = scopes.clone();
    activation.extend(encoder.assumption_lits());
    assert_eq!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    );
    for selector in scopes {
        assert!(!encoder
            .solver
            .root_sources_for_test()
            .iter()
            .any(|(literal, _, _)| *literal == !selector));
    }
    assert!(encoder.solver.certificate.final_conflict());
}
