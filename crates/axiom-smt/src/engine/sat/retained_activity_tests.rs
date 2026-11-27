use super::*;

#[test]
fn reason_activity_omits_owned_selectors_even_when_unassigned() {
    let (_session, mut solver, activation) = retained_solver();
    for literal in activation {
        assert!(solver.is_retained_base_variable(literal.var()));
        solver.levels[literal.var().index()] = 1;
        solver.bump_reason_lit(literal);
        assert_eq!(solver.seen[literal.var().index()], 0);
    }
    assert!(solver.analyzed.is_empty());
}

#[test]
fn reason_activity_omits_consequences_at_each_activation_level() {
    let (_session, mut solver, activation) = retained_solver();
    for literal in activation {
        solver.new_level();
        solver.assign(literal, Reason::DECISION);
        let consequence = solver.new_var().pos();
        solver.assign(consequence, Reason::binary(!literal, ArtifactId::LOCAL));
        assert!(solver.is_retained_base_variable(consequence.var()));
        solver.bump_reason_lit(!consequence);
        assert_eq!(solver.seen[consequence.var().index()], 0);
        assert!(matches!(
            solver.reasons[consequence.var().index()].kind(),
            ReasonKind::Binary(other) if other == !literal
        ));
    }
    assert!(solver.analyzed.is_empty());
}

#[test]
fn reason_activity_preserves_semantic_assumptions_frozen_atoms_and_decisions() {
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let assumption = solver.new_var().pos();
    solver.freeze_var(assumption.var());
    solver.assumptions.push(assumption);
    solver.new_level();
    solver.assign(assumption, Reason::DECISION);
    let decision = solver.new_var().pos();
    solver.new_level();
    solver.assign(decision, Reason::DECISION);
    let frozen = solver.new_var().pos();
    solver.freeze_var(frozen.var());
    assert!(!solver.is_retained_base_variable(frozen.var()));
    for literal in [assumption, decision] {
        assert!(!solver.is_retained_base_variable(literal.var()));
        solver.bump_reason_lit(literal);
        solver.bump_reason_lit(!literal);
        assert_eq!(solver.seen[literal.var().index()], SOURCE);
    }
    assert_eq!(solver.analyzed, [assumption.var().0, decision.var().0]);
    solver.bump_analyzed();
    assert!(solver.scores.score(assumption.var().0) > 0.0);
    assert!(solver.scores.score(decision.var().0) > 0.0);
}

#[test]
fn reason_activity_distinguishes_empty_activation_levels_from_physical_root() {
    let (_session, mut solver, activation) = retained_solver();
    solver.new_level();
    solver.assign(activation[0], Reason::DECISION);
    solver.assign(activation[1], Reason::DECISION);
    solver.new_level();
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    assert!(solver.is_retained_base_variable(consequence.var()));
    solver.bump_reason_lit(consequence);
    let root = solver.new_var().pos();
    assert!(!solver.is_retained_base_variable(root.var()));
    solver.bump_reason_lit(root);
    assert!(solver.analyzed.is_empty());
}

#[test]
fn fresh_reason_activity_keeps_semantic_assumptions() {
    let mut solver = Solver::new_with_certificate(NoTheory, QualitySink);
    let assumption = solver.new_var().pos();
    solver.assumptions.push(assumption);
    activate(&mut solver, &[assumption]);
    assert!(!solver.is_retained_base_variable(assumption.var()));
    solver.bump_reason_lit(assumption);
    assert_eq!(solver.analyzed, [assumption.var().0]);
}

#[test]
fn disabled_reason_activity_policy_keeps_owned_selector_bumps() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let activation = solver
        .checked_selector_view(&snapshot, &transaction)
        .unwrap()
        .activation()
        .to_vec();
    solver.assumptions = activation.clone();
    activate(&mut solver, &activation);
    for &literal in &activation {
        assert!(!solver.is_retained_base_variable(literal.var()));
        solver.bump_reason_lit(literal);
    }
    assert_eq!(
        solver.analyzed,
        activation.iter().map(|lit| lit.var().0).collect::<Vec<_>>()
    );
}

#[test]
fn direct_analysis_activity_keeps_activation_facts_and_selectors() {
    let (_session, mut solver, activation) = retained_solver();
    activate(&mut solver, &activation);
    let consequence = solver.new_var().pos();
    solver.assign(consequence, Reason::DECISION);
    solver.evsids = false;
    solver.analyzed = vec![activation[0].var().0, consequence.var().0];
    let stamps = [
        solver.vmtf.stamp(activation[0].var().0),
        solver.vmtf.stamp(consequence.var().0),
    ];
    solver.bump_analyzed();
    for (literal, stamp) in [activation[0], consequence].into_iter().zip(stamps) {
        assert!(solver.scores.score(literal.var().0) > 0.0);
        assert!(solver.vmtf.stamp(literal.var().0) > stamp);
    }
}
