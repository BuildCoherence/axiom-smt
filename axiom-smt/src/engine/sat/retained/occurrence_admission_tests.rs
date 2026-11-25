fn record_unit_local_root(solver: &mut Solver<NoTheory>, var: Var, selector: bool) {
    let lit = var.neg();
    if selector {
        solver.freeze_var(var);
        solver
            .retained
            .as_mut()
            .unwrap()
            .retired_selectors
            .insert(var);
    }
    solver.trail.push(lit);
    solver.values[lit.index()] = LBool::True;
    solver.values[(!lit).index()] = LBool::False;
    solver.levels[var.index()] = 0;
    solver.reasons[var.index()] = super::super::super::Reason::unit(ArtifactId::LOCAL);
    solver.qhead = solver.trail.len();
    solver.theory_head = solver.trail.len();
    solver.retained.as_mut().unwrap().record_root(
        lit,
        ArtifactId::LOCAL,
        &[lit],
        &solver.artifacts,
    );
}

#[test]
fn administrative_admission_requires_intrinsic_local_artifact() {
    // A stored nonintrinsic Local-validity unit is independent of the trail's intrinsic Unit reason.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    record_unit_local_root(&mut solver, Var(6), true);
    let meta = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let id = solver.artifacts.admit(meta, &snapshot).unwrap();
    solver.units.push(super::super::super::UnitClause {
        lit: Var(6).neg(),
        kind: super::super::super::clause::Kind::Original,
        artifact: id,
    });
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::Artifact(ArtifactError::InvalidPhysicalGuard)
        ))
    ));
}

#[test]
fn administrative_admission_requires_exactly_one_literal() {
    // Inspection skips retired root sources; the census must still reject both selector literals.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    record_unit_local_root(&mut solver, Var(5), true);
    record_unit_local_root(&mut solver, Var(6), true);
    solver.retained.as_mut().unwrap().record_root(
        Var(5).neg(),
        ArtifactId::LOCAL,
        &[Var(5).neg(), Var(6).neg()],
        &solver.artifacts,
    );
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::Artifact(ArtifactError::InvalidPhysicalGuard)
        ))
    ));
}

#[test]
fn administrative_admission_requires_selector_membership() {
    // A consistent ordinary Local root stays semantic; administration would discard its clause.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    record_unit_local_root(&mut solver, Var(6), false);
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let (_, records) = solver
        .checked_occurrence_records(&snapshot, &transaction, &control)
        .unwrap();
    let record = records
        .iter()
        .find(|r| r.emission.raw == [Var(6).neg()])
        .unwrap();
    assert!(!record.administrative);
    assert_eq!(record.emission.semantic, [Var(6).neg()]);
}

#[test]
fn administrative_admission_requires_true_value() {
    // An untrailed Undef selector passes checkpoint inspection but cannot be administrative.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    solver.freeze_var(Var(6));
    solver
        .retained
        .as_mut()
        .unwrap()
        .retired_selectors
        .insert(Var(6));
    solver.reasons[6] = super::super::super::Reason::unit(ArtifactId::LOCAL);
    solver.units.push(super::super::super::UnitClause {
        lit: Var(6).neg(),
        kind: super::super::super::clause::Kind::Original,
        artifact: ArtifactId::LOCAL,
    });
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidRoot
        ))
    ));
}

#[test]
fn administrative_admission_requires_root_level() {
    // A consistent level-one Unit trail passes inspection but cannot be root administration.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    let root_end = solver.trail.len();
    record_unit_local_root(&mut solver, Var(6), true);
    solver.trail_lim.push(root_end);
    solver.levels[6] = 1;
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidRoot
        ))
    ));
}

#[test]
fn administrative_admission_requires_local_unit_reason() {
    // An expired live selector skips root-source inspection before transition.
    // Its Unit reason names a registered Local-validity artifact instead of intrinsic LOCAL.
    let (mut session, snapshot, control, mut solver, _) = fixture();
    session.push(1).unwrap();
    let child = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let expired = ScopeToken::for_snapshot(&child);
    session.pop(1).unwrap();
    solver.freeze_var(Var(6));
    let context = solver.retained.as_mut().unwrap();
    context.live.push((expired.clone(), Var(6)));
    context.scopes.insert(expired.scope_id(), Var(6));
    context
        .assumptions
        .insert(context.assumptions.len() - 1, Var(6).pos());
    record_unit_local_root(&mut solver, Var(6), false);
    let meta = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let id = solver.artifacts.admit(meta, &snapshot).unwrap();
    solver.reasons[6] = super::super::super::Reason::unit(id);
    solver.retained.as_mut().unwrap().record_root(
        Var(6).neg(),
        id,
        &[Var(5).pos()],
        &solver.artifacts,
    );
    solver.units.push(super::super::super::UnitClause {
        lit: Var(6).neg(),
        kind: super::super::super::clause::Kind::Original,
        artifact: ArtifactId::LOCAL,
    });
    let transaction = solver.issue_retained_check(&snapshot).unwrap();
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidRoot
        ))
    ));
}

#[test]
fn retained_inspection_rejects_positive_selector_before_admission() {
    // A consistent positive selector reaches Unit guard inspection, which refuses it before the census.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    solver.freeze_var(Var(6));
    solver
        .retained
        .as_mut()
        .unwrap()
        .retired_selectors
        .insert(Var(6));
    let lit = Var(6).pos();
    solver.trail.push(lit);
    solver.values[lit.index()] = LBool::True;
    solver.values[(!lit).index()] = LBool::False;
    solver.reasons[6] = super::super::super::Reason::unit(ArtifactId::LOCAL);
    solver.qhead = solver.trail.len();
    solver.theory_head = solver.trail.len();
    solver.retained.as_mut().unwrap().record_root(
        lit,
        ArtifactId::LOCAL,
        &[lit],
        &solver.artifacts,
    );
    let result =
        solver.inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        });
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::Artifact(ArtifactError::InvalidPhysicalGuard)
        ))
    ));
}

#[test]
fn retained_inspection_rejects_valid_live_scope_before_admission() {
    // A valid live scope's negative True root fails selector consistency before the census.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    let selector = solver.retained.as_ref().unwrap().live[0].1;
    record_unit_local_root(&mut solver, selector, false);
    let result =
        solver.inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        });
    assert!(matches!(
        result,
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::InvalidSelector
        ))
    ));
}
#[test]
fn census_reports_the_selector_class_before_the_administrative_class_when_both_emissions_are_damaged(
) {
    // Two distinct refusals are both live. The selector class: a retired
    // selector's negative unit whose stored artifact is nonintrinsic, so the
    // emission inspection refuses as Rejected(Artifact). The administrative
    // class: a retired selector's untrailed negative unit whose value is not
    // True, so the admission refuses as Rejected(InvalidRoot). The walk reaches
    // units in slot order, so the selector unit pushed first is refused before
    // the administrative unit is ever inspected.
    let (_session, snapshot, control, mut solver, transaction) = fixture();
    record_unit_local_root(&mut solver, Var(5), true);
    solver.freeze_var(Var(6));
    solver
        .retained
        .as_mut()
        .unwrap()
        .retired_selectors
        .insert(Var(6));
    solver.reasons[6] = super::super::super::Reason::unit(ArtifactId::LOCAL);
    let meta = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap();
    let id = solver.artifacts.admit(meta, &snapshot).unwrap();
    solver.units.push(super::super::super::UnitClause {
        lit: Var(5).neg(),
        kind: super::super::super::clause::Kind::Original,
        artifact: id,
    });
    solver.units.push(super::super::super::UnitClause {
        lit: Var(6).neg(),
        kind: super::super::super::clause::Kind::Original,
        artifact: ArtifactId::LOCAL,
    });
    solver
        .inspect_retained_transaction_with_roots(&snapshot, &transaction, &[], &mut || {
            control.poll()
        })
        .unwrap();
    let result = solver.checked_occurrence_records(&snapshot, &transaction, &control);
    assert!(
        matches!(
            result,
            Err(RetainedPreparationError::Rejected(
                ReuseRejection::Artifact(_)
            ))
        ),
        "the selector class must be reported before the administrative class"
    );
}
