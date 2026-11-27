#[test]
fn cached_projection_refuses_each_invalid_physical_guard() {
    use crate::engine::artifact::PhysicalGuards;
    for fault in 0..5 {
        let (_session, snapshot, _control, mut solver, transaction) = fixture();
        let view = solver
            .checked_selector_view_held(&snapshot, &transaction)
            .unwrap();
        let active = view.activation[0];
        let guard = !active;
        let ordinary = Var(6).pos();
        let (raw, guards) = match fault {
            0 => (vec![Var(solver.num_vars()).pos()], vec![]),
            1 => {
                let retired = Var(6);
                solver.freeze_var(retired);
                solver
                    .retained
                    .as_mut()
                    .unwrap()
                    .retired_selectors
                    .insert(retired);
                solver.retained.as_mut().unwrap().held = None;
                (vec![retired.neg()], vec![retired.neg()])
            }
            2 => (vec![guard], vec![!view.activation[1]]),
            3 => (vec![guard, guard], vec![guard]),
            4 => (vec![ordinary], vec![guard]),
            _ => unreachable!(),
        };
        let metadata = ArtifactMeta::new(
            PassDiscipline::Local,
            ProvenanceSet::for_local_scaffolding(&snapshot),
            ValidityContext::Local,
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(guards).unwrap());
        let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
        let view = solver
            .checked_selector_view_held(&snapshot, &transaction)
            .unwrap();
        if fault == 1 {
            assert!(view.is_selector(Var(6)));
            assert!(!view.active_guard(Var(6).neg()));
        }
        assert!(
            matches!(
                solver.inspect_raw_projection(&view, &raw, artifact),
                Err(ArtifactError::InvalidPhysicalGuard)
            ),
            "fault {fault}"
        );
    }
}

#[test]
fn cached_context_requires_every_current_query_guard() {
    let (_session, snapshot, _control, mut solver, transaction) = fixture();
    let view = solver
        .checked_selector_view_held(&snapshot, &transaction)
        .unwrap();
    assert!(!view.activation.is_empty());
    let metadata = ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::SingleQuery(
            crate::engine::artifact::SingleQueryKey::for_snapshot(&snapshot).unwrap(),
        ),
    )
    .unwrap();
    let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
    assert!(matches!(
        solver.inspect_required_guards(&view, artifact),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
}
