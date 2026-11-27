use super::*;
use crate::engine::artifact::{ArtifactMeta, PassDiscipline, ProvenanceSet};
use crate::engine::theory::NoTheory;
use crate::query::CheckLimits;
use crate::session::Session;

fn refuted_selector() -> (
    Session,
    QuerySnapshot,
    Solver<NoTheory>,
    RetainedCheckId,
    Var,
) {
    let mut session = Session::new();
    session.push(1).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let selector = solver.retained.as_ref().unwrap().live.last().unwrap().1;
    assert!(solver.add_clause(&[selector.neg()]));
    solver.retained.as_mut().unwrap().record_root(
        selector.neg(),
        ArtifactId::LOCAL,
        &[selector.neg()],
        &solver.artifacts,
    );
    assert_eq!(solver.value(selector.neg()), LBool::True);
    let reason = solver.reasons[selector.index()];
    assert!(matches!(reason.kind(), ReasonKind::Unit));
    let root = &solver.retained.as_ref().unwrap().root_justifications[&selector.neg()];
    assert_eq!(root.artifact, reason.artifact());
    assert_eq!(root.source.as_ref(), [selector.neg()]);
    assert!(solver
        .artifacts
        .matches_ancestry(root.ancestry.as_ref().unwrap(), &mut || Ok(()))
        .unwrap());
    (session, snapshot, solver, transaction, selector)
}

#[test]
fn selector_projection_accepts_only_authenticated_root_units() {
    for fault in 0..7 {
        let (_session, snapshot, mut solver, transaction, selector) = refuted_selector();
        assert!(solver
            .checked_selector_view(&snapshot, &transaction)
            .is_ok());
        match fault {
            0 => solver.levels[selector.index()] = 1,
            1 => {
                let antecedent = solver.new_var().pos();
                solver.reasons[selector.index()] = Reason::binary(antecedent, ArtifactId::LOCAL);
            }
            2 | 6 => {
                let metadata = ArtifactMeta::new(
                    PassDiscipline::Local,
                    ProvenanceSet::for_local_scaffolding(&snapshot),
                    ValidityContext::Local,
                )
                .unwrap();
                let metadata = metadata.with_guards(
                    crate::engine::artifact::PhysicalGuards::new(vec![selector.neg()]).unwrap(),
                );
                let replacement = solver.artifacts.admit(metadata, &snapshot).unwrap();
                if fault == 2 {
                    solver
                        .retained
                        .as_mut()
                        .unwrap()
                        .root_justifications
                        .get_mut(&selector.neg())
                        .unwrap()
                        .artifact = replacement;
                } else {
                    let ancestry = solver.artifacts.capture_ancestry(replacement).unwrap();
                    solver
                        .retained
                        .as_mut()
                        .unwrap()
                        .root_justifications
                        .get_mut(&selector.neg())
                        .unwrap()
                        .ancestry = Some(ancestry);
                    solver.artifacts.clear_context_guards_for_test(replacement);
                    assert!(!solver
                        .artifacts
                        .matches_ancestry(
                            solver.retained.as_ref().unwrap().root_justifications[&selector.neg()]
                                .ancestry
                                .as_ref()
                                .unwrap(),
                            &mut || Ok(())
                        )
                        .unwrap());
                }
            }
            3 => {
                solver
                    .retained
                    .as_mut()
                    .unwrap()
                    .root_justifications
                    .get_mut(&selector.neg())
                    .unwrap()
                    .source = vec![selector.pos()].into()
            }
            4 => {
                solver
                    .retained
                    .as_mut()
                    .unwrap()
                    .root_justifications
                    .get_mut(&selector.neg())
                    .unwrap()
                    .ancestry = None
            }
            5 => {
                solver
                    .retained
                    .as_mut()
                    .unwrap()
                    .root_justifications
                    .remove(&selector.neg());
            }
            _ => unreachable!(),
        }
        assert!(
            matches!(
                solver.checked_selector_view(&snapshot, &transaction),
                Err(ArtifactError::InvalidPhysicalGuard)
            ),
            "fault {fault}"
        );
        assert!(
            solver
                .checked_selector_view_inner(&snapshot, &transaction, true)
                .is_ok(),
            "terminal fault {fault}"
        );
    }
}

#[test]
fn selector_projection_accepts_root_satisfied_emission_without_storage() {
    let (_session, snapshot, mut solver, transaction, selector) = refuted_selector();
    let atom = solver.new_var();
    let before = (
        solver.units.len(),
        solver.originals.len(),
        solver.bins.iter().map(|edges| edges.len()).sum::<usize>(),
    );
    let raw = [selector.neg(), atom.pos()];
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Local,
    )
    .unwrap()
    .with_guards(crate::engine::artifact::PhysicalGuards::new(vec![selector.neg()]).unwrap());
    let artifact = solver.artifacts.admit(metadata, &snapshot).unwrap();
    let emission = solver
        .bind_checked_raw_emission(&snapshot, &transaction, &raw, artifact)
        .unwrap();
    assert_eq!(emission.raw(), raw);
    assert!(solver.add_clause_with_artifact(&raw, artifact).unwrap());
    let after = (
        solver.units.len(),
        solver.originals.len(),
        solver.bins.iter().map(|edges| edges.len()).sum::<usize>(),
    );
    assert_eq!(before, after);
    assert_eq!(solver.value(atom.pos()), LBool::Undef);
}

#[test]
fn selector_projection_rejects_authenticated_query_root_unit() {
    let mut session = Session::new();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut solver = Solver::new(NoTheory);
    let transaction = solver
        .initialize_empty_retained_for_test(&snapshot)
        .unwrap();
    let query = solver.retained.as_ref().unwrap().query.as_ref().unwrap().1;
    assert!(solver.add_clause(&[query.neg()]));
    solver.retained.as_mut().unwrap().record_root(
        query.neg(),
        ArtifactId::LOCAL,
        &[query.neg()],
        &solver.artifacts,
    );
    assert!(matches!(
        solver.checked_selector_view(&snapshot, &transaction),
        Err(ArtifactError::InvalidPhysicalGuard)
    ));
    assert!(solver
        .checked_selector_view_inner(&snapshot, &transaction, true)
        .is_ok());
}
