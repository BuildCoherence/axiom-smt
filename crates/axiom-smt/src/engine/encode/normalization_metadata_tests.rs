use super::*;
use crate::engine::artifact::{
    PassDiscipline, PhysicalGuards, ProvenanceSet, ScopeToken, SingleQueryKey, ValidityContext,
};

fn local_metadata(snapshot: &QuerySnapshot) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap()
}

#[test]
fn intrinsic_normalization_requires_named_local_authority() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let metadata = local_metadata(&snapshot);
    let local = registry.admit(metadata.clone(), &snapshot).unwrap();
    assert!(
        normalization_output_matches(ArtifactId::LOCAL, Some(local), &metadata, &registry).unwrap()
    );
    assert!(!normalization_output_matches(ArtifactId::LOCAL, None, &metadata, &registry).unwrap());
    assert!(!normalization_output_matches(
        ArtifactId::LOCAL,
        Some(ArtifactId::LOCAL),
        &metadata,
        &registry
    )
    .unwrap());
}

#[test]
fn intrinsic_normalization_rejects_supported_and_guarded_authority() {
    let (_session, snapshot, _control) = crate::engine::encode::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)",
    );
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 3);
    let supported = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot(snapshot.assertions().iter().map(|a| a.id), &snapshot).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let guarded =
        local_metadata(&snapshot).with_guards(PhysicalGuards::new(vec![Var(1).neg()]).unwrap());
    for metadata in [supported, guarded] {
        let artifact = registry.admit(metadata.clone(), &snapshot).unwrap();
        assert!(!normalization_output_matches(
            ArtifactId::LOCAL,
            Some(artifact),
            &metadata,
            &registry
        )
        .unwrap());
    }
}

#[test]
fn intrinsic_normalization_keeps_owner_scope_and_query_authority() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let (_foreign, foreign, _foreign_control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let metadata = local_metadata(&snapshot);
    let local = registry.admit(metadata, &snapshot).unwrap();
    let foreign = local_metadata(&foreign);
    let scoped = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
    )
    .unwrap();
    let query = ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
    )
    .unwrap();
    for metadata in [foreign, scoped, query] {
        assert!(!normalization_output_matches(
            ArtifactId::LOCAL,
            Some(local),
            &metadata,
            &registry
        )
        .unwrap());
    }
}

#[test]
fn named_normalization_output_keeps_exact_metadata() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
    )
    .unwrap();
    let artifact = registry.admit(metadata.clone(), &snapshot).unwrap();
    assert!(normalization_output_matches(artifact, None, &metadata, &registry).unwrap());
    assert!(
        !normalization_output_matches(artifact, None, &local_metadata(&snapshot), &registry)
            .unwrap()
    );
}

#[test]
fn revs7_intrinsic_normalization_rejects_supported_context_separately() {
    let (_session, snapshot, _control) = crate::engine::encode::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)",
    );
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let metadata = ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_snapshot(snapshot.assertions().iter().map(|a| a.id), &snapshot).unwrap(),
        ValidityContext::Local,
    )
    .unwrap();
    let named = registry.admit(metadata.clone(), &snapshot).unwrap();
    assert!(
        !normalization_output_matches(ArtifactId::LOCAL, Some(named), &metadata, &registry)
            .unwrap()
    );
}

#[test]
fn revs7_intrinsic_normalization_rejects_guarded_context_separately() {
    let (_session, snapshot, _control) = crate::engine::encode::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(check-sat)",
    );
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let metadata =
        local_metadata(&snapshot).with_guards(PhysicalGuards::new(vec![Var(1).neg()]).unwrap());
    let named = registry.admit(metadata.clone(), &snapshot).unwrap();
    assert!(
        !normalization_output_matches(ArtifactId::LOCAL, Some(named), &metadata, &registry)
            .unwrap()
    );
}

#[test]
fn revs7_intrinsic_normalization_rejects_scoped_composition_separately() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let named = registry
        .admit(local_metadata(&snapshot), &snapshot)
        .unwrap();
    let metadata = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
    )
    .unwrap();
    assert!(
        !normalization_output_matches(ArtifactId::LOCAL, Some(named), &metadata, &registry)
            .unwrap()
    );
}

#[test]
fn revs7_intrinsic_normalization_rejects_query_composition_separately() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let named = registry
        .admit(local_metadata(&snapshot), &snapshot)
        .unwrap();
    let metadata = ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_local_scaffolding(&snapshot),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&snapshot).unwrap()),
    )
    .unwrap();
    assert!(
        !normalization_output_matches(ArtifactId::LOCAL, Some(named), &metadata, &registry)
            .unwrap()
    );
}

#[test]
fn revs7_intrinsic_normalization_rejects_foreign_owner_separately() {
    let (_session, snapshot, _control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let (_foreign_session, foreign, _foreign_control) =
        crate::engine::encode::tests::prepared_script("(set-logic QF_UF)(check-sat)");
    let mut registry = ArtifactRegistry::for_snapshot(&snapshot, 1);
    let named = registry
        .admit(local_metadata(&snapshot), &snapshot)
        .unwrap();
    assert!(!normalization_output_matches(
        ArtifactId::LOCAL,
        Some(named),
        &local_metadata(&foreign),
        &registry
    )
    .unwrap());
}
#[test]
fn borrowed_normalization_reference_rejects_changed_rows_and_indexes() {
    let reference = vec![
        (
            CheckedOccurrenceSource::Unit { slot: 0, role: 0 },
            ArtifactId::from_raw(1),
            vec![Var(1).pos()],
        ),
        (
            CheckedOccurrenceSource::Unit { slot: 1, role: 0 },
            ArtifactId::from_raw(2),
            vec![Var(2).neg()],
        ),
    ];
    for field in 0..6 {
        let mut changed = reference.clone();
        match field {
            0 => changed.reverse(),
            1 => changed[0].0 = CheckedOccurrenceSource::Unit { slot: 3, role: 0 },
            2 => changed[0].1 = ArtifactId::from_raw(3),
            3 => changed[0].2[0] = !changed[0].2[0],
            _ => {}
        }
        let rows: Vec<_> = changed
            .iter()
            .map(|(source, artifact, raw)| (*source, *artifact, raw.as_slice()))
            .collect();
        let mut index = NormalizationIndex::new(
            rows.iter()
                .enumerate()
                .map(|(i, (source, artifact, raw))| (i, *source, *artifact, *raw)),
        );
        match field {
            4 => index.bodies.clear(),
            5 => {
                index
                    .reasons
                    .insert((Var(3).pos(), ArtifactId::from_raw(3)));
            }
            _ => {}
        }
        assert!(
            std::panic::catch_unwind(|| {
                compare_normalization_rows_reference(&rows, &index, &reference);
            })
            .is_err(),
            "changed normalization field {field} was accepted"
        );
    }
}
