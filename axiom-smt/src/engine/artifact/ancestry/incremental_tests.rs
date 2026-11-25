use super::tests::{fixture, private_nodes};
use super::*;

fn result(
    registry: &ArtifactRegistry,
    store: &Arc<AncestryStore>,
    root: ArtifactId,
) -> Result<(), ArtifactInspectionError> {
    let actual = store.capture(registry, root, &mut || Ok(())).map(|_| ());
    let fresh = PrivateAncestry::capture(registry, root).map(|_| ());
    assert_eq!(actual, fresh);
    actual
}

#[test]
fn incremental_fill_validates_each_appended_slot_once() {
    let (_session, _snapshot, mut registry, [_, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let initial = store.validation_reads_for_test();
    assert_eq!(initial, 3);
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial);
    let joined = registry.duplicate_entry_for_test(root);
    result(&registry, &store, joined).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 1);
    result(&registry, &store, right).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 1);
}

#[test]
fn incremental_fill_reselects_a_tombstoned_shared_ancestor() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    registry.remove_entry_for_test(left);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
}

#[test]
fn incremental_fill_reads_a_failure_latched_between_captures() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    // A direct failure latch leaves every previously filled slot present.
    registry.failure = Some(ArtifactError::AlienProvenanceOwner);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::AlienProvenanceOwner.into())
    );
    assert_eq!(
        result(&registry, &store, ArtifactId::LOCAL),
        Err(ArtifactError::AlienProvenanceOwner.into())
    );
}

#[test]
fn incremental_fill_binds_equal_ids_to_one_registry() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let mut other = ArtifactRegistry::default();
    other.entries.replace(
        registry
            .entries
            .iter()
            .map(|entry| ArtifactEntry {
                left: entry.left,
                right: entry.right,
                context: entry.context,
            })
            .collect(),
    );
    other.contexts.replace(registry.contexts.clone());
    other.metadata.replace(registry.metadata.clone());
    assert!(PrivateAncestry::capture(&registry, root) == PrivateAncestry::capture(&other, root));
    assert_eq!(
        store.fill(&other, root, &mut || Ok(())),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_preserves_selection_before_foreign_binding() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let mut other = ArtifactRegistry::default();
    other.entries.replace(
        registry
            .entries
            .iter()
            .take(root.raw() as usize)
            .map(|entry| ArtifactEntry {
                left: entry.left,
                right: entry.right,
                context: entry.context,
            })
            .collect(),
    );
    other.contexts.replace(registry.contexts.clone());
    other.metadata.replace(registry.metadata.clone());
    while registry.identity.revision() < other.identity.revision() {
        let _ = registry.entries.as_mut_slice();
    }
    assert_eq!(registry.identity.revision(), other.identity.revision());
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    assert_eq!(
        store.fill(&other, root, &mut || Ok(())),
        Err(ArtifactError::UnknownArtifactId(root.raw()).into())
    );
}

#[test]
fn incremental_fill_observes_stop_with_no_slots_left_to_validate() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    for root in [root, ArtifactId::LOCAL] {
        let mut polls = 0;
        let mut stopped = false;
        let actual = store.fill(&registry, root, &mut || {
            polls += 1;
            if stopped {
                return Err(crate::check_control::StopReason::Cancelled);
            }
            if polls == 3 {
                stopped = true;
            }
            Ok(())
        });
        let mut fresh_polls = 0;
        let mut fresh_stopped = false;
        let fresh = PrivateAncestry::capture_controlled(&registry, root, &mut || {
            fresh_polls += 1;
            if fresh_stopped {
                return Err(crate::check_control::StopReason::Cancelled);
            }
            if fresh_polls == 3 {
                fresh_stopped = true;
            }
            Ok(())
        })
        .map(|_| ());
        assert_eq!(actual, fresh);
        assert_eq!(polls, 4);
        assert_eq!(
            actual,
            Err(ArtifactInspectionError::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        );
    }
}

#[test]
fn incremental_fill_revalidates_an_ancestor_after_pruning_kept_values() {
    let (_session, snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let initial = store.validation_reads_for_test();
    registry
        .prune_retired(&snapshot, [root], &mut || Ok(()))
        .unwrap();
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 3);
    result(&registry, &store, left).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 3);
}

#[test]
fn incremental_fill_keeps_right_first_selection_and_least_id_refill() {
    let (_session, _snapshot, mut registry, [left, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    registry.entries[left.raw() as usize].context = 987;
    registry.remove_entry_for_test(right);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::UnknownArtifactId(right.raw()).into())
    );
    registry.remove_entry_for_test(left);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::UnknownArtifactId(right.raw()).into())
    );
    registry.remove_entry_for_test(root);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::UnknownArtifactId(root.raw()).into())
    );
}

#[test]
fn incremental_fill_checks_shape_and_non_lower_parents_after_validation() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    registry.capture = ArtifactCapture::Listed(Box::default());
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::JoinShapeMismatch.into())
    );
    registry.capture = ArtifactCapture::Detached(None);
    registry.corrupt_dependency_for_test(root);
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_falls_back_for_an_unmodelled_container_binding() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let (_other_session, _other_snapshot, other, _) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    registry.entries = other.entries;
    assert_eq!(registry.validation_revision(), None);
    let initial = store.validation_reads_for_test();
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 3);
}

#[test]
fn incremental_fill_mutable_context_and_metadata_views_revoke_validation() {
    for damage_context in [true, false] {
        let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
        let store = Arc::new(AncestryStore::default());
        result(&registry, &store, root).unwrap();
        if damage_context {
            let index = registry.entries[left.raw() as usize].context() as usize;
            registry.contexts[index].owner += 1;
        } else {
            let index = registry.entries[left.raw() as usize].left.raw() as usize;
            registry.metadata[index].damage_provenance_owner_for_test(998);
        }
        assert!(private_nodes(&registry, root).is_ok());
        assert_eq!(
            store.fill(&registry, root, &mut || Ok(())),
            Err(ArtifactError::SuspectLedger.into())
        );
    }
}

#[test]
fn incremental_fill_revalidates_after_a_vector_replacement() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let initial = store.validation_reads_for_test();
    registry.metadata.replace(registry.metadata.clone());
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 3);
}

#[test]
fn incremental_fill_revalidates_after_constructing_a_replacement_container() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let initial = store.validation_reads_for_test();
    registry.metadata = RegistryVec::new(registry.identity.clone(), registry.metadata.clone());
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 3);
}

#[test]
fn incremental_fill_publishes_only_a_complete_validated_closure() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    registry.entries[left.raw() as usize].context = 998;
    for _ in 0..2 {
        assert_eq!(
            result(&registry, &store, root),
            Err(ArtifactError::SuspectLedger.into())
        );
    }
}

#[test]
fn incremental_fill_keeps_a_non_lower_parent_before_a_missing_sibling() {
    let (_session, _snapshot, mut registry, [_, _, root, keep]) = fixture();
    let joined = registry.compose(keep, root).unwrap();
    assert_ne!(joined, root);
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, joined).unwrap();
    registry.corrupt_dependency_for_test(root);
    registry.remove_entry_for_test(keep);
    assert_eq!(
        result(&registry, &store, joined),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_mutable_iteration_revokes_a_shared_ancestor() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    for (index, entry) in (&mut registry.entries).into_iter().enumerate() {
        if index == left.raw() as usize {
            entry.context = u32::MAX;
        }
    }
    assert_eq!(
        result(&registry, &store, root),
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
}

#[test]
fn incremental_fill_rejects_foreign_context_storage() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let mut other = ArtifactRegistry::default();
    let mut contexts = registry.contexts.clone();
    contexts[0].owner += 1;
    other.contexts.replace(contexts);
    registry.contexts = other.contexts;
    assert_eq!(registry.validation_revision(), None);
    assert_eq!(
        store.fill(&registry, root, &mut || Ok(())),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_rejects_foreign_metadata_storage() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let mut other = ArtifactRegistry::default();
    let mut metadata = registry.metadata.clone();
    metadata[registry.entries[left.raw() as usize].left.raw() as usize]
        .damage_provenance_owner_for_test(998);
    other.metadata.replace(metadata);
    registry.metadata = other.metadata;
    assert_eq!(registry.validation_revision(), None);
    assert_eq!(
        store.fill(&registry, root, &mut || Ok(())),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_binds_local_roots_to_one_registry() {
    let registry = ArtifactRegistry::default();
    let other = ArtifactRegistry::default();
    let store = AncestryStore::default();
    store
        .fill(&registry, ArtifactId::LOCAL, &mut || Ok(()))
        .unwrap();
    assert_eq!(
        store.fill(&other, ArtifactId::LOCAL, &mut || Ok(())),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn incremental_fill_reservation_preserves_validated_slots() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let initial = store.validation_reads_for_test();
    registry.reserve_leaves(128);
    registry.contexts.reserve(128);
    result(&registry, &store, root).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial);
}

#[test]
fn incremental_fill_polls_before_refilling_a_new_slot() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    let joined = registry.duplicate_entry_for_test(root);
    let mut selection_polls = 0;
    store
        .select_unvalidated(
            &registry,
            joined,
            registry.validation_revision(),
            &mut || {
                selection_polls += 1;
                Ok(())
            },
        )
        .unwrap();
    let initial = store.validation_reads_for_test();
    let mut polls = 0;
    let actual = store.fill(&registry, joined, &mut || {
        polls += 1;
        if polls == selection_polls + 2 {
            Err(crate::check_control::StopReason::Cancelled)
        } else {
            Ok(())
        }
    });
    assert_eq!(
        actual,
        Err(ArtifactInspectionError::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    );
    assert_eq!(store.validation_reads_for_test(), initial);
    result(&registry, &store, joined).unwrap();
    assert_eq!(store.validation_reads_for_test(), initial + 1);
}

#[derive(Default)]
struct FullCapture {
    identity: Option<Arc<RegistryIdentity>>,
    nodes: Vec<Option<ArtifactAncestryNode>>,
}

impl FullCapture {
    fn fill(
        &mut self,
        registry: &ArtifactRegistry,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(), ArtifactInspectionError> {
        let selected = registry.selected_roots([root], poll)?;
        match &self.identity {
            Some(identity) if !Arc::ptr_eq(identity, &registry.identity) => {
                return Err(ArtifactError::SuspectLedger.into());
            }
            None => self.identity = Some(registry.identity.clone()),
            Some(_) => {}
        }
        for id in selected {
            poll()?;
            let node = registry.ancestry_node(id)?;
            let raw = id.raw() as usize;
            if self.nodes.len() <= raw {
                self.nodes.resize_with(raw + 1, || None);
            }
            if let Some(known) = &self.nodes[raw] {
                if *known != node {
                    return Err(ArtifactError::SuspectLedger.into());
                }
            } else {
                self.nodes[raw] = Some(node);
            }
        }
        poll()?;
        Ok(())
    }
}

type Shape = Vec<Option<(u32, u32)>>;

fn model_registry(template: &ArtifactRegistry, shape: &Shape) -> ArtifactRegistry {
    let mut registry = ArtifactRegistry::default();
    registry.contexts.push(template.contexts[0].clone());
    registry.metadata.push(template.metadata[0].clone());
    for parents in shape {
        let (left, right) = parents.map_or((0, u32::MAX), |parents| parents);
        registry.entries.push(ArtifactEntry {
            left: ArtifactId::from_raw(left),
            right: ArtifactId::from_raw(right),
            context: 0,
        });
    }
    registry
}

fn copy_model_registry(registry: &ArtifactRegistry) -> ArtifactRegistry {
    let mut other = ArtifactRegistry::default();
    other.entries.replace(
        registry
            .entries
            .iter()
            .map(|entry| ArtifactEntry {
                left: entry.left,
                right: entry.right,
                context: entry.context,
            })
            .collect(),
    );
    other.contexts.replace(registry.contexts.clone());
    other.metadata.replace(registry.metadata.clone());
    other
}

fn model_event(registry: &mut ArtifactRegistry, event: usize) {
    let nodes = registry.entries.len();
    if event < nodes * 5 {
        let raw = event / 5;
        match event % 5 {
            0 => registry.entries[raw].context = u32::MAX,
            1 => registry.entries[raw].context = 998,
            2 => registry.entries[raw].left = ArtifactId::from_raw(998),
            3 => {
                registry.entries[raw].left = ArtifactId::from_raw(raw as u32);
                registry.entries[raw].right = ArtifactId::from_raw(raw as u32);
            }
            4 => {
                let mut context = registry.contexts[0].clone();
                context.owner += 1;
                registry.contexts.push(context);
                registry.entries[raw].context = 1;
            }
            _ => unreachable!(),
        }
        return;
    }
    match event - nodes * 5 {
        0 => registry.entries.replace(
            registry
                .entries
                .iter()
                .map(|entry| ArtifactEntry {
                    left: entry.left,
                    right: entry.right,
                    context: entry.context,
                })
                .collect(),
        ),
        1 => registry.contexts.replace(registry.contexts.clone()),
        2 => registry.metadata.replace(registry.metadata.clone()),
        3 => registry.entries.clear(),
        4 => registry.contexts.clear(),
        5 => registry.metadata.clear(),
        6 => registry.entries.truncate(nodes - 1),
        7 => registry.contexts.truncate(0),
        8 => registry.metadata.truncate(0),
        9 => {
            registry.metadata =
                RegistryVec::new(registry.identity.clone(), registry.metadata.clone())
        }
        10 => registry.entries = copy_model_registry(registry).entries,
        11 => registry.contexts = copy_model_registry(registry).contexts,
        12 => registry.metadata = copy_model_registry(registry).metadata,
        13 => *registry = copy_model_registry(registry),
        14 => {
            registry.quarantine(ArtifactError::AlienProvenanceOwner);
        }
        15 => registry.failure = Some(ArtifactError::AlienProvenanceOwner),
        16 => registry.capture = ArtifactCapture::Listed(Box::default()),
        17 => registry.entries = RegistryVec::new(registry.identity.clone(), Vec::new()),
        18 => registry.contexts = RegistryVec::new(registry.identity.clone(), Vec::new()),
        19 => registry.metadata = RegistryVec::new(registry.identity.clone(), Vec::new()),
        _ => unreachable!(),
    }
}

fn model_event_after_capture(
    registry: &mut ArtifactRegistry,
    event: usize,
    root: ArtifactId,
    store: &AncestryStore,
    full: &mut FullCapture,
) {
    let refresh = |registry: &ArtifactRegistry, full: &mut FullCapture| {
        store.fill(registry, root, &mut || Ok(())).unwrap();
        full.fill(registry, root, &mut || Ok(())).unwrap();
    };
    match event.checked_sub(registry.entries.len() * 5) {
        Some(17) => {
            let replacement = RegistryVec::new(registry.identity.clone(), Vec::new());
            refresh(registry, full);
            registry.entries = replacement;
        }
        Some(18) => {
            let replacement = RegistryVec::new(registry.identity.clone(), Vec::new());
            refresh(registry, full);
            registry.contexts = replacement;
        }
        Some(19) => {
            let replacement = RegistryVec::new(registry.identity.clone(), Vec::new());
            refresh(registry, full);
            registry.metadata = replacement;
        }
        _ => model_event(registry, event),
    }
}

fn assert_current_closures(store: &AncestryStore, registry: &ArtifactRegistry) {
    if registry.failure.is_some() || registry.shape() != JoinShape::Pairs {
        return;
    }
    let Some(revision) = registry.validation_revision() else {
        return;
    };
    let state = store.state.lock().unwrap();
    if !state.is_bound_to(registry) {
        return;
    }
    for (raw, &mark) in state.validated.iter().enumerate() {
        if mark != revision {
            continue;
        }
        let node = state.nodes[raw].as_ref().unwrap();
        assert!(registry
            .ancestry_node(ArtifactId::from_raw(raw as u32))
            .is_ok_and(|value| value == **node));
        if let ArtifactAncestrySource::Join(left, right) = node.source {
            for parent in [left, right] {
                assert!(parent.raw() < raw as u32);
                assert_eq!(state.validated.get(parent.raw() as usize), Some(&revision));
            }
        }
    }
}

fn stop_at(position: usize) -> impl FnMut() -> Result<(), crate::check_control::StopReason> {
    let mut polls = 0;
    move || {
        polls += 1;
        if position != 0 && polls >= position {
            Err(crate::check_control::StopReason::Cancelled)
        } else {
            Ok(())
        }
    }
}

fn model_shapes() -> Vec<Shape> {
    fn exhaustive(prefix: &mut Shape, shapes: &mut Vec<Shape>) {
        if !prefix.is_empty() {
            shapes.push(prefix.clone());
        }
        if prefix.len() == 4 {
            return;
        }
        let size = prefix.len() as u32;
        for parents in std::iter::once(None)
            .chain((0..size).flat_map(|left| (0..size).map(move |right| Some((left, right)))))
        {
            prefix.push(parents);
            exhaustive(prefix, shapes);
            prefix.pop();
        }
    }
    let mut shapes = Vec::new();
    exhaustive(&mut Vec::new(), &mut shapes);
    assert_eq!(shapes.len(), 113);
    let mut distinct = FxHashSet::default();
    let mut seed = 0x9e3779b97f4a7c15_u64;
    while distinct.len() < 1024 {
        let mut shape = vec![None];
        for raw in 1..6_u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let choice = (seed >> 32) % (1 + u64::from(raw * raw));
            shape.push((choice != 0).then(|| {
                let pair = choice as u32 - 1;
                (pair / raw, pair % raw)
            }));
        }
        if distinct.insert(shape.clone()) {
            shapes.push(shape);
        }
    }
    shapes
}

#[test]
fn incremental_fill_small_model_matches_private_full_capture() {
    let (_session, _snapshot, template, _) = fixture();
    let shapes = model_shapes();
    let mut comparisons = 0;
    let mut scenarios = 0;
    let mut event_cases = 0;
    for (shape_index, shape) in shapes.iter().enumerate() {
        let root = ArtifactId::from_raw(shape.len() as u32 - 1);
        let registry = model_registry(&template, shape);
        let mut initial_polls = 0;
        PrivateAncestry::capture_controlled(&registry, root, &mut || {
            initial_polls += 1;
            Ok(())
        })
        .unwrap();
        for event in 0..shape.len() * 5 + 20 {
            event_cases += 1;
            for first_stop in 0..=initial_polls {
                let mut registry = model_registry(&template, shape);
                let store = Arc::new(AncestryStore::default());
                let mut full = FullCapture::default();
                let actual = store
                    .capture_with_metadata(&registry, root, &mut stop_at(first_stop))
                    .map(|(_, metadata)| metadata);
                let expected = full
                    .fill(&registry, root, &mut stop_at(first_stop))
                    .and_then(|()| registry.metadata(root).map_err(Into::into));
                assert_eq!(
                    actual, expected,
                    "shape {shape_index} event {event} first stop {first_stop}"
                );
                assert_current_closures(&store, &registry);
                model_event_after_capture(&mut registry, event, root, &store, &mut full);
                let actual = store
                    .capture_with_metadata(&registry, root, &mut || Ok(()))
                    .map(|(_, metadata)| metadata);
                let expected = full
                    .fill(&registry, root, &mut || Ok(()))
                    .and_then(|()| registry.metadata(root).map_err(Into::into));
                assert_eq!(
                    actual, expected,
                    "shape {shape_index} event {event} resume {first_stop}"
                );
                assert_current_closures(&store, &registry);
                comparisons += 2;
                scenarios += 1;
            }
            let mut registry = model_registry(&template, shape);
            model_event(&mut registry, event);
            let mut second_polls = 0;
            let _ = PrivateAncestry::capture_controlled(&registry, root, &mut || {
                second_polls += 1;
                Ok(())
            });
            for second_stop in 0..=second_polls {
                let mut registry = model_registry(&template, shape);
                let store = Arc::new(AncestryStore::default());
                let mut full = FullCapture::default();
                store
                    .capture_with_metadata(&registry, root, &mut || Ok(()))
                    .unwrap();
                full.fill(&registry, root, &mut || Ok(())).unwrap();
                model_event_after_capture(&mut registry, event, root, &store, &mut full);
                let actual = store
                    .capture_with_metadata(&registry, root, &mut stop_at(second_stop))
                    .map(|(_, metadata)| metadata);
                let expected = full
                    .fill(&registry, root, &mut stop_at(second_stop))
                    .and_then(|()| registry.metadata(root).map_err(Into::into));
                assert_eq!(
                    actual, expected,
                    "shape {shape_index} event {event} second stop {second_stop}"
                );
                assert_current_closures(&store, &registry);
                let actual = store
                    .capture_with_metadata(&registry, root, &mut || Ok(()))
                    .map(|(_, metadata)| metadata);
                let expected = full
                    .fill(&registry, root, &mut || Ok(()))
                    .and_then(|()| registry.metadata(root).map_err(Into::into));
                assert_eq!(
                    actual, expected,
                    "shape {shape_index} event {event} retry {second_stop}"
                );
                assert_current_closures(&store, &registry);
                comparisons += 2;
                scenarios += 1;
            }
        }
    }
    eprintln!("small model: {} shapes, {event_cases} shape/event cases, {scenarios} stop scenarios, {comparisons} metadata/error comparisons, 0 disagreements", shapes.len());
}

#[test]
fn incremental_fill_rechecks_identity_after_a_reentrant_poll() {
    let (_session, _snapshot, template, _) = fixture();
    let registry = ArtifactRegistry::default();
    let other = model_registry(&template, &vec![None]);
    assert_eq!(registry.validation_revision(), other.validation_revision());
    let root = ArtifactId::from_raw(0);
    let store = AncestryStore::default();
    let mut polls = 0;
    let actual = store.fill(&registry, root, &mut || {
        polls += 1;
        if polls == 2 {
            store.fill(&other, root, &mut || Ok(())).unwrap();
        }
        Ok(())
    });
    let expected = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(root.raw()).into())
    );
    assert_eq!(actual, expected);
}

#[test]
fn incremental_metadata_small_model_matches_every_captured_root() {
    let (_session, _snapshot, template, _) = fixture();
    let mut comparisons = 0usize;
    let shapes = model_shapes();
    for shape in &shapes {
        for event in 0..shape.len() * 5 + 20 {
            let mut registry = model_registry(&template, shape);
            registry.metadata.replace(template.metadata.clone());
            let ids: Vec<_> = template
                .metadata
                .iter()
                .map(|meta| meta.provenance.as_slice()[0])
                .collect();
            for (raw, parents) in shape.iter().enumerate() {
                if parents.is_none() {
                    let mut metadata = template.metadata[raw % 3].clone();
                    let a = ids[raw % 3];
                    let b = ids[(raw + 1) % 3];
                    metadata.provenance.ids = match raw % 4 {
                        0 => AssertionSupport::Many(Arc::new(vec![b, a, b, a])),
                        1 => AssertionSupport::One(b),
                        2 => AssertionSupport::Empty,
                        _ => AssertionSupport::Many(Arc::new(vec![ids[2], ids[0], ids[1]])),
                    };
                    let index = registry.metadata.len();
                    registry.metadata.push(metadata);
                    registry.entries[raw].left = ArtifactId::from_raw(index as u32);
                }
            }
            let store = Arc::new(AncestryStore::default());
            let mut full = FullCapture::default();
            for changed in [false, true] {
                if changed {
                    let root = ArtifactId::from_raw(shape.len() as u32 - 1);
                    model_event_after_capture(&mut registry, event, root, &store, &mut full);
                }
                for raw in 0..shape.len() {
                    let root = ArtifactId::from_raw(raw as u32);
                    let actual = store
                        .capture_with_metadata(&registry, root, &mut || Ok(()))
                        .map(|(_, metadata)| metadata);
                    let expected = full
                        .fill(&registry, root, &mut || Ok(()))
                        .and_then(|()| registry.metadata(root).map_err(Into::into));
                    assert_eq!(
                        actual, expected,
                        "shape {shape:?} event {event} changed {changed} root {raw}"
                    );
                    if let Ok(metadata) = actual {
                        assert_eq!(
                            metadata,
                            PrivateAncestry::capture(&registry, root)
                                .unwrap()
                                .metadata(root)
                                .unwrap()
                        );
                    }
                    comparisons += 1;
                }
            }
        }
    }
    eprintln!(
        "all-root metadata model: {} shapes, {comparisons} scenarios, 0 disagreements",
        shapes.len()
    );
}

#[test]
fn incremental_metadata_deep_and_wide_dags_match_every_root() {
    let (_session, _snapshot, template, _) = fixture();
    let mut deep = vec![None; 3];
    for raw in 3..1024 {
        deep.push(Some((raw - 1, raw % 3)));
    }
    let mut wide = vec![None; 3];
    wide.extend((0..128).map(|index| Some((index % 3, (index + 1) % 3))));
    for parent in 3..131 {
        wide.push(Some((wide.len() as u32 - 1, parent)));
    }
    let mut comparisons = 0;
    for shape in [deep, wide] {
        let mut registry = model_registry(&template, &shape);
        registry.metadata.replace(template.metadata.clone());
        for raw in 0..3 {
            registry.entries[raw].left = ArtifactId::from_raw(raw as u32);
        }
        let store = Arc::new(AncestryStore::default());
        for raw in (0..shape.len()).rev() {
            let root = ArtifactId::from_raw(raw as u32);
            let (_, metadata) = store
                .capture_with_metadata(&registry, root, &mut || Ok(()))
                .unwrap();
            assert_eq!(
                metadata,
                PrivateAncestry::capture(&registry, root)
                    .unwrap()
                    .metadata(root)
                    .unwrap()
            );
            assert_eq!(metadata, registry.metadata(root).unwrap());
            comparisons += 1;
        }
        assert_eq!(
            store.state.lock().unwrap().support_computations,
            shape.len()
        );
    }
    eprintln!("deep/wide metadata: {comparisons} scenarios, 0 disagreements");
}

#[test]
fn incremental_fill_revalidates_a_delayed_same_identity_wrapper_swap() {
    let (_session, _snapshot, template, _) = fixture();
    let mut registry = model_registry(&template, &vec![None]);
    let mut replacement = RegistryVec::new(registry.identity.clone(), Vec::new());
    let root = ArtifactId::from_raw(0);
    let store = Arc::new(AncestryStore::default());
    result(&registry, &store, root).unwrap();
    std::mem::swap(&mut registry.metadata, &mut replacement);
    let expected = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(expected, Err(ArtifactError::SuspectLedger.into()));
    assert_eq!(store.fill(&registry, root, &mut || Ok(())), expected);
}

#[test]
fn incremental_fill_does_not_publish_into_a_reentrant_container_binding() {
    let (_session, _snapshot, template, _) = fixture();
    let registry = model_registry(&template, &vec![None, None]);
    let mut other = model_registry(&template, &vec![None]);
    other.identity = registry.identity.clone();
    other.entries = RegistryVec::new(
        other.identity.clone(),
        other
            .entries
            .iter()
            .map(|entry| ArtifactEntry {
                left: entry.left,
                right: entry.right,
                context: entry.context,
            })
            .collect(),
    );
    other.contexts = RegistryVec::new(other.identity.clone(), other.contexts.clone());
    other.metadata = RegistryVec::new(other.identity.clone(), other.metadata.clone());
    let store = Arc::new(AncestryStore::default());
    let mut polls = 0;
    store
        .fill(&registry, ArtifactId::from_raw(1), &mut || {
            polls += 1;
            if polls == 2 {
                result(&other, &store, ArtifactId::from_raw(0)).unwrap();
            }
            Ok(())
        })
        .unwrap();
    let root = ArtifactId::from_raw(1);
    let expected = PrivateAncestry::capture(&other, root).map(|_| ());
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(root.raw()).into())
    );
    assert_eq!(store.fill(&other, root, &mut || Ok(())), expected);
}

#[test]
fn incremental_fill_retains_only_completed_prefix_marks_after_a_stop() {
    for stop in 1..=13 {
        let (_session, _snapshot, mut registry, [_, _, root, keep]) = fixture();
        let joined = registry.compose(keep, root).unwrap();
        let store = Arc::new(AncestryStore::default());
        let actual = store
            .capture(&registry, joined, &mut stop_at(stop))
            .map(|_| ());
        let expected =
            PrivateAncestry::capture_controlled(&registry, joined, &mut stop_at(stop)).map(|_| ());
        assert_eq!(actual, expected, "stop at poll {stop}");
        assert_eq!(
            actual,
            Err(ArtifactInspectionError::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        );
        let unrefilled = if stop <= 8 { 5 } else { 13 - stop };
        let before = store.validation_reads_for_test();
        result(&registry, &store, joined).unwrap();
        assert_eq!(
            store.validation_reads_for_test() - before,
            unrefilled,
            "completed prefix at stop {stop}"
        );
        let before = store.validation_reads_for_test();
        registry.entries.as_mut_slice();
        result(&registry, &store, joined).unwrap();
        assert_eq!(store.validation_reads_for_test() - before, 5);
    }
}

fn compared_support(
    registry: &ArtifactRegistry,
    root: ArtifactId,
    cached: bool,
) -> Result<Result<Vec<AssertionId>, ArtifactError>, ()> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        registry.entry(root)?;
        if cached {
            super::super::persistent_support::read(
                &registry.entries,
                &registry.metadata,
                None,
                registry.capture.live_entries(),
                root,
                registry.validation_revision().map(|_| {
                    (
                        registry.identity.support_memo(),
                        registry.validation_containers(),
                    )
                }),
            )
            .map(|ids| ids.as_slice().to_vec())
        } else {
            ArtifactRegistry::persistent_support(
                &registry.entries,
                &registry.metadata,
                None,
                registry.capture.live_entries(),
                root,
            )
        }
    }))
    .map_err(|_| ())
}

#[test]
fn incremental_registry_support_matches_walk_after_every_model_event() {
    let (_session, _snapshot, template, _) = fixture();
    let shapes = model_shapes();
    let mut comparisons = 0;
    let mut panics = 0;
    for (shape_index, shape) in shapes.iter().enumerate() {
        for event in 0..shape.len() * 5 + 20 {
            let mut registry = model_registry(&template, shape);
            registry.metadata.replace(template.metadata.clone());
            for (raw, parents) in shape.iter().enumerate() {
                if parents.is_none() {
                    registry.entries[raw].left = ArtifactId::from_raw((raw % 3) as u32);
                }
            }
            let mut delayed = match event.checked_sub(shape.len() * 5) {
                Some(17) => Some((
                    Some(RegistryVec::new(registry.identity.clone(), Vec::new())),
                    None,
                    None,
                )),
                Some(18) => Some((
                    None,
                    Some(RegistryVec::new(registry.identity.clone(), Vec::new())),
                    None,
                )),
                Some(19) => Some((
                    None,
                    None,
                    Some(RegistryVec::new(registry.identity.clone(), Vec::new())),
                )),
                _ => None,
            };
            for changed in [false, true] {
                if changed {
                    if let Some((entries, contexts, metadata)) = delayed.take() {
                        if let Some(entries) = entries {
                            registry.entries = entries;
                        }
                        if let Some(contexts) = contexts {
                            registry.contexts = contexts;
                        }
                        if let Some(metadata) = metadata {
                            registry.metadata = metadata;
                        }
                    } else {
                        model_event(&mut registry, event);
                    }
                }
                for raw in 0..shape.len() {
                    let id = ArtifactId::from_raw(raw as u32);
                    let expected = compared_support(&registry, id, false);
                    let actual = compared_support(&registry, id, true);
                    assert_eq!(
                        actual, expected,
                        "shape {shape_index} event {event} changed {changed} root {raw}"
                    );
                    panics += usize::from(expected.is_err());
                    comparisons += 1;
                }
            }
        }
    }
    eprintln!("registry support model: {} shapes, {comparisons} scenarios, {panics} matching walk panics, 0 disagreements", shapes.len());
}
