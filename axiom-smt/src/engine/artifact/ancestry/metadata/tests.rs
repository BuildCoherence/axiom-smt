use super::*;
use crate::engine::artifact::ancestry::tests::fixture;

fn captured(
    registry: &ArtifactRegistry,
    store: &Arc<AncestryStore>,
    root: ArtifactId,
) -> ArtifactMeta {
    let (_, metadata) = store
        .capture_with_metadata(registry, root, &mut || Ok(()))
        .unwrap();
    let fresh = PrivateAncestry::capture(registry, root).unwrap();
    assert_eq!(metadata, fresh.metadata(root).unwrap());
    assert_eq!(metadata, registry.metadata(root).unwrap());
    metadata
}

#[test]
fn support_summary_unites_both_parents_in_dependency_order() {
    let (_session, _snapshot, registry, [left, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let metadata = captured(&registry, &store, root);
    assert_eq!(metadata.provenance.as_slice().len(), 2);
    for parent in [left, right] {
        assert!(metadata
            .provenance
            .as_slice()
            .contains(&registry.metadata(parent).unwrap().provenance.as_slice()[0]));
    }
}

#[test]
fn support_summary_reads_only_its_roots_closure() {
    let (_session, _snapshot, mut registry, [left, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let wide = registry.compose(root, keep).unwrap();
    captured(&registry, &store, wide);
    captured(&registry, &store, root);
    captured(&registry, &store, keep);
    captured(&registry, &store, left);
    assert_eq!(
        store
            .summarized_metadata(root)
            .unwrap()
            .provenance
            .as_slice()
            .len(),
        2
    );
}

#[test]
fn support_summary_uses_the_join_context_and_ignores_leaf_owners() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let mut private = PrivateAncestry::capture(&registry, root).unwrap();
    let root_node = private
        .nodes
        .iter_mut()
        .find(|node| node.id == root)
        .unwrap();
    root_node.context.owner = root_node.context.owner.wrapping_add(1);
    root_node.context.validity = ValidityContext::Local;
    root_node.context.guards = PhysicalGuards::new(vec![Lit(1), Lit(3)]).unwrap();
    let store = Arc::new(AncestryStore::default());
    for node in &private.nodes {
        store.admit(node.clone()).unwrap();
    }
    assert_eq!(
        store.summarized_metadata(root).unwrap(),
        private.metadata(root).unwrap()
    );
}

#[test]
fn support_summary_keeps_leaf_metadata_and_normalizes_join_ids() {
    let (_session, _snapshot, mut registry, [left, right, root, _]) = fixture();
    let mut leaf = registry.metadata(left).unwrap();
    let a = leaf.provenance.as_slice()[0];
    let b = registry.metadata(right).unwrap().provenance.as_slice()[0];
    leaf.provenance.ids = AssertionSupport::Many(Arc::new(vec![b, a, b, a]));
    let metadata_index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata.as_mut_slice()[metadata_index] = leaf.clone();
    let store = Arc::new(AncestryStore::default());
    assert_eq!(captured(&registry, &store, left), leaf);
    assert_eq!(
        captured(&registry, &store, root).provenance.as_slice(),
        &[a, b]
    );
}

#[test]
fn support_summary_computes_each_reached_slot_once() {
    let (_session, _snapshot, mut registry, [_, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    assert_eq!(store.state.lock().unwrap().support_computations, 3);
    captured(&registry, &store, root);
    assert_eq!(store.state.lock().unwrap().support_computations, 3);
    let joined = registry.compose(root, keep).unwrap();
    captured(&registry, &store, joined);
    assert_eq!(store.state.lock().unwrap().support_computations, 5);
    captured(&registry, &store, keep);
    assert_eq!(store.state.lock().unwrap().support_computations, 5);
}

#[test]
fn support_summary_requires_a_current_fill_after_a_tombstone() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    registry.remove_entry_for_test(left);
    let result = store
        .capture_with_metadata(&registry, root, &mut || Ok(()))
        .map(|_| ());
    assert_eq!(
        result,
        PrivateAncestry::capture(&registry, root).map(|_| ())
    );
    assert_eq!(
        result,
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
}

#[test]
fn support_summary_requires_a_current_fill_after_a_failure() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    registry.failure = Some(ArtifactError::AlienProvenanceOwner);
    let result = store
        .capture_with_metadata(&registry, root, &mut || Ok(()))
        .map(|_| ());
    assert_eq!(
        result,
        PrivateAncestry::capture(&registry, root).map(|_| ())
    );
    assert_eq!(result, Err(ArtifactError::AlienProvenanceOwner.into()));
}

#[test]
fn support_summary_cannot_cross_a_registry_identity() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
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
    assert_eq!(
        PrivateAncestry::capture(&registry, root)
            .unwrap()
            .metadata(root)
            .unwrap(),
        PrivateAncestry::capture(&other, root)
            .unwrap()
            .metadata(root)
            .unwrap()
    );
    assert_eq!(
        store
            .capture_with_metadata(&other, root, &mut || Ok(()))
            .map(|_| ()),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn support_summary_keeps_the_fill_poll_trace_and_partial_fill_recovery() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    for warm in [false, true] {
        for stop in 1..16 {
            let shared = Arc::new(AncestryStore::default());
            let reference = Arc::new(AncestryStore::default());
            if warm {
                captured(&registry, &shared, root);
                reference.capture(&registry, root, &mut || Ok(())).unwrap();
            }
            let mut shared_polls = 0;
            let mut reference_polls = 0;
            let result = shared
                .capture_with_metadata(&registry, root, &mut || {
                    shared_polls += 1;
                    if shared_polls >= stop {
                        Err(crate::check_control::StopReason::Cancelled)
                    } else {
                        Ok(())
                    }
                })
                .map(|(_, metadata)| metadata);
            let fresh = reference
                .capture(&registry, root, &mut || {
                    reference_polls += 1;
                    if reference_polls >= stop {
                        Err(crate::check_control::StopReason::Cancelled)
                    } else {
                        Ok(())
                    }
                })
                .and_then(|_| {
                    registry
                        .metadata(root)
                        .map_err(ArtifactInspectionError::from)
                });
            assert_eq!(result, fresh);
            assert_eq!(shared_polls, reference_polls);
            captured(&registry, &shared, root);
        }
    }
}

#[test]
fn support_summary_requires_a_current_fill_after_a_delayed_container_swap() {
    let (_session, _snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    let replacement = RegistryVec::new(registry.identity.clone(), Vec::new());
    captured(&registry, &store, root);
    let revision = registry.validation_revision();
    registry.metadata = replacement;
    assert_eq!(registry.validation_revision(), revision);
    let result = store.capture_with_metadata(&registry, root, &mut || Ok(()));
    let expected = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(result.map(|_| ()), expected);
    assert_eq!(expected, Err(ArtifactError::SuspectLedger.into()));
}

#[test]
fn support_summary_local_root_preserves_the_reader_error_and_every_poll() {
    let (_session, _snapshot, registry, _) = fixture();
    for stop in 0..=5 {
        let store = Arc::new(AncestryStore::default());
        let reference = Arc::new(AncestryStore::default());
        let mut actual_polls = 0;
        let mut expected_polls = 0;
        let result = store
            .capture_with_metadata(&registry, ArtifactId::LOCAL, &mut || {
                actual_polls += 1;
                if stop != 0 && actual_polls >= stop {
                    Err(crate::check_control::StopReason::Cancelled)
                } else {
                    Ok(())
                }
            })
            .map(|(_, metadata)| metadata);
        let expected = reference
            .capture(&registry, ArtifactId::LOCAL, &mut || {
                expected_polls += 1;
                if stop != 0 && expected_polls >= stop {
                    Err(crate::check_control::StopReason::Cancelled)
                } else {
                    Ok(())
                }
            })
            .and_then(|_| registry.metadata(ArtifactId::LOCAL).map_err(Into::into));
        assert_eq!(result, expected);
        assert_eq!(actual_polls, expected_polls);
    }
}

#[test]
fn support_summary_returns_a_leafs_metadata_without_its_separate_context() {
    let (_session, _snapshot, mut registry, [left, _, _, _]) = fixture();
    let original = registry.metadata(left).unwrap();
    registry.contexts[0].guards = PhysicalGuards::new(vec![Lit(7)]).unwrap();
    let store = Arc::new(AncestryStore::default());
    assert_eq!(captured(&registry, &store, left), original);
}

#[test]
fn support_summary_shares_a_containing_left_parents_storage() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    registry.admission = ArtifactAdmission::default();
    let wide = registry.compose(root, keep).unwrap();
    let repeated = registry.compose(wide, left).unwrap();
    assert_ne!(repeated, wide);
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, repeated);
    let state = store.state.lock().unwrap();
    let parent = state.supports[wide.raw() as usize].as_ref().unwrap();
    let child = state.supports[repeated.raw() as usize].as_ref().unwrap();
    assert_eq!(parent.as_slice().len(), 3);
    assert!(matches!(parent, AssertionSupport::Many(_)));
    assert!(parent.shares_storage(child));
    assert!(child
        .as_slice()
        .contains(&registry.metadata(right).unwrap().provenance.as_slice()[0]));
}

#[test]
fn support_summary_refuses_a_foreign_registry_with_equal_revisions() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let mut other = ArtifactRegistry::default();
    for context in registry.contexts.iter() {
        other.contexts.push(context.clone());
    }
    for metadata in registry.metadata.iter() {
        other.metadata.push(metadata.clone());
    }
    for entry in registry.entries.iter() {
        other.entries.push(ArtifactEntry {
            left: entry.left,
            right: entry.right,
            context: entry.context,
        });
    }
    while other.validation_revision() < registry.validation_revision() {
        let _ = other.contexts.as_mut_slice();
    }
    assert_eq!(other.validation_revision(), registry.validation_revision());
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    assert_eq!(
        store
            .capture_with_metadata(&other, root, &mut || Ok(()))
            .map(|_| ()),
        Err(ArtifactError::SuspectLedger.into())
    );
    captured(&registry, &store, root);
}

#[test]
fn support_summary_shares_a_containing_right_parents_storage() {
    let (_session, _snapshot, mut registry, [left, _, root, keep]) = fixture();
    registry.admission = ArtifactAdmission::default();
    let wide = registry.compose(root, keep).unwrap();
    let repeated = registry.compose(left, wide).unwrap();
    assert_ne!(repeated, wide);
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, repeated);
    let state = store.state.lock().unwrap();
    let parent = state.supports[wide.raw() as usize].as_ref().unwrap();
    let child = state.supports[repeated.raw() as usize].as_ref().unwrap();
    assert_eq!(parent.as_slice().len(), 3);
    assert!(matches!(parent, AssertionSupport::Many(_)));
    assert!(parent.shares_storage(child));
}

#[test]
fn support_summary_shares_a_normalized_leafs_storage() {
    let (_session, _snapshot, mut registry, [left, right, _, keep]) = fixture();
    let mut leaf = registry.metadata(left).unwrap();
    let mut ids = vec![
        leaf.provenance.as_slice()[0],
        registry.metadata(right).unwrap().provenance.as_slice()[0],
        registry.metadata(keep).unwrap().provenance.as_slice()[0],
    ];
    ids.sort_unstable();
    ids.reserve(32);
    leaf.provenance.ids = AssertionSupport::Many(Arc::new(ids));
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata[index] = leaf.clone();
    let store = Arc::new(AncestryStore::default());
    assert_eq!(captured(&registry, &store, left), leaf);
    let state = store.state.lock().unwrap();
    let support = state.supports[left.raw() as usize].as_ref().unwrap();
    assert!(support.shares_storage(&leaf.provenance.ids));
}

#[test]
fn support_summary_copies_and_compacts_an_unsorted_leaf_without_changing_it() {
    let (_session, _snapshot, mut registry, [left, right, _, keep]) = fixture();
    let mut leaf = registry.metadata(left).unwrap();
    let a = leaf.provenance.as_slice()[0];
    let b = registry.metadata(right).unwrap().provenance.as_slice()[0];
    let c = registry.metadata(keep).unwrap().provenance.as_slice()[0];
    let mut ids = Vec::with_capacity(64);
    ids.extend([c, b, a, c, b]);
    leaf.provenance.ids = AssertionSupport::Many(Arc::new(ids));
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata[index] = leaf.clone();
    let store = Arc::new(AncestryStore::default());
    assert_eq!(captured(&registry, &store, left), leaf);
    let state = store.state.lock().unwrap();
    let support = state.supports[left.raw() as usize].as_ref().unwrap();
    let mut expected = vec![a, b, c];
    expected.sort_unstable();
    assert_eq!(support.as_slice(), expected);
    assert!(!support.shares_storage(&leaf.provenance.ids));
    let AssertionSupport::Many(ids) = support else {
        panic!("three assertions require a support buffer");
    };
    assert_eq!(ids.capacity(), ids.len());
    assert_eq!(leaf.provenance.as_slice(), &[c, b, a, c, b]);
}

#[test]
fn support_summary_deduplicates_a_sorted_leaf_with_a_repeated_id() {
    let (_session, _snapshot, mut registry, [left, right, _, _]) = fixture();
    let mut leaf = registry.metadata(left).unwrap();
    let a = leaf.provenance.as_slice()[0];
    let b = registry.metadata(right).unwrap().provenance.as_slice()[0];
    let (low, high) = (a.min(b), a.max(b));
    leaf.provenance.ids = AssertionSupport::Many(Arc::new(vec![low, low, high]));
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata[index] = leaf.clone();
    let store = Arc::new(AncestryStore::default());
    assert_eq!(captured(&registry, &store, left), leaf);
    let state = store.state.lock().unwrap();
    let support = state.supports[left.raw() as usize].as_ref().unwrap();
    assert_eq!(support.as_slice(), &[low, high]);
    assert!(!support.shares_storage(&leaf.provenance.ids));
}

#[test]
fn support_summary_publishes_a_new_union_with_exact_capacity() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    let mut left_meta = registry.metadata(left).unwrap();
    let mut right_meta = registry.metadata(right).unwrap();
    let a = left_meta.provenance.as_slice()[0];
    let b = right_meta.provenance.as_slice()[0];
    let c = registry.metadata(keep).unwrap().provenance.as_slice()[0];
    left_meta.provenance.ids = AssertionSupport::Two([a, b]);
    right_meta.provenance.ids = AssertionSupport::Two([b, c]);
    let left_index = registry.entries[left.raw() as usize].left.raw() as usize;
    let right_index = registry.entries[right.raw() as usize].left.raw() as usize;
    registry.metadata[left_index] = left_meta;
    registry.metadata[right_index] = right_meta;
    let store = Arc::new(AncestryStore::default());
    captured(&registry, &store, root);
    let state = store.state.lock().unwrap();
    let support = state.supports[root.raw() as usize].as_ref().unwrap();
    assert_eq!(support.as_slice(), &[a, b, c]);
    let AssertionSupport::Many(ids) = support else {
        panic!("three assertions require a support buffer");
    };
    assert_eq!(ids.capacity(), ids.len());
}

#[test]
fn support_summary_keeps_join_metadata_canonical_for_small_leaf_buffers() {
    let (_session, _snapshot, template, [left, right, root, _]) = fixture();
    let a = template.metadata(left).unwrap().provenance.as_slice()[0];
    let b = template.metadata(right).unwrap().provenance.as_slice()[0];
    for ids in [vec![a], vec![a, b]] {
        let mut registry = ArtifactRegistry::default();
        registry.entries.replace(
            template
                .entries
                .iter()
                .map(|entry| ArtifactEntry {
                    left: entry.left,
                    right: entry.right,
                    context: entry.context,
                })
                .collect(),
        );
        registry.contexts.replace(template.contexts.clone());
        registry.metadata.replace(template.metadata.clone());
        let mut leaf = registry.metadata(left).unwrap();
        leaf.provenance.ids = AssertionSupport::Many(Arc::new(ids));
        for parent in [left, right] {
            let index = registry.entries[parent.raw() as usize].left.raw() as usize;
            registry.metadata[index] = leaf.clone();
        }
        let store = Arc::new(AncestryStore::default());
        captured(&registry, &store, root);
        let state = store.state.lock().unwrap();
        for id in [left, right, root] {
            assert!(state.supports[id.raw() as usize]
                .as_ref()
                .unwrap()
                .shares_storage(&leaf.provenance.ids));
        }
    }
}
