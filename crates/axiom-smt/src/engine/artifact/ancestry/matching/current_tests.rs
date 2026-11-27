use super::*;
use crate::check_control::CheckControl;
use crate::engine::artifact::ancestry::equality_tests::growing_registry;
use crate::engine::artifact::ancestry::tests::fixture;
use crate::query::{CancellationToken, CheckLimits};

fn current(
    registry: &ArtifactRegistry,
    ancestry: &ArtifactAncestry,
) -> Result<bool, ArtifactInspectionError> {
    AncestryMatchingPass::new(registry)
        .matches_current(ancestry, &CheckControl::new(&CheckLimits::default()))
}

#[test]
fn current_matching_is_bounded_for_growing_captured_contexts() {
    for assertions in [1, 8, 64, 512] {
        let (registry, root) = growing_registry(assertions);
        let ancestry = Arc::new(AncestryStore::default())
            .capture(&registry, root, &mut || Ok(()))
            .unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut pass = AncestryMatchingPass::new(&registry);
        let visits = count_node_visits_for_test(|| {
            for _ in 0..32 {
                assert_eq!(pass.matches_current(&ancestry, &control), Ok(true));
            }
        });
        assert_eq!(visits, 0, "assertions={assertions}");
        assert_eq!(pass.comparisons_for_test(), 0, "assertions={assertions}");
        assert!(pass.stores.is_empty(), "assertions={assertions}");
    }
}

#[test]
fn native_capture_publishes_the_same_current_validation_proof() {
    for assertions in [1, 8, 64, 512] {
        let (registry, root) = growing_registry(assertions);
        let ancestry = CapturePass::new(&registry).capture(root).unwrap();
        let mut pass = AncestryMatchingPass::new(&registry);
        assert_eq!(
            pass.matches_current(&ancestry, &CheckControl::new(&CheckLimits::default())),
            Ok(true)
        );
        assert_eq!(pass.comparisons_for_test(), 0, "assertions={assertions}");
        assert!(pass.stores.is_empty(), "assertions={assertions}");
    }
}

#[test]
fn current_matching_observes_cancellation_before_a_positive_proof() {
    let (_, _, registry, [_, _, root, _]) = fixture();
    let ancestry = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let limits = CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    };
    assert_eq!(
        AncestryMatchingPass::new(&registry)
            .matches_current(&ancestry, &CheckControl::new(&limits)),
        Err(crate::check_control::StopReason::Cancelled.into())
    );
}

fn changed_physical_value(change: usize) {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    let ancestry = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    match change {
        0 => registry.replace_leaf_ancestry_for_test(left, keep),
        1 => registry.remove_entry_for_test(left),
        2 => registry.entries[root.raw() as usize].left = right,
        3 => registry.entries[root.raw() as usize].right = left,
        4..=6 => {
            let index = registry.entries[left.raw() as usize].context as usize;
            match change {
                4 => {
                    registry.contexts[index].owner = registry.contexts[index].owner.wrapping_add(1)
                }
                5 => registry.contexts[index].validity = ValidityContext::Local,
                6 => registry.contexts[index].guards = PhysicalGuards::new(vec![Lit(1)]).unwrap(),
                _ => unreachable!(),
            }
        }
        7..=10 => {
            let index = registry.entries[left.raw() as usize].left.raw() as usize;
            let metadata = &mut registry.metadata[index];
            match change {
                7 => metadata.discipline = PassDiscipline::Local,
                8 => metadata.provenance.owner = metadata.provenance.owner.wrapping_add(1),
                9 => metadata.validity = ValidityContext::Local,
                10 => metadata.guards = PhysicalGuards::new(vec![Lit(1)]).unwrap(),
                _ => unreachable!(),
            }
        }
        11 => registry.failure = Some(ArtifactError::AlienProvenanceOwner),
        12 => registry.capture = ArtifactCapture::Listed(Box::default()),
        _ => unreachable!(),
    }
    let expected = ancestry.matches(&registry, &mut || Ok(()));
    assert_ne!(expected, Ok(true), "change={change}");
    assert_eq!(current(&registry, &ancestry), expected, "change={change}");
}

#[test]
fn current_matching_detects_leaf_support() {
    changed_physical_value(0);
}

#[test]
fn current_matching_detects_removed_node() {
    changed_physical_value(1);
}

#[test]
fn current_matching_detects_left_parent() {
    changed_physical_value(2);
}

#[test]
fn current_matching_detects_right_parent() {
    changed_physical_value(3);
}

#[test]
fn current_matching_detects_context_owner() {
    changed_physical_value(4);
}

#[test]
fn current_matching_detects_context_validity() {
    changed_physical_value(5);
}

#[test]
fn current_matching_detects_context_guards() {
    changed_physical_value(6);
}

#[test]
fn current_matching_detects_leaf_discipline() {
    changed_physical_value(7);
}

#[test]
fn current_matching_detects_leaf_owner() {
    changed_physical_value(8);
}

#[test]
fn current_matching_detects_leaf_validity() {
    changed_physical_value(9);
}

#[test]
fn current_matching_detects_leaf_guards() {
    changed_physical_value(10);
}

#[test]
fn current_matching_detects_quarantine() {
    changed_physical_value(11);
}

#[test]
fn current_matching_detects_join_shape() {
    changed_physical_value(12);
}

#[test]
fn current_matching_qualifies_each_container_and_the_registry_identity() {
    for container in 0..3 {
        let (_, _, mut registry, [left, _, root, keep]) = fixture();
        let store = Arc::new(AncestryStore::default());
        let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
        let entries = RegistryVec::new(
            registry.identity.clone(),
            registry
                .entries
                .iter()
                .map(|e| ArtifactEntry {
                    left: e.left,
                    right: e.right,
                    context: e.context,
                })
                .collect(),
        );
        let contexts = RegistryVec::new(registry.identity.clone(), registry.contexts.clone());
        let mut values = registry.metadata.clone();
        let index = registry.entries[left.raw() as usize].left.raw() as usize;
        values[index] = registry.metadata(keep).unwrap();
        let metadata = RegistryVec::new(registry.identity.clone(), values);
        store.capture(&registry, root, &mut || Ok(())).unwrap();
        let revision = registry.validation_revision();
        match container {
            0 => registry.entries = entries,
            1 => registry.contexts = contexts,
            2 => registry.metadata = metadata,
            _ => unreachable!(),
        }
        assert_eq!(registry.validation_revision(), revision);
        let expected = ancestry.matches(&registry, &mut || Ok(()));
        assert_eq!(current(&registry, &ancestry), expected);
        let mut pass = AncestryMatchingPass::new(&registry);
        pass.matches_current(&ancestry, &CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert!(!pass.stores.is_empty(), "container={container}");
    }
    let (_, _, mut registry, [_, _, root, _]) = fixture();
    let ancestry = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    registry.identity = Arc::new(RegistryIdentity::default());
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(
        pass.matches_current(&ancestry, &CheckControl::new(&CheckLimits::default())),
        Ok(true)
    );
    assert!(!pass.stores.is_empty());
}

#[test]
fn failed_native_capture_does_not_publish_an_invalid_parent_or_root() {
    let (_, _, mut registry, [left, _, root, _]) = fixture();
    registry.remove_entry_for_test(left);
    let mut pass = CapturePass::new(&registry);
    assert!(pass.capture(root).is_err());
    assert!(!pass.store.ancestry(left).is_current_in(&registry));
    assert!(!pass.store.ancestry(root).is_current_in(&registry));
}

#[test]
fn current_matching_preserves_retirement_errors_and_local_roots() {
    let (_, snapshot, mut registry, [left, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let local = store
        .capture(&registry, ArtifactId::LOCAL, &mut || Ok(()))
        .unwrap();
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let expected = ancestry.matches(&registry, &mut || Ok(()));
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
    assert_eq!(current(&registry, &ancestry), expected);
    registry.failure = Some(ArtifactError::AlienProvenanceOwner);
    assert_eq!(current(&registry, &local), Ok(true));
}

#[test]
fn current_matching_keeps_private_owned_and_unvalidated_fallbacks() {
    let (_, _, registry, [left, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    for change in 0..5 {
        let mut changed = ancestry.clone();
        let ArtifactAncestry::Shared {
            root: changed_root,
            private,
            ..
        } = &mut changed
        else {
            unreachable!()
        };
        let mut nodes = super::super::tests::private_nodes(&registry, root).unwrap();
        match change {
            0 => nodes[0].id = keep,
            1 => {
                nodes.remove(0);
            }
            2 => nodes.push(registry.ancestry_node(keep).unwrap()),
            3 => nodes[0].source = registry.ancestry_node(keep).unwrap().source,
            4 => *changed_root = left,
            _ => unreachable!(),
        }
        *private = Some(PrivateAncestry {
            nodes: nodes.into_boxed_slice(),
        });
        assert_eq!(
            current(&registry, &changed),
            changed.matches(&registry, &mut || Ok(())),
            "change={change}"
        );
    }
    let mut owned = registry.capture_ancestry(root).unwrap();
    assert_eq!(current(&registry, &owned), Ok(true));
    let ArtifactAncestry::Owned { nodes } = &mut owned else {
        unreachable!()
    };
    nodes[0].source = registry.ancestry_node(keep).unwrap().source;
    assert_eq!(current(&registry, &owned), Ok(false));
    let bare = Arc::new(AncestryStore::default());
    bare.bind(&registry).unwrap();
    for node in super::super::tests::private_nodes(&registry, root).unwrap() {
        bare.admit(node).unwrap();
    }
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(
        pass.matches_current(
            &bare.ancestry(root),
            &CheckControl::new(&CheckLimits::default())
        ),
        Ok(true)
    );
    assert!(!pass.stores.is_empty());
}

#[test]
fn current_matching_misses_keep_the_original_first_refusal_poll() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    for missing in [false, true] {
        let (_, _, mut registry, [left, _, root, keep]) = fixture();
        let ancestry = Arc::new(AncestryStore::default())
            .capture(&registry, root, &mut || Ok(()))
            .unwrap();
        if missing {
            registry.remove_entry_for_test(left);
        } else {
            registry.replace_leaf_ancestry_for_test(left, keep);
        }
        let limits = CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        };
        let make_control = || {
            let reads = Rc::new(Cell::new(0));
            CheckControl::with_test_clock(&limits, move || {
                let read = reads.get() + 1;
                reads.set(read);
                if read == 1 {
                    Duration::ZERO
                } else {
                    Duration::from_millis(1)
                }
            })
        };
        let reference_control = make_control();
        let expected = ancestry.matches(&registry, &mut || reference_control.poll());
        assert_ne!(expected, Ok(true));
        assert_eq!(
            AncestryMatchingPass::new(&registry).matches_current(&ancestry, &make_control()),
            expected
        );
    }
}

#[test]
fn native_capture_extends_validation_slots_without_skipping_the_boundary() {
    let (_, _, registry, [left, right, root, _]) = fixture();
    let mut pass = CapturePass::new(&registry);
    for id in [left, right, root] {
        let ancestry = pass.capture(id).unwrap();
        assert!(ancestry.is_current_in(&registry));
        assert_eq!(current(&registry, &ancestry), Ok(true));
    }
}

#[test]
fn current_matching_requires_the_roots_stamp_after_a_partial_refresh() {
    let (_, _, mut registry, [left, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert_eq!(left.raw(), 0);
    registry.entries[root.raw() as usize].left = right;
    store.capture(&registry, left, &mut || Ok(())).unwrap();
    assert_eq!(ancestry.matches(&registry, &mut || Ok(())), Ok(false));
    assert_eq!(current(&registry, &ancestry), Ok(false));
}

#[test]
fn native_capture_does_not_qualify_an_unvisited_slot() {
    let (_, _, registry, [_, _, root, keep]) = fixture();
    assert!(keep.raw() < root.raw());
    let mut pass = CapturePass::new(&registry);
    pass.capture(root).unwrap();
    let mut node = registry.ancestry_node(keep).unwrap();
    node.context.owner = node.context.owner.wrapping_add(1);
    pass.store.admit(node).unwrap();
    let ancestry = pass.store.ancestry(keep);
    assert_eq!(ancestry.matches(&registry, &mut || Ok(())), Ok(false));
    assert_eq!(current(&registry, &ancestry), Ok(false));
}

#[test]
fn current_matching_fast_path_agrees_with_the_full_comparison_across_recapture_and_retirement() {
    let _guard = super::super::differential::Guard::start();
    let (_, _, mut registry, [left, _right, root, _keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut pass = AncestryMatchingPass::new(&registry);
    for _ in 0..8 {
        assert_eq!(pass.matches_current(&ancestry, &control), Ok(true));
    }
    assert_eq!(pass.comparisons_for_test(), 0);
    assert!(pass.stores.is_empty());
    let index = registry.entries[left.raw() as usize].context as usize;
    registry.contexts[index].owner = registry.contexts[index].owner.wrapping_add(1);
    let expected = ancestry.matches(&registry, &mut || Ok(()));
    assert_ne!(expected, Ok(true));
    assert_eq!(current(&registry, &ancestry), expected);
    let (_, snapshot, mut retired, [left2, _right2, root2, keep2]) = fixture();
    let store2 = Arc::new(AncestryStore::default());
    let retired_ancestry = store2.capture(&retired, root2, &mut || Ok(())).unwrap();
    assert_eq!(current(&retired, &retired_ancestry), Ok(true));
    retired
        .prune_retired(&snapshot, [keep2], &mut || Ok(()))
        .unwrap();
    let expected = retired_ancestry.matches(&retired, &mut || Ok(()));
    assert!(expected.is_err());
    assert_eq!(left2.raw(), 0);
    assert_eq!(current(&retired, &retired_ancestry), expected);
}
