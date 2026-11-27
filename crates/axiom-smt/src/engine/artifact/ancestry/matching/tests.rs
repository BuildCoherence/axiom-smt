use super::*;
use crate::engine::artifact::ancestry::tests::{fixture, private_nodes};

fn reference(
    registry: &ArtifactRegistry,
    nodes: &[ArtifactAncestryNode],
    poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
) -> Result<bool, ArtifactInspectionError> {
    for node in nodes {
        poll()?;
        if registry.ancestry_node(node.id)? != *node {
            return Ok(false);
        }
    }
    poll()?;
    Ok(true)
}

#[test]
fn matching_pass_restarts_after_a_slot_is_retired() {
    let (_session, snapshot, mut registry, [left, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    {
        let mut pass = AncestryMatchingPass::new(&registry);
        assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
        assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
        assert_eq!(pass.comparisons_for_test(), private.len());
    }
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    let expected = reference(&registry, &private, &mut || Ok(()));
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
    assert_eq!(pass.matches(&ancestry, &mut || Ok(())), expected);
}

#[test]
fn matching_pass_does_not_touch_the_store_for_an_owned_closure() {
    let (_session, snapshot, mut registry, [left, _, root, keep]) = fixture();
    let ancestry = registry.capture_ancestry(root).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    assert!(!private.is_empty());
    {
        let mut pass = AncestryMatchingPass::new(&registry);
        assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
        assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
        assert_eq!(pass.comparisons_for_test(), 0);
    }
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    let expected = reference(&registry, &private, &mut || Ok(()));
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
    assert_eq!(pass.matches(&ancestry, &mut || Ok(())), expected);
    assert_eq!(pass.comparisons_for_test(), 0);
}

#[test]
fn matching_pass_limits_a_difference_to_the_roots_own_closure() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let right_ancestry = store.capture(&registry, right, &mut || Ok(())).unwrap();
    let joined_private = private_nodes(&registry, root).unwrap();
    let right_private = private_nodes(&registry, right).unwrap();
    registry.replace_leaf_ancestry_for_test(left, keep);
    let mut pass = AncestryMatchingPass::new(&registry);
    for (ancestry, private, expected) in [
        (&joined, &joined_private, false),
        (&right_ancestry, &right_private, true),
    ] {
        assert_eq!(reference(&registry, private, &mut || Ok(())), Ok(expected));
        assert_eq!(pass.matches(ancestry, &mut || Ok(())), Ok(expected));
    }
}

#[test]
fn matching_pass_preserves_the_first_missing_id_after_a_cached_refusal() {
    let (_session, snapshot, mut registry, [left, right, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let right_ancestry = store.capture(&registry, right, &mut || Ok(())).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(
        pass.matches(&right_ancestry, &mut || Ok(())),
        Err(ArtifactError::UnknownArtifactId(right.raw()).into())
    );
    let expected = reference(&registry, &private, &mut || Ok(()));
    assert_eq!(
        expected,
        Err(ArtifactError::UnknownArtifactId(left.raw()).into())
    );
    assert_eq!(pass.matches(&joined, &mut || Ok(())), expected);
}

#[test]
fn matching_pass_polls_cached_slots_when_stop_latches_mid_root() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
    let stop = crate::check_control::StopReason::Cancelled;
    for stop_on in 1..=private.len() + 1 {
        let mut actual_polls = 0;
        let actual = pass.matches(&ancestry, &mut || {
            actual_polls += 1;
            if actual_polls == stop_on {
                Err(stop)
            } else {
                Ok(())
            }
        });
        let mut expected_polls = 0;
        let expected = reference(&registry, &private, &mut || {
            expected_polls += 1;
            if expected_polls == stop_on {
                Err(stop)
            } else {
                Ok(())
            }
        });
        assert_eq!((actual, actual_polls), (expected, expected_polls));
    }
    assert_eq!(pass.comparisons_for_test(), private.len());
}

#[test]
fn matching_pass_polls_an_owned_closure_for_a_mid_root_stop() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let ancestry = registry.capture_ancestry(root).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(pass.matches(&ancestry, &mut || Ok(())), Ok(true));
    let stop = crate::check_control::StopReason::Cancelled;
    for stop_on in 1..=private.len() + 1 {
        let mut actual_polls = 0;
        let actual = pass.matches(&ancestry, &mut || {
            actual_polls += 1;
            if actual_polls == stop_on {
                Err(stop)
            } else {
                Ok(())
            }
        });
        let mut expected_polls = 0;
        let expected = reference(&registry, &private, &mut || {
            expected_polls += 1;
            if expected_polls == stop_on {
                Err(stop)
            } else {
                Ok(())
            }
        });
        assert_eq!((actual, actual_polls), (expected, expected_polls));
    }
    assert_eq!(pass.comparisons_for_test(), 0);
}

#[test]
fn matching_pass_keeps_both_store_values_for_overlapping_closures() {
    let (_session, _snapshot, mut registry, [left, _, root, keep]) = fixture();
    let old_store = Arc::new(AncestryStore::default());
    let old = old_store.capture(&registry, root, &mut || Ok(())).unwrap();
    let old_private = private_nodes(&registry, root).unwrap();
    registry.replace_leaf_ancestry_for_test(left, keep);
    let current_store = Arc::new(AncestryStore::default());
    let current = current_store
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let current_private = private_nodes(&registry, root).unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(pass.matches(&current, &mut || Ok(())), Ok(true));
    assert_eq!(pass.matches(&old, &mut || Ok(())), Ok(false));
    assert_eq!(
        pass.matches(&old, &mut || Ok(())),
        reference(&registry, &old_private, &mut || Ok(()))
    );
    assert_eq!(
        pass.matches(&current, &mut || Ok(())),
        reference(&registry, &current_private, &mut || Ok(()))
    );
}

#[test]
fn matching_pass_observes_the_final_poll_for_an_empty_root() {
    let (_session, _snapshot, registry, _) = fixture();
    let ancestry = registry.capture_ancestry(ArtifactId::LOCAL).unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    let mut polls = 0;
    assert_eq!(
        pass.matches(&ancestry, &mut || {
            polls += 1;
            Err(crate::check_control::StopReason::Cancelled)
        }),
        Err(crate::check_control::StopReason::Cancelled.into())
    );
    assert_eq!(polls, 1);
    assert_eq!(pass.comparisons_for_test(), 0);
}

#[test]
fn matching_pass_callback_reads_the_store_without_a_lock() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    crate::engine::artifact::ancestry::tests::callback_finishes(move || {
        let store = Arc::new(AncestryStore::default());
        let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
        let mut pass = AncestryMatchingPass::new(&registry);
        assert_eq!(
            pass.matches(&ancestry, &mut || {
                assert_eq!(store.node_count(), 3);
                Ok(())
            }),
            Ok(true)
        );
    });
}

#[test]
fn matching_pass_orders_sparse_marks_across_words() {
    let (_session, _snapshot, mut registry, [left, _, _, _]) = fixture();
    let leaf = &registry.entries[left.raw() as usize];
    let (metadata, context) = (leaf.left, leaf.context);
    registry.entries.resize_with(131, || ArtifactEntry {
        left: metadata,
        right: ArtifactId::LOCAL,
        context,
    });
    let other = ArtifactId::from_raw(64);
    let high = ArtifactId::from_raw(128);
    let root = ArtifactId::from_raw(131);
    registry.entries.push(ArtifactEntry {
        left,
        right: high,
        context,
    });
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let other = store.capture(&registry, other, &mut || Ok(())).unwrap();
    let private = private_nodes(&registry, root).unwrap();
    registry.entries[64].context = u32::MAX;
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(
        pass.matches(&other, &mut || Ok(())),
        Err(ArtifactError::UnknownArtifactId(64).into())
    );
    let mut polls = 0;
    assert_eq!(
        pass.matches(&joined, &mut || {
            polls += 1;
            Ok(())
        }),
        reference(&registry, &private, &mut || Ok(()))
    );
    assert_eq!(polls, private.len() + 1);
    assert_eq!(pass.comparisons_for_test(), private.len() + 1);
}

#[test]
fn two_ancestors_in_error_with_different_errors_agree_on_the_lower_id() {
    let (_session, _snapshot, mut registry, [left, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    // Two different refusal kinds on the two parents, in both orders. The ascending walk reads the
    // lower parent first, so the lower error wins, and the shared pass agrees with the legacy reader.
    for (left_context, right_context, expected) in [
        (
            u32::MAX,
            u32::MAX - 1,
            Err(ArtifactError::UnknownArtifactId(left.raw()).into()),
        ),
        (
            u32::MAX - 1,
            u32::MAX,
            Err(ArtifactError::SuspectLedger.into()),
        ),
    ] {
        registry.entries[left.raw() as usize].context = left_context;
        registry.entries[right.raw() as usize].context = right_context;
        assert_eq!(registry.matches_ancestry(&joined, &mut || Ok(())), expected);
        let mut pass = AncestryMatchingPass::new(&registry);
        assert_eq!(pass.matches(&joined, &mut || Ok(())), expected);
    }
}

#[test]
fn a_lower_value_difference_precedes_a_higher_error() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    // The lower parent now differs from the registry (a value refusal); the higher parent is gone
    // (an error). The ascending walk reaches the value refusal first and returns false before the
    // higher error is even read, and the shared pass agrees with the legacy reader.
    registry.replace_leaf_ancestry_for_test(left, keep);
    registry.entries[right.raw() as usize].context = u32::MAX;
    let expected = Ok(false);
    assert_eq!(registry.matches_ancestry(&joined, &mut || Ok(())), expected);
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(pass.matches(&joined, &mut || Ok(())), expected);
}

#[test]
fn a_slot_compared_once_is_not_recompared_for_a_second_root_of_the_same_store() {
    let (_session, _snapshot, registry, [_, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let right_ancestry = store.capture(&registry, right, &mut || Ok(())).unwrap();
    let mut pass = AncestryMatchingPass::new(&registry);
    // `joined` compares left, right and root; `right_ancestry` overlaps only right, so right is
    // read from the shared cache rather than re-compared.
    assert_eq!(pass.matches(&joined, &mut || Ok(())), Ok(true));
    assert_eq!(pass.matches(&right_ancestry, &mut || Ok(())), Ok(true));
    assert_eq!(pass.comparisons_for_test(), 3);
}

#[test]
fn matching_pass_reports_the_lower_error_when_two_lie_in_different_words() {
    let (_session, _snapshot, mut registry, [left, _, _, _]) = fixture();
    let leaf = &registry.entries[left.raw() as usize];
    let (metadata, context) = (leaf.left, leaf.context);
    registry.entries.resize_with(131, || ArtifactEntry {
        left: metadata,
        right: ArtifactId::LOCAL,
        context,
    });
    let high = ArtifactId::from_raw(128);
    let root = ArtifactId::from_raw(131);
    registry.entries.push(ArtifactEntry {
        left,
        right: high,
        context,
    });
    let store = Arc::new(AncestryStore::default());
    let joined = store.capture(&registry, root, &mut || Ok(())).unwrap();
    registry.entries[left.raw() as usize].context = u32::MAX;
    registry.entries[high.raw() as usize].context = u32::MAX - 1;
    let expected = Err(ArtifactError::UnknownArtifactId(left.raw()).into());
    assert_eq!(registry.matches_ancestry(&joined, &mut || Ok(())), expected);
    let mut pass = AncestryMatchingPass::new(&registry);
    assert_eq!(pass.matches(&joined, &mut || Ok(())), expected);
}
