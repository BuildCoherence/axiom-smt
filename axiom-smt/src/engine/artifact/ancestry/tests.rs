use super::*;
use crate::query::CheckLimits;
use crate::session::Session;
use crate::term::Operator;

pub(super) fn fixture() -> (Session, QuerySnapshot, ArtifactRegistry, [ArtifactId; 4]) {
    let mut session = Session::new();
    let declaration = session
        .declare("ancestry", &[], session.bool_sort())
        .unwrap();
    let term = session
        .construct(Operator::Apply(declaration), &[])
        .unwrap();
    let sources: Vec<_> = (0..3)
        .map(|_| session.assert(term, None).unwrap())
        .collect();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut registry = ArtifactRegistry::default();
    registry.detach().unwrap();
    let mut leaf = |source| {
        registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([source], &snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                )
                .unwrap(),
                &snapshot,
            )
            .unwrap()
    };
    let left = leaf(sources[0]);
    let right = leaf(sources[1]);
    let keep = leaf(sources[2]);
    let root = registry.compose(left, right).unwrap();
    (session, snapshot, registry, [left, right, root, keep])
}

pub(super) fn private_nodes(
    registry: &ArtifactRegistry,
    root: ArtifactId,
) -> Result<Vec<ArtifactAncestryNode>, ArtifactInspectionError> {
    registry
        .selected_roots([root], &mut || Ok(()))?
        .into_iter()
        .map(|id| {
            registry
                .ancestry_node(id)
                .map_err(ArtifactInspectionError::from)
        })
        .collect()
}

fn private_matches(
    registry: &ArtifactRegistry,
    nodes: &[ArtifactAncestryNode],
) -> Result<bool, ArtifactInspectionError> {
    for node in nodes {
        if registry.ancestry_node(node.id)? != *node {
            return Ok(false);
        }
    }
    Ok(true)
}

#[test]
fn shared_fill_rejects_a_root_retired_by_pruning() {
    let (_session, snapshot, mut registry, [_, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert!(ancestry.same_owner(snapshot.owner()));
    assert_eq!(ancestry.structure_defect(), None);
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let fresh = private_nodes(&registry, root).map(|_| ());
    let shared = store.fill(&registry, root, &mut || Ok(()));
    eprintln!(
        "retired: private={fresh:?} shared={shared:?} contains={} owner={} defect={:?}",
        ancestry.contains(root),
        ancestry.same_owner(snapshot.owner()),
        ancestry.structure_defect()
    );
    assert_eq!(shared, fresh);
}

#[test]
fn shared_fill_refuses_differing_values_for_an_existing_id() {
    let (_session, snapshot, mut registry, [left, _, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert!(ancestry.same_owner(snapshot.owner()));
    assert_eq!(ancestry.structure_defect(), None);
    registry.replace_leaf_ancestry_for_test(left, keep);
    let fresh = private_nodes(&registry, root).unwrap();
    let shared = store.fill(&registry, root, &mut || Ok(()));
    eprintln!(
        "replaced: fill={shared:?} private_matches={:?} shared_matches={:?}",
        private_matches(&registry, &fresh),
        registry.matches_ancestry(&ancestry, &mut || Ok(()))
    );
    assert!(
        shared.is_err(),
        "a differing captured value must be refused"
    );
}

#[test]
fn shared_fill_revalidates_a_summarized_root_after_dependency_damage() {
    let (_session, snapshot, mut registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert!(ancestry.same_owner(snapshot.owner()));
    assert_eq!(ancestry.structure_defect(), None);
    registry.corrupt_dependency_for_test(root);
    let fresh = private_nodes(&registry, root).map(|_| ());
    let shared = store.fill(&registry, root, &mut || Ok(()));
    eprintln!(
        "dependency: private={fresh:?} shared={shared:?} defect={:?}",
        ancestry.structure_defect()
    );
    assert_eq!(shared, fresh);
}

#[test]
fn shared_fill_refuses_a_second_registry_with_the_same_raw_ids() {
    let (_session, snapshot, registry, [_, _, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert!(ancestry.same_owner(snapshot.owner()));
    assert_eq!(ancestry.structure_defect(), None);
    let (_next_session, next_snapshot, next_registry, [_, _, next_root, _]) = fixture();
    assert_eq!(root, next_root);
    assert_ne!(snapshot.owner(), next_snapshot.owner());
    let fresh = private_nodes(&next_registry, next_root).unwrap();
    let shared = store.fill(&next_registry, next_root, &mut || Ok(()));
    eprintln!("registry: fill={shared:?} private_owner={} shared_owner={} private_matches={:?} shared_matches={:?}",
            fresh.iter().all(|node| node.context.owner == next_snapshot.owner()),
            ancestry.same_owner(next_snapshot.owner()), private_matches(&next_registry, &fresh),
            next_registry.matches_ancestry(&ancestry, &mut || Ok(())));
    assert!(
        shared.is_err(),
        "a different registry value must be refused"
    );
}

#[test]
fn shared_matching_preserves_private_refusal_order_after_pruning() {
    let (_session, snapshot, mut registry, [_, _, root, keep]) = fixture();
    let original = private_nodes(&registry, root).unwrap();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    let expected = private_matches(&registry, &original);
    let actual = registry.matches_ancestry(&ancestry, &mut || Ok(()));
    eprintln!("matching: private={expected:?} shared={actual:?}");
    assert_eq!(actual, expected);
}

#[test]
fn shared_ancestry_equality_restricts_both_roots_to_their_own_closure() {
    let (_session, _snapshot, registry, [left, right, root, _]) = fixture();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let left_ancestry = store.capture(&registry, left, &mut || Ok(())).unwrap();
    let right_ancestry = store.capture(&registry, right, &mut || Ok(())).unwrap();
    assert_ne!(left, right);
    eprintln!(
        "equality: distinct leaves compare equal={}",
        left_ancestry == right_ancestry
    );
    assert!(left_ancestry != right_ancestry);
}

pub(super) fn callback_finishes(operation: impl FnOnce() + Send + 'static) {
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        operation();
        sender.send(()).unwrap();
    });
    receiver
        .recv_timeout(std::time::Duration::from_secs(2))
        .expect("store callback reenters");
}

#[test]
fn shared_fill_poll_can_read_the_store() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    callback_finishes(move || {
        let store = AncestryStore::default();
        store
            .fill(&registry, root, &mut || {
                let _ = store.node_count();
                Ok(())
            })
            .unwrap();
    });
}

#[test]
fn shared_matches_poll_can_read_the_store() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    callback_finishes(move || {
        let store = Arc::new(AncestryStore::default());
        let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
        registry
            .matches_ancestry(&ancestry, &mut || {
                let _ = store.node_count();
                Ok(())
            })
            .unwrap();
    });
}

#[test]
fn shared_local_ancestry_matching_observes_stop() {
    let (_session, _snapshot, registry, _) = fixture();
    let ancestry = registry.capture_ancestry(ArtifactId::LOCAL).unwrap();
    assert!(private_nodes(&registry, ArtifactId::LOCAL)
        .unwrap()
        .is_empty());
    let actual = registry.matches_ancestry(&ancestry, &mut || {
        Err(crate::check_control::StopReason::Cancelled)
    });
    let expected = Err(ArtifactInspectionError::Stopped(
        crate::check_control::StopReason::Cancelled,
    ));
    eprintln!("local stop: private={expected:?} shared={actual:?}");
    assert_eq!(actual, expected);
}

#[test]
fn shared_readers_keep_original_values_across_append_detach_and_pop() {
    let (mut session, snapshot, mut registry, [left, right, root, keep]) = fixture();
    let original = private_nodes(&registry, root).unwrap();
    let store = Arc::new(AncestryStore::default());
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    let ancestry = store.capture(&registry, root, &mut || Ok(())).unwrap();
    let verify = |registry: &ArtifactRegistry| {
        for id in [left, right, root, keep] {
            assert_eq!(
                ancestry.contains(id),
                original.iter().any(|node| node.id == id)
            );
        }
        for owner in [snapshot.owner(), snapshot.owner() + 1, snapshot.owner()] {
            assert_eq!(
                ancestry.same_owner(owner),
                original.iter().all(|node| node.context.owner == owner)
            );
        }
        assert_eq!(ancestry.structure_defect(), None);
        assert_eq!(
            registry.matches_ancestry(&ancestry, &mut || Ok(())),
            private_matches(registry, &original)
        );
    };
    verify(&registry);
    store.fill(&registry, keep, &mut || Ok(())).unwrap();
    verify(&registry);
    registry.detach().unwrap();
    verify(&registry);
    session.push(1).unwrap();
    let _inside = session.prepare_query(&[], CheckLimits::default()).unwrap();
    verify(&registry);
    session.pop(1).unwrap();
    let _outside = session.prepare_query(&[], CheckLimits::default()).unwrap();
    verify(&registry);
    registry
        .prune_retired(&snapshot, [root, keep], &mut || Ok(()))
        .unwrap();
    verify(&registry);
}

#[test]
fn capture_pass_checks_each_shared_ancestor_once() {
    let (_session, _snapshot, registry, roots) = fixture();
    let mut pass = CapturePass::new(&registry);
    for root in roots.into_iter().chain(roots) {
        let ancestry = pass.capture(root).unwrap();
        let private = PrivateAncestry::capture(&registry, root).unwrap();
        assert!(ancestry
            .nodes()
            .iter()
            .map(Arc::as_ref)
            .eq(private.nodes.iter()));
    }
    assert_eq!(pass.captured_nodes_for_test(), registry.entries.len());
}

#[test]
fn inspection_pass_shares_captured_ancestry() {
    let (_session, snapshot, registry, roots) = fixture();
    let mut pass = InspectionPass::new(&registry, &snapshot);
    for root in roots.into_iter().chain(roots) {
        let ancestry = pass.capture(root).unwrap();
        let private = PrivateAncestry::capture(&registry, root).unwrap();
        assert!(ancestry
            .nodes()
            .iter()
            .map(Arc::as_ref)
            .eq(private.nodes.iter()));
    }
    assert_eq!(pass.captured_nodes_for_test(), registry.entries.len());
}

#[test]
fn shared_store_rejects_an_equal_registry_with_a_different_identity() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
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
    let store = Arc::new(AncestryStore::default());
    let first = store.capture(&registry, root, &mut || Ok(())).unwrap();
    assert!(private_nodes(&registry, root) == private_nodes(&other, root));
    assert_eq!(other.matches_ancestry(&first, &mut || Ok(())), Ok(true));
    assert_eq!(
        store.fill(&other, root, &mut || Ok(())),
        Err(ArtifactError::SuspectLedger.into())
    );
}

#[test]
fn shared_membership_uses_only_the_captured_roots_closure() {
    let (_session, _snapshot, registry, [left, right, root, keep]) = fixture();
    let store = Arc::new(AncestryStore::default());
    let ancestry = store.capture(&registry, left, &mut || Ok(())).unwrap();
    store.fill(&registry, root, &mut || Ok(())).unwrap();
    store.fill(&registry, keep, &mut || Ok(())).unwrap();
    assert!(ancestry.contains(left));
    for absent in [right, root, keep] {
        assert!(!ancestry.contains(absent));
    }
}

#[test]
fn capture_pass_restarts_after_an_ancestor_is_retired() {
    let (_session, _snapshot, mut registry, [left, _, root, _]) = fixture();
    let first = CapturePass::new(&registry).capture(root).unwrap();
    assert!(first.contains(left));
    registry.remove_entry_for_test(left);
    let fresh = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert!(fresh.is_err());
    let actual = CapturePass::new(&registry).capture(root).map(|_| ());
    assert_eq!(actual, fresh);
}

#[test]
fn capture_pass_keeps_selection_before_the_first_value_refusal() {
    let (_session, _snapshot, mut registry, [left, right, root, _]) = fixture();
    registry.entries[left.raw() as usize].context = 987;
    registry.entries[right.raw() as usize].context = 986;
    registry.entries[root.raw() as usize].context = 985;
    let fresh = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(CapturePass::new(&registry).capture(root).map(|_| ()), fresh);
    registry.remove_entry_for_test(right);
    let fresh = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(CapturePass::new(&registry).capture(root).map(|_| ()), fresh);
    registry.remove_entry_for_test(left);
    let fresh = PrivateAncestry::capture(&registry, root).map(|_| ());
    assert_eq!(CapturePass::new(&registry).capture(root).map(|_| ()), fresh);
}

#[test]
fn borrowed_refill_compares_every_field_of_the_fresh_value() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    for id in [left, right, root, keep] {
        let mut node = registry.ancestry_node(id).unwrap();
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(true));
        node.id = ArtifactId::LOCAL;
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(false));
        node = registry.ancestry_node(id).unwrap();
        node.context.owner = node.context.owner.wrapping_add(1);
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(false));
        node = registry.ancestry_node(id).unwrap();
        node.context.validity = ValidityContext::Local;
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(false));
        node = registry.ancestry_node(id).unwrap();
        node.context.guards = PhysicalGuards::new(vec![Lit(1)]).unwrap();
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(false));
        node = registry.ancestry_node(id).unwrap();
        node.source = ArtifactAncestrySource::Join(keep, keep);
        assert_eq!(registry.ancestry_node_matches(id, &node), Ok(false));
    }
    let node = registry.ancestry_node(left).unwrap();
    registry.replace_leaf_ancestry_for_test(left, keep);
    assert_eq!(registry.ancestry_node_matches(left, &node), Ok(false));
    registry.remove_entry_for_test(left);
    assert_eq!(
        registry.ancestry_node_matches(left, &node).map(|_| ()),
        registry.ancestry_node(left).map(|_| ())
    );
}

#[test]
fn shared_admission_refuses_a_join_with_an_empty_parent_slot() {
    let (_session, _snapshot, registry, [_, _, root, _]) = fixture();
    let store = AncestryStore::default();
    assert_eq!(
        store
            .admit(registry.ancestry_node(root).unwrap())
            .map(|_| ()),
        Err(ArtifactError::SuspectLedger)
    );
}

#[test]
fn shared_admission_refuses_a_second_value_for_a_known_slot() {
    let (_session, _snapshot, registry, [left, _, _, _]) = fixture();
    let store = AncestryStore::default();
    let node = registry.ancestry_node(left).unwrap();
    store.admit(node.clone()).unwrap();
    let mut changed = node;
    changed.context.owner = changed.context.owner.wrapping_add(1);
    assert_eq!(
        store.admit(changed).map(|_| ()),
        Err(ArtifactError::SuspectLedger)
    );
}

#[test]
fn shared_owner_summary_includes_a_foreign_parent() {
    let (_session, snapshot, registry, [left, right, root, _]) = fixture();
    let mut foreign = registry.ancestry_node(left).unwrap();
    foreign.context.owner = snapshot.owner().wrapping_add(1);
    let nodes = vec![
        foreign,
        registry.ancestry_node(right).unwrap(),
        registry.ancestry_node(root).unwrap(),
    ];
    let private = PrivateAncestry {
        nodes: nodes.clone().into_boxed_slice(),
    };
    let store = Arc::new(AncestryStore::default());
    for node in nodes {
        store.admit(node).unwrap();
    }
    let shared = store.ancestry(root);
    assert!(!private.same_owner(snapshot.owner()));
    assert_eq!(
        shared.same_owner(snapshot.owner()),
        private.same_owner(snapshot.owner())
    );
}

#[test]
fn capture_pass_keeps_the_least_value_refusal_under_two_parents() {
    let (_session, _snapshot, mut registry, [left, right, left_tree, keep]) = fixture();
    let right_tree = registry.compose(right, keep).unwrap();
    let root = registry.compose(left_tree, right_tree).unwrap();
    registry.entries[left.raw() as usize].left = ArtifactId::LOCAL;
    registry.entries[keep.raw() as usize].left = ArtifactId::LOCAL;
    let ordered = registry.selected_roots([root], &mut || Ok(())).unwrap();
    let expected = ordered
        .into_iter()
        .find_map(|id| registry.ancestry_node(id).err().map(|error| (id, error)))
        .unwrap();
    assert_eq!(expected.0, left);
    let fresh = PrivateAncestry::capture(&registry, root).map(|_| ());
    let mut pass = CapturePass::new(&registry);
    assert_eq!(pass.capture(root).map(|_| ()), fresh);
    assert_eq!(pass.summaries[&root].value, Some(expected));
}

#[test]
fn capture_pass_refuses_a_latched_failure_on_a_local_root() {
    let registry = ArtifactRegistry {
        failure: Some(ArtifactError::SuspectLedger),
        ..ArtifactRegistry::default()
    };
    let fresh = PrivateAncestry::capture(&registry, ArtifactId::LOCAL).map(|_| ());
    assert_eq!(fresh, Err(ArtifactError::SuspectLedger.into()));
    let mut pass = CapturePass::new(&registry);
    assert_eq!(pass.capture(ArtifactId::LOCAL).map(|_| ()), fresh);
}

#[test]
fn shared_admission_refuses_a_present_non_lower_parent() {
    let (_session, _snapshot, registry, [left, right, root, keep]) = fixture();
    let store = AncestryStore::default();
    let left_node = registry.ancestry_node(left).unwrap();
    let keep_node = registry.ancestry_node(keep).unwrap();
    store.admit(left_node.clone()).unwrap();
    store.admit(keep_node.clone()).unwrap();
    let mut join = registry.ancestry_node(root).unwrap();
    join.id = right;
    join.source = ArtifactAncestrySource::Join(left, keep);
    let private = PrivateAncestry {
        nodes: vec![left_node, join.clone(), keep_node].into_boxed_slice(),
    };
    assert_eq!(private.structure_defect(), Some(AncestryDefect::Cyclic));
    assert_eq!(
        store.admit(join).map(|_| ()),
        Err(ArtifactError::SuspectLedger)
    );
}

#[test]
fn one_shot_capture_work_does_not_follow_the_registry_span() {
    let (_session, _snapshot, mut registry, [left, right, root, keep]) = fixture();
    let flat = registry.capture_ancestry(root).unwrap();
    let flat_size = flat.node_ids().count();
    assert_eq!(flat_size, 3);
    let span = registry.len();
    for _ in 0..256 {
        let wider = registry.compose(left, right).unwrap();
        registry.compose(wider, keep).unwrap();
    }
    assert!(registry.len() > span);
    let padded = registry.capture_ancestry(root).unwrap();
    assert_eq!(padded.node_ids().count(), flat_size);
    assert!(padded == flat);
}

#[test]
fn one_shot_holder_reads_its_own_values_after_later_captures() {
    let (_session, _snapshot, mut registry, [left, _, root, keep]) = fixture();
    let held = registry.capture_ancestry(root).unwrap();
    let frozen = private_nodes(&registry, root).unwrap();
    assert_eq!(held.node_ids().count(), frozen.len());
    assert!(held.contains(root));
    let _later = registry.capture_ancestry(keep).unwrap();
    registry.replace_leaf_ancestry_for_test(left, keep);
    let live = private_nodes(&registry, root).unwrap();
    assert!(live != frozen);
    assert_eq!(held.node_ids().count(), frozen.len());
    assert_eq!(
        held.matches(&registry, &mut || Ok(())),
        private_matches(&registry, &frozen)
    );
}

#[test]
fn one_shot_owner_rule_rejects_a_single_foreign_node() {
    let (_session, snapshot, registry, [left, _right, root, _keep]) = fixture();
    let mut ancestry = registry.capture_ancestry(root).unwrap();
    let owner = snapshot.owner();
    assert!(ancestry.nodes().len() >= 3);
    // the undamaged one-shot closure carries the capture owner on every node
    assert!(ancestry.same_owner(owner));
    // one non-root node given a foreign owner breaks the rule: all, not any
    {
        let ArtifactAncestry::Owned { nodes } = &mut ancestry else {
            unreachable!("a one-shot capture is owned")
        };
        let node = nodes.iter_mut().find(|node| node.id == left).unwrap();
        node.context.owner = owner.wrapping_add(1);
    }
    assert!(!ancestry.same_owner(owner));
}

#[test]
fn one_shot_structure_defect_reports_each_owned_damage() {
    let (_session, _snapshot, registry, [_left, _right, root, keep]) = fixture();
    // the undamaged one-shot closure is well formed
    let clean = registry.capture_ancestry(root).unwrap();
    assert!(clean.nodes().len() >= 3);
    assert_eq!(clean.structure_defect(), None);
    // two nodes claim one id
    let mut duplicate = registry.capture_ancestry(root).unwrap();
    {
        let ArtifactAncestry::Owned { nodes } = &mut duplicate else {
            unreachable!("a one-shot capture is owned")
        };
        let first = nodes[0].id;
        nodes[1].id = first;
    }
    assert_eq!(
        duplicate.structure_defect(),
        Some(AncestryDefect::Duplicate)
    );
    // a join reaches a parent outside the closure
    let mut missing = registry.capture_ancestry(root).unwrap();
    {
        let ArtifactAncestry::Owned { nodes } = &mut missing else {
            unreachable!("a one-shot capture is owned")
        };
        let first = nodes[0].id;
        nodes.last_mut().unwrap().source = ArtifactAncestrySource::Join(first, keep);
    }
    assert_eq!(missing.structure_defect(), Some(AncestryDefect::Missing));
    // the first node reaches itself
    #[cfg(any(feature = "certify", feature = "proofs"))]
    {
        let mut cyclic = registry.capture_ancestry(root).unwrap();
        cyclic.cyclicize_first_node_for_test();
        assert_eq!(cyclic.structure_defect(), Some(AncestryDefect::Cyclic));
    }
}
