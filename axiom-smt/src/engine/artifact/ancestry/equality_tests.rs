use super::*;
use crate::query::CheckLimits;
use crate::session::Session;
use crate::term::Operator;

pub(crate) fn growing_context(assertions: usize) -> ArtifactAncestry {
    let (registry, root) = growing_registry(assertions);
    Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap()
}

pub(super) fn growing_registry(assertions: usize) -> (ArtifactRegistry, ArtifactId) {
    let mut session = Session::new();
    let declaration = session
        .declare("context", &[], session.bool_sort())
        .unwrap();
    let term = session
        .construct(Operator::Apply(declaration), &[])
        .unwrap();
    let sources: Vec<_> = (0..assertions)
        .map(|_| session.assert(term, None).unwrap())
        .collect();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut registry = ArtifactRegistry::default();
    registry.detach().unwrap();
    let mut root = ArtifactId::LOCAL;
    for source in sources {
        let leaf = registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([source], &snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                )
                .unwrap(),
                &snapshot,
            )
            .unwrap();
        root = registry.compose(root, leaf).unwrap();
    }
    (registry, root)
}

#[test]
fn shared_id_comparison_does_not_materialize_growing_context() {
    for assertions in [1, 8, 64, 512] {
        let ancestry = growing_context(assertions);
        let copy = ancestry.clone();
        assert!(ancestry.ids().count() >= assertions);
        let materialized = count_node_visits_for_test(|| {
            for _ in 0..32 {
                assert!(ancestry.same_ids(&copy));
            }
        });
        assert_eq!(materialized, 0, "assertions={assertions}");
    }
}

#[test]
fn shared_equality_keeps_equal_distinct_and_owned_values() {
    let (_, _, registry, [_, _, root, _]) = tests::fixture();
    let left = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let right = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let owned = registry.capture_ancestry(root).unwrap();
    assert!(left == right);
    assert!(right == left);
    assert!(left == owned);
    assert!(owned == left);
}

#[test]
fn shared_equality_compares_distinct_stores_with_the_same_root() {
    let (_, _, registry, [left, _, root, keep]) = tests::fixture();
    let original = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    for change in 0..9 {
        let mut nodes = tests::private_nodes(&registry, root).unwrap();
        match change {
            0 => nodes[0].context.owner = nodes[0].context.owner.wrapping_add(1),
            1 => nodes[0].context.validity = ValidityContext::Local,
            2 => nodes[0].context.guards = PhysicalGuards::new(vec![Lit(1)]).unwrap(),
            3 => nodes[0].source = registry.ancestry_node(keep).unwrap().source,
            4 => {
                let ArtifactAncestrySource::Join(a, b) = &mut nodes.last_mut().unwrap().source
                else {
                    panic!("join root");
                };
                assert_eq!(*a, left);
                std::mem::swap(a, b);
            }
            5..=8 => {
                let ArtifactAncestrySource::Leaf(metadata) = &mut nodes[0].source else {
                    panic!("leaf node");
                };
                match change {
                    5 => metadata.discipline = PassDiscipline::Local,
                    6 => metadata.provenance.owner = metadata.provenance.owner.wrapping_add(1),
                    7 => metadata.validity = ValidityContext::Local,
                    8 => metadata.guards = PhysicalGuards::new(vec![Lit(1)]).unwrap(),
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
        let store = Arc::new(AncestryStore::default());
        for node in nodes {
            store.admit(node).unwrap();
        }
        let changed = store.ancestry(root);
        assert!(original != changed, "change={change}");
        assert!(changed != original, "change={change}");
    }
}

#[test]
fn shared_equality_compares_both_private_overrides_and_node_membership() {
    let (_, _, registry, [_, _, root, keep]) = tests::fixture();
    let original = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    for change in 0..4 {
        let mut changed = original.clone();
        let ArtifactAncestry::Shared { private, .. } = &mut changed else {
            panic!("shared ancestry");
        };
        let mut nodes = tests::private_nodes(&registry, root).unwrap();
        match change {
            0 => {}
            1 => nodes[0].id = ArtifactId::LOCAL,
            2 => {
                nodes.pop().unwrap();
            }
            3 => nodes.push(registry.ancestry_node(keep).unwrap()),
            _ => unreachable!(),
        }
        *private = Some(PrivateAncestry {
            nodes: nodes.into_boxed_slice(),
        });
        assert_eq!(original == changed, change == 0, "change={change}");
        assert_eq!(changed == original, change == 0, "change={change}");
    }
}

#[test]
fn shared_identity_does_not_replace_registry_retirement_validation() {
    let (_, snapshot, mut registry, [_, _, root, keep]) = tests::fixture();
    let ancestry = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let copy = ancestry.clone();
    registry
        .prune_retired(&snapshot, [keep], &mut || Ok(()))
        .unwrap();
    assert!(ancestry == copy);
    assert!(registry
        .matches_ancestry(&ancestry, &mut || Ok(()))
        .is_err());
}

#[test]
fn ancestry_ids_preserve_the_ordered_id_projection() {
    let (_, _, registry, [_, _, root, keep]) = tests::fixture();
    let original = Arc::new(AncestryStore::default())
        .capture(&registry, root, &mut || Ok(()))
        .unwrap();
    let different_store = Arc::new(AncestryStore::default());
    let mut root_node = registry.ancestry_node(root).unwrap();
    root_node.source = registry.ancestry_node(keep).unwrap().source;
    different_store.admit(root_node).unwrap();
    assert!(!original.same_ids(&different_store.ancestry(root)));
    let same_store_other_root = match &original {
        ArtifactAncestry::Shared { store, .. } => store.ancestry(ArtifactId::LOCAL),
        _ => unreachable!(),
    };
    assert!(!original.same_ids(&same_store_other_root));
    for change in 0..6 {
        let mut changed = original.clone();
        let mut nodes = tests::private_nodes(&registry, root).unwrap();
        match change {
            0 => {}
            1 => nodes[0].context.owner = nodes[0].context.owner.wrapping_add(1),
            2 => nodes[0].id = ArtifactId::LOCAL,
            3 => {
                nodes.pop().unwrap();
            }
            4 => nodes.push(registry.ancestry_node(keep).unwrap()),
            5 => nodes.reverse(),
            _ => unreachable!(),
        }
        if let ArtifactAncestry::Shared { private, .. } = &mut changed {
            *private = Some(PrivateAncestry {
                nodes: nodes.into_boxed_slice(),
            });
        }
        assert_eq!(original.same_ids(&changed), change <= 1, "change={change}");
        assert_eq!(changed.same_ids(&original), change <= 1, "change={change}");
        assert_eq!(original == changed, change == 0, "change={change}");
    }
    let owned = registry.capture_ancestry(root).unwrap();
    let count = count_node_visits_for_test(|| assert!(original.same_ids(&owned)));
    assert_eq!(count, original.ids().count() * 2);
}
