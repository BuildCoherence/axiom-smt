use super::*;
use crate::query::CheckLimits;
use crate::session::Session;
use crate::term::Operator;

fn fixture() -> (Session, QuerySnapshot, ArtifactRegistry, [ArtifactId; 4]) {
    let mut session = Session::new();
    let declaration = session
        .declare("support", &[], session.bool_sort())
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

fn copy_entries(registry: &ArtifactRegistry) -> Vec<ArtifactEntry> {
    registry
        .entries
        .iter()
        .map(|entry| ArtifactEntry {
            left: entry.left,
            right: entry.right,
            context: entry.context,
        })
        .collect()
}

fn cached(
    registry: &ArtifactRegistry,
    root: ArtifactId,
) -> Result<AssertionSupport, ArtifactError> {
    registry.entry(root)?;
    read(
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
}

fn fresh(registry: &ArtifactRegistry, root: ArtifactId) -> Result<Vec<AssertionId>, ArtifactError> {
    registry.entry(root)?;
    ArtifactRegistry::persistent_support(
        &registry.entries,
        &registry.metadata,
        None,
        registry.capture.live_entries(),
        root,
    )
}

fn agrees(registry: &ArtifactRegistry, root: ArtifactId) {
    assert_eq!(
        cached(registry, root)
            .as_ref()
            .map(AssertionSupport::as_slice),
        fresh(registry, root).as_ref().map(Vec::as_slice)
    );
}

fn counts(registry: &ArtifactRegistry) -> (usize, usize) {
    let memo = registry.identity.support_memo().lock().unwrap();
    (memo.computations, memo.pending_visits)
}

fn clear(registry: &ArtifactRegistry) {
    registry.identity.support_memo().lock().unwrap().clear();
}

fn empty(registry: &ArtifactRegistry) -> bool {
    registry
        .identity
        .support_memo()
        .lock()
        .unwrap()
        .values
        .is_empty()
}

#[test]
fn support_summarizes_each_reached_entry_once_and_keeps_appends() {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    clear(&registry);
    let before = counts(&registry);
    for _ in 0..12 {
        agrees(&registry, root);
    }
    assert_eq!(counts(&registry).0 - before.0, 3);
    assert_eq!(counts(&registry).1 - before.1, 4);
    registry.reserve_leaves(100);
    assert!(!empty(&registry));
    agrees(&registry, root);
    assert_eq!(counts(&registry).0 - before.0, 3);
    let larger = registry.compose(root, keep).unwrap();
    agrees(&registry, larger);
    assert_eq!(counts(&registry).0 - before.0, 5);
    for id in [left, right, root, keep, larger] {
        agrees(&registry, id);
    }
    assert_eq!(counts(&registry).0 - before.0, 5);
    assert!(counts(&registry).1 - before.1 <= 4 * 5);
}

#[test]
fn support_unions_both_parents_for_each_root() {
    let (_, _, registry, [left, right, root, keep]) = fixture();
    clear(&registry);
    agrees(&registry, root);
    agrees(&registry, keep);
    assert_eq!(cached(&registry, root).unwrap().as_slice().len(), 2);
    assert_eq!(cached(&registry, keep).unwrap().as_slice().len(), 1);
    assert_ne!(
        cached(&registry, left).unwrap(),
        cached(&registry, right).unwrap()
    );
}

#[test]
fn support_mutable_entry_view_clears_the_actual_memo() {
    let (_, _, mut registry, [_, _, root, keep]) = fixture();
    agrees(&registry, root);
    registry.entries[root.raw() as usize].left = keep;
    assert!(empty(&registry));
    agrees(&registry, root);
    assert_eq!(cached(&registry, root).unwrap().as_slice().len(), 2);
}

#[test]
fn support_promotion_clears_values_before_the_full_support_bit_changes() {
    let (_, _, mut registry, [left, _, root, _]) = fixture();
    agrees(&registry, root);
    let metadata = registry.metadata(left).unwrap();
    assert_eq!(registry.push_entry(metadata, true), left);
    assert!(registry.entries[left.raw() as usize].has_full_support());
    assert!(empty(&registry));
    agrees(&registry, root);
}

#[test]
fn support_detach_clears_values_before_exposing_mutable_entries() {
    let (_, _, mut registry, [_, _, root, _]) = fixture();
    agrees(&registry, root);
    registry.detach().unwrap();
    assert!(empty(&registry));
    agrees(&registry, root);
}

#[test]
fn support_prune_drops_values_before_remapping_and_tombstoning() {
    let (_, snapshot, mut registry, [_, _, root, keep]) = fixture();
    agrees(&registry, root);
    agrees(&registry, keep);
    registry
        .prune_retired(&snapshot, [root], &mut || Ok(()))
        .unwrap();
    assert!(empty(&registry));
    agrees(&registry, root);
    agrees(&registry, keep);
    assert_eq!(
        cached(&registry, keep),
        Err(ArtifactError::UnknownArtifactId(keep.raw()))
    );
}

#[test]
fn support_quarantine_drops_values_and_preserves_the_latched_error() {
    let (_, _, mut registry, [_, _, root, _]) = fixture();
    agrees(&registry, root);
    let error = ArtifactError::AlienProvenanceOwner;
    registry.quarantine(error);
    assert!(empty(&registry));
    agrees(&registry, root);
    assert_eq!(cached(&registry, root), Err(error));
    assert_eq!(registry.compose(root, root), Err(error));
}

#[test]
fn support_metadata_mutation_recomputes_the_changed_support() {
    let (_, _, mut registry, [left, _, root, keep]) = fixture();
    agrees(&registry, root);
    let keep_support = registry.metadata(keep).unwrap().provenance.ids;
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata.as_mut_slice()[index].provenance.ids = keep_support;
    assert!(empty(&registry));
    agrees(&registry, root);
}

#[test]
fn support_context_mutation_clears_values_and_keeps_current_owner_checks() {
    let (_, _, mut registry, [left, right, root, _]) = fixture();
    agrees(&registry, root);
    let context = registry.entries[left.raw() as usize].context() as usize;
    registry.contexts[context].owner += 1;
    assert!(empty(&registry));
    agrees(&registry, root);
    registry.contexts.replace(registry.contexts.to_vec());
    assert!(empty(&registry));
    let composed = registry.compose(left, right).unwrap();
    agrees(&registry, composed);
}

#[test]
fn support_each_replacement_clears_the_memo_even_for_equal_values() {
    let (_, _, mut registry, [_, _, root, _]) = fixture();
    for class in 0..3 {
        agrees(&registry, root);
        match class {
            0 => registry.entries.replace(copy_entries(&registry)),
            1 => registry.contexts.replace(registry.contexts.to_vec()),
            _ => registry.metadata.replace(registry.metadata.to_vec()),
        }
        assert!(empty(&registry));
        agrees(&registry, root);
    }
}

#[test]
fn support_rechecks_delayed_container_installation_at_consumption() {
    for class in 0..3 {
        let (_, _, mut registry, [left, _, root, keep]) = fixture();
        let mut entries = copy_entries(&registry);
        entries[root.raw() as usize].left = keep;
        let entries = RegistryVec::new(registry.identity.clone(), entries);
        let contexts = RegistryVec::new(registry.identity.clone(), registry.contexts.to_vec());
        let mut metadata = registry.metadata.to_vec();
        let index = registry.entries[left.raw() as usize].left.raw() as usize;
        metadata[index].provenance.ids = registry.metadata(keep).unwrap().provenance.ids;
        let metadata = RegistryVec::new(registry.identity.clone(), metadata);
        agrees(&registry, root);
        let before = counts(&registry).0;
        match class {
            0 => registry.entries = entries,
            1 => registry.contexts = contexts,
            _ => registry.metadata = metadata,
        }
        agrees(&registry, root);
        assert_eq!(counts(&registry).0 - before, 3);
    }
}

#[test]
fn support_does_not_trust_a_foreign_container_with_equal_generations() {
    let (_, _, mut registry, [_, _, root, keep]) = fixture();
    let foreign = Arc::new(RegistryIdentity::default());
    let mut values = copy_entries(&registry);
    values[root.raw() as usize].left = keep;
    let replacement = RegistryVec::new(foreign, values);
    agrees(&registry, root);
    assert_eq!(replacement.generation(), registry.entries.generation());
    registry.entries = replacement;
    assert!(registry.validation_revision().is_none());
    agrees(&registry, root);
}

#[test]
fn support_rebuilt_registry_has_its_own_memo_for_equal_raw_ids() {
    let (_, _, registry, [_, _, root, _]) = fixture();
    agrees(&registry, root);
    let (_, _, mut rebuilt, [_, _, next, keep]) = fixture();
    rebuilt.entries[next.raw() as usize].left = keep;
    assert_eq!(root, next);
    agrees(&rebuilt, next);
    assert_ne!(
        cached(&registry, root).unwrap(),
        cached(&rebuilt, next).unwrap()
    );
}

#[test]
fn support_legacy_materializer_shortcuts_remain_current_inputs() {
    let (_, _, registry, [_, _, root, keep]) = fixture();
    agrees(&registry, root);
    let mut materialized: Vec<_> = (0..registry.entries.len())
        .map(|_| OnceLock::new())
        .collect();
    materialized[root.raw() as usize]
        .set(Box::new(registry.metadata(keep).unwrap()))
        .unwrap();
    let expected = ArtifactRegistry::persistent_support(
        &registry.entries,
        &registry.metadata,
        Some(&mut materialized),
        None,
        root,
    )
    .unwrap();
    assert_ne!(
        expected.as_slice(),
        cached(&registry, root).unwrap().as_slice()
    );
    let actual = read(
        &registry.entries,
        &registry.metadata,
        Some(&mut materialized),
        None,
        root,
        registry.validation_revision().map(|_| {
            (
                registry.identity.support_memo(),
                registry.validation_containers(),
            )
        }),
    )
    .unwrap();
    assert_eq!(actual.as_slice(), expected);
}

#[test]
fn support_non_lower_dependencies_and_noncanonical_leaves_use_the_old_walk() {
    let (_, _, mut registry, [left, _, root, _]) = fixture();
    let next = ArtifactId::from_raw(registry.entries.len() as u32);
    registry.entries.push(ArtifactEntry {
        left: registry.entries[left.raw() as usize].left,
        right: ArtifactId::LOCAL,
        context: registry.entries[left.raw() as usize].context,
    });
    registry.entries[root.raw() as usize].left = next;
    agrees(&registry, root);
    assert!(registry.identity.support_memo().lock().unwrap().values[root.raw() as usize].is_none());
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    let source = registry.metadata[index].provenance.as_slice()[0];
    registry.metadata[index].provenance.ids = AssertionSupport::from_sorted(vec![source, source]);
    agrees(&registry, left);
    assert_eq!(cached(&registry, left).unwrap().as_slice().len(), 2);
    assert!(registry.identity.support_memo().lock().unwrap().values[left.raw() as usize].is_none());
}

#[test]
fn support_listed_join_keeps_the_old_refusal() {
    let (_, _, mut registry, [_, _, root, _]) = fixture();
    registry.entries[root.raw() as usize].context = DEFERRED_CONTEXT;
    agrees(&registry, root);
    assert_eq!(
        cached(&registry, root),
        Err(ArtifactError::JoinShapeMismatch)
    );
}

#[test]
fn support_partial_fill_does_not_publish_a_failed_root() {
    let (_, _, mut registry, [_, right, root, _]) = fixture();
    registry.entries[root.raw() as usize].left = ArtifactId::from_raw(100);
    let containers = registry.validation_containers();
    let mut memo = registry.identity.support_memo().lock().unwrap();
    assert!(memo
        .read(containers, &registry.entries, &registry.metadata, root)
        .is_none());
    assert!(memo.values[root.raw() as usize].is_none());
    drop(memo);
    agrees(&registry, right);
}

#[test]
fn support_small_model_agrees_after_events_between_every_use() {
    for shape in 0..81usize {
        for event in 0..13 {
            let (_, _, mut registry, [left, right, root, keep]) = fixture();
            for index in 0..4 {
                let parent = [left, right, keep][(shape / 3usize.pow(index)) % 3];
                registry.entries.push(ArtifactEntry {
                    left: if index == 0 {
                        root
                    } else {
                        ArtifactId::from_raw(3 + index)
                    },
                    right: parent,
                    context: registry.entries[root.raw() as usize].context,
                });
            }
            for raw in 0..registry.entries.len() {
                agrees(&registry, ArtifactId::from_raw(raw as u32));
            }
            let delayed = RegistryVec::new(registry.identity.clone(), registry.metadata.to_vec());
            for raw in 0..registry.entries.len() {
                agrees(&registry, ArtifactId::from_raw(raw as u32));
            }
            match event {
                0 => registry.entries[root.raw() as usize].left = keep,
                1 => registry.entries[root.raw() as usize].context |= FULL_SUPPORT,
                2 => {
                    registry.detach().unwrap();
                }
                3 => {
                    registry.metadata[0].provenance.ids =
                        registry.metadata[2].provenance.ids.clone()
                }
                4 => registry.contexts[0].owner += 1,
                5 => registry.entries.replace(copy_entries(&registry)),
                6 => registry.contexts.replace(registry.contexts.to_vec()),
                7 => registry.metadata.replace(registry.metadata.to_vec()),
                8 => registry.metadata = delayed,
                9 => {
                    registry.quarantine(ArtifactError::SuspectLedger);
                }
                10 => registry.entries[root.raw() as usize].context = u32::MAX,
                11 => {
                    registry.reserve_leaves(30);
                }
                _ => {
                    let mut values = copy_entries(&registry);
                    values[root.raw() as usize].right = keep;
                    registry.entries =
                        RegistryVec::new(Arc::new(RegistryIdentity::default()), values);
                }
            }
            for raw in 0..8 {
                agrees(&registry, ArtifactId::from_raw(raw));
            }
        }
    }
}

#[test]
fn support_pending_work_is_bounded_per_entry_on_a_shared_chain() {
    let (_, _, mut registry, [left, _, root, _]) = fixture();
    for _ in 0..512 {
        let previous = ArtifactId::from_raw((registry.entries.len() - 1) as u32);
        registry.entries.push(ArtifactEntry {
            left: previous,
            right: left,
            context: registry.entries[root.raw() as usize].context,
        });
    }
    clear(&registry);
    let before = counts(&registry);
    for _ in 0..2 {
        for raw in (0..registry.entries.len()).rev() {
            agrees(&registry, ArtifactId::from_raw(raw as u32));
        }
    }
    let nodes = registry.entries.len();
    assert_eq!(counts(&registry).0 - before.0, nodes);
    assert!(counts(&registry).1 - before.1 <= 4 * nodes);
}

#[test]
fn support_identity_formatting_releases_the_lock_before_calling_the_sink() {
    let (_, _, registry, [_, _, root, _]) = fixture();
    agrees(&registry, root);
    struct Sink<'a> {
        identity: &'a RegistryIdentity,
        locked: bool,
    }
    impl std::fmt::Write for Sink<'_> {
        fn write_str(&mut self, _: &str) -> std::fmt::Result {
            self.locked |= self.identity.support_memo().try_lock().is_err();
            Ok(())
        }
    }
    let mut sink = Sink {
        identity: &registry.identity,
        locked: false,
    };
    std::fmt::write(&mut sink, format_args!("{:?}", registry.identity)).unwrap();
    assert!(!sink.locked, "a formatting sink can re-enter the memo");
}

#[test]
fn support_right_parent_containment_shares_the_existing_buffer() {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    let ids: Vec<_> = [left, right, keep]
        .into_iter()
        .map(|id| registry.metadata(id).unwrap().provenance.as_slice()[0])
        .collect();
    let index = registry.entries[right.raw() as usize].left.raw() as usize;
    registry.metadata[index].provenance.ids = AssertionSupport::Many(Arc::new(ids));
    let right_ids = cached(&registry, right).unwrap();
    let joined = cached(&registry, root).unwrap();
    assert_eq!(joined.as_slice(), right_ids.as_slice());
    assert!(joined.shares_storage(&right_ids));
}

#[test]
fn support_new_union_publishes_only_its_used_capacity() {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    let ids: Vec<_> = [left, right, keep]
        .into_iter()
        .map(|id| registry.metadata(id).unwrap().provenance.as_slice()[0])
        .collect();
    let left_index = registry.entries[left.raw() as usize].left.raw() as usize;
    let right_index = registry.entries[right.raw() as usize].left.raw() as usize;
    registry.metadata[left_index].provenance.ids =
        AssertionSupport::Many(Arc::new(vec![ids[0], ids[1]]));
    registry.metadata[right_index].provenance.ids =
        AssertionSupport::Many(Arc::new(vec![ids[1], ids[2]]));
    let joined = cached(&registry, root).unwrap();
    assert_eq!(joined.as_slice(), ids);
    let AssertionSupport::Many(values) = joined else {
        panic!("three-element union");
    };
    assert_eq!(values.capacity(), values.len());
}

fn compose_walk(
    registry: &mut ArtifactRegistry,
    left: ArtifactId,
    right: ArtifactId,
) -> Result<ArtifactId, ArtifactError> {
    debug_assert_eq!(registry.shape(), JoinShape::Pairs);
    let result = (|| {
        if left == right || right.is_local() {
            return registry.require_live_artifact(left);
        }
        if left.is_local() {
            return registry.require_live_artifact(right);
        }
        let a = registry.entry(left)?;
        let b = registry.entry(right)?;
        let context = registry.compose_context(a.context(), b.context())?;
        let a = &registry.entries[left.raw() as usize];
        let b = &registry.entries[right.raw() as usize];
        if a.has_full_support() && context == a.context() {
            return Ok(left);
        }
        if b.has_full_support() && context == b.context() {
            return Ok(right);
        }
        if registry.admission.persistent() {
            if let Some(id) = dominance_walk(
                &registry.entries,
                &registry.metadata,
                registry.memoized.get_mut(),
                registry.capture.live_entries(),
                left,
                right,
                context,
            ) {
                return Ok(id);
            }
        }
        let full_support = (a.context | b.context) & FULL_SUPPORT;
        if registry.neutral(a) {
            return Ok(right);
        }
        if registry.neutral(b) {
            return Ok(left);
        }
        let id = ArtifactRegistry::next_id(registry.entries.len());
        if registry.memoized.get().is_some() {
            registry.memoized.take();
        }
        registry.entries.push(ArtifactEntry {
            left,
            right,
            context: context | full_support,
        });
        if let Some(live) = registry.capture.live_entries_mut() {
            live.insert(id, live.len());
        }
        Ok(id)
    })();
    let result = result.map_err(|error| registry.quarantine(error));
    #[cfg(test)]
    ancestry::differential::mutation(registry);
    result
}

fn dominance_walk(
    entries: &[ArtifactEntry],
    metadata: &[ArtifactMeta],
    mut memoized: Option<&mut Vec<OnceLock<Box<ArtifactMeta>>>>,
    positions: Option<&FxHashMap<ArtifactId, usize>>,
    left: ArtifactId,
    right: ArtifactId,
    context: u32,
) -> Option<ArtifactId> {
    let left_context = entries[left.raw() as usize].context();
    let right_context = entries[right.raw() as usize].context();
    if context != left_context && context != right_context {
        return None;
    }
    let left_ids = ArtifactRegistry::persistent_support(
        entries,
        metadata,
        memoized.as_deref_mut(),
        positions,
        left,
    )
    .ok()?;
    let right_ids =
        ArtifactRegistry::persistent_support(entries, metadata, memoized, positions, right).ok()?;
    if context == left_context && ProvenanceSet::contains_ids(&left_ids, &right_ids) {
        return Some(left);
    }
    if context == right_context && ProvenanceSet::contains_ids(&right_ids, &left_ids) {
        return Some(right);
    }
    None
}

fn dominance_cached(
    registry: &ArtifactRegistry,
    left: ArtifactId,
    right: ArtifactId,
    context: u32,
) -> Option<ArtifactId> {
    ArtifactRegistry::persistent_dominance(
        &registry.entries,
        &registry.metadata,
        None,
        registry.capture.live_entries(),
        left,
        right,
        context,
        registry.validation_revision().map(|_| {
            (
                registry.identity.support_memo(),
                registry.validation_containers(),
            )
        }),
    )
}

#[test]
fn support_dominance_keeps_context_reads_and_left_precedence() {
    let mut cases = 0;
    for kind in 0..8 {
        let (_, _, mut registry, [left, right, root, keep]) = fixture();
        let context = registry.entries[root.raw() as usize].context();
        let (a, b, context) = match kind {
            0 => (root, left, context),
            1 => (left, root, context),
            2 => (left, left, context),
            3 => (left, right, context),
            4 => (left, right, 987),
            5 => {
                registry.entries[root.raw() as usize].left = keep;
                (root, right, context)
            }
            6 => {
                registry.entries[root.raw() as usize].left = root;
                (root, right, context)
            }
            _ => {
                registry.entries[root.raw() as usize].context = DEFERRED_CONTEXT;
                registry.entries[right.raw() as usize].left = ArtifactId::from_raw(987);
                (root, right, context)
            }
        };
        assert_eq!(
            dominance_cached(&registry, a, b, context),
            dominance_walk(
                &registry.entries,
                &registry.metadata,
                None,
                registry.capture.live_entries(),
                a,
                b,
                context
            )
        );
        cases += 1;
    }
    assert_eq!(cases, 8);
    eprintln!("dominance ordering: {cases} of {cases} cases equal");
}

#[test]
fn support_composition_keeps_walk_first_errors_and_quarantine() {
    let mut cases = 0;
    for kind in 0..7 {
        let (_, _, mut current, [left, right, root, _]) = fixture();
        let (_, _, mut reference, [old_left, old_right, old_root, _]) = fixture();
        assert_eq!((left, right, root), (old_left, old_right, old_root));
        for registry in [&mut current, &mut reference] {
            match kind {
                0 => {
                    registry.entries[left.raw() as usize].context = u32::MAX;
                    registry.entries[right.raw() as usize].context = u32::MAX;
                }
                1 => registry.entries[left.raw() as usize].context = u32::MAX,
                2 => registry.entries[right.raw() as usize].context = u32::MAX,
                3 => {
                    registry.quarantine(ArtifactError::AlienProvenanceOwner);
                }
                4 => registry.failure = Some(ArtifactError::InvalidPhysicalGuard),
                5 => registry.contexts[0].owner += 1,
                _ => registry.entries[root.raw() as usize].left = root,
            }
        }
        let actual = current.compose(left, right);
        let expected = compose_walk(&mut reference, left, right);
        assert_eq!(actual, expected, "case {kind}");
        assert_eq!(current.failure, reference.failure, "case {kind} latch");
        cases += 1;
    }
    eprintln!("composition first errors: {cases} of {cases} cases equal");
}

#[test]
fn support_noncanonical_leaf_keeps_exact_order_and_join_normalization() {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    let ids: Vec<_> = [left, right, keep]
        .into_iter()
        .map(|id| registry.metadata(id).unwrap().provenance.as_slice()[0])
        .collect();
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata[index].provenance.ids =
        AssertionSupport::Many(Arc::new(vec![ids[2], ids[0], ids[2]]));
    assert_eq!(
        cached(&registry, left).unwrap().as_slice(),
        [ids[2], ids[0], ids[2]]
    );
    agrees(&registry, root);
    assert_eq!(cached(&registry, root).unwrap().as_slice(), ids);
}

#[test]
fn support_canonical_leaf_shares_its_admitted_buffer() {
    let (_, _, mut registry, [left, right, _, keep]) = fixture();
    let ids: Vec<_> = [left, right, keep]
        .into_iter()
        .map(|id| registry.metadata(id).unwrap().provenance.as_slice()[0])
        .collect();
    let mut buffer = Vec::with_capacity(50);
    buffer.extend_from_slice(&ids);
    let support = AssertionSupport::Many(Arc::new(buffer));
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    registry.metadata[index].provenance.ids = support.clone();
    let result = cached(&registry, left).unwrap();
    assert_eq!(result.as_slice(), ids);
    assert!(result.shares_storage(&support));
}

#[test]
fn support_revocation_frees_the_table_and_unshared_union() {
    let (_, _, mut registry, [left, right, root, keep]) = fixture();
    let ids: Vec<_> = [left, right, keep]
        .into_iter()
        .map(|id| registry.metadata(id).unwrap().provenance.as_slice()[0])
        .collect();
    let a = registry.entries[left.raw() as usize].left.raw() as usize;
    let b = registry.entries[right.raw() as usize].left.raw() as usize;
    registry.metadata[a].provenance.ids = AssertionSupport::Many(Arc::new(vec![ids[0], ids[1]]));
    registry.metadata[b].provenance.ids = AssertionSupport::Many(Arc::new(vec![ids[1], ids[2]]));
    let result = cached(&registry, root).unwrap();
    let AssertionSupport::Many(values) = result else {
        panic!("three-element union");
    };
    let weak = Arc::downgrade(&values);
    drop(values);
    let identity = registry.identity.clone();
    assert!(identity.support_memo().lock().unwrap().values.capacity() > 0);
    registry.entries[root.raw() as usize].context ^= FULL_SUPPORT;
    assert_eq!(identity.support_memo().lock().unwrap().values.capacity(), 0);
    assert!(weak.upgrade().is_none());
}

#[test]
fn support_failed_left_subtree_retains_its_completed_right_prefix() {
    let (_, _, mut registry, [left, right, root, _]) = fixture();
    let index = registry.entries[left.raw() as usize].left.raw() as usize;
    let id = registry.metadata[index].provenance.as_slice()[0];
    registry.metadata[index].provenance.ids = AssertionSupport::Many(Arc::new(vec![id, id]));
    {
        let mut memo = registry.identity.support_memo().lock().unwrap();
        assert!(memo
            .read(
                registry.validation_containers(),
                &registry.entries,
                &registry.metadata,
                root
            )
            .is_none());
        assert!(memo.values[root.raw() as usize].is_none());
        assert!(memo.values[left.raw() as usize].is_none());
        assert!(memo.values[right.raw() as usize].is_some());
    }
    let before = counts(&registry).0;
    agrees(&registry, right);
    assert_eq!(counts(&registry).0, before);
}

#[test]
fn support_shared_identity_rebuilds_keep_distinct_container_namespaces() {
    let (_, _, first, [_, _, root, _]) = fixture();
    let (_, _, mut rebuilt, [_, _, next, _]) = fixture();
    assert_eq!(root, next);
    rebuilt.identity = first.identity.clone();
    rebuilt.entries = RegistryVec::new(rebuilt.identity.clone(), copy_entries(&rebuilt));
    rebuilt.contexts = RegistryVec::new(rebuilt.identity.clone(), rebuilt.contexts.to_vec());
    rebuilt.metadata = RegistryVec::new(rebuilt.identity.clone(), rebuilt.metadata.to_vec());
    let first_ids = cached(&first, root).unwrap();
    let rebuilt_ids = cached(&rebuilt, next).unwrap();
    assert_ne!(first_ids.as_slice(), rebuilt_ids.as_slice());
    agrees(&first, root);
    agrees(&rebuilt, next);
    drop(first);
    agrees(&rebuilt, next);
}

#[test]
fn support_composition_fills_and_reuses_the_registry_memo() {
    let (_, _, mut registry, [_, _, root, keep]) = fixture();
    clear(&registry);
    let before = counts(&registry).0;
    registry.compose(root, keep).unwrap();
    let filled = counts(&registry).0;
    assert_eq!(filled - before, 4);
    registry.compose(root, keep).unwrap();
    assert_eq!(counts(&registry).0, filled);
}

#[test]
fn support_composition_leaves_the_memo_empty_under_a_foreign_container() {
    let (_, _, mut registry, [_, _, root, keep]) = fixture();
    let values = copy_entries(&registry);
    registry.entries = RegistryVec::new(Arc::new(RegistryIdentity::default()), values);
    clear(&registry);
    let before = counts(&registry).0;
    assert!(registry.validation_revision().is_none());
    registry.compose(root, keep).unwrap();
    assert!(empty(&registry));
    assert_eq!(counts(&registry).0, before);
}
