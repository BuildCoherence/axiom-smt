//! The antecedent-list registry against the pair registry: join records, the absorber, the conclusion check and
//! the shape each reader accepts.

use super::*;

/// An antecedent-list registry and a pair registry that receives the same leaves and, pair by pair, the same
/// joins.
struct Twins {
    snapshot: QuerySnapshot,
    lists: ArtifactRegistry,
    pairs: ArtifactRegistry,
    /// The pair registry's artifact for each artifact of the antecedent-list registry.
    twin: Vec<ArtifactId>,
}

impl Twins {
    fn new(snapshot: &QuerySnapshot) -> Self {
        Self {
            snapshot: snapshot.clone(),
            lists: ArtifactRegistry::with_antecedent_lists(),
            pairs: ArtifactRegistry::for_snapshot(snapshot, 0),
            twin: Vec::new(),
        }
    }

    fn twin(&self, id: ArtifactId) -> ArtifactId {
        if id.is_local() {
            id
        } else {
            self.twin[id.raw() as usize]
        }
    }

    fn bind(&mut self, id: ArtifactId, twin: ArtifactId) {
        if id.raw() as usize == self.twin.len() {
            self.twin.push(twin);
        }
    }

    fn admit(&mut self, metadata: ArtifactMeta) -> ArtifactId {
        let id = self
            .lists
            .admit_listed(metadata.clone(), &self.snapshot)
            .unwrap();
        let twin = self.pairs.admit(metadata, &self.snapshot).unwrap();
        self.bind(id, twin);
        id
    }

    /// The pair registry's left fold of `antecedents`.
    fn fold(&mut self, seed: ArtifactId, antecedents: &[ArtifactId]) -> ArtifactId {
        let mut folded = self.twin(seed);
        for &antecedent in antecedents {
            folded = self.pairs.compose(folded, self.twin(antecedent)).unwrap();
        }
        folded
    }

    /// Joins `antecedents` in both registries and requires equal metadata, discipline and guards.
    fn join(&mut self, antecedents: &[ArtifactId]) -> ArtifactId {
        let folded = self.fold(antecedents[0], &antecedents[1..]);
        let joined = self.lists.join_antecedents(antecedents).unwrap();
        self.bind(joined, folded);
        self.lists.conclude().unwrap();
        assert_eq!(self.lists.get(joined), self.pairs.get(folded));
        assert_eq!(self.lists.discipline(joined), self.pairs.discipline(folded));
        assert_eq!(self.lists.guards(joined), self.pairs.guards(folded));
        joined
    }
}

fn assertions(name: &str, count: usize) -> (Session, Vec<AssertionId>) {
    let mut session = Session::new();
    let p = boolean(&mut session, name);
    let ids = (0..count)
        .map(|_| session.assert(p, None).unwrap())
        .collect();
    (session, ids)
}

fn query_metadata(snapshot: &QuerySnapshot, ids: &[AssertionId]) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::SingleQuery,
        ProvenanceSet::for_snapshot(ids.iter().copied(), snapshot).unwrap(),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(snapshot).unwrap()),
    )
    .unwrap()
}

fn local_metadata(snapshot: &QuerySnapshot) -> ArtifactMeta {
    ArtifactMeta::new(
        PassDiscipline::Local,
        ProvenanceSet::for_local_scaffolding(snapshot),
        ValidityContext::Local,
    )
    .unwrap()
}

fn guarded(metadata: ArtifactMeta, guard: Lit) -> ArtifactMeta {
    metadata.with_guards(PhysicalGuards::new(vec![guard]).unwrap())
}

fn never_stops() -> impl FnMut() -> Result<(), crate::check_control::StopReason> {
    || Ok(())
}

#[test]
fn a_join_is_one_record_whatever_the_order_and_repetition_of_its_antecedents() {
    let (mut session, ids) = assertions("join-record", 5);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let leaves: Vec<_> = ids[..4]
        .iter()
        .map(|&id| twins.admit(scoped_metadata(&snapshot, &[id])))
        .collect();
    let entries = twins.lists.len();
    assert_eq!(twins.lists.join_antecedents(&leaves[..1]), Ok(leaves[0]));
    assert_eq!(twins.lists.len(), entries);

    let ordered = twins.join(&leaves);
    assert_eq!(twins.lists.len(), entries + 1);
    assert_eq!(twins.lists.get(ordered).provenance().as_slice(), &ids[..4]);
    let shuffled = twins.join(&[
        leaves[3], leaves[1], leaves[1], leaves[0], leaves[2], leaves[3],
    ]);
    assert_eq!(twins.lists.len(), entries + 2);
    assert_eq!(twins.lists.get(shuffled), twins.lists.get(ordered));

    let nested = twins.join(&[ordered, shuffled, leaves[0]]);
    assert_eq!(twins.lists.get(nested), twins.lists.get(ordered));
    assert_eq!(
        twins.lists.represented_ancestry(nested).len(),
        leaves.len() + 3
    );
}

#[test]
fn joins_materialize_the_metadata_pair_composition_gives() {
    let (mut session, ids) = assertions("join-metadata", 4);
    let p = boolean(&mut session, "join-metadata-assumption");
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let local = twins.admit(local_metadata(&snapshot));
    let scoped = twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let other = twins.admit(scoped_metadata(&snapshot, &ids[1..3]));
    let query = twins.admit(query_metadata(&snapshot, &ids[2..]));
    let guarded_scoped = twins.admit(guarded(scoped_metadata(&snapshot, &ids[..2]), Lit(1)));
    let guarded_query = twins.admit(guarded(query_metadata(&snapshot, &ids[3..]), Lit(3)));

    let scoped_join = twins.join(&[scoped, other]);
    assert_eq!(
        twins.lists.discipline(scoped_join),
        Ok(PassDiscipline::Scoped)
    );
    let mixed = twins.join(&[scoped, query]);
    assert_eq!(
        twins.lists.discipline(mixed),
        Ok(PassDiscipline::SingleQuery)
    );
    let with_local = twins.join(&[local, other]);
    assert_eq!(twins.lists.get(with_local), twins.lists.get(other));
    let guards = twins.join(&[guarded_scoped, other, guarded_query]);
    assert_eq!(twins.lists.guards(guards).unwrap(), &[Lit(1), Lit(3)]);
    let of_joins = twins.join(&[scoped_join, guards, mixed]);
    assert_eq!(
        twins.lists.get(of_joins).provenance().as_slice(),
        ids.as_slice()
    );

    let checked = twins.lists.check(&snapshot).unwrap();
    let exported = checked
        .try_get(checked.answer_id_for_test(of_joins.raw()))
        .unwrap();
    assert_eq!(exported.provenance().as_slice(), ids.as_slice());
    assert_eq!(exported.discipline(), PassDiscipline::SingleQuery);
    assert_eq!(exported.guards(), &[Lit(1), Lit(3)]);
}

#[test]
fn a_root_join_returns_what_the_pair_fold_returns() {
    let (mut session, ids) = assertions("root-join", 3);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let neutral = twins.admit(local_metadata(&snapshot));
    let a = twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let b = twins.admit(scoped_metadata(&snapshot, &ids[1..2]));
    let c = twins.admit(scoped_metadata(&snapshot, &ids[2..]));
    let local = ArtifactId::LOCAL;
    let cases: &[(ArtifactId, &[ArtifactId])] = &[
        (local, &[]),
        (local, &[local, local]),
        (local, &[neutral, local]),
        (neutral, &[]),
        (neutral, &[neutral, local]),
        (a, &[]),
        (a, &[neutral, local, a]),
        (neutral, &[a, neutral]),
        (local, &[neutral, b, b]),
        (a, &[b]),
        (a, &[b, b, a, neutral, c]),
        (neutral, &[c, local, a]),
    ];
    for &(seed, rest) in cases {
        let folded = twins.fold(seed, rest);
        let entries = twins.lists.len();
        let joined = twins
            .lists
            .join(seed, rest.iter().copied(), neutral)
            .unwrap();
        if folded.is_local() || twins.pairs.entry(folded).unwrap().right.is_local() {
            assert_eq!(twins.twin(joined), folded, "{seed:?} {rest:?}");
            assert_eq!(twins.lists.len(), entries);
        } else {
            twins.bind(joined, folded);
            assert_eq!(twins.lists.len(), entries + 1);
            assert_eq!(twins.lists.get(joined), twins.pairs.get(folded));
        }
    }
    twins.lists.conclude().unwrap();
    twins.lists.assert_pairwise_agreement();
}

#[test]
fn the_top_full_support_leaf_absorbs_and_no_other_artifact_does() {
    let (mut session, ids) = assertions("absorber", 3);
    let p = boolean(&mut session, "absorber-assumption");
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let partial = twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let other = twins.admit(scoped_metadata(&snapshot, &ids[1..2]));
    // No full-support leaf yet: every join is a record.
    let entries = twins.lists.len();
    twins.join(&[partial, other]);
    assert_eq!(twins.lists.len(), entries + 1);
    // A later leaf of the same context with part of the support does not absorb either.
    let third = twins.admit(scoped_metadata(&snapshot, &ids[2..]));
    let entries = twins.lists.len();
    assert_ne!(twins.join(&[partial, third]), third);
    assert_eq!(twins.lists.len(), entries + 1);

    let full = twins.admit(scoped_metadata(&snapshot, &ids));
    let entries = twins.lists.len();
    assert_eq!(twins.lists.join_antecedents(&[partial, full]), Ok(full));
    assert_eq!(twins.join(&[other, full, partial]), full);
    assert_eq!(
        twins
            .lists
            .join(partial, [other, full].into_iter(), ArtifactId::LOCAL),
        Ok(full)
    );
    assert_eq!(twins.lists.len(), entries);
    // A second full-support leaf of the same context does not take the absorber's place.
    let partial_query = twins.admit(query_metadata(&snapshot, &ids[2..]));
    let entries = twins.lists.len();
    // The single-query context is now the top, and no leaf of it has full support: the scoped full-support
    // leaf no longer absorbs, because joining it with a single-query leaf changes its context.
    let joined = twins.join(&[full, partial]);
    assert_ne!(joined, full);
    let promoted = twins.join(&[full, partial_query]);
    assert_eq!(
        twins.lists.discipline(promoted),
        Ok(PassDiscipline::SingleQuery)
    );
    assert_eq!(twins.lists.len(), entries + 2);
    // Nor does a full-support leaf admitted into the scoped context while the single-query context is the top.
    let late = twins.admit(scoped_metadata(&snapshot, &ids));
    let entries = twins.lists.len();
    assert_ne!(twins.join(&[late, partial_query]), late);
    assert_eq!(twins.lists.len(), entries + 1);

    // A full-support leaf of the top context takes the register over.
    let full_query = twins.admit(query_metadata(&snapshot, &ids));
    let entries = twins.lists.len();
    assert_eq!(twins.join(&[full, partial_query, full_query]), full_query);
    assert_eq!(twins.join(&[full_query, promoted]), full_query);
    assert_ne!(twins.join(&[full, partial]), full);
    assert_eq!(twins.lists.len(), entries + 1);
    twins.lists.check(&snapshot).unwrap();
}

#[test]
fn a_guarded_leaf_leaves_the_ledger_without_an_absorber() {
    let (mut session, ids) = assertions("guarded-absorber", 2);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for guarded_first in [false, true] {
        let mut twins = Twins::new(&snapshot);
        let guard = guarded(scoped_metadata(&snapshot, &ids[..1]), Lit(5));
        let (full, guarded_leaf) = if guarded_first {
            let guarded_leaf = twins.admit(guard);
            (twins.admit(scoped_metadata(&snapshot, &ids)), guarded_leaf)
        } else {
            let full = twins.admit(scoped_metadata(&snapshot, &ids));
            let plain = twins.admit(scoped_metadata(&snapshot, &ids[1..]));
            assert_eq!(twins.lists.join_antecedents(&[plain, full]), Ok(full));
            (full, twins.admit(guard))
        };
        let plain = twins.admit(scoped_metadata(&snapshot, &ids[1..]));
        // The composed context carries the guard, which the full-support leaf lacks.
        let joined = twins.join(&[full, guarded_leaf]);
        assert_ne!(joined, full);
        assert_eq!(twins.lists.guards(joined).unwrap(), &[Lit(5)]);
        // No leaf absorbs any more, the unguarded join included.
        assert_ne!(twins.join(&[full, plain]), full);
    }

    // A full-support leaf of the strongest context that carries the guard itself: the register stays empty.
    let (mut session, ids) = assertions("guarded-top", 2);
    let p = boolean(&mut session, "guarded-top-assumption");
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let plain = twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let guarded_full = twins.admit(guarded(query_metadata(&snapshot, &ids), Lit(5)));
    let entries = twins.lists.len();
    assert_ne!(twins.join(&[plain, guarded_full]), guarded_full);
    assert_eq!(twins.lists.len(), entries + 1);
}

#[test]
fn a_full_support_leaf_admitted_while_a_context_waits_absorbs() {
    let (mut session, ids) = assertions("waiting-context", 3);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    let partial = twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let other = twins.admit(scoped_metadata(&snapshot, &ids[1..2]));
    // The first join looks at the one context there is and finds no full-support leaf.
    twins.join(&[partial, other]);
    // A weaker context arrives, then the full-support leaf of the context that stays the top.
    let local = twins.admit(local_metadata(&snapshot));
    let full = twins.admit(scoped_metadata(&snapshot, &ids));
    let entries = twins.lists.len();
    assert_eq!(twins.join(&[partial, full]), full);
    assert_eq!(twins.join(&[local, other, full]), full);
    assert_eq!(twins.lists.len(), entries);
}

#[test]
fn an_absorbed_join_still_rejects_an_unknown_antecedent() {
    let (mut session, ids) = assertions("absorbed-unknown", 2);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut ledger = ArtifactRegistry::with_antecedent_lists();
    let full = ledger
        .admit_listed(scoped_metadata(&snapshot, &ids), &snapshot)
        .unwrap();
    assert_eq!(
        ledger.join_antecedents(&[full, ArtifactId::from_raw(17)]),
        Err(ArtifactError::UnknownArtifactId(17))
    );
    assert_eq!(ledger.failure(), Some(ArtifactError::UnknownArtifactId(17)));
    assert_eq!(ledger.len(), 0);
    assert_eq!(
        ledger.join_antecedents(&[full, full]),
        Err(ArtifactError::UnknownArtifactId(17))
    );
}

#[test]
fn conclusion_rejects_what_pair_composition_rejects() {
    let (mut session, ids) = assertions("conclusion", 2);
    let p = boolean(&mut session, "conclusion-assumption");
    let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
    let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let alien = Session::new()
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let rejected: [(ArtifactMeta, ArtifactError); 2] = [
        (
            query_metadata(&changed, &ids[..1]),
            ArtifactError::IncompatibleSingleQueryContexts,
        ),
        (local_metadata(&alien), ArtifactError::AlienProvenanceOwner),
    ];
    for (metadata, error) in rejected {
        // Whether or not a join names both contexts, and whether or not one absorbed it.
        for (full_support, joined) in [(false, false), (false, true), (true, true)] {
            let support = if full_support { &ids[..] } else { &ids[1..] };
            let mut pairs = ArtifactRegistry::for_snapshot(&snapshot, 0);
            let mut lists = ArtifactRegistry::with_antecedent_lists();
            let first = lists
                .admit_listed(query_metadata(&snapshot, support), &snapshot)
                .unwrap();
            pairs
                .admit(query_metadata(&snapshot, support), &snapshot)
                .unwrap();
            let second = lists.insert(metadata.clone());
            pairs.insert(metadata.clone());
            if joined {
                lists.join_antecedents(&[first, second]).unwrap();
            }
            assert_eq!(pairs.compose(first, second), Err(error));
            assert_eq!(lists.conclude(), Err(error));
            assert_eq!(lists.failure(), Some(error));
            assert_eq!(lists.len(), 0);
            assert_eq!(lists.conclude(), Err(error));
        }
    }
}

#[test]
fn every_conclusion_requires_every_scope_to_be_live() {
    let (mut session, ids) = assertions("conclusion-liveness", 1);
    session.push(1).unwrap();
    let p = boolean(&mut session, "conclusion-liveness-inner");
    let inner = session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut ledger = ArtifactRegistry::with_antecedent_lists();
    let outer_leaf = ledger
        .admit_listed(
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                ProvenanceSet::for_snapshot([ids[0]], &snapshot).unwrap(),
                ValidityContext::Scoped(ScopeToken::for_assertion(&snapshot, ids[0]).unwrap()),
            )
            .unwrap(),
            &snapshot,
        )
        .unwrap();
    let inner_leaf = ledger
        .admit_listed(scoped_metadata(&snapshot, &[inner]), &snapshot)
        .unwrap();
    let joined = ledger.join_antecedents(&[outer_leaf, inner_leaf]).unwrap();
    assert_eq!(ledger.conclude(), Ok(()));
    assert_eq!(
        ledger.get(joined).validity(),
        &ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot))
    );
    // Nothing is recorded after the first conclusion; the second still sees the scope retire.
    session.pop(1).unwrap();
    assert_eq!(
        ledger.conclude(),
        Err(ArtifactError::IncompatibleScopedContexts)
    );
    assert_eq!(
        ledger.failure(),
        Some(ArtifactError::IncompatibleScopedContexts)
    );
}

#[test]
fn conclusion_checks_the_antecedents_of_every_join_once() {
    let (mut session, ids) = assertions("conclusion-antecedents", 3);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let build = || {
        let mut ledger = ArtifactRegistry::with_antecedent_lists();
        let leaves: Vec<_> = ids
            .iter()
            .map(|&id| {
                ledger
                    .admit_listed(scoped_metadata(&snapshot, &[id]), &snapshot)
                    .unwrap()
            })
            .collect();
        let joined = ledger.join_antecedents(&leaves).unwrap();
        (ledger, joined)
    };
    fn stored(ledger: &mut ArtifactRegistry) -> &mut Vec<ArtifactId> {
        &mut ledger.lists_mut().unwrap().stored
    }

    // An antecedent that is not an earlier entry: beyond the ledger, the join itself, the reserved identity.
    for unknown in [17, 3, u32::MAX] {
        let (mut ledger, joined) = build();
        assert_eq!(joined.raw(), 3);
        stored(&mut ledger)[1] = ArtifactId::from_raw(unknown);
        assert_eq!(
            ledger.conclude(),
            Err(ArtifactError::UnknownArtifactId(unknown))
        );
        assert_eq!(
            ledger.try_get(joined),
            Err(ArtifactError::UnknownArtifactId(unknown))
        );
    }
    // A record whose span leaves the stored antecedents, or names fewer than two.
    for (left, right) in [(1, 3), (0, 1), (2, 0)] {
        let (mut ledger, joined) = build();
        let entry = &mut ledger.entries[joined.raw() as usize];
        (entry.left, entry.right) = (ArtifactId(left), ArtifactId(right));
        assert_eq!(ledger.conclude(), Err(ArtifactError::SuspectLedger));
    }
    // A record that names a context the way a pair join does.
    let (mut ledger, joined) = build();
    ledger.entries[joined.raw() as usize].context = 0;
    assert_eq!(ledger.conclude(), Err(ArtifactError::SuspectLedger));
    // Entries a conclusion covered are not read again; later ones are.
    let (mut ledger, joined) = build();
    ledger.conclude().unwrap();
    stored(&mut ledger)[0] = ArtifactId::from_raw(17);
    assert_eq!(ledger.conclude(), Ok(()));
    let later = ledger
        .join_antecedents(&[joined, ArtifactId::from_raw(0)])
        .unwrap();
    stored(&mut ledger)[4] = ArtifactId::from_raw(later.raw());
    assert_eq!(
        ledger.conclude(),
        Err(ArtifactError::UnknownArtifactId(later.raw()))
    );
}

#[test]
fn antecedent_space_ends_below_the_leaf_marker() {
    let limit = u32::MAX as usize;
    assert_eq!(antecedent_span(0, 2), Ok((0, 2)));
    assert_eq!(antecedent_span(limit - 3, 2), Ok((u32::MAX - 3, 2)));
    for (offset, count) in [(limit - 2, 2), (limit, 0), (0, limit), (usize::MAX, 2)] {
        assert_eq!(
            antecedent_span(offset, count),
            Err(ArtifactError::AntecedentSpaceExhausted)
        );
    }
    // A ledger whose stored antecedents reach the limit quarantines instead of wrapping an offset.
    let (mut session, ids) = assertions("antecedent-space", 2);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut ledger = ArtifactRegistry::with_antecedent_lists();
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| {
            ledger
                .admit_listed(scoped_metadata(&snapshot, &[id]), &snapshot)
                .unwrap()
        })
        .collect();
    let stored = &mut ledger.lists_mut().unwrap().stored;
    stored.extend(leaves.iter().copied());
    assert_eq!(
        antecedent_span(limit - 1, stored.len()),
        Err(ArtifactError::AntecedentSpaceExhausted)
    );
}

#[test]
fn each_reader_rejects_the_other_join_shape() {
    let (mut session, ids) = assertions("join-shape", 2);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mismatch = ArtifactError::JoinShapeMismatch;
    let inspection = |error: ArtifactInspectionError| match error {
        ArtifactInspectionError::Artifact(error) => error,
        ArtifactInspectionError::Stopped(reason) => panic!("stopped: {reason:?}"),
    };
    let mut lists = ArtifactRegistry::with_antecedent_lists();
    assert_eq!(lists.join_shape(), JoinShape::AntecedentLists);
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| {
            lists
                .admit_listed(scoped_metadata(&snapshot, &[id]), &snapshot)
                .unwrap()
        })
        .collect();
    let joined = lists.join_antecedents(&leaves).unwrap();
    lists.conclude().unwrap();

    assert_eq!(
        ArtifactRegistry::collect_support::<false>(
            &lists.entries,
            &lists.metadata,
            joined,
            |_, _| false
        ),
        Err(mismatch)
    );
    assert_eq!(
        ArtifactRegistry::collect_support::<true>(
            &lists.entries,
            &lists.metadata,
            joined,
            |_, _| false
        ),
        Err(mismatch)
    );
    assert_eq!(
        ArtifactRegistry::persistent_support(&lists.entries, &lists.metadata, None, None, joined),
        Err(mismatch)
    );
    assert_eq!(lists.ancestry_node(joined).err(), Some(mismatch));
    assert_eq!(
        lists
            .selected_roots([joined], &mut never_stops())
            .map_err(inspection),
        Err(mismatch)
    );
    assert_eq!(
        lists
            .classify_retirement(&snapshot, [joined], &Default::default(), &mut never_stops())
            .map(|_| ())
            .map_err(inspection),
        Err(mismatch)
    );
    assert_eq!(
        lists
            .inspect_roots(&snapshot, [joined], &mut never_stops())
            .map_err(inspection),
        Err(mismatch)
    );
    assert_eq!(
        lists
            .export_controlled(&snapshot, [joined], &mut never_stops())
            .map(|_| ())
            .map_err(inspection),
        Err(mismatch)
    );
    assert_eq!(
        lists
            .prune_retired(&snapshot, [joined], &mut never_stops())
            .map_err(inspection),
        Err(mismatch)
    );
    assert_eq!(lists.detach(), Err(mismatch));
    // None of the rejections quarantined the ledger or changed what it holds.
    assert_eq!(lists.failure(), None);
    assert_eq!(lists.get(joined).provenance().as_slice(), ids.as_slice());

    let mut pairs = ArtifactRegistry::for_snapshot(&snapshot, 0);
    assert_eq!(pairs.join_shape(), JoinShape::Pairs);
    let leaves: Vec<_> = ids
        .iter()
        .map(|&id| {
            pairs
                .admit(scoped_metadata(&snapshot, &[id]), &snapshot)
                .unwrap()
        })
        .collect();
    let composed = pairs.compose(leaves[0], leaves[1]).unwrap();
    assert_eq!(pairs.materialize_list(composed).err(), Some(mismatch));
    assert_eq!(
        pairs.antecedents(&pairs.entries[composed.raw() as usize]),
        Err(mismatch)
    );
    assert_eq!(pairs.failure(), None);
    assert_eq!(pairs.get(composed).provenance().as_slice(), ids.as_slice());
    assert_eq!(pairs.conclude(), Err(mismatch));
    for attempt in 0..3 {
        let mut pairs = ArtifactRegistry::for_snapshot(&snapshot, 0);
        let leaf = pairs
            .admit(scoped_metadata(&snapshot, &ids[..1]), &snapshot)
            .unwrap();
        let rejected = match attempt {
            0 => pairs.join_antecedents(&[leaf, leaf]),
            1 => pairs.join(leaf, [leaf].into_iter(), ArtifactId::LOCAL),
            _ => pairs.admit_listed(scoped_metadata(&snapshot, &ids), &snapshot),
        };
        assert_eq!(rejected, Err(mismatch));
        assert_eq!(pairs.failure(), Some(mismatch));
    }
}

#[test]
fn the_list_state_adds_no_bytes_to_a_registry() {
    #[allow(dead_code)]
    enum PairCapture {
        Empty,
        Fresh(QueryCaptureIdentity),
        Detached(Option<Box<FxHashMap<ArtifactId, usize>>>),
    }
    assert_eq!(
        std::mem::size_of::<ArtifactCapture>(),
        std::mem::size_of::<PairCapture>()
    );
}

#[test]
fn the_fast_context_proof_agrees_with_the_pair_check_on_random_context_sets() {
    let mut first_session = Session::new();
    let first = first_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut second_session = Session::new();
    let second = second_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let query_a = SingleQueryKey::for_snapshot(&first).unwrap();
    let query_b = SingleQueryKey::for_snapshot(&second).unwrap();

    let root = ScopeIdentity::new(1, 1, None);
    let fork_a = ScopeIdentity::new(1, 2, Some(Arc::clone(&root)));
    let fork_b = ScopeIdentity::new(1, 3, Some(Arc::clone(&root)));
    let a_child = ScopeIdentity::new(1, 4, Some(Arc::clone(&fork_a)));
    let a_grandchild = ScopeIdentity::new(1, 5, Some(Arc::clone(&a_child)));
    let b_child = ScopeIdentity::new(1, 6, Some(Arc::clone(&fork_b)));
    let alien_root = ScopeIdentity::new(2, 1, None);
    let alien_child = ScopeIdentity::new(2, 2, Some(Arc::clone(&alien_root)));
    let alien_grandchild = ScopeIdentity::new(2, 3, Some(Arc::clone(&alien_child)));
    let scopes = [
        (1, Arc::clone(&root)),
        (1, Arc::clone(&fork_a)),
        (1, Arc::clone(&fork_b)),
        (1, Arc::clone(&a_child)),
        (1, Arc::clone(&a_grandchild)),
        (1, Arc::clone(&b_child)),
        (2, Arc::clone(&alien_root)),
        (2, Arc::clone(&alien_child)),
        (2, Arc::clone(&alien_grandchild)),
    ];

    let mut state = 0x9e37_79b9_7f4a_7c15;
    let pick = |state: &mut u64, count: usize| -> usize {
        *state = state.wrapping_mul(6_364_136_223).wrapping_add(1_442_699);
        ((*state >> 16) as usize) % count
    };

    for _ in 0..2_000 {
        let count = 1 + pick(&mut state, 8);
        let mut contexts = Vec::with_capacity(count);
        for _ in 0..count {
            let validity = match pick(&mut state, 10) {
                0..=3 => ValidityContext::Local,
                4..=7 => {
                    let scope = scopes[pick(&mut state, scopes.len())].1.clone();
                    ValidityContext::Scoped(ScopeToken::from_identity(scope))
                }
                _ => match pick(&mut state, 4) {
                    0 | 2 => ValidityContext::SingleQuery(Arc::clone(&query_a)),
                    1 => ValidityContext::SingleQuery(Arc::clone(&query_b)),
                    _ => {
                        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&first).unwrap())
                    }
                },
            };
            contexts.push(ArtifactContext {
                owner: 1 + pick(&mut state, 2) as u64,
                validity,
                guards: if pick(&mut state, 2) == 0 {
                    PhysicalGuards::default()
                } else {
                    PhysicalGuards::new(vec![Lit(201)]).unwrap()
                },
            });
        }
        for index in (1..contexts.len()).rev() {
            contexts.swap(index, pick(&mut state, index + 1));
        }
        let checked = pick(&mut state, contexts.len() + 1);
        assert_eq!(
            ArtifactRegistry::compatible_contexts(&contexts, checked),
            ArtifactRegistry::pairs_compatible(&contexts, checked),
            "checked {checked}: {contexts:?}"
        );
    }
}

#[test]
fn a_deep_scope_chain_concludes() {
    const DEPTH: usize = 20_000;
    let mut session = Session::new();
    for _ in 0..DEPTH {
        session.push(1).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut ledger = ArtifactRegistry::with_antecedent_lists();
    let scope = snapshot.scope();
    for depth in 1..=DEPTH {
        let ancestor = scope.ancestor_at(depth).unwrap();
        ledger.contexts.push(ArtifactContext {
            owner: 1,
            validity: ValidityContext::Scoped(ScopeToken::from_identity(Arc::clone(ancestor))),
            guards: PhysicalGuards::default(),
        });
    }
    assert_eq!(ledger.conclude(), Ok(()));
}

fn unguarded(owner: u64, validity: ValidityContext) -> ArtifactContext {
    ArtifactContext {
        owner,
        validity,
        guards: PhysicalGuards::default(),
    }
}

#[test]
fn sibling_scopes_fall_back_to_their_pair_error() {
    let root = ScopeIdentity::new(1, 1, None);
    let fork_a = ScopeIdentity::new(1, 2, Some(Arc::clone(&root)));
    let fork_b = ScopeIdentity::new(1, 3, Some(Arc::clone(&root)));
    let contexts = [
        unguarded(
            1,
            ValidityContext::Scoped(ScopeToken::from_identity(Arc::clone(&fork_a))),
        ),
        unguarded(
            1,
            ValidityContext::Scoped(ScopeToken::from_identity(Arc::clone(&fork_b))),
        ),
    ];
    assert_eq!(
        ArtifactRegistry::compatible_contexts(&contexts, 0),
        Err(ArtifactError::IncompatibleScopedContexts)
    );
}

#[test]
fn distinct_single_queries_fall_back_to_their_pair_error() {
    let mut first_session = Session::new();
    let first = first_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut second_session = Session::new();
    let second = second_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let contexts = [
        unguarded(
            1,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&first).unwrap()),
        ),
        unguarded(
            1,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&second).unwrap()),
        ),
    ];
    assert_eq!(
        ArtifactRegistry::compatible_contexts(&contexts, 0),
        Err(ArtifactError::IncompatibleSingleQueryContexts)
    );
}

#[test]
fn mixed_provenance_owners_fall_back_to_their_pair_error() {
    let root = ScopeIdentity::new(1, 1, None);
    let fork = ScopeIdentity::new(1, 2, Some(Arc::clone(&root)));
    let contexts = [
        unguarded(
            1,
            ValidityContext::Scoped(ScopeToken::from_identity(Arc::clone(&fork))),
        ),
        unguarded(2, ValidityContext::Scoped(ScopeToken::from_identity(fork))),
    ];
    assert_eq!(
        ArtifactRegistry::compatible_contexts(&contexts, 0),
        Err(ArtifactError::AlienProvenanceOwner)
    );
}

#[test]
fn a_scope_outside_the_single_query_scope_falls_back_to_the_pair_error() {
    let mut first_session = Session::new();
    let first = first_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut second_session = Session::new();
    second_session.push(1).unwrap();
    let second = second_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let contexts = [
        unguarded(
            1,
            ValidityContext::Scoped(ScopeToken::for_snapshot(&second)),
        ),
        unguarded(
            1,
            ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&first).unwrap()),
        ),
    ];
    assert_eq!(
        ArtifactRegistry::compatible_contexts(&contexts, 0),
        Err(ArtifactError::IncompatibleScopedContexts)
    );
}

#[test]
fn the_fast_context_proof_holds_exactly_when_every_pair_composes() {
    let snapshots: Vec<_> = (0..3)
        .map(|_| {
            Session::new()
                .prepare_query(&[], CheckLimits::default())
                .unwrap()
        })
        .collect();
    let root = ScopeIdentity::new(1, 1, None);
    let fork_a = ScopeIdentity::new(1, 2, Some(Arc::clone(&root)));
    let fork_b = ScopeIdentity::new(1, 3, Some(Arc::clone(&root)));
    let a_child = ScopeIdentity::new(1, 4, Some(Arc::clone(&fork_a)));
    let a_grandchild = ScopeIdentity::new(1, 5, Some(Arc::clone(&a_child)));
    let b_child = ScopeIdentity::new(1, 6, Some(Arc::clone(&fork_b)));
    let alien_root = ScopeIdentity::new(2, 1, None);
    let scoped = |scope: &Arc<ScopeIdentity>| {
        ValidityContext::Scoped(ScopeToken::from_identity(Arc::clone(scope)))
    };
    let query = |snapshot: &QuerySnapshot, scope: &Arc<ScopeIdentity>| {
        ValidityContext::SingleQuery(Arc::new(SingleQueryKey {
            capture: snapshot.capture_identity(),
            scope: ScopeToken::from_identity(Arc::clone(scope)),
            assumptions: Box::default(),
        }))
    };
    let validities = [
        ValidityContext::Local,
        scoped(&root),
        scoped(&fork_a),
        scoped(&fork_b),
        scoped(&a_child),
        scoped(&a_grandchild),
        scoped(&b_child),
        scoped(&alien_root),
        query(&snapshots[0], &root),
        query(&snapshots[1], &a_child),
        // Equal to the key before it, in another allocation.
        query(&snapshots[1], &a_child),
        query(&snapshots[2], &b_child),
    ];
    let universe: Vec<_> = [1, 2]
        .into_iter()
        .flat_map(|owner| {
            validities
                .iter()
                .map(move |validity| unguarded(owner, validity.clone()))
        })
        .collect();
    let mut sets = 0;
    for size in 1..=3 {
        let mut chosen = vec![0; size];
        loop {
            let contexts: Vec<_> = chosen
                .iter()
                .map(|&index| universe[index].clone())
                .collect();
            let pairs = |checked: usize| -> Result<(), ArtifactError> {
                for index in checked..size {
                    for earlier in &contexts[..index] {
                        earlier.stronger(&contexts[index])?;
                    }
                }
                Ok(())
            };
            assert_eq!(
                ArtifactRegistry::provably_compatible(&contexts),
                pairs(0).is_ok(),
                "{contexts:?}"
            );
            for checked in 0..=size {
                assert_eq!(
                    ArtifactRegistry::compatible_contexts(&contexts, checked),
                    pairs(checked),
                    "checked {checked}: {contexts:?}"
                );
            }
            sets += 1;
            let Some(position) = chosen.iter().rposition(|&index| index + 1 < universe.len())
            else {
                break;
            };
            chosen[position] += 1;
            chosen[position + 1..].fill(0);
        }
    }
    assert_eq!(sets, 24 + 24 * 24 + 24 * 24 * 24);
}

#[test]
fn a_context_admitted_after_a_conclusion_is_checked_against_every_earlier_one() {
    let root = ScopeIdentity::new(1, 1, None);
    let fork_a = ScopeIdentity::new(1, 2, Some(Arc::clone(&root)));
    let fork_b = ScopeIdentity::new(1, 3, Some(Arc::clone(&root)));
    let mut ledger = ArtifactRegistry::with_antecedent_lists();
    for scope in [root, fork_a] {
        ledger.contexts.push(unguarded(
            1,
            ValidityContext::Scoped(ScopeToken::from_identity(scope)),
        ));
    }
    assert_eq!(ledger.conclude(), Ok(()));
    ledger.contexts.push(unguarded(
        1,
        ValidityContext::Scoped(ScopeToken::from_identity(fork_b)),
    ));
    assert_eq!(
        ledger.conclude(),
        Err(ArtifactError::IncompatibleScopedContexts)
    );
}

/// A bind difference with a refusal class other than the scope-liveness refusal still latches and
/// panics: the tolerance is specific to the scope-liveness refusal, not every refusal class.
#[test]
fn a_bind_difference_with_another_refusal_class_still_panics() {
    let (mut session, ids) = assertions("witness-other-class", 2);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&snapshot);
    twins.admit(scoped_metadata(&snapshot, &ids[..1]));
    let b = twins.admit(scoped_metadata(&snapshot, &ids[1..]));
    // The pair side carries a refusal class other than the scope-liveness refusal: a single-query
    // context from a different snapshot is admitted here but is alien to the pair ledger.
    let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let alien = twins.pairs.insert(query_metadata(&changed, &ids[..1]));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let join = twins.lists.shadow_open(alien);
        twins.lists.shadow_bind(b, join);
        twins.lists.assert_pairwise_agreement();
    }));
    // The bind maps a list artifact to an identity the pair ledger never bound: the panic must name
    // that unbound identity, not merely be any panic.
    let Some(message) = payload_message(&result) else {
        panic!("expected a panic for the unbound pairwise identity");
    };
    assert!(
        message.contains("unknown pairwise ArtifactId(4294967294)"),
        "expected the unbound pairwise identity in the panic, got: {message}"
    );
}

/// The panic payload's message, when the closure panicked with a string payload.
fn payload_message(
    result: &std::result::Result<(), Box<dyn std::any::Any + Send>>,
) -> Option<String> {
    let payload = result.as_ref().err()?;
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
}

/// A refusal class other than the scope-liveness refusal, latched before a conclusion that rejects
/// with the scope class, still panics with the admission-difference message: the tolerance is
/// specific to the scope-liveness refusal, so a foreign single-query refusal is latched, not deferred
/// to the conclusion where the list ledger rejects with the scope class.
#[test]
fn a_non_scope_refusal_latched_before_a_scope_class_conclusion_still_panics() {
    let (mut session, ids) = assertions("non-scope-before-scope", 2);
    let main = session.prepare_query(&[], CheckLimits::default()).unwrap();
    // A scope retired before the conclusion, so the list ledger's conclusion rejects with the scope class.
    session.push(1).unwrap();
    let inner = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.pop(1).unwrap();
    let mut twins = Twins::new(&main);
    twins.admit(scoped_metadata(&main, &ids[..1]));
    twins.admit(scoped_metadata(&main, &ids[1..]));
    // The pair side refuses a class other than the scope refusal: a foreign single-query context
    // quarantines the shadow registry with the single-query class.
    let mut alien_session = Session::new();
    let alien_atom = boolean(&mut alien_session, "non-scope-alien");
    let alien_assertion = alien_session.assert(alien_atom, None).unwrap();
    let alien = alien_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let _ = twins
        .lists
        .shadow_admit(&query_metadata(&alien, &[alien_assertion]), &alien);
    // The list ledger's conclusion rejects with the scope class: a retired scope is on the list.
    twins.lists.contexts.push(ArtifactContext {
        owner: main.owner(),
        validity: ValidityContext::Scoped(ScopeToken::for_snapshot(&inner)),
        guards: PhysicalGuards::default(),
    });
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // The list ledger admits; the pair side refuses with its non-scope class: an admission difference.
        let _ = twins
            .lists
            .admit_listed(scoped_metadata(&main, &ids[..1]), &main);
        twins.lists.assert_pairwise_agreement();
    }));
    let Some(message) = payload_message(&result) else {
        panic!("expected a panic for the non-scope admission difference");
    };
    assert!(
        message.contains("admission differs")
            && message.contains("IncompatibleSingleQueryContexts"),
        "expected the non-scope admission-difference panic, got: {message}"
    );
}

/// The pair side refuses for scope liveness while the list ledger's conclusion rejects with a class
/// other than the scope class: the agreement panics with "conclusion differs", because the pair
/// side's scope refusal defers only the scope class, not every class.
#[test]
fn a_scope_refused_agreement_with_a_different_class_conclusion_still_panics() {
    let (mut session, ids) = assertions("scope-refused-differs", 2);
    let main = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut twins = Twins::new(&main);
    // A single-query leaf, so the list ledger's conclusion is single-query, not scoped.
    twins
        .lists
        .admit_listed(query_metadata(&main, &ids[..1]), &main)
        .unwrap();
    // The pair side refuses for scope liveness: a foreign scoped context quarantines the shadow
    // registry with the scope class (a same-snapshot carry keeps the capture, so the refusal is the
    // scope class, not a capture mismatch).
    let mut foreign_session = Session::new();
    let foreign_atom = boolean(&mut foreign_session, "scope-refused-foreign");
    foreign_session.assert(foreign_atom, None).unwrap();
    let foreign = foreign_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let scoped_foreign = ArtifactMeta::new(
        PassDiscipline::Scoped,
        ProvenanceSet::for_snapshot(ids.iter().copied(), &main).unwrap(),
        ValidityContext::Scoped(ScopeToken::for_snapshot(&foreign)),
    )
    .unwrap();
    let _ = twins.lists.shadow_admit(&scoped_foreign, &main);
    // The list ledger's conclusion rejects with a class other than the scope class: two foreign
    // single-query contexts that do not compose.
    let mut alien_session = Session::new();
    let alien = alien_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut other_session = Session::new();
    let other = other_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    twins.lists.contexts.push(unguarded(
        main.owner(),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&alien).unwrap()),
    ));
    twins.lists.contexts.push(unguarded(
        main.owner(),
        ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(&other).unwrap()),
    ));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        // The pair side refuses with the scope class: scope_refused latches the admission difference.
        let _ = twins
            .lists
            .admit_listed(query_metadata(&main, &ids[1..2]), &main);
        twins.lists.assert_pairwise_agreement();
    }));
    let Some(message) = payload_message(&result) else {
        panic!("expected a 'conclusion differs' panic");
    };
    assert!(
        message.contains("conclusion differs"),
        "expected the conclusion-difference panic, got: {message}"
    );
}
