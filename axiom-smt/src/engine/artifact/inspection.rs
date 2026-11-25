use super::*;

#[derive(Clone, Copy, Default)]
struct Verdict {
    selection: Option<ArtifactError>,
    provenance: Option<(ArtifactId, ArtifactError)>,
    validity: Option<(ArtifactId, ArtifactError)>,
}

impl Verdict {
    fn result(self) -> Result<(), ArtifactInspectionError> {
        self.selection
            .or(self.provenance.map(|(_, error)| error))
            .or(self.validity.map(|(_, error)| error))
            .map_or(Ok(()), |error| Err(error.into()))
    }
}

fn first_error(
    first: Option<(ArtifactId, ArtifactError)>,
    second: Option<(ArtifactId, ArtifactError)>,
) -> Option<(ArtifactId, ArtifactError)> {
    [first, second]
        .into_iter()
        .flatten()
        .min_by_key(|(id, _)| id.raw())
}

enum Pending {
    Visit(ArtifactId),
    Join {
        id: ArtifactId,
        left: ArtifactId,
        right: ArtifactId,
        context: u32,
    },
}

pub(crate) struct InspectionPass<'a> {
    registry: &'a ArtifactRegistry,
    snapshot: &'a QuerySnapshot,
    verdicts: FxHashMap<ArtifactId, Verdict>,
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    capture: ancestry::CapturePass<'a>,
    #[cfg(test)]
    visits: usize,
}

impl<'a> InspectionPass<'a> {
    #[cfg(test)]
    pub(crate) fn inspected_nodes_for_test(&self) -> usize {
        self.visits
    }

    pub(crate) fn new(registry: &'a ArtifactRegistry, snapshot: &'a QuerySnapshot) -> Self {
        #[cfg(test)]
        differential::new_pass();
        Self {
            registry,
            snapshot,
            verdicts: FxHashMap::default(),
            #[cfg(any(test, feature = "certify", feature = "proofs"))]
            capture: ancestry::CapturePass::new(registry),
            #[cfg(test)]
            visits: 0,
        }
    }

    pub(crate) fn capture(
        &mut self,
        root: ArtifactId,
    ) -> Result<ArtifactAncestry, ArtifactInspectionError> {
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        {
            self.capture.capture(root)
        }
        #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
        {
            self.registry.capture_ancestry(root)
        }
    }

    #[cfg(test)]
    pub(crate) fn captured_nodes_for_test(&self) -> usize {
        self.capture.captured_nodes_for_test()
    }

    pub(crate) fn inspect(
        &mut self,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(), ArtifactInspectionError> {
        #[cfg(test)]
        let before = self.visits;
        let result = self.inspect_closure(root, poll);
        #[cfg(test)]
        differential::check(
            self.registry,
            self.snapshot,
            root,
            result,
            self.visits - before,
        );
        result
    }

    fn inspect_closure(
        &mut self,
        root: ArtifactId,
        poll: &mut dyn FnMut() -> Result<(), crate::check_control::StopReason>,
    ) -> Result<(), ArtifactInspectionError> {
        self.registry.shape().require(JoinShape::Pairs)?;
        if let Some(error) = self.registry.failure {
            return Err(error.into());
        }
        poll()?;
        if root.is_local() {
            return Ok(());
        }
        if let Some(verdict) = self.verdicts.get(&root) {
            return verdict.result();
        }
        let mut pending = vec![Pending::Visit(root)];
        while let Some(next) = pending.pop() {
            poll()?;
            match next {
                Pending::Visit(id) => {
                    if id.is_local() || self.verdicts.contains_key(&id) {
                        continue;
                    }
                    #[cfg(test)]
                    {
                        self.visits += 1;
                    }
                    let entry = match self.registry.entry(id) {
                        Ok(entry) => entry,
                        Err(error) => {
                            self.verdicts.insert(
                                id,
                                Verdict {
                                    selection: Some(error),
                                    ..Verdict::default()
                                },
                            );
                            continue;
                        }
                    };
                    if entry.right.is_local() {
                        let verdict = Verdict {
                            provenance: self
                                .provenance(id, entry.left)
                                .err()
                                .map(|error| (id, error)),
                            validity: self
                                .validity(id, entry.context())
                                .err()
                                .map(|error| (id, error)),
                            ..Verdict::default()
                        };
                        self.verdicts.insert(id, verdict);
                    } else {
                        let (left, right) = entry.parents();
                        if left.raw() >= id.raw() || right.raw() >= id.raw() {
                            self.verdicts.insert(
                                id,
                                Verdict {
                                    selection: Some(ArtifactError::SuspectLedger),
                                    ..Verdict::default()
                                },
                            );
                            continue;
                        }
                        pending.push(Pending::Join {
                            id,
                            left,
                            right,
                            context: entry.context(),
                        });
                        pending.push(Pending::Visit(left));
                        pending.push(Pending::Visit(right));
                    }
                }
                Pending::Join {
                    id,
                    left,
                    right,
                    context,
                } => {
                    let left = self.parent(left);
                    let right = self.parent(right);
                    let verdict = Verdict {
                        selection: right.selection.or(left.selection),
                        provenance: first_error(left.provenance, right.provenance),
                        validity: first_error(
                            first_error(left.validity, right.validity),
                            self.validity(id, context).err().map(|error| (id, error)),
                        ),
                    };
                    self.verdicts.insert(id, verdict);
                }
            }
        }
        poll()?;
        self.verdicts[&root].result()
    }

    fn parent(&self, id: ArtifactId) -> Verdict {
        if id.is_local() {
            Verdict::default()
        } else {
            self.verdicts[&id]
        }
    }

    fn provenance(&self, id: ArtifactId, metadata: ArtifactId) -> Result<(), ArtifactError> {
        let provenance = &self
            .registry
            .metadata
            .get(metadata.raw() as usize)
            .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?
            .provenance;
        if provenance.owner != self.snapshot.owner() {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        for &source in provenance.as_slice() {
            validate_assertion(source, self.snapshot)?;
        }
        Ok(())
    }

    fn validity(&self, id: ArtifactId, context: u32) -> Result<(), ArtifactError> {
        let context = self
            .registry
            .contexts
            .get(context as usize)
            .ok_or(ArtifactError::UnknownArtifactId(id.raw()))?;
        if context.owner != self.snapshot.owner() {
            return Err(ArtifactError::AlienProvenanceOwner);
        }
        context.validity.validate_for(self.snapshot)
    }
}

#[cfg(test)]
pub(crate) mod differential {
    use super::*;
    #[derive(Default)]
    pub(crate) struct Counts {
        pub(crate) passes: usize,
        pub(crate) roots: usize,
        pub(crate) visits: usize,
    }
    std::thread_local! {
        static COUNTS: std::cell::RefCell<Option<Counts>> = const { std::cell::RefCell::new(None) };
    }
    pub(crate) struct Guard;
    impl Guard {
        pub(crate) fn start() -> Self {
            COUNTS.with(|state| assert!(state.replace(Some(Counts::default())).is_none()));
            Self
        }
        pub(crate) fn counts(&self) -> Counts {
            COUNTS.with(|state| {
                let state = state.borrow();
                let state = state.as_ref().unwrap();
                Counts {
                    passes: state.passes,
                    roots: state.roots,
                    visits: state.visits,
                }
            })
        }
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            COUNTS.with(|state| {
                state.replace(None);
            });
        }
    }
    pub(super) fn new_pass() {
        COUNTS.with(|state| {
            if let Some(state) = state.borrow_mut().as_mut() {
                state.passes += 1;
            }
        });
    }
    pub(super) fn check(
        registry: &ArtifactRegistry,
        snapshot: &QuerySnapshot,
        root: ArtifactId,
        result: Result<(), ArtifactInspectionError>,
        visits: usize,
    ) {
        let enabled = COUNTS.with(|state| state.borrow().is_some());
        if enabled {
            let fresh = registry
                .inspect_roots(snapshot, [root], &mut || Ok(()))
                .map(|_| ());
            assert_eq!(result, fresh, "root {}", root.raw());
            COUNTS.with(|state| {
                let mut state = state.borrow_mut();
                let state = state.as_mut().unwrap();
                state.roots += 1;
                state.visits += visits;
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;
    use crate::term::{Operator, Term};

    fn boolean(session: &mut Session) -> Term {
        let symbol = session
            .declare("inspection", &[], session.bool_sort())
            .unwrap();
        session.construct(Operator::Apply(symbol), &[]).unwrap()
    }

    fn leaf(
        registry: &mut ArtifactRegistry,
        snapshot: &QuerySnapshot,
        source: AssertionId,
    ) -> ArtifactId {
        registry
            .admit(
                ArtifactMeta::new(
                    PassDiscipline::Scoped,
                    ProvenanceSet::for_snapshot([source], snapshot).unwrap(),
                    ValidityContext::Scoped(ScopeToken::for_assertion(snapshot, source).unwrap()),
                )
                .unwrap(),
                snapshot,
            )
            .unwrap()
    }

    #[test]
    fn inspection_pass_checks_each_shared_ancestor_once() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let sources: Vec<_> = (0..32)
            .map(|_| session.assert(term, None).unwrap())
            .collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let leaves: Vec<_> = sources
            .into_iter()
            .map(|id| leaf(&mut registry, &snapshot, id))
            .collect();
        let mut root = leaves[0];
        let mut roots = leaves.clone();
        for next in leaves.iter().copied().skip(1) {
            root = registry.compose(root, next).unwrap();
            roots.push(root);
        }
        let mut pass = InspectionPass::new(&registry, &snapshot);
        for root in roots.iter().copied().chain(roots.iter().copied()) {
            assert_eq!(pass.inspect(root, &mut || Ok(())), Ok(()));
        }
        assert_eq!(pass.inspected_nodes_for_test(), registry.entries.len());
    }

    #[test]
    fn inspection_pass_distinguishes_artifacts_and_keeps_failed_verdicts() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let first = session.assert(term, None).unwrap();
        let second = session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let good = leaf(&mut registry, &snapshot, first);
        let bad = leaf(&mut registry, &snapshot, second);
        let root = registry.compose(good, bad).unwrap();
        let metadata = registry.entries[bad.raw() as usize].left.raw() as usize;
        registry.metadata[metadata].provenance.owner += 1;
        let expected = Err(ArtifactInspectionError::Artifact(
            ArtifactError::AlienProvenanceOwner,
        ));
        let mut pass = InspectionPass::new(&registry, &snapshot);
        assert_eq!(pass.inspect(good, &mut || Ok(())), Ok(()));
        for id in [bad, root, bad, root, good] {
            let actual = pass.inspect(id, &mut || Ok(()));
            let fresh = registry
                .inspect_roots(&snapshot, [id], &mut || Ok(()))
                .map(|_| ());
            assert_eq!(actual, fresh);
            assert_eq!(actual, if id == good { Ok(()) } else { expected });
        }
        assert_eq!(registry.failure(), None);
    }

    #[test]
    fn inspection_pass_restarts_after_pop_and_preserves_provenance_priority() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let outer = session.assert(term, None).unwrap();
        session.push(1).unwrap();
        let inner = session.assert(term, None).unwrap();
        let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let left = leaf(&mut registry, &first, inner);
        let right = leaf(&mut registry, &first, outer);
        let root = registry.compose(left, right).unwrap();
        {
            let mut pass = InspectionPass::new(&registry, &first);
            assert_eq!(pass.inspect(root, &mut || Ok(())), Ok(()));
        }
        session.pop(1).unwrap();
        let second = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut pass = InspectionPass::new(&registry, &second);
        for id in [right, root, left, root] {
            let fresh = registry
                .inspect_roots(&second, [id], &mut || Ok(()))
                .map(|_| ());
            assert_eq!(pass.inspect(id, &mut || Ok(())), fresh);
            if id != right {
                assert_eq!(
                    fresh,
                    Err(ArtifactInspectionError::Artifact(
                        ArtifactError::RetiredSupport(inner)
                    ))
                );
            }
        }
    }

    #[test]
    fn inspection_pass_refusals_match_fresh_for_corrupted_ancestors() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let first = session.assert(term, None).unwrap();
        let second = session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for corruption in 0..7 {
            let mut registry = ArtifactRegistry::with_capacity(0);
            registry.detach().unwrap();
            let left = leaf(&mut registry, &snapshot, first);
            let right = leaf(&mut registry, &snapshot, second);
            let root = registry.compose(left, right).unwrap();
            match corruption {
                0 => registry.entries[left.raw() as usize].left = ArtifactId::from_raw(900),
                1 => registry.entries[left.raw() as usize].context = 900,
                2 => {
                    let context = registry.entries[left.raw() as usize].context();
                    registry.contexts[context as usize].owner += 1;
                }
                3 => registry.entries[root.raw() as usize].left = root,
                4 => registry.entries[root.raw() as usize].right = root,
                5 => {
                    registry.entries[root.raw() as usize].left =
                        ArtifactId::from_raw(root.raw() + 1)
                }
                6 => {
                    let metadata = registry.entries[left.raw() as usize].left.raw() as usize;
                    registry.metadata[metadata].provenance.owner += 1;
                }
                _ => unreachable!(),
            }
            let mut pass = InspectionPass::new(&registry, &snapshot);
            for id in [root, left, right, root, left] {
                let fresh = registry
                    .inspect_roots(&snapshot, [id], &mut || Ok(()))
                    .map(|_| ());
                assert_eq!(
                    pass.inspect(id, &mut || Ok(())),
                    fresh,
                    "corruption {corruption}"
                );
            }
            assert_eq!(registry.failure(), None);
        }
    }

    #[test]
    fn inspection_pass_keeps_the_fresh_refusal_across_a_join() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let sources: Vec<_> = (0..4)
            .map(|_| session.assert(term, None).unwrap())
            .collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let build = || {
            let mut registry = ArtifactRegistry::with_capacity(0);
            registry.detach().unwrap();
            let leaves: Vec<_> = sources
                .iter()
                .map(|&source| leaf(&mut registry, &snapshot, source))
                .collect();
            (registry, leaves)
        };
        let refusal = |error| Err(ArtifactInspectionError::Artifact(error));
        let agrees = |registry: &ArtifactRegistry, root, expected| {
            let fresh = registry
                .inspect_roots(&snapshot, [root], &mut || Ok(()))
                .map(|_| ());
            assert_eq!(fresh, expected);
            let mut pass = InspectionPass::new(registry, &snapshot);
            assert_eq!(pass.inspect(root, &mut || Ok(())), expected);
            assert_eq!(pass.inspect(root, &mut || Ok(())), expected);
        };

        // A structural refusal under each parent: the right parent's is found first.
        let (mut registry, leaves) = build();
        let left = registry.compose(leaves[0], leaves[1]).unwrap();
        let right = registry.compose(leaves[2], leaves[3]).unwrap();
        let root = registry.compose(left, right).unwrap();
        registry.entries[leaves[0].raw() as usize].context = u32::MAX;
        registry.entries[right.raw() as usize].left = right;
        agrees(&registry, root, refusal(ArtifactError::SuspectLedger));

        // A provenance refusal under each parent: the lower artifact's is reported.
        let (mut registry, leaves) = build();
        let root = registry.compose(leaves[0], leaves[1]).unwrap();
        registry.entries[leaves[0].raw() as usize].left = ArtifactId::from_raw(900);
        let metadata = registry.entries[leaves[1].raw() as usize].left.raw() as usize;
        registry.metadata[metadata].provenance.owner += 1;
        agrees(
            &registry,
            root,
            refusal(ArtifactError::UnknownArtifactId(leaves[0].raw())),
        );

        // Valid parents under a join whose own context is unknown.
        let (mut registry, leaves) = build();
        let root = registry.compose(leaves[0], leaves[1]).unwrap();
        registry.entries[root.raw() as usize].context = 900;
        agrees(
            &registry,
            root,
            refusal(ArtifactError::UnknownArtifactId(root.raw())),
        );
    }

    #[test]
    fn inspection_pass_reports_provenance_before_an_earlier_invalid_context() {
        let mut session = Session::new();
        let term = boolean(&mut session);
        let first = session.assert(term, None).unwrap();
        let second = session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let left = leaf(&mut registry, &snapshot, first);
        let right = leaf(&mut registry, &snapshot, second);
        let root = registry.compose(left, right).unwrap();
        registry.entries[left.raw() as usize].context = 900;
        let metadata = registry.entries[right.raw() as usize].left.raw() as usize;
        registry.metadata[metadata].provenance.owner += 1;
        let mut pass = InspectionPass::new(&registry, &snapshot);
        assert_eq!(
            pass.inspect(left, &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::UnknownArtifactId(left.raw())
            ))
        );
        let expected = Err(ArtifactInspectionError::Artifact(
            ArtifactError::AlienProvenanceOwner,
        ));
        assert_eq!(
            registry
                .inspect_roots(&snapshot, [root], &mut || Ok(()))
                .map(|_| ()),
            expected
        );
        assert_eq!(pass.inspect(root, &mut || Ok(())), expected);
        assert_eq!(pass.inspect(root, &mut || Ok(())), expected);
    }

    #[test]
    fn inspection_pass_cache_hits_observe_stop() {
        use crate::check_control::StopReason;
        let mut session = Session::new();
        let term = boolean(&mut session);
        let source = session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut registry = ArtifactRegistry::with_capacity(0);
        registry.detach().unwrap();
        let root = leaf(&mut registry, &snapshot, source);
        let mut pass = InspectionPass::new(&registry, &snapshot);
        assert_eq!(pass.inspect(root, &mut || Ok(())), Ok(()));
        assert_eq!(
            pass.inspect(root, &mut || Err(StopReason::Cancelled)),
            Err(ArtifactInspectionError::Stopped(StopReason::Cancelled))
        );
    }

    #[test]
    fn inspection_pass_local_roots_keep_shape_and_failure_checks() {
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let listed = ArtifactRegistry::with_antecedent_lists();
        let mut pass = InspectionPass::new(&listed, &snapshot);
        assert_eq!(
            pass.inspect(ArtifactId::LOCAL, &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::JoinShapeMismatch
            ))
        );
        let registry = ArtifactRegistry {
            failure: Some(ArtifactError::SuspectLedger),
            ..ArtifactRegistry::default()
        };
        let mut pass = InspectionPass::new(&registry, &snapshot);
        assert_eq!(
            pass.inspect(ArtifactId::LOCAL, &mut || Ok(())),
            Err(ArtifactInspectionError::Artifact(
                ArtifactError::SuspectLedger
            ))
        );
    }
}
