use super::super::certificate::AttachmentSink;
use super::super::transport::CheckedExecutionError;
use super::*;
type CurrentOccurrences<'a> = (
    Arc<CheckedSelectorView>,
    Vec<(CheckedOccurrenceSource, InspectedRawEmission, bool)>,
    &'a ArtifactRegistry,
);
use std::marker::PhantomData;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum CheckedOccurrenceSource {
    Unit {
        slot: usize,
        role: u8,
    },
    Binary {
        bucket: Lit,
        slot: usize,
    },
    Long {
        role: u8,
        reference: u32,
    },
    Reason {
        trail: usize,
        literal: Lit,
        packed: u32,
    },
}

#[cfg(test)]
pub(crate) use induction::{
    damage_full_seal_result_for_test, observe_occurrence_seals_for_test,
    probe_occurrence_seal_for_test, record_whole_seal_comparison_for_test,
    same_occurrence_ancestries_for_test, take_full_seal_result_damage_for_test, OccurrenceFault,
};
#[cfg(any(test, feature = "certify"))]
pub(crate) use induction::{OccurrenceBaseline, OccurrenceFallback};

#[cfg(any(test, feature = "certify"))]
mod induction {
    use super::*;
    use crate::engine::artifact::OccurrenceRegistryStamp;

    #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
    pub(crate) enum OccurrenceFallback {
        First,
        Stream,
        Transaction,
        Stale,
        Foreign,
        Selector,
        Registry,
        Pop,
        Prune,
        Remap,
        Unqualified,
    }

    pub(crate) struct OccurrenceBaseline {
        view: Arc<CheckedSelectorView>,
        stamp: CheckedReplayStamp,
        registry: Option<OccurrenceRegistryStamp>,
        ordinary: FxHashMap<CheckedOccurrenceSource, InspectedRawEmission>,
        invalidated: Vec<OccurrenceFallback>,
        seed: bool,
    }

    pub(crate) struct PendingOccurrenceBaseline {
        baseline: Option<OccurrenceBaseline>,
        physical: Vec<(CheckedOccurrenceSource, ArtifactId, Vec<Lit>)>,
    }

    #[cfg(test)]
    impl PendingOccurrenceBaseline {
        pub(crate) fn discard_for_test(&mut self) {
            self.baseline = None;
            self.physical.clear();
        }

        pub(crate) fn damage_for_test(&mut self, field: usize) {
            let baseline = self.baseline.as_mut().unwrap();
            match field {
                0 => Arc::make_mut(&mut baseline.view).transaction.ordinal += 1,
                1 => Arc::make_mut(&mut baseline.view).projection.limit += 1,
                2 => baseline.stamp.stream = Arc::new(()),
                3 => baseline.stamp.epoch += 1,
                4 => baseline
                    .registry
                    .as_mut()
                    .unwrap()
                    .damage_identity_for_test(),
                5 => baseline
                    .registry
                    .as_mut()
                    .unwrap()
                    .damage_container_for_test(),
                6 => baseline
                    .registry
                    .as_mut()
                    .unwrap()
                    .damage_revision_for_test(),
                7 => {
                    self.physical[0].0 = CheckedOccurrenceSource::Reason {
                        trail: usize::MAX,
                        literal: Var(0).pos(),
                        packed: 0,
                    }
                }
                8 => self.physical[0].1 = ArtifactId::from_raw(u32::MAX - 1),
                9 => self.physical[0].2[0] = !self.physical[0].2[0],
                10 => {
                    self.physical.pop().unwrap();
                }
                11 => self.physical.push(self.physical.last().unwrap().clone()),
                12 => baseline.registry = None,
                _ => unreachable!(),
            }
        }
    }

    #[cfg(test)]
    #[derive(Clone, Debug, Default)]
    pub(crate) struct OccurrenceObservation {
        pub(crate) full_seals: usize,
        pub(crate) seeded_reasons: usize,
        pub(crate) seeded_candidates: usize,
        pub(crate) cached_seed_reasons: usize,
        pub(crate) cached_seed_candidates: usize,
        pub(crate) prepared_reasons: usize,
        pub(crate) prepared_candidates: usize,
        pub(crate) prepared_administrative: usize,
        pub(crate) cached_prepared_reasons: usize,
        pub(crate) cached_prepared_candidates: usize,
        pub(crate) seeded_censuses: usize,
        pub(crate) seeded_fallbacks: FxHashMap<OccurrenceFallback, usize>,
        pub(crate) inductive_seals: usize,
        pub(crate) published_baselines: usize,
        pub(crate) seals_compared: usize,
        pub(crate) disagreements: usize,
        pub(crate) whole_seals_compared: usize,
        pub(crate) whole_seal_disagreements: usize,
        pub(crate) reused_entries: usize,
        pub(crate) refreshed_entries: usize,
        pub(crate) probed_source: Option<CheckedOccurrenceSource>,
        pub(crate) probed_source_refreshed: bool,
        pub(crate) held_bytes: usize,
        pub(crate) shared_ancestry_bytes: usize,
        pub(crate) fallbacks: FxHashMap<OccurrenceFallback, usize>,
    }

    #[cfg(test)]
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(crate) enum OccurrenceFault {
        Stale,
        Stream,
        Transaction,
        Selector,
        Limit,
        Registry,
        RegistryContainer,
        RegistryRevision,
        RegistryIdentity,
        Raw,
        Artifact,
        Source,
        Semantic,
        Positions,
    }

    #[cfg(test)]
    thread_local! {
        static OBSERVATION: std::cell::RefCell<Option<OccurrenceObservation>> = const { std::cell::RefCell::new(None) };
        static PROBE: std::cell::Cell<Option<(usize, OccurrenceFault)>> = const { std::cell::Cell::new(None) };
        static SEALS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        static WHOLE_SEAL_PROBE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    #[cfg(test)]
    pub(crate) struct OccurrenceObservationGuard;

    #[cfg(test)]
    impl OccurrenceObservationGuard {
        pub(crate) fn counts(&self) -> OccurrenceObservation {
            occurrence_seals_for_test()
        }
    }

    #[cfg(test)]
    impl Drop for OccurrenceObservationGuard {
        fn drop(&mut self) {
            OBSERVATION.with(|state| state.borrow_mut().take());
            PROBE.with(|state| state.set(None));
            WHOLE_SEAL_PROBE.with(|state| state.set(false));
        }
    }

    #[cfg(test)]
    pub(crate) fn observe_occurrence_seals_for_test() -> OccurrenceObservationGuard {
        OBSERVATION.with(|state| *state.borrow_mut() = Some(OccurrenceObservation::default()));
        SEALS.with(|state| state.set(0));
        OccurrenceObservationGuard
    }

    #[cfg(test)]
    pub(crate) fn occurrence_seals_for_test() -> OccurrenceObservation {
        OBSERVATION.with(|state| state.borrow().clone().unwrap_or_default())
    }

    #[cfg(test)]
    pub(crate) fn probe_occurrence_seal_for_test(seal: usize, fault: OccurrenceFault) {
        PROBE.with(|state| state.set(Some((seal, fault))));
    }

    #[cfg(test)]
    fn observe(update: impl FnOnce(&mut OccurrenceObservation)) {
        OBSERVATION.with(|state| {
            if let Some(state) = state.borrow_mut().as_mut() {
                update(state);
            }
        });
    }

    #[cfg(test)]
    pub(crate) fn damage_full_seal_result_for_test() {
        WHOLE_SEAL_PROBE.with(|state| state.set(true));
    }

    #[cfg(test)]
    pub(crate) fn take_full_seal_result_damage_for_test() -> bool {
        WHOLE_SEAL_PROBE.with(|state| state.replace(false))
    }

    #[cfg(test)]
    pub(crate) fn record_whole_seal_comparison_for_test(equal: bool) {
        observe(|state| {
            state.whole_seals_compared += 1;
            state.whole_seal_disagreements += usize::from(!equal);
        });
    }

    #[cfg(test)]
    pub(crate) fn same_occurrence_ancestries_for_test(
        left: &[(CheckedOccurrenceSource, InspectedRawEmission, bool)],
        right: &[(CheckedOccurrenceSource, InspectedRawEmission, bool)],
    ) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(left, right)| left.1.ancestry == right.1.ancestry)
    }

    impl OccurrenceBaseline {
        pub(in crate::engine::sat::retained) fn invalidate(&mut self, reason: OccurrenceFallback) {
            if !self.invalidated.contains(&reason) {
                self.invalidated.push(reason);
            }
        }

        #[cfg(test)]
        fn held_bytes(&self) -> (usize, usize) {
            fn table<K, V>(capacity: usize) -> usize {
                if capacity == 0 {
                    return 0;
                }
                let buckets = (capacity + 1).next_power_of_two();
                let group = std::mem::size_of::<u128>();
                let values = buckets * std::mem::size_of::<(K, V)>();
                values.next_multiple_of(group) + buckets + group
            }
            let mut ancestry = FxHashMap::default();
            let mut shared = FxHashMap::default();
            let mut bytes = std::mem::size_of::<std::sync::Mutex<Option<Self>>>()
                + std::mem::size_of::<CheckedSelectorView>()
                + 2 * std::mem::size_of::<usize>()
                + table::<Var, bool>(self.view.selectors.capacity())
                + self.view.activation.capacity() * std::mem::size_of::<Lit>()
                + self.invalidated.capacity() * std::mem::size_of::<OccurrenceFallback>()
                + table::<CheckedOccurrenceSource, InspectedRawEmission>(self.ordinary.capacity())
                + 2 * std::mem::size_of::<usize>();
            for emission in self.ordinary.values() {
                bytes += emission.raw.capacity() * std::mem::size_of::<Lit>()
                    + emission.semantic.capacity() * std::mem::size_of::<Lit>()
                    + emission.positions.capacity() * std::mem::size_of::<Option<u32>>();
                emission
                    .ancestry
                    .held_allocations_for_test(&mut ancestry, &mut shared);
            }
            (
                bytes + ancestry.values().sum::<usize>(),
                shared.values().sum(),
            )
        }
    }

    impl<C: AttachmentSink> CheckedOccurrenceSnapshot<'_, C> {
        pub(in crate::engine::sat) fn into_occurrence_seed(
            self,
        ) -> Result<OccurrenceBaseline, RetainedPreparationError> {
            let stamp = self.certificate.checked_replay_stamp(&self.view).ok_or(
                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner),
            )?;
            #[cfg(test)]
            observe(|state| {
                for record in &self.records {
                    let candidate = record.emission.artifact.is_local()
                        && record.emission.raw.len() == 1
                        && record.emission.raw[0].is_negated();
                    state.seeded_reasons += usize::from(
                        matches!(record.source, CheckedOccurrenceSource::Reason { .. })
                            && !candidate,
                    );
                    state.seeded_candidates += usize::from(
                        !matches!(record.source, CheckedOccurrenceSource::Reason { .. })
                            && candidate,
                    );
                }
            });
            let ordinary: FxHashMap<_, _> = self
                .records
                .into_iter()
                .filter(|record| {
                    !(matches!(record.source, CheckedOccurrenceSource::Reason { .. })
                        || (record.emission.artifact.is_local()
                            && record.emission.raw.len() == 1
                            && record.emission.raw[0].is_negated()))
                })
                .map(|record| (record.source, record.emission.inspection))
                .collect();
            #[cfg(test)]
            observe(|state| {
                for (source, emission) in &ordinary {
                    state.cached_seed_reasons +=
                        usize::from(matches!(source, CheckedOccurrenceSource::Reason { .. }));
                    state.cached_seed_candidates += usize::from(
                        emission.artifact.is_local()
                            && emission.raw.len() == 1
                            && emission.raw[0].is_negated(),
                    );
                }
            });
            Ok(OccurrenceBaseline {
                view: self.view,
                stamp,
                registry: self.registry.occurrence_registry_stamp(),
                ordinary,
                invalidated: Vec::new(),
                seed: true,
            })
        }
    }

    #[allow(private_bounds)]
    impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
        fn occurrence_baseline_slot(
            &self,
        ) -> Option<&std::sync::Mutex<Option<OccurrenceBaseline>>> {
            self.retained
                .as_deref()
                .filter(|_| C::CAPTURE_ROOTS && C::CHECK_TRANSIENT)
                .map(|context| &context.occurrence_baseline)
        }

        pub(in crate::engine::sat) fn install_occurrence_seed(&self, seed: OccurrenceBaseline) {
            let Some(slot) = self.occurrence_baseline_slot() else {
                return;
            };

            #[cfg(test)]
            observe(|state| {
                state.seeded_censuses += 1;
                *state
                    .seeded_fallbacks
                    .entry(OccurrenceFallback::Stream)
                    .or_default() += 1;
                if let Some(old) = slot.lock().unwrap().as_ref() {
                    for &reason in &old.invalidated {
                        *state.seeded_fallbacks.entry(reason).or_default() += 1;
                    }
                }
            });
            *slot.lock().unwrap() = Some(seed);
        }

        pub(in crate::engine::sat) fn invalidate_occurrence_baseline(
            &self,
            reason: OccurrenceFallback,
        ) {
            let Some(slot) = self.occurrence_baseline_slot() else {
                return;
            };

            if let Some(baseline) = slot.lock().unwrap().as_mut() {
                baseline.invalidate(reason);
            }
        }

        #[cfg(test)]
        pub(crate) fn duplicate_administrative_unit_for_test(&mut self) {
            let context = self.retained.as_ref().unwrap();
            let lit = self
                .trail
                .iter()
                .copied()
                .find(|lit| {
                    lit.is_negated()
                        && context.retired_selectors.contains(&lit.var())
                        && self.levels[lit.var().index()] == 0
                        && self.reasons[lit.var().index()]
                            == super::super::super::Reason::unit(ArtifactId::LOCAL)
                })
                .expect("rooted retired selector");
            self.units.push(super::super::super::UnitClause {
                lit,
                kind: super::super::super::clause::Kind::Original,
                artifact: ArtifactId::LOCAL,
            });
        }

        #[cfg(test)]
        pub(crate) fn seed_current_occurrences_for_test(
            &mut self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<(), RetainedPreparationError>
        where
            C: AttachmentSink,
        {
            let (view, rows, _) = self.current_occurrence_records(snapshot, control)?;
            let records = rows
                .into_iter()
                .map(|(source, inspection, administrative)| OccurrenceRecord {
                    source,
                    emission: CheckedRawEmission {
                        view: view.clone(),
                        inspection,
                    },
                    administrative,
                    consumed: true,
                })
                .collect();
            let census = CheckedOccurrenceSnapshot {
                certificate: &mut self.certificate,
                owner_ok: &mut self.ok,
                query: snapshot,
                control,
                registry: &self.artifacts,
                revision: Arc::new(()),
                view,
                records,
                inspection: InspectionPass::new(&self.artifacts, snapshot),
                storage: PhantomData,
            };
            let seed = census.into_occurrence_seed()?;
            self.install_occurrence_seed(seed);
            Ok(())
        }

        #[cfg(test)]
        pub(crate) fn occurrence_slot_with_context_from_for_test<U: Theory, D: ConsumptionSink>(
            &mut self,
            other: &mut Solver<U, D>,
        ) -> bool {
            let saved = std::mem::replace(&mut self.retained, other.retained.take());
            let eligible = self.occurrence_baseline_slot().is_some();
            other.retained = std::mem::replace(&mut self.retained, saved);
            eligible
        }

        #[cfg(test)]
        pub(crate) fn quarantine_occurrence_registry_for_test(&mut self) {
            self.artifacts
                .quarantine(ArtifactError::InvalidPhysicalGuard);
        }

        #[cfg(test)]
        pub(crate) fn has_occurrence_baseline_slot_for_test(&self) -> bool {
            self.occurrence_baseline_slot().is_some()
        }

        #[cfg(test)]
        pub(crate) fn swap_occurrence_baseline_for_test<U: Theory, D: ConsumptionSink>(
            &self,
            other: &Solver<U, D>,
        ) {
            let mut left = self
                .occurrence_baseline_slot()
                .expect("retained baseline slot")
                .lock()
                .unwrap();
            let mut right = other
                .occurrence_baseline_slot()
                .expect("retained baseline slot")
                .lock()
                .unwrap();
            std::mem::swap(&mut *left, &mut *right);
        }

        #[cfg(test)]
        pub(crate) fn prepare_delayed_occurrence_entries_for_test(
            &self,
        ) -> crate::engine::artifact::DelayedOccurrenceEntries {
            let mut reasons = Vec::new();
            self.walk_occurrences(self.trail.len(), true, &mut |source, _, artifact| {
                if matches!(source, CheckedOccurrenceSource::Reason { .. }) {
                    reasons.push(self.artifacts.capture_ancestry(artifact).unwrap());
                }
                Ok(())
            })
            .unwrap();
            let baseline = self
                .occurrence_baseline_slot()
                .expect("retained baseline slot")
                .lock()
                .unwrap();
            let baseline = baseline.as_ref().expect("completed owner has baseline");
            let target = baseline
                .ordinary
                .values()
                .map(|entry| entry.artifact)
                .find(|artifact| {
                    !artifact.is_local() && reasons.iter().all(|reason| !reason.contains(*artifact))
                })
                .expect("ordinary artifact outside current Reasons");
            self.artifacts
                .prepare_delayed_occurrence_entries_for_test(target)
        }

        #[cfg(test)]
        pub(crate) fn install_delayed_occurrence_entries_for_test(
            &mut self,
            delayed: crate::engine::artifact::DelayedOccurrenceEntries,
        ) {
            self.artifacts
                .install_delayed_occurrence_entries_for_test(delayed);
        }

        #[cfg(test)]
        pub(crate) fn damage_cached_required_guards_for_test(&mut self) {
            let mut fresh_roots = crate::engine::hash::FxHashSet::default();
            self.walk_occurrences(self.trail.len(), true, &mut |source, _, artifact| {
                if matches!(source, CheckedOccurrenceSource::Reason { .. }) {
                    fresh_roots.insert(artifact);
                }
                Ok(())
            })
            .expect("searched native occurrence domain");
            let state = self
                .occurrence_baseline_slot()
                .expect("retained baseline slot")
                .lock()
                .unwrap();
            let baseline = state
                .as_ref()
                .expect("a searched seal baseline must precede its probe");
            let mut artifacts: Vec<_> = baseline
                .ordinary
                .iter()
                .filter(|(source, emission)| {
                    matches!(
                        source,
                        CheckedOccurrenceSource::Binary { .. }
                            | CheckedOccurrenceSource::Long { .. }
                    ) && !fresh_roots.contains(&emission.artifact)
                        && emission
                            .raw
                            .iter()
                            .any(|lit| baseline.view.is_selector(lit.var()))
                })
                .map(|(_, emission)| emission.artifact)
                .collect();
            drop(state);
            artifacts.sort_unstable_by_key(|artifact| artifact.raw());
            artifacts.dedup();
            assert!(
                artifacts.into_iter().any(|artifact| {
                    self.artifacts
                        .clear_inspected_join_guards_for_test(artifact)
                }),
                "a searched guarded ordinary join must precede its probe"
            );
        }

        #[cfg(test)]
        fn probe_occurrence_baseline(&self) {
            let seal = SEALS.with(|state| {
                let seal = state.get() + 1;
                state.set(seal);
                seal
            });
            let fault = PROBE.with(|state| match state.get() {
                Some((expected, fault)) if expected == seal => {
                    state.set(None);
                    Some(fault)
                }
                _ => None,
            });
            let Some(fault) = fault else {
                return;
            };
            let mut state = self
                .occurrence_baseline_slot()
                .expect("retained baseline slot")
                .lock()
                .unwrap();
            let baseline = state
                .as_mut()
                .expect("a searched seal baseline must precede its probe");
            match fault {
                OccurrenceFault::Stale => {
                    baseline.stamp.epoch = u32::MAX;
                }
                OccurrenceFault::Stream => {
                    baseline.stamp.stream = Arc::new(());
                }
                OccurrenceFault::Transaction => {
                    Arc::make_mut(&mut baseline.view).transaction.ordinal += 1;
                }
                OccurrenceFault::Selector => {
                    Arc::make_mut(&mut baseline.view)
                        .projection
                        .activation
                        .reverse();
                }
                OccurrenceFault::Limit => {
                    Arc::make_mut(&mut baseline.view).projection.limit += 1;
                }
                OccurrenceFault::RegistryContainer => {
                    baseline
                        .registry
                        .as_mut()
                        .unwrap()
                        .damage_container_for_test();
                }
                OccurrenceFault::Registry => {
                    baseline.registry = None;
                }
                OccurrenceFault::RegistryIdentity => {
                    baseline
                        .registry
                        .as_mut()
                        .unwrap()
                        .damage_identity_for_test();
                }
                OccurrenceFault::RegistryRevision => {
                    baseline
                        .registry
                        .as_mut()
                        .expect("a searched qualified registry must precede its probe")
                        .damage_revision_for_test();
                }
                OccurrenceFault::Raw => {
                    let old = baseline
                        .ordinary
                        .values_mut()
                        .find(|old| !old.raw.is_empty())
                        .expect("a searched ordinary emission must precede its probe");
                    old.raw[0] = !old.raw[0];
                }
                OccurrenceFault::Artifact => {
                    baseline
                        .ordinary
                        .values_mut()
                        .next()
                        .expect("a searched ordinary emission must precede its probe")
                        .artifact = ArtifactId::from_raw(u32::MAX - 1);
                }
                OccurrenceFault::Semantic => {
                    let old = baseline
                        .ordinary
                        .values_mut()
                        .find(|old| !old.semantic.is_empty())
                        .expect("a searched semantic emission must precede its probe");
                    old.semantic[0] = !old.semantic[0];
                }
                OccurrenceFault::Positions => {
                    let old = baseline
                        .ordinary
                        .values_mut()
                        .find(|old| old.positions.iter().any(Option::is_some))
                        .expect("a searched positional emission must precede its probe");
                    let position = old
                        .positions
                        .iter_mut()
                        .find(|position| position.is_some())
                        .unwrap();
                    *position = None;
                }
                OccurrenceFault::Source => {
                    let source = *baseline
                        .ordinary
                        .keys()
                        .next()
                        .expect("a searched ordinary emission must precede its probe");
                    observe(|state| state.probed_source = Some(source));
                    let emission = baseline.ordinary.remove(&source).unwrap();
                    baseline.ordinary.insert(
                        CheckedOccurrenceSource::Reason {
                            trail: usize::MAX,
                            literal: Var(0).pos(),
                            packed: 0,
                        },
                        emission,
                    );
                }
            }
        }

        pub(crate) fn current_occurrence_records_by_induction(
            &self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<(CurrentOccurrences<'_>, PendingOccurrenceBaseline), RetainedPreparationError>
        where
            C: AttachmentSink,
        {
            #[cfg(test)]
            self.probe_occurrence_baseline();
            #[cfg(test)]
            let span = super::super::super::observe::AttributionSpan::new("occurrence_induction");
            let result = self.prepare_occurrence_baseline(snapshot, control);
            #[cfg(test)]
            drop(span);
            #[cfg(test)]
            if crate::engine::recompute_switch::gate_census() {
                let _span = super::super::super::observe::AttributionSpan::new("occurrence_oracle");
                let oracle = self.current_occurrence_records(snapshot, control);
                let stopped = |error: &RetainedPreparationError| {
                    matches!(
                        error,
                        RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
                    )
                };
                let compared = match (&result, &oracle) {
                    (Err(error), _) if stopped(error) => None,
                    (_, Err(error)) if stopped(error) => None,
                    (Err(left), Err(right)) => Some(left == right),
                    (Ok(((view, records, _), _)), Ok((fresh_view, fresh_records, _))) => Some(
                        view.same_check(fresh_view)
                            && view.limit() == fresh_view.limit()
                            && records.len() == fresh_records.len()
                            && records.iter().zip(fresh_records).all(|(old, new)| {
                                old.0 == new.0
                                    && old.2 == new.2
                                    && old.1.artifact == new.1.artifact
                                    && old.1.raw == new.1.raw
                                    && old.1.semantic == new.1.semantic
                                    && old.1.positions == new.1.positions
                                    && old.1.ancestry == new.1.ancestry
                            }),
                    ),
                    _ => Some(false),
                };
                if let Some(equal) = compared {
                    observe(|state| {
                        state.seals_compared += 1;
                        state.disagreements += usize::from(!equal);
                    });
                    assert!(
                        equal,
                        "inductive occurrence seal disagrees with native census"
                    );
                }
            }
            result
        }

        fn prepare_occurrence_baseline(
            &self,
            snapshot: &QuerySnapshot,
            control: &CheckControl,
        ) -> Result<(CurrentOccurrences<'_>, PendingOccurrenceBaseline), RetainedPreparationError>
        where
            C: AttachmentSink,
        {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            let issuer = self
                .retained
                .as_deref()
                .and_then(super::super::RetainedContext::consuming_issuer::<C>)
                .ok_or(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner,
                ))?;
            let view = Arc::new(
                match self.certificate.search_terminal() {
                    Some(event) => self.current_terminal_view(snapshot, event),
                    None => self.checked_selector_view(snapshot, &issuer),
                }
                .map_err(|error| {
                    RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
                })?,
            );
            let Some(stamp) = self.certificate.checked_replay_stamp(&view) else {
                #[cfg(test)]
                observe(|state| {
                    state.full_seals += 1;
                    *state
                        .fallbacks
                        .entry(OccurrenceFallback::Unqualified)
                        .or_default() += 1;
                });
                return Ok((
                    self.current_occurrence_records(snapshot, control)?,
                    PendingOccurrenceBaseline {
                        baseline: None,
                        physical: Vec::new(),
                    },
                ));
            };
            let registry = self.artifacts.occurrence_registry_stamp();
            let Some(slot) = self.occurrence_baseline_slot() else {
                #[cfg(test)]
                observe(|state| {
                    state.full_seals += 1;
                    *state
                        .fallbacks
                        .entry(OccurrenceFallback::Unqualified)
                        .or_default() += 1;
                });
                return Ok((
                    self.current_occurrence_records(snapshot, control)?,
                    PendingOccurrenceBaseline {
                        baseline: None,
                        physical: Vec::new(),
                    },
                ));
            };
            let state = slot.lock().unwrap().take();
            let fallback = match state.as_ref() {
                None => Some(OccurrenceFallback::First),
                Some(old) if !old.invalidated.is_empty() => Some(old.invalidated[0]),
                Some(old)
                    if (old.view.transaction.owner, old.view.transaction.incarnation)
                        != (view.transaction.owner, view.transaction.incarnation) =>
                {
                    Some(OccurrenceFallback::Foreign)
                }
                Some(old) if !Arc::ptr_eq(&old.stamp.stream, &stamp.stream) => {
                    Some(OccurrenceFallback::Stream)
                }
                Some(old) if old.stamp.epoch > stamp.epoch => Some(OccurrenceFallback::Stale),
                Some(old) if !old.view.same_transaction(&view) => {
                    Some(OccurrenceFallback::Transaction)
                }
                Some(old)
                    if !old.seed
                        && (!old.view.same_check(&view) || old.view.limit() != view.limit()) =>
                {
                    Some(OccurrenceFallback::Selector)
                }
                Some(old) if matches!((&old.registry, &registry), (Some(old), Some(new)) if !old.same_state(new)) => {
                    Some(OccurrenceFallback::Registry)
                }
                Some(old) if old.registry.is_none() => Some(OccurrenceFallback::Registry),
                Some(_) if registry.is_none() => Some(OccurrenceFallback::Unqualified),
                _ => None,
            };
            #[cfg(test)]
            observe(|observed| {
                if let Some(reason) = fallback {
                    observed.full_seals += 1;
                    *observed.fallbacks.entry(reason).or_default() += 1;
                    if let Some(baseline) = state.as_ref() {
                        for &also in &baseline.invalidated {
                            if also != reason {
                                *observed.fallbacks.entry(also).or_default() += 1;
                            }
                        }
                    }
                } else {
                    observed.inductive_seals += 1;
                }
            });
            let mut reusable = state.filter(|_| fallback.is_none());
            let mut records = Vec::new();
            let mut physical = Vec::new();
            let mut ordinary = FxHashMap::default();
            let mut inspection = InspectionPass::new(&self.artifacts, snapshot);
            self.walk_occurrences(self.trail.len(), true, &mut |source, raw, artifact| {
                control.poll().map_err(|reason| {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                })?;
                physical.push((source, artifact, raw.to_vec()));
                let candidate = artifact.is_local() && raw.len() == 1 && raw[0].is_negated();
                let old = reusable
                    .as_mut()
                    .and_then(|old| old.ordinary.remove(&source))
                    .filter(|old| old.raw == raw && old.artifact == artifact);
                let (emission, administrative) = if let Some(old) = old {
                    self.inspect_required_guards(&view, artifact)
                        .map_err(|error| {
                            RetainedPreparationError::Rejected(ReuseRejection::Artifact(error))
                        })?;
                    #[cfg(test)]
                    observe(|state| state.reused_entries += 1);
                    let emission = if reusable.as_ref().is_some_and(|baseline| baseline.seed) {
                        let (semantic, positions) = self
                            .inspect_raw_projection(&view, raw, artifact)
                            .map_err(|error| {
                                RetainedPreparationError::Rejected(ReuseRejection::Artifact(error))
                            })?;
                        InspectedRawEmission {
                            artifact,
                            ancestry: old.ancestry,
                            raw: old.raw,
                            semantic,
                            positions,
                        }
                    } else {
                        old
                    };
                    (emission, false)
                } else {
                    #[cfg(test)]
                    observe(|state| {
                        state.refreshed_entries += 1;
                        state.probed_source_refreshed |= state.probed_source == Some(source);
                    });
                    self.inspect_occurrence_emission(
                        snapshot,
                        &view,
                        raw,
                        artifact,
                        |var| self.reasons[var.index()],
                        &mut inspection,
                    )?
                };
                if !candidate && !matches!(source, CheckedOccurrenceSource::Reason { .. }) {
                    ordinary.insert(source, emission.copy_for_baseline());
                }
                records.push((source, emission, administrative));
                Ok(())
            })?;
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            #[cfg(test)]
            observe(|state| {
                for (source, emission, administrative) in &records {
                    let candidate = emission.artifact.is_local()
                        && emission.raw.len() == 1
                        && emission.raw[0].is_negated();
                    state.prepared_reasons += usize::from(
                        matches!(source, CheckedOccurrenceSource::Reason { .. }) && !candidate,
                    );
                    state.prepared_candidates += usize::from(
                        !matches!(source, CheckedOccurrenceSource::Reason { .. }) && candidate,
                    );
                    state.prepared_administrative += usize::from(*administrative);
                }
                for (source, emission) in &ordinary {
                    state.cached_prepared_reasons +=
                        usize::from(matches!(source, CheckedOccurrenceSource::Reason { .. }));
                    state.cached_prepared_candidates += usize::from(
                        emission.artifact.is_local()
                            && emission.raw.len() == 1
                            && emission.raw[0].is_negated(),
                    );
                }
            });
            Ok((
                (view.clone(), records, &self.artifacts),
                PendingOccurrenceBaseline {
                    baseline: Some(OccurrenceBaseline {
                        view,
                        stamp,
                        registry,
                        ordinary,
                        invalidated: Vec::new(),
                        seed: false,
                    }),
                    physical,
                },
            ))
        }

        pub(crate) fn publish_occurrence_baseline(
            &self,
            pending: PendingOccurrenceBaseline,
            control: &CheckControl,
        ) -> Result<(), RetainedPreparationError>
        where
            C: AttachmentSink,
        {
            let Some(baseline) = pending.baseline else {
                return Ok(());
            };
            let Some(slot) = self.occurrence_baseline_slot() else {
                return Err(RetainedPreparationError::Aborted(
                    RetainedAbort::FailedOwner,
                ));
            };
            let poll = || {
                control.poll().map_err(|reason| {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                })
            };
            poll()?;
            let invalid = || RetainedPreparationError::Aborted(RetainedAbort::FailedOwner);
            let issuer = self
                .retained
                .as_deref()
                .and_then(super::super::RetainedContext::consuming_issuer::<C>)
                .ok_or_else(invalid)?;
            if !baseline.view.transaction.matches_consuming_issuer(&issuer)
                || baseline.view.limit() != self.num_vars()
            {
                return Err(invalid());
            }
            let stamp = self
                .certificate
                .checked_replay_stamp(&baseline.view)
                .ok_or_else(invalid)?;
            if !Arc::ptr_eq(&baseline.stamp.stream, &stamp.stream)
                || baseline.stamp.epoch != stamp.epoch
                || !matches!((&baseline.registry, self.artifacts.occurrence_registry_stamp()),
                    (Some(old), Some(new)) if old.same_state(&new))
            {
                return Err(invalid());
            }
            let mut physical = pending.physical.iter();
            self.walk_occurrences(self.trail.len(), true, &mut |source, raw, artifact| {
                poll()?;
                if !physical
                    .next()
                    .is_some_and(|old| old.0 == source && old.1 == artifact && old.2 == raw)
                {
                    return Err(invalid());
                }
                Ok(())
            })?;
            if physical.next().is_some() {
                return Err(invalid());
            }
            poll()?;
            #[cfg(test)]
            observe(|state| {
                let (held, shared) = baseline.held_bytes();
                state.held_bytes = held;
                state.shared_ancestry_bytes = shared;
            });
            *slot.lock().unwrap() = Some(baseline);
            #[cfg(test)]
            observe(|state| state.published_baselines += 1);
            Ok(())
        }
    }
}

#[cfg(any(test, feature = "certify"))]
impl CheckedOccurrenceSource {
    pub(crate) fn root_justification_literal(self) -> Option<Lit> {
        match self {
            Self::Reason {
                literal, packed, ..
            } if packed == super::super::Reason::UNIT_PACKED => Some(literal),
            _ => None,
        }
    }
}

pub(crate) struct CheckedOccurrence {
    revision: Arc<()>,
    ordinal: usize,
}

#[cfg(test)]
impl CheckedOccurrence {
    pub(crate) fn damage_revision_for_test(&mut self) {
        self.revision = Arc::new(());
    }
}

#[derive(Debug)]
#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
pub(crate) enum CheckedOccurrenceError<E> {
    Preparation(RetainedPreparationError),
    Consumption(E),
}

#[derive(Clone)]
pub(crate) struct CheckedReplayStamp {
    pub(crate) stream: Arc<()>,
    pub(crate) epoch: u32,
}

pub(crate) struct RetirementCompletion {
    revision: Arc<()>,
    view: Arc<CheckedSelectorView>,
    stamp: CheckedReplayStamp,
    records: Vec<OccurrenceRecord>,
}

impl RetirementCompletion {
    #[cfg(test)]
    pub(crate) fn damage_stamp_for_test(&mut self, field: usize) {
        match field {
            0 => self.revision = Arc::new(()),
            1 => {
                let mut view = (*self.view).clone();
                view.transaction.owner += 1;
                self.view = Arc::new(view);
            }
            2 => self.stamp.epoch += 1,
            3 => self.stamp.stream = Arc::new(()),
            4 => {
                let ancestry = &mut self
                    .records
                    .iter_mut()
                    .find(|record| {
                        !record.emission.artifact.is_local()
                            && record.emission.ancestry.node_ids().count() > 0
                    })
                    .expect("nonlocal ancestry absent")
                    .emission
                    .ancestry;
                ancestry.foreignize_owner_for_test(u64::MAX);
            }
            _ => unreachable!(),
        }
    }

    #[cfg(test)]
    pub(crate) fn corrupt_record_for_test(&mut self, field: usize) {
        let record = &mut self.records[0];
        match field {
            0 => record.source = CheckedOccurrenceSource::Unit { slot: 0, role: 0 },
            1 => record.emission.artifact = ArtifactId::from_raw(u32::MAX - 1),
            2 => record.emission.raw[0] = !record.emission.raw[0],
            3 => record.emission.semantic[0] = !record.emission.semantic[0],
            4 => record.emission.positions[0] = None,
            5 => record.administrative = !record.administrative,
            _ => unreachable!(),
        }
    }

    #[cfg(test)]
    pub(crate) fn replace_ancestry_for_test(&mut self, mut other: Self) {
        std::mem::swap(
            &mut self.records[0].emission.ancestry,
            &mut other.records[0].emission.ancestry,
        );
    }

    #[cfg(test)]
    pub(crate) fn validate_for_test<C: AttachmentSink>(
        self,
        census: &mut CheckedOccurrenceSnapshot<'_, C>,
    ) -> Result<(), RetainedPreparationError> {
        self.validate(census)
    }

    pub(in super::super) fn revision(&self) -> &Arc<()> {
        &self.revision
    }

    pub(in super::super) fn validate<C: AttachmentSink>(
        self,
        census: &mut CheckedOccurrenceSnapshot<'_, C>,
    ) -> Result<(), RetainedPreparationError> {
        let invalid = || RetainedPreparationError::Aborted(RetainedAbort::FailedOwner);
        let stamp = census
            .certificate
            .checked_replay_stamp(&self.view)
            .ok_or_else(invalid)?;
        if !Arc::ptr_eq(&self.stamp.stream, &stamp.stream)
            || self.stamp.epoch != stamp.epoch
            || !self.view.same_transaction(&census.view)
            || self.view.limit() != census.view.limit()
            || self.records.len() != census.records.len()
        {
            return Err(invalid());
        }
        #[cfg(any(test, feature = "certify", feature = "proofs"))]
        let mut matching = crate::engine::artifact::AncestryMatchingPass::new(census.registry);
        for (expected, current) in self.records.iter().zip(&census.records) {
            census.control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            if expected.source != current.source
                || expected.emission.artifact != current.emission.artifact
                || expected.emission.raw != current.emission.raw
                || expected.emission.semantic != current.emission.semantic
                || expected.emission.positions != current.emission.positions
                || expected.administrative != current.administrative
                || !self.view.same_transaction(&current.emission.view)
                || !{
                    #[cfg(any(test, feature = "certify", feature = "proofs"))]
                    let result =
                        matching.matches_current(&expected.emission.ancestry, census.control);
                    #[cfg(not(any(test, feature = "certify", feature = "proofs")))]
                    let result = census
                        .registry
                        .matches_ancestry(&expected.emission.ancestry, &mut || {
                            census.control.poll()
                        });
                    result.map_err(|error| match error {
                        ArtifactInspectionError::Artifact(error) => {
                            RetainedPreparationError::Aborted(RetainedAbort::Artifact(error))
                        }
                        ArtifactInspectionError::Stopped(reason) => {
                            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                        }
                    })?
                }
            {
                return Err(invalid());
            }
        }
        Ok(())
    }
}

/// Borrows certificate replay independently of the census's immutable storage records.
#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
pub(crate) struct CensusReplayAccess<'a, C: ConsumptionSink> {
    certificate: &'a mut C,
    owner_ok: &'a mut bool,
    control: &'a CheckControl,
    registry: &'a ArtifactRegistry,
}

#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
impl<C: AttachmentSink> CensusReplayAccess<'_, C> {
    pub(crate) fn certificate(&mut self) -> &mut C {
        self.certificate
    }

    pub(crate) fn replay_operation<T>(
        &mut self,
        operation: impl FnOnce(
            &mut C,
        )
            -> Result<T, super::super::transport::RetainedTransportError<C::Failure>>,
    ) -> Result<T, super::super::transport::RetainedTransportError<C::Failure>> {
        let result = if let Some(error) = self.certificate.attachment_latched_failure() {
            Err(super::super::transport::RetainedTransportError::Certificate(error))
        } else if !*self.owner_ok {
            Err(
                super::super::transport::RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::FailedOwner),
                ),
            )
        } else if let Err(reason) = self.control.poll() {
            Err(
                super::super::transport::RetainedTransportError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)),
                ),
            )
        } else {
            operation(self.certificate)
        };
        if result.is_err() {
            *self.owner_ok = false;
            self.certificate.revoke_retained_authority();
        }
        result.map_err(|error| match error {
            super::super::transport::RetainedTransportError::Preparation(error) => {
                super::super::transport::RetainedTransportError::Preparation(
                    super::super::transport::consumed_preparation(error, C::CHECK_TRANSIENT),
                )
            }
            error => error,
        })
    }

    pub(crate) fn replay_capture_operation<T>(
        &mut self,
        operation: impl FnOnce(
            &mut C,
            &ArtifactRegistry,
        )
            -> Result<T, super::super::transport::RetainedTransportError<C::Failure>>,
    ) -> Result<T, super::super::transport::RetainedTransportError<C::Failure>> {
        let registry = self.registry;
        self.replay_operation(|sink| operation(sink, registry))
    }
}

struct OccurrenceRecord {
    source: CheckedOccurrenceSource,
    emission: CheckedRawEmission,
    consumed: bool,
    administrative: bool,
}

/// Freezes physical storage while its independently borrowed certificate sink accepts occurrences.
#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
pub(crate) struct CheckedOccurrenceSnapshot<'storage, C: ConsumptionSink> {
    certificate: &'storage mut C,
    owner_ok: &'storage mut bool,
    query: &'storage QuerySnapshot,
    control: &'storage CheckControl,
    registry: &'storage ArtifactRegistry,
    revision: Arc<()>,
    view: Arc<CheckedSelectorView>,
    records: Vec<OccurrenceRecord>,
    inspection: InspectionPass<'storage>,
    storage: PhantomData<&'storage mut ()>,
}

#[allow(dead_code, reason = "Consumed by retained certificate replay.")]
impl<'a, C: AttachmentSink> CheckedOccurrenceSnapshot<'a, C> {
    #[cfg(test)]
    pub(crate) fn replace_query_for_test(&mut self, query: &'a QuerySnapshot) {
        self.query = query;
        self.inspection = InspectionPass::new(self.registry, query);
    }

    #[cfg(test)]
    pub(crate) fn corrupt_view_for_test(&mut self, field: usize) {
        match field {
            0 => {
                let mut view = (*self.view).clone();
                view.transaction.owner += 1;
                self.view = Arc::new(view);
            }
            1 => {
                let mut view = (*self.view).clone();
                view.projection.limit += 1;
                self.view = Arc::new(view);
            }
            2 => {
                let record = &mut self.records[0];
                let mut view = (*record.emission.view).clone();
                view.transaction.owner += 1;
                record.emission.view = Arc::new(view);
            }
            _ => unreachable!(),
        }
    }

    #[cfg(test)]
    pub(crate) fn invalidate_owner_for_test(&mut self) {
        *self.owner_ok = false;
    }

    pub(crate) fn seal_retirement(
        self,
    ) -> Result<RetirementCompletion, CheckedExecutionError<C::Failure>> {
        let stamp = match self.retirement_stamp() {
            Ok(stamp) => stamp,
            Err(error) => {
                *self.owner_ok = false;
                if C::CHECK_TRANSIENT {
                    self.certificate.revoke_retained_authority();
                }
                return Err(error);
            }
        };
        Ok(RetirementCompletion {
            revision: self.revision,
            view: self.view,
            stamp,
            records: self.records,
        })
    }

    fn retirement_stamp(&self) -> Result<CheckedReplayStamp, CheckedExecutionError<C::Failure>> {
        if let Some(error) = self.certificate.attachment_failure() {
            return Err(CheckedExecutionError::Certificate(error));
        }
        if let Some(reason) = self.certificate.attachment_stop() {
            return Err(CheckedExecutionError::Stopped(reason));
        }
        self.control
            .poll()
            .map_err(CheckedExecutionError::Stopped)?;
        if !*self.owner_ok || self.records.iter().any(|record| !record.consumed) {
            return Err(CheckedExecutionError::FailedOwner);
        }
        self.certificate
            .checked_replay_stamp(&self.view)
            .ok_or(CheckedExecutionError::FailedOwner)
    }

    pub(in super::super) fn revision(&self) -> Arc<()> {
        self.revision.clone()
    }

    pub(crate) fn certificate(&mut self) -> &mut C {
        self.certificate
    }
    pub(crate) fn len(&self) -> usize {
        self.records.len()
    }

    pub(crate) fn planning_context(
        &self,
    ) -> (
        &QuerySnapshot,
        &CheckControl,
        &ArtifactRegistry,
        &CheckedSelectorView,
    ) {
        (self.query, self.control, self.registry, &self.view)
    }

    pub(crate) fn planning_records(
        &self,
    ) -> impl ExactSizeIterator<Item = (CheckedOccurrenceSource, &CheckedRawEmission, bool)> {
        self.records
            .iter()
            .map(|record| (record.source, &record.emission, record.administrative))
    }

    #[cfg(test)]
    pub(in crate::engine) fn plan_recapture_for_test(
        &self,
    ) -> Result<crate::engine::encode::replay_plan::ReplayPlan, RetainedPreparationError> {
        let graph = self
            .certificate
            .replay_capture()
            .expect("retaining sink owns graph");
        crate::engine::encode::replay_plan::ReplayPlan::from_survivors(
            graph,
            self.query,
            self.control,
            &self.view,
            self.planning_records()
                .map(|(source, emission, admin)| (source, &**emission, admin)),
            |artifact| self.registry.contains(artifact),
        )
    }

    #[cfg(test)]
    pub(crate) fn invalid_occurrence_for_test(&self) -> CheckedOccurrence {
        CheckedOccurrence {
            revision: self.revision.clone(),
            ordinal: self.records.len(),
        }
    }

    pub(crate) fn occurrence(&mut self, ordinal: usize) -> Option<CheckedOccurrence> {
        let occurrence = self.records.get(ordinal).map(|_| CheckedOccurrence {
            revision: self.revision.clone(),
            ordinal,
        });
        if C::CHECK_TRANSIENT && occurrence.is_none() {
            *self.owner_ok = false;
            self.certificate.revoke_retained_authority();
        }
        occurrence
    }

    fn record(
        &mut self,
        occurrence: &CheckedOccurrence,
    ) -> Result<&OccurrenceRecord, ArtifactError> {
        if !Arc::ptr_eq(&self.revision, &occurrence.revision)
            || occurrence.ordinal >= self.records.len()
        {
            if C::CHECK_TRANSIENT {
                *self.owner_ok = false;
                self.certificate.revoke_retained_authority();
            }
            return Err(ArtifactError::InvalidRetainedContext);
        }
        Ok(&self.records[occurrence.ordinal])
    }

    pub(crate) fn source(
        &mut self,
        occurrence: &CheckedOccurrence,
    ) -> Result<CheckedOccurrenceSource, ArtifactError> {
        Ok(self.record(occurrence)?.source)
    }
    pub(crate) fn emission(
        &mut self,
        occurrence: &CheckedOccurrence,
    ) -> Result<&CheckedRawEmission, ArtifactError> {
        Ok(&self.record(occurrence)?.emission)
    }
    /// Test read-back of the census's own administrative flag for an occurrence.
    #[cfg(test)]
    pub(crate) fn administrative(
        &mut self,
        occurrence: &CheckedOccurrence,
    ) -> Result<bool, ArtifactError> {
        Ok(self.record(occurrence)?.administrative)
    }

    #[cfg(test)]
    pub(crate) fn administrative_for_test(&mut self, occurrence: &CheckedOccurrence) -> bool {
        self.record(occurrence)
            .is_ok_and(|record| record.administrative)
    }

    pub(crate) fn approve(
        &mut self,
        occurrence: CheckedOccurrence,
    ) -> Result<(), CheckedOccurrenceError<C::Error>> {
        let result = self.approve_occurrence(occurrence, None);
        if C::CHECK_TRANSIENT && result.is_err() {
            *self.owner_ok = false;
            self.certificate.revoke_retained_authority();
            return result.map_err(|error| match error {
                CheckedOccurrenceError::Preparation(error) => CheckedOccurrenceError::Preparation(
                    super::super::transport::consumed_preparation(error, true),
                ),
                error => error,
            });
        }
        result
    }

    #[cfg(test)]
    pub(crate) fn replay_owner_ok_for_test(&self) -> bool {
        *self.owner_ok
    }

    #[cfg(test)]
    pub(crate) fn replay_control_for_test(&self) -> &CheckControl {
        self.control
    }

    #[cfg(test)]
    pub(crate) fn damage_approval_sign_for_test(&mut self, index: usize) {
        let record = &mut self.records[index];
        assert!(!record.emission.semantic.is_empty());
        record.emission.semantic[0] = !record.emission.semantic[0];
    }

    #[cfg(test)]
    pub(crate) fn damage_replay_emission_for_test(&mut self, index: usize, field: usize) {
        let record = &mut self.records[index];
        match field {
            0 => record.emission.artifact = ArtifactId::from_raw(u32::MAX - 1),
            1 => {
                let guard = record
                    .emission
                    .inspection
                    .raw
                    .iter_mut()
                    .find(|lit| record.emission.view.is_selector(lit.var()))
                    .expect("guarded occurrence");
                *guard = !*guard;
            }
            2 => record.emission.semantic.reverse(),
            3 => {
                let mut view = (*record.emission.view).clone();
                view.transaction.owner += 1;
                record.emission.view = Arc::new(view);
            }
            _ => unreachable!(),
        }
    }

    fn replay_access(&mut self) -> CensusReplayAccess<'_, C> {
        CensusReplayAccess {
            certificate: self.certificate,
            owner_ok: self.owner_ok,
            control: self.control,
            registry: self.registry,
        }
    }

    pub(crate) fn split_replay_records(
        &mut self,
    ) -> (
        impl ExactSizeIterator<Item = (CheckedOccurrenceSource, &CheckedRawEmission, bool)> + '_,
        CensusReplayAccess<'_, C>,
    ) {
        let records = self
            .records
            .iter()
            .map(|record| (record.source, &record.emission, record.administrative));
        let replay = CensusReplayAccess {
            certificate: self.certificate,
            owner_ok: self.owner_ok,
            control: self.control,
            registry: self.registry,
        };
        (records, replay)
    }

    pub(crate) fn replay_operation<T>(
        &mut self,
        operation: impl FnOnce(
            &mut C,
        )
            -> Result<T, super::super::transport::RetainedTransportError<C::Failure>>,
    ) -> Result<T, super::super::transport::RetainedTransportError<C::Failure>> {
        self.replay_access().replay_operation(operation)
    }

    pub(crate) fn replay_capture_operation<T>(
        &mut self,
        operation: impl FnOnce(
            &mut C,
            &ArtifactRegistry,
        )
            -> Result<T, super::super::transport::RetainedTransportError<C::Failure>>,
    ) -> Result<T, super::super::transport::RetainedTransportError<C::Failure>> {
        let registry = self.registry;
        self.replay_operation(|sink| operation(sink, registry))
    }

    pub(crate) fn approve_replay_and_capture(
        &mut self,
        occurrence: CheckedOccurrence,
        receipt: &crate::engine::encode::replay_approval::ReplayReceipt,
        capture: impl FnOnce(
            &mut C,
            CheckedOccurrenceSource,
            &CheckedRawEmission,
            &ArtifactRegistry,
        )
            -> Result<(), super::super::transport::RetainedTransportError<C::Failure>>,
    ) -> Result<(), super::super::transport::RetainedTransportError<C::Failure>> {
        let ordinal = occurrence.ordinal;
        self.approve_replay(occurrence, receipt)
            .map_err(|error| match error {
                CheckedOccurrenceError::Preparation(error) => error.into(),
                CheckedOccurrenceError::Consumption(error) => {
                    use super::super::certificate::ConsumptionError;
                    match error.into() {
                        ConsumptionError::Certificate(error) => {
                            super::super::transport::RetainedTransportError::Certificate(error)
                        }
                        ConsumptionError::Artifact(error) => {
                            RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)).into()
                        }
                        ConsumptionError::Callback(_) => {
                            super::super::transport::RetainedTransportError::Preparation(
                                RetainedPreparationError::Aborted(RetainedAbort::FailedOwner),
                            )
                        }
                    }
                }
            })?;
        let record = &self.records[ordinal];
        let result = capture(
            self.certificate,
            record.source,
            &record.emission,
            self.registry,
        );
        if result.is_err() {
            *self.owner_ok = false;
            self.certificate.revoke_retained_authority();
        }
        result
    }

    pub(crate) fn approve_replay(
        &mut self,
        occurrence: CheckedOccurrence,
        receipt: &crate::engine::encode::replay_approval::ReplayReceipt,
    ) -> Result<(), CheckedOccurrenceError<C::Error>> {
        let result = self.approve_occurrence(occurrence, Some(receipt));
        if result.is_err() {
            *self.owner_ok = false;
            self.certificate.revoke_retained_authority();
        }
        result.map_err(|error| match error {
            CheckedOccurrenceError::Preparation(error) => CheckedOccurrenceError::Preparation(
                super::super::transport::consumed_preparation(error, C::CHECK_TRANSIENT),
            ),
            error => error,
        })
    }

    pub(crate) fn approve_checked(
        &mut self,
        occurrence: CheckedOccurrence,
    ) -> Result<(), CheckedExecutionError<C::Failure>> {
        self.approve(occurrence).map_err(|error| match error {
            CheckedOccurrenceError::Preparation(error) => error.into(),
            CheckedOccurrenceError::Consumption(error) => {
                use super::super::certificate::ConsumptionError;
                let error: ConsumptionError<C::Failure, crate::engine::theory::CallbackError> =
                    error.into();
                match error {
                    ConsumptionError::Artifact(error) => CheckedExecutionError::Artifact(error),
                    ConsumptionError::Certificate(error) => {
                        CheckedExecutionError::Certificate(error)
                    }
                    ConsumptionError::Callback(_) => CheckedExecutionError::FailedOwner,
                }
            }
        })
    }

    fn approve_occurrence(
        &mut self,
        occurrence: CheckedOccurrence,
        receipt: Option<&crate::engine::encode::replay_approval::ReplayReceipt>,
    ) -> Result<(), CheckedOccurrenceError<C::Error>> {
        if C::CHECK_TRANSIENT {
            if let Some(error) = self.certificate.attachment_latched_failure() {
                return Err(CheckedOccurrenceError::Consumption(C::certificate_error(
                    error,
                )));
            }
            if !*self.owner_ok {
                return Err(CheckedOccurrenceError::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::FailedOwner),
                ));
            }
        }
        self.control.poll().map_err(|reason| {
            CheckedOccurrenceError::Preparation(RetainedPreparationError::Aborted(
                RetainedAbort::Stopped(reason),
            ))
        })?;
        if !self.query.scope().is_live() {
            return Err(CheckedOccurrenceError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::InvalidTransaction),
            ));
        }
        self.record(&occurrence).map_err(|error| {
            CheckedOccurrenceError::Preparation(RetainedPreparationError::Rejected(
                ReuseRejection::Artifact(error),
            ))
        })?;
        let record = &self.records[occurrence.ordinal];
        if record.consumed {
            return Err(CheckedOccurrenceError::Preparation(
                RetainedPreparationError::Rejected(ReuseRejection::Artifact(
                    ArtifactError::InvalidRetainedContext,
                )),
            ));
        }
        self.inspection
            .inspect(record.emission.artifact, &mut || self.control.poll())
            .map_err(|error| CheckedOccurrenceError::Preparation(error.into()))?;
        let raw: Vec<_> = record
            .emission
            .raw
            .iter()
            .copied()
            .map(Into::into)
            .collect();
        let semantic: Vec<_> = record
            .emission
            .semantic
            .iter()
            .copied()
            .map(Into::into)
            .collect();
        if !record.administrative {
            match receipt {
                Some(receipt) => self.certificate.check_retained_replay(
                    receipt,
                    &record.emission.view,
                    &raw,
                    &semantic,
                ),
                None => self
                    .certificate
                    .check_retained_raw(&record.emission.view, &raw, &semantic),
            }
            .map_err(|error| {
                if self.certificate.attachment_latched_failure().is_none() {
                    if let Some(reason) = self.certificate.attachment_stop() {
                        return CheckedOccurrenceError::Preparation(
                            RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)),
                        );
                    }
                }
                CheckedOccurrenceError::Consumption(error)
            })?;
        }
        self.records[occurrence.ordinal].consumed = true;
        Ok(())
    }
}

#[allow(private_bounds)]
impl<T: Theory, C: ConsumptionSink> Solver<T, C> {
    #[cfg(test)]
    pub(crate) fn preview_obsolete_occurrences_for_test(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<crate::engine::hash::FxHashSet<CheckedOccurrenceSource>, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        self.preview_compatibility_seed(snapshot, control, &[])
            .map(|seed| seed.obsolete)
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(crate) fn preview_compatibility_seed(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        roots: &[ArtifactId],
    ) -> Result<CompatibilitySeed, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        let context = self
            .retained
            .as_ref()
            .ok_or(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidTransaction,
            ))?;
        if context.owner != snapshot.owner() || !snapshot.scope().is_live() {
            return Err(RetainedPreparationError::Rejected(
                ReuseRejection::InvalidTransaction,
            ));
        }
        if C::DEFERS_ARTIFACT_JOINS {
            return Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ));
        }
        let descriptor = ProspectiveCheck {
            owner: context.owner,
            incarnation: context.incarnation,
            ordinal: successor_ordinal(context.next_transaction)?,
            capture: snapshot.capture_identity(),
        };
        let (root, census, retirement) =
            self.inspect_retained_state(snapshot, false, roots, &mut || control.poll())?;
        let projection = self
            .inspect_selector_projection(snapshot, descriptor.ordinal, false)
            .map_err(|error| RetainedPreparationError::Rejected(ReuseRejection::Artifact(error)))?;
        let survivors =
            self.predicted_occurrences(snapshot, control, &projection, root.trail, &retirement)?;
        #[cfg(any(test, feature = "certify"))]
        let mut survivors = survivors;
        #[cfg(any(test, feature = "certify"))]
        let obsolete = self.obsolete_occurrences(snapshot, control, &projection, &survivors)?;
        #[cfg(test)]
        if crate::engine::recompute_switch::reference_walk_enabled() {
            context.semantic_previews.lock().unwrap().push((
                ProspectiveCheck {
                    owner: descriptor.owner,
                    incarnation: descriptor.incarnation,
                    ordinal: descriptor.ordinal,
                    capture: snapshot.capture_identity(),
                },
                obsolete.clone(),
            ));
        }
        #[cfg(any(test, feature = "certify"))]
        survivors.retain(|(source, _, _)| !obsolete.contains(source));
        Ok(CompatibilitySeed {
            root,
            consumers: census.counts,
            descriptor,
            retirement,
            projection,
            survivors,
            #[cfg(any(test, feature = "certify"))]
            obsolete,
        })
    }

    fn predicted_occurrences(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        projection: &SelectorProjection,
        trail: usize,
        retirement: &ArtifactRetirement,
    ) -> Result<Vec<(CheckedOccurrenceSource, InspectedRawEmission, bool)>, RetainedPreparationError>
    {
        let mut survivors = Vec::new();
        let reason = |var: Var| {
            let stored = self.reasons[var.index()];
            retained_reason_replacement(stored, retirement).unwrap_or(stored)
        };
        let mut inspection = InspectionPass::new(&self.artifacts, snapshot);
        self.walk_retained_occurrences(trail, &mut |source, raw, artifact| {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            let artifact = match source {
                CheckedOccurrenceSource::Reason { literal, .. } => reason(literal.var()).artifact(),
                _ => artifact,
            };
            if !retirement.expires(artifact) {
                let (emission, administrative) = self.inspect_occurrence_emission(
                    snapshot,
                    projection,
                    raw,
                    artifact,
                    reason,
                    &mut inspection,
                )?;
                if !administrative {
                    survivors.push((source, emission, administrative));
                }
            }
            Ok(())
        })?;
        Ok(survivors)
    }

    #[cfg(any(test, feature = "certify"))]
    fn obsolete_occurrences(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        projection: &SelectorProjection,
        survivors: &[(CheckedOccurrenceSource, InspectedRawEmission, bool)],
    ) -> Result<crate::engine::hash::FxHashSet<CheckedOccurrenceSource>, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        let Some(capture) = self.certificate.replay_capture() else {
            return Ok(Default::default());
        };
        if !capture
            .capture_binding()
            .is_some_and(|binding| self.preview_capture_matches(binding))
        {
            // Foreign or unissued bindings stay with the existing compatibility validation.
            return Ok(Default::default());
        }
        crate::engine::encode::replay_plan::ReplayPlan::obsolete_occurrences(
            capture, snapshot, control, projection, survivors,
        )
    }

    #[cfg(any(test, feature = "certify"))]
    pub(in crate::engine::sat) fn select_semantic_retirement_preflight(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        preflight: &mut RetainedPreflight,
    ) -> Result<(), RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        if preflight.repeat || self.certificate.replay_capture().is_none() {
            return Ok(());
        }
        let projection = self
            .inspect_selector_projection(snapshot, preflight.transaction.ordinal, false)
            .map_err(|error| RetainedPreparationError::Rejected(ReuseRejection::Artifact(error)))?;
        let survivors = match self.predicted_occurrences(
            snapshot,
            control,
            &projection,
            preflight.root.trail,
            &preflight.retirement,
        ) {
            Ok(survivors) => survivors,
            // Physical guard errors remain with the existing post-purge census.
            Err(RetainedPreparationError::Rejected(ReuseRejection::Artifact(_))) => return Ok(()),
            Err(error) => return Err(error),
        };
        preflight.semantic_retirement =
            self.obsolete_occurrences(snapshot, control, &projection, &survivors)?;
        #[cfg(test)]
        if crate::engine::recompute_switch::gate_detach_comparison() {
            if let Some(context) = &self.retained {
                let mut previews = context.semantic_previews.lock().unwrap();
                for (descriptor, selected) in previews.iter() {
                    if descriptor.matches_issued(&preflight.transaction) {
                        assert_eq!(
                            selected, &preflight.semantic_retirement,
                            "semantic retirement preview differs at detach"
                        );
                    }
                }
                previews.clear();
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn preview_unfiltered_occurrences_for_test(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<CompatibilitySeed, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        let mut seed = self.preview_compatibility_seed(snapshot, control, &[])?;
        let (root, _, _) =
            self.inspect_retained_state(snapshot, false, &[], &mut || control.poll())?;
        seed.survivors = self.predicted_occurrences(
            snapshot,
            control,
            &seed.projection,
            root.trail,
            &seed.retirement,
        )?;
        Ok(seed)
    }

    #[cfg(test)]
    pub(in crate::engine) fn compare_semantic_preview_for_test(&self, seed: &CompatibilitySeed) {
        if !crate::engine::recompute_switch::gate_detach_comparison() {
            return;
        }
        if let Some(context) = &self.retained {
            let mut previews = context.semantic_previews.lock().unwrap();
            for (descriptor, selected) in previews.iter() {
                if (descriptor.owner, descriptor.incarnation, descriptor.ordinal)
                    == (
                        seed.descriptor.owner,
                        seed.descriptor.incarnation,
                        seed.descriptor.ordinal,
                    )
                    && descriptor.capture.same_identity(&seed.descriptor.capture)
                {
                    assert_eq!(
                        selected, &seed.obsolete,
                        "semantic retirement preview differs at detach"
                    );
                }
            }
            previews.clear();
        }
    }

    #[cfg(test)]
    pub(crate) fn clear_semantic_preview_for_test(&self) {
        let context = self.retained.as_ref().unwrap();
        let mut previews = context.semantic_previews.lock().unwrap();
        let (_, selected) = previews.last_mut().unwrap();
        assert!(!selected.is_empty());
        selected.clear();
    }

    #[cfg(test)]
    pub(in crate::engine) fn discard_semantic_previews_for_test(&self) {
        if let Some(context) = &self.retained {
            context.semantic_previews.lock().unwrap().clear();
        }
    }

    #[cfg(test)]
    pub(in crate::engine) fn semantic_preview_count_for_test(&self) -> usize {
        self.retained
            .as_ref()
            .unwrap()
            .semantic_previews
            .lock()
            .unwrap()
            .len()
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(crate) fn preview_capture_matches(&self, binding: &crate::certify::CheckBinding) -> bool {
        self.retained
            .as_ref()
            .and_then(|context| context.query.as_ref())
            .is_some_and(|(capture, _)| binding.matches_capture(capture))
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(crate) fn predict_pruned_artifacts(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        roots: &[ArtifactId],
    ) -> Result<ArtifactRetirement, RetainedPreparationError> {
        self.artifacts
            .classify_retirement(
                snapshot,
                roots.iter().copied(),
                &Default::default(),
                &mut || control.poll(),
            )
            .map_err(Into::into)
    }
    #[allow(dead_code, reason = "Consumed by retained certificate replay.")]
    pub(crate) fn checked_occurrences<'storage>(
        &'storage mut self,
        snapshot: &'storage QuerySnapshot,
        transaction: &RetainedCheckId,
        control: &'storage CheckControl,
    ) -> Result<CheckedOccurrenceSnapshot<'storage, C>, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        if C::CHECK_TRANSIENT && !self.ok {
            self.certificate.revoke_retained_authority();
            return Err(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ));
        }
        let (view, records) = match self.checked_occurrence_records(snapshot, transaction, control)
        {
            Ok(records) => records,
            Err(error) if C::CHECK_TRANSIENT => {
                self.ok = false;
                self.certificate.revoke_retained_authority();
                return Err(super::super::transport::consumed_preparation(error, true));
            }
            Err(error) => return Err(error),
        };
        Ok(CheckedOccurrenceSnapshot {
            certificate: &mut self.certificate,
            owner_ok: &mut self.ok,
            query: snapshot,
            control,
            registry: &self.artifacts,
            revision: Arc::new(()),
            view,
            records,
            inspection: InspectionPass::new(&self.artifacts, snapshot),
            storage: PhantomData,
        })
    }

    /// Test census read that omits the live-owner gate: the next-check census enumerates the
    /// retained storage regardless of the completed check's owner outcome.
    #[cfg(test)]
    pub(crate) fn checked_census_for_test<'storage>(
        &'storage mut self,
        snapshot: &'storage QuerySnapshot,
        transaction: &RetainedCheckId,
        control: &'storage CheckControl,
    ) -> Result<CheckedOccurrenceSnapshot<'storage, C>, RetainedPreparationError>
    where
        C: AttachmentSink,
    {
        let (view, records) = self.checked_occurrence_records(snapshot, transaction, control)?;
        Ok(CheckedOccurrenceSnapshot {
            certificate: &mut self.certificate,
            owner_ok: &mut self.ok,
            query: snapshot,
            control,
            registry: &self.artifacts,
            revision: Arc::new(()),
            view,
            records,
            inspection: InspectionPass::new(&self.artifacts, snapshot),
            storage: PhantomData,
        })
    }

    fn checked_occurrence_records(
        &self,
        snapshot: &QuerySnapshot,
        transaction: &RetainedCheckId,
        control: &CheckControl,
    ) -> Result<(Arc<CheckedSelectorView>, Vec<OccurrenceRecord>), RetainedPreparationError> {
        self.inspect_retained_transaction_with_roots(snapshot, transaction, &[], &mut || {
            control.poll()
        })?;
        // The census walk is read-only, so the gate, phase and selector set cannot change
        // between records: one live view covers the whole census.
        let view = self
            .held_or_built_view(snapshot, transaction)
            .map_err(|error| RetainedPreparationError::Rejected(ReuseRejection::Artifact(error)))?;
        let mut records = Vec::new();
        let mut inspection = InspectionPass::new(&self.artifacts, snapshot);
        let mut add =
            |source, raw: &[Lit], artifact: ArtifactId| -> Result<(), RetainedPreparationError> {
                control.poll().map_err(|reason| {
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
                })?;
                let (inspection, administrative) = self.inspect_occurrence_emission(
                    snapshot,
                    &view,
                    raw,
                    artifact,
                    |var| self.reasons[var.index()],
                    &mut inspection,
                )?;
                let emission = CheckedRawEmission {
                    view: Arc::clone(&view),
                    inspection,
                };
                records.push(OccurrenceRecord {
                    source,
                    emission,
                    consumed: false,
                    administrative,
                });
                Ok(())
            };
        self.walk_retained_occurrences(self.trail.len(), &mut add)?;
        control
            .poll()
            .map_err(|reason| RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason)))?;
        Ok((view, records))
    }
    fn inspect_occurrence_emission(
        &self,
        snapshot: &QuerySnapshot,
        view: &SelectorProjection,
        raw: &[Lit],
        artifact: ArtifactId,
        reason: impl Fn(Var) -> Reason,
        inspection: &mut InspectionPass<'_>,
    ) -> Result<(InspectedRawEmission, bool), RetainedPreparationError> {
        let administrative = artifact.is_local()
            && raw.len() == 1
            && raw[0].is_negated()
            && self.retained.as_ref().is_some_and(|context| {
                context.retired_selectors.contains(&raw[0].var())
                    || context.live.iter().any(|(scope, selector)| {
                        *selector == raw[0].var() && !scope.is_valid_for(snapshot)
                    })
            });
        let emission = if administrative {
            if self.value(raw[0]) != LBool::True
                || self.level(raw[0]) != 0
                || reason(raw[0].var()) != super::super::Reason::unit(ArtifactId::LOCAL)
            {
                return Err(RetainedPreparationError::Rejected(
                    ReuseRejection::InvalidRoot,
                ));
            }
            InspectedRawEmission {
                artifact,
                ancestry: inspection.capture(artifact)?,
                raw: raw.into(),
                semantic: Vec::new(),
                positions: vec![None],
            }
        } else {
            self.inspect_raw_emission(snapshot, view, raw, artifact, Some(inspection))
                .map_err(|error| {
                    RetainedPreparationError::Rejected(ReuseRejection::Artifact(error))
                })?
        };
        Ok((emission, administrative))
    }

    fn walk_retained_occurrences(
        &self,
        trail_end: usize,
        visit: &mut impl FnMut(
            CheckedOccurrenceSource,
            &[Lit],
            ArtifactId,
        ) -> Result<(), RetainedPreparationError>,
    ) -> Result<(), RetainedPreparationError> {
        self.walk_occurrences(trail_end, false, visit)
    }

    fn walk_occurrences(
        &self,
        trail_end: usize,
        current: bool,
        visit: &mut impl FnMut(
            CheckedOccurrenceSource,
            &[Lit],
            ArtifactId,
        ) -> Result<(), RetainedPreparationError>,
    ) -> Result<(), RetainedPreparationError> {
        for (slot, unit) in self.units.iter().enumerate() {
            visit(
                CheckedOccurrenceSource::Unit {
                    slot,
                    role: unit.kind as u8,
                },
                &[unit.lit],
                unit.artifact,
            )?;
        }
        for (bucket, edges) in self.bins.iter().enumerate() {
            for (slot, edge) in edges.iter().enumerate() {
                visit(
                    CheckedOccurrenceSource::Binary {
                        bucket: Lit(bucket as u32),
                        slot,
                    },
                    &[Lit(bucket as u32), edge.other],
                    edge.artifact,
                )?;
            }
        }
        for (role, clauses) in [&self.originals, &self.learnts, &self.explanations]
            .into_iter()
            .enumerate()
        {
            for &reference in clauses {
                if let Some((raw, artifact)) =
                    self.checked_live_clause(reference).map_err(|error| {
                        RetainedPreparationError::Rejected(ReuseRejection::Artifact(error))
                    })?
                {
                    visit(
                        CheckedOccurrenceSource::Long {
                            role: role as u8,
                            reference,
                        },
                        raw,
                        artifact,
                    )?;
                }
            }
        }
        for (trail, &literal) in self.trail[..trail_end].iter().enumerate() {
            let reason = self.reasons[literal.var().index()];
            let source = CheckedOccurrenceSource::Reason {
                trail,
                literal,
                packed: reason.packed,
            };
            match reason.kind() {
                ReasonKind::Unit => {
                    let unit = [literal];
                    let raw = self
                        .retained
                        .as_ref()
                        .and_then(|context| context.root_justifications.get(&literal))
                        .map_or(&unit[..], |root| root.source.as_ref());
                    visit(source, raw, reason.artifact())?;
                }
                ReasonKind::Binary(other) => visit(source, &[literal, other], reason.artifact())?,
                ReasonKind::Clause(reference) => {
                    let (raw, _) = self
                        .checked_live_clause(reference)
                        .map_err(|error| {
                            RetainedPreparationError::Rejected(ReuseRejection::Artifact(error))
                        })?
                        .ok_or(RetainedPreparationError::Rejected(
                            ReuseRejection::InvalidRoot,
                        ))?;
                    visit(source, raw, reason.artifact())?;
                }
                ReasonKind::Decision | ReasonKind::Theory
                    if current && self.levels[literal.var().index()] > 0 => {}
                ReasonKind::Decision | ReasonKind::Theory => {
                    return Err(RetainedPreparationError::Rejected(
                        ReuseRejection::InvalidRoot,
                    ));
                }
            }
        }
        Ok(())
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn physical_mentions_variables(
        &self,
        variables: &crate::engine::hash::FxHashSet<Var>,
        control: &CheckControl,
    ) -> Result<bool, RetainedPreparationError> {
        let mut mentioned = false;
        self.walk_occurrences(self.trail.len(), true, &mut |_, raw, _| {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            mentioned |= raw.iter().any(|literal| variables.contains(&literal.var()));
            Ok(())
        })?;
        Ok(mentioned)
    }

    #[cfg(test)]
    pub(crate) fn physical_variable_mentions_for_test(
        &self,
        variables: &crate::engine::hash::FxHashSet<Var>,
        control: &CheckControl,
    ) -> Result<usize, RetainedPreparationError> {
        let mut mentions = 0;
        self.walk_occurrences(self.trail.len(), true, &mut |_, raw, _| {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            mentions += raw
                .iter()
                .filter(|literal| variables.contains(&literal.var()))
                .count();
            Ok(())
        })?;
        Ok(mentions)
    }
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn retained_root_mentions_variables(
        &self,
        variables: &crate::engine::hash::FxHashSet<Var>,
        control: &CheckControl,
    ) -> Result<bool, crate::check_control::StopReason> {
        if let Some(context) = &self.retained {
            for (literal, root) in &context.root_justifications {
                control.poll()?;
                if variables.contains(&literal.var())
                    || root
                        .source
                        .iter()
                        .any(|source| variables.contains(&source.var()))
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    #[cfg(test)]
    pub(crate) fn inject_atom_retirement_consumer_for_test(&mut self, variable: Var, root: bool) {
        if root {
            self.retained.as_mut().unwrap().root_justifications.insert(
                variable.pos(),
                super::RootJustification {
                    artifact: crate::engine::artifact::ArtifactId::LOCAL,
                    source: Box::new([variable.pos()]),
                    ancestry: None,
                },
            );
        } else {
            self.units.push(super::super::UnitClause {
                lit: variable.pos(),
                kind: super::super::clause::Kind::Original,
                artifact: crate::engine::artifact::ArtifactId::LOCAL,
            });
        }
    }

    #[allow(dead_code, reason = "The checked retained search is fenced.")]
    pub(crate) fn current_occurrence_records(
        &self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<CurrentOccurrences<'_>, RetainedPreparationError> {
        let issuer = self
            .retained
            .as_deref()
            .and_then(super::RetainedContext::consuming_issuer::<C>)
            .ok_or(RetainedPreparationError::Aborted(
                RetainedAbort::FailedOwner,
            ))?;
        let view = match self.certificate.search_terminal() {
            Some(event) => self.current_terminal_view(snapshot, event),
            None => self.checked_selector_view(snapshot, &issuer),
        }
        .map_err(|error| RetainedPreparationError::Aborted(RetainedAbort::Artifact(error)))?;
        let mut records = Vec::new();
        let mut inspection = InspectionPass::new(&self.artifacts, snapshot);
        self.walk_occurrences(self.trail.len(), true, &mut |source, raw, artifact| {
            control.poll().map_err(|reason| {
                RetainedPreparationError::Aborted(RetainedAbort::Stopped(reason))
            })?;
            let (emission, administrative) = self.inspect_occurrence_emission(
                snapshot,
                &view,
                raw,
                artifact,
                |var| self.reasons[var.index()],
                &mut inspection,
            )?;
            records.push((source, emission, administrative));
            Ok(())
        })?;
        Ok((Arc::new(view), records, &self.artifacts))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::theory::NoTheory;
    use crate::query::CheckLimits;
    use crate::session::Session;

    fn fixture() -> (
        Session,
        QuerySnapshot,
        CheckControl,
        Solver<NoTheory>,
        RetainedCheckId,
    ) {
        let mut session = Session::new();
        let mut reader = crate::reader::SExprReader::new("occurrence.smt2");
        reader.feed(b"(declare-const p Bool)(assert p)").unwrap();
        reader.finish();
        while let crate::reader::ReadOutcome::Item(form) = reader.next_form().unwrap() {
            crate::command::execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut solver = Solver::new(NoTheory);
        let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
        solver
            .prepare_retained_transaction(&snapshot, &transaction, &control)
            .unwrap();
        for _ in 0..5 {
            solver.new_var();
        }
        (session, snapshot, control, solver, transaction)
    }

    #[test]
    fn occurrence_revision_rejects_replaced_deleted_and_compacted_sources() {
        for change in 0..4 {
            let (_session, snapshot, control, mut solver, transaction) = fixture();
            let body = [Var(2).pos(), Var(3).pos(), Var(4).pos()];
            for _ in 0..2 {
                solver.add_clause(&body);
            }
            let stale = {
                let mut census = solver
                    .checked_occurrences(&snapshot, &transaction, &control)
                    .unwrap();
                let ordinal = (0..census.len())
                    .find(|&i| {
                        let occurrence = census.occurrence(i).unwrap();
                        matches!(
                            census.source(&occurrence).unwrap(),
                            CheckedOccurrenceSource::Long { .. }
                        )
                    })
                    .unwrap();
                census.occurrence(ordinal).unwrap()
            };
            let first = solver.originals[0];
            match change {
                0 => {
                    solver.arena.data[first as usize + super::super::super::clause::HEADER + 2] =
                        Var(5).pos()
                }
                1 => solver.delete_clause(first),
                2 => {
                    solver.delete_clause(first);
                    solver.collect_garbage();
                }
                3 => {
                    solver.delete_clause(first);
                    solver.add_clause(&body);
                }
                _ => unreachable!(),
            }
            let mut census = solver
                .checked_occurrences(&snapshot, &transaction, &control)
                .unwrap();
            assert!(census.approve(stale).is_err());
            let survivor = (0..census.len())
                .find(|&i| {
                    let occurrence = census.occurrence(i).unwrap();
                    matches!(
                        census.source(&occurrence).unwrap(),
                        CheckedOccurrenceSource::Long { .. }
                    ) && census.emission(&occurrence).unwrap().raw() == body
                })
                .unwrap();
            let occurrence = census.occurrence(survivor).unwrap();
            census.approve(occurrence).unwrap();
        }
    }

    #[test]
    fn occurrence_duplicates_have_distinct_sources_and_single_use_authority() {
        let (_session, snapshot, control, mut solver, _) = fixture();
        let long = [Var(2).pos(), Var(3).pos(), Var(4).pos()];
        for _ in 0..2 {
            solver.add_clause(&long);
            solver.add_clause(&[Var(3).neg(), Var(4).neg()]);
        }
        let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
        solver
            .prepare_retained_transaction(&snapshot, &transaction, &control)
            .unwrap();
        solver.units.push(super::super::super::UnitClause {
            lit: solver.trail[0],
            kind: super::super::super::clause::Kind::Original,
            artifact: ArtifactId::LOCAL,
        });
        let mut census = solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .unwrap();
        let mut sources = Vec::new();
        let mut counts = [0; 4];
        for i in 0..census.len() {
            let occurrence = census.occurrence(i).unwrap();
            let source = census.source(&occurrence).unwrap();
            assert!(!sources.contains(&source));
            sources.push(source);
            counts[match source {
                CheckedOccurrenceSource::Unit { .. } => 0,
                CheckedOccurrenceSource::Binary { .. } => 1,
                CheckedOccurrenceSource::Long { .. } => 2,
                CheckedOccurrenceSource::Reason { .. } => 3,
            }] += 1;
            let duplicate_token = census.occurrence(i).unwrap();
            census.approve(occurrence).unwrap();
            assert!(census.approve(duplicate_token).is_err());
        }
        assert_eq!(counts, [1, 4, 2, 1]);
        assert!(census.occurrence(census.len()).is_none());
        let invalid = CheckedOccurrence {
            revision: census.revision.clone(),
            ordinal: census.len(),
        };
        assert!(census.source(&invalid).is_err());
        assert!(census.emission(&invalid).is_err());
        assert!(census.approve(invalid).is_err());
    }

    #[test]
    fn occurrence_census_authenticates_storage_and_cancellation() {
        let (_session, snapshot, control, mut solver, transaction) = fixture();
        solver.add_clause(&[Var(2).pos(), Var(3).pos()]);
        solver.bins[Var(2).pos().index()] = super::super::super::propagate::BinaryEdges::default();
        assert!(solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .is_err());
        let (_session, snapshot, _, mut solver, transaction) = fixture();
        let token = crate::query::CancellationToken::default();
        let limits = CheckLimits {
            cancellation: Some(token.clone()),
            ..CheckLimits::default()
        };
        let control = CheckControl::new(&limits);
        token.cancel();
        assert!(solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .is_err());
    }

    #[test]
    fn occurrence_approval_rejects_corrupted_artifact_authority() {
        let (_session, snapshot, control, mut solver, transaction) = fixture();
        solver.add_clause(&[Var(2).pos(), Var(3).pos(), Var(4).pos()]);
        let mut census = solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .unwrap();
        census.records[0].emission.artifact = ArtifactId::from_raw(u32::MAX - 1);
        let occurrence = census.occurrence(0).unwrap();
        assert!(census.approve(occurrence).is_err());
        assert!(!census.records[0].consumed);
    }

    #[test]
    fn occurrence_approval_rejects_retired_scope_and_cancellation() {
        for cancel in [false, true] {
            let mut session = Session::new();
            session.push(1).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let cancellation = crate::query::CancellationToken::new();
            let control = CheckControl::new(&CheckLimits {
                cancellation: Some(cancellation.clone()),
                ..CheckLimits::default()
            });
            let mut solver = Solver::new(NoTheory);
            let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
            solver
                .prepare_retained_transaction(&snapshot, &transaction, &control)
                .unwrap();
            for _ in 0..3 {
                solver.new_var();
            }
            solver.add_clause(&[Var(3).pos(), Var(4).pos()]);
            let mut census = solver
                .checked_occurrences(&snapshot, &transaction, &control)
                .unwrap();
            let token = census.occurrence(0).unwrap();
            if cancel {
                cancellation.cancel();
            } else {
                session.pop(1).unwrap();
            }
            assert!(census.approve(token).is_err());
            assert!(!census.records[0].consumed);
            if cancel {
                let invalid = CheckedOccurrence {
                    revision: Arc::new(()),
                    ordinal: usize::MAX,
                };
                assert!(matches!(
                    census.approve(invalid),
                    Err(CheckedOccurrenceError::Preparation(
                        RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
                    ))
                ));
            }
        }
    }

    #[test]
    fn occurrence_binding_rejects_missing_required_scope_guard() {
        let (_session, snapshot, control, mut solver, transaction) = fixture();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], &snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap();
        let id = solver.artifacts.admit(metadata, &snapshot).unwrap();
        assert!(solver
            .bind_checked_raw_emission(&snapshot, &transaction, &[Var(2).pos()], id)
            .is_err());
        let _ = control;
    }

    #[test]
    fn occurrence_binding_preserves_leaf_metadata_guard_refusal_without_cache_writes() {
        let (_session, snapshot, _control, mut solver, transaction) = fixture();
        let metadata = ArtifactMeta::new(
            PassDiscipline::Scoped,
            ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], &snapshot).unwrap(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap();
        let replacement = solver.artifacts.admit(metadata, &snapshot).unwrap();
        let source = solver.local_artifact;
        solver.replace_retained_leaf_ancestry_for_test(source, replacement);
        let before = solver.preview_readback_for_test();
        assert!(matches!(
            solver.bind_checked_raw_emission(&snapshot, &transaction, &[Var(2).pos()], source),
            Err(ArtifactError::InvalidPhysicalGuard)
        ));
        assert!(solver.preview_readback_for_test() == before);
    }

    #[test]
    fn occurrence_binding_preserves_cached_join_metadata_fields_without_cache_writes() {
        use crate::engine::artifact::PhysicalGuards;
        let (_session, snapshot, _control, mut solver, transaction) = fixture();
        let guard = solver.retained.as_ref().unwrap().live[0].1.neg();
        let support =
            ProvenanceSet::for_snapshot([snapshot.assertions()[0].id], &snapshot).unwrap();
        let scoped = ArtifactMeta::new(
            PassDiscipline::Scoped,
            support.clone(),
            ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
        )
        .unwrap()
        .with_guards(PhysicalGuards::new(vec![guard]).unwrap());
        let query_guard = solver
            .retained
            .as_ref()
            .unwrap()
            .query
            .as_ref()
            .unwrap()
            .1
            .neg();
        let local = ArtifactMeta::new(PassDiscipline::Local, support, ValidityContext::Local)
            .unwrap()
            .with_guards(PhysicalGuards::new(vec![query_guard]).unwrap());
        let scoped = solver.artifacts.admit(scoped, &snapshot).unwrap();
        let local = solver.artifacts.admit(local, &snapshot).unwrap();
        let joined = solver.artifacts.compose(scoped, local).unwrap();
        assert_ne!(joined, scoped);
        assert_ne!(joined, local);
        let _ = solver.artifacts.metadata(joined).unwrap();
        solver.artifacts.clear_context_guards_for_test(joined);
        let before = solver.preview_readback_for_test();
        assert!(solver
            .bind_checked_raw_emission(&snapshot, &transaction, &[], joined)
            .is_ok());
        assert!(solver.preview_readback_for_test() == before);
    }

    #[test]
    fn occurrence_census_rejects_unrooted_administration_and_decisions() {
        let (_session, snapshot, control, mut solver, transaction) = fixture();
        solver.freeze_var(Var(6));
        solver
            .retained
            .as_mut()
            .unwrap()
            .retired_selectors
            .insert(Var(6));
        solver.units.push(super::super::super::UnitClause {
            lit: Var(6).neg(),
            kind: super::super::super::clause::Kind::Original,
            artifact: ArtifactId::LOCAL,
        });
        assert!(solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .is_err());
        let (_session, snapshot, control, mut solver, transaction) = fixture();
        solver.add_clause(&[Var(2).pos(), Var(3).pos(), Var(4).pos()]);
        assert_eq!(
            solver.solve(&[Var(0).pos(), Var(1).pos()], &mut || false),
            super::super::super::SolveResult::Sat
        );
        assert!(solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .is_err());
    }

    #[test]
    fn occurrence_census_preserves_intrinsic_retired_selector_termination() {
        let (_session, snapshot, control, mut solver, _) = fixture();
        let transaction = solver.begin_retained_check(&snapshot, &control).unwrap();
        solver
            .prepare_retained_transaction(&snapshot, &transaction, &control)
            .unwrap();
        solver.units.push(super::super::super::UnitClause {
            lit: solver.trail[0],
            kind: super::super::super::clause::Kind::Original,
            artifact: ArtifactId::LOCAL,
        });
        let mut census = solver
            .checked_occurrences(&snapshot, &transaction, &control)
            .unwrap();
        assert_eq!(census.len(), 2);
        for i in 0..census.len() {
            let token = census.occurrence(i).unwrap();
            assert_eq!(census.emission(&token).unwrap().semantic(), []);
            census.approve(token).unwrap();
        }
    }
    include!("occurrence_admission_tests.rs");
    include!("occurrence_cache_tests.rs");
}
