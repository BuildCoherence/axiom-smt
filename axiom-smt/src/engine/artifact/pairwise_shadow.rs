//! Differential oracle of the antecedent-list ledger. Every antecedent-list registry of a test build carries a pair
//! registry that receives, at the recording call sites, the admissions and compositions a pair-shaped solver makes.
//! [`ArtifactRegistry::assert_pairwise_agreement`] then compares the two artifact by artifact.

use super::*;
use std::cell::Cell;

/// Entries up to which every artifact is also compared through the ledger's own readers (`try_get`,
/// `discipline`); larger ledgers read a sample. Support, context and discipline are compared for every artifact
/// of any ledger.
const MATERIALIZE_ALL: usize = 1 << 16;
const MATERIALIZE_SAMPLE: usize = 64;
/// Interned support sets may take this many bytes before the comparison gives up.
const SET_BUDGET_BYTES: usize = 8 << 30;
/// A pairwise identity no ledger issues: what an unknown antecedent-list identity maps to.
const UNKNOWN: ArtifactId = ArtifactId(u32::MAX - 1);

/// Interned assertion sets as bitsets, with memoized unions.
struct SupportSets {
    dense: FxHashMap<AssertionId, usize>,
    words: usize,
    sets: Vec<Box<[u64]>>,
    ids: FxHashMap<Box<[u64]>, u32>,
    unions: FxHashMap<(u32, u32), u32>,
}

impl SupportSets {
    fn over<'a>(leaves: impl Iterator<Item = &'a ArtifactMeta>) -> Self {
        let mut dense = FxHashMap::default();
        for metadata in leaves {
            for &source in metadata.provenance.as_slice() {
                let next = dense.len();
                dense.entry(source).or_insert(next);
            }
        }
        Self {
            words: dense.len().div_ceil(64).max(1),
            dense,
            sets: Vec::new(),
            ids: FxHashMap::default(),
            unions: FxHashMap::default(),
        }
    }

    fn intern(&mut self, bits: Box<[u64]>) -> u32 {
        if let Some(&id) = self.ids.get(&bits) {
            return id;
        }
        let id = self.sets.len() as u32;
        self.sets.push(bits.clone());
        self.ids.insert(bits, id);
        id
    }

    fn leaf(&mut self, metadata: &ArtifactMeta) -> u32 {
        let mut bits = vec![0u64; self.words].into_boxed_slice();
        for source in metadata.provenance.as_slice() {
            let index = self.dense[source];
            bits[index / 64] |= 1 << (index % 64);
        }
        self.intern(bits)
    }

    fn union(&mut self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&id) = self.unions.get(&key) {
            return id;
        }
        let bits = self.sets[a as usize]
            .iter()
            .zip(self.sets[b as usize].iter())
            .map(|(x, y)| x | y)
            .collect();
        let id = self.intern(bits);
        self.unions.insert(key, id);
        id
    }

    fn size(&self, set: u32) -> u32 {
        self.sets[set as usize]
            .iter()
            .map(|word| word.count_ones())
            .sum()
    }

    fn over_budget(&self) -> bool {
        self.sets.len() * self.words * 8 > SET_BUDGET_BYTES
    }
}

thread_local! {
    static TOTALS: Cell<ShadowAudit> = const { Cell::new(ShadowAudit::ZERO) };
}

// The rejection class the agreement check last validated at a conclusion, where both forms report it.
thread_local! {
    static LAST_REJECTION: Cell<Option<ArtifactError>> = const { Cell::new(None) };
}

/// What the comparisons of this thread covered.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ShadowAudit {
    pub(crate) comparisons: usize,
    pub(crate) rejections: usize,
    pub(crate) artifacts: usize,
    pub(crate) joins: usize,
    pub(crate) antecedents: usize,
    pub(crate) pairwise_entries: usize,
    pub(crate) materialized: usize,
}

impl ShadowAudit {
    const ZERO: Self = Self {
        comparisons: 0,
        rejections: 0,
        artifacts: 0,
        joins: 0,
        antecedents: 0,
        pairwise_entries: 0,
        materialized: 0,
    };

    pub(crate) fn totals() -> Self {
        TOTALS.with(Cell::get)
    }

    pub(crate) fn reset() {
        TOTALS.with(|totals| totals.set(Self::ZERO));
    }

    /// The class the agreement check validated most recently at a conclusion, where both forms report it, or
    /// `None` before any conclusion rejection; a test pins the class on both forms after a rejected solve.
    pub(crate) fn last_rejection() -> Option<ArtifactError> {
        LAST_REJECTION.with(Cell::get)
    }

    /// Clears the recorded conclusion rejection.
    pub(crate) fn reset_rejection() {
        LAST_REJECTION.with(|cell| cell.set(None));
    }

    fn add(self) {
        TOTALS.with(|totals| {
            let mut sum = totals.get();
            sum.comparisons += self.comparisons;
            sum.rejections += self.rejections;
            sum.artifacts += self.artifacts;
            sum.joins += self.joins;
            sum.antecedents += self.antecedents;
            sum.pairwise_entries += self.pairwise_entries;
            sum.materialized += self.materialized;
            totals.set(sum);
        });
    }
}

/// The pairwise identity of an accumulation in progress: `Solver::record_artifact`'s state on a pair ledger.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ShadowJoin {
    root: ArtifactId,
    last: ArtifactId,
}

impl ShadowJoin {
    pub(crate) const NONE: Self = Self {
        root: ArtifactId::LOCAL,
        last: ArtifactId::LOCAL,
    };
}

#[derive(Debug, Default)]
pub(super) struct PairwiseShadow {
    registry: ArtifactRegistry,
    /// Antecedent-list identity to the pairwise identity recorded in its place.
    of: Vec<ArtifactId>,
    /// Pairwise identities that must name equal support and context: the antecedent-list ledger returned an
    /// existing identity where pair composition returned another.
    equivalent: Vec<(ArtifactId, ArtifactId)>,
    mismatch: Option<String>,
    /// The pair side has refused a scoped composition (IncompatibleScopedContexts) at bind or admission while the
    /// list ledger defers the same refusal to its conclusion; from here on the only compared fact is the list
    /// ledger's conclusion, which must reject with the same class.
    scope_refused: bool,
}

impl PairwiseShadow {
    fn of(&self, id: ArtifactId) -> ArtifactId {
        if id.is_local() {
            id
        } else {
            self.of.get(id.raw() as usize).copied().unwrap_or(UNKNOWN)
        }
    }

    fn fail(&mut self, mismatch: String) {
        self.mismatch.get_or_insert(mismatch);
    }

    /// The scope-liveness refusal: a scoped composition whose scope is no longer live,
    /// [`ArtifactError::IncompatibleScopedContexts`].
    fn is_scope_refusal(error: &ArtifactError) -> bool {
        std::mem::discriminant(error)
            == std::mem::discriminant(&ArtifactError::IncompatibleScopedContexts)
    }

    fn compose(&mut self, left: ArtifactId, right: ArtifactId) -> ArtifactId {
        self.registry.compose(left, right).unwrap_or(left)
    }

    fn record(&mut self, join: &mut ShadowJoin, artifact: ArtifactId, local: ArtifactId) {
        if join.last == artifact || artifact.is_local() || artifact == local {
            return;
        }
        if join.root.is_local() || join.root == local {
            join.root = artifact;
        } else if join.root != artifact {
            join.root = self.compose(join.root, artifact);
        }
        join.last = artifact;
    }

    fn bind(&mut self, id: ArtifactId, pairwise: ArtifactId) {
        if id.is_local() || pairwise.is_local() {
            if id.is_local() != pairwise.is_local() {
                self.note_difference(
                    None,
                    format!("antecedent lists {id:?}, pairwise {pairwise:?}"),
                );
            }
        } else if id.raw() as usize == self.of.len() {
            self.of.push(pairwise);
        } else {
            match self.of.get(id.raw() as usize) {
                Some(&bound) if bound == pairwise => {}
                Some(&bound) => self.equivalent.push((bound, pairwise)),
                None => self.note_difference(None, format!("antecedent-list {id:?} is not bound")),
            }
        }
    }

    /// Latches a bind or admission difference, or records the pair side's scoped-composition refusal instead,
    /// when the list ledger defers the same refusal to its conclusion: the only comparison left is that the
    /// list ledger's conclusion rejects with the same class.
    fn note_difference(&mut self, direct: Option<&ArtifactError>, mismatch: String) {
        if self.refuses_scopes(direct) {
            self.scope_refused = true;
        } else {
            self.fail(mismatch);
        }
    }

    /// Whether the pair side is already refusing the scoped composition: the refusal has been recorded, the pair
    /// ledger has latched it itself, or the difference named by `direct` is the scope-liveness refusal.
    fn refuses_scopes(&self, direct: Option<&ArtifactError>) -> bool {
        self.scope_refused
            || self
                .registry
                .failure()
                .as_ref()
                .is_some_and(Self::is_scope_refusal)
            || direct.is_some_and(Self::is_scope_refusal)
    }
}

impl ArtifactRegistry {
    pub(super) fn shadow_admit(
        &mut self,
        metadata: &ArtifactMeta,
        snapshot: &QuerySnapshot,
    ) -> Option<Result<ArtifactId, ArtifactError>> {
        self.shadow_mut()
            .map(|shadow| shadow.registry.admit(metadata.clone(), snapshot))
    }

    pub(super) fn shadow_admitted(
        &mut self,
        id: &Result<ArtifactId, ArtifactError>,
        pairwise: Option<Result<ArtifactId, ArtifactError>>,
    ) {
        let (Some(shadow), Some(pairwise)) = (self.shadow_mut(), pairwise) else {
            return;
        };
        match (id, pairwise) {
            (Ok(id), Ok(pairwise)) => shadow.bind(*id, pairwise),
            (Err(_), Err(_)) => {}
            (Ok(_), Err(error)) => shadow.note_difference(
                Some(&error),
                format!("admission differs: antecedent lists {id:?}, pairwise Err({error:?})"),
            ),
            (id, pairwise) => shadow.fail(format!(
                "admission differs: antecedent lists {id:?}, pairwise {pairwise:?}"
            )),
        }
    }

    /// Opens the pairwise accumulation seeded with `seed`.
    pub(crate) fn shadow_open(&self, seed: ArtifactId) -> ShadowJoin {
        match self.shadow() {
            Some(shadow) => {
                let root = shadow.of(seed);
                ShadowJoin { root, last: root }
            }
            None => ShadowJoin::NONE,
        }
    }

    /// `Solver::record_artifact` on the pair ledger; `local` is the solver's local artifact.
    pub(crate) fn shadow_record(
        &mut self,
        join: &mut ShadowJoin,
        artifact: ArtifactId,
        local: ArtifactId,
    ) {
        if let Some(shadow) = self.shadow_mut() {
            let (artifact, local) = (shadow.of(artifact), shadow.of(local));
            shadow.record(join, artifact, local);
        }
    }

    /// The pair ledger's record of a successful minimization attempt: `record_artifact(outer, attempt.id())`.
    pub(crate) fn shadow_merge(
        &mut self,
        outer: &mut ShadowJoin,
        attempt: ShadowJoin,
        local: ArtifactId,
    ) {
        if let Some(shadow) = self.shadow_mut() {
            let local = shadow.of(local);
            shadow.record(outer, attempt.root, local);
        }
    }

    /// The root-propagation step `unit = compose(unit, artifact)` on the pair ledger.
    pub(super) fn shadow_compose(&mut self, join: &mut ShadowJoin, artifact: ArtifactId) {
        if let Some(shadow) = self.shadow_mut() {
            let artifact = shadow.of(artifact);
            join.root = shadow.compose(join.root, artifact);
        }
    }

    /// Binds the artifact an accumulation closed into to the identity the pair ledger holds for it.
    pub(crate) fn shadow_bind(&mut self, id: ArtifactId, join: ShadowJoin) {
        if let Some(shadow) = self.shadow_mut() {
            shadow.bind(id, join.root);
        }
    }

    /// Stops comparing; for a test that corrupts the ledger on purpose or reads it before anything materialized it.
    pub(crate) fn drop_shadow_for_test(&mut self) {
        if let Some(lists) = self.lists_mut() {
            lists.shadow = None;
        }
    }

    /// Panics unless this ledger and its pairwise shadow agree: on whether the conclusion is rejected and with
    /// which error class, and otherwise on the support, validity context and discipline of every artifact.
    pub(crate) fn assert_pairwise_agreement(&self) {
        let Some(shadow) = self.shadow() else {
            return;
        };
        match self.pairwise_agreement(shadow) {
            Ok(audit) => audit.add(),
            Err(mismatch) => panic!("antecedent lists differ from pair composition: {mismatch}"),
        }
    }

    fn pairwise_agreement(&self, shadow: &PairwiseShadow) -> Result<ShadowAudit, String> {
        if let Some(mismatch) = &shadow.mismatch {
            return Err(mismatch.clone());
        }
        let pairwise = &shadow.registry;
        let class = |error: ArtifactError| std::mem::discriminant(&error);
        let rejected = self.failure.or_else(|| self.conclusion((0, 0)).err());
        if shadow.scope_refused {
            // The pair side refused the scoped composition at bind or admission while the list ledger defers the
            // same refusal to its conclusion; the only compared fact is that the list ledger's conclusion rejects
            // with the same class. The pair ledger is quarantined, so the per-artifact comparison is skipped.
            return match rejected {
                Some(error) if PairwiseShadow::is_scope_refusal(&error) => {
                    LAST_REJECTION.with(|cell| cell.set(Some(error)));
                    Ok(ShadowAudit {
                        comparisons: 1,
                        rejections: 1,
                        ..ShadowAudit::ZERO
                    })
                }
                other => Err(format!(
                    "conclusion differs: antecedent lists {:?}, pairwise {:?} (the pair side refused at bind or \
                     admission)",
                    other,
                    ArtifactError::IncompatibleScopedContexts
                )),
            };
        }
        let expected = pairwise
            .failure
            .or_else(|| Self::compatible_contexts(&pairwise.contexts, 0).err());
        match (rejected, expected) {
            (None, None) => {}
            (Some(rejected), Some(expected)) if class(rejected) == class(expected) => {
                LAST_REJECTION.with(|cell| cell.set(Some(rejected)));
                return Ok(ShadowAudit {
                    comparisons: 1,
                    rejections: 1,
                    ..ShadowAudit::ZERO
                });
            }
            (rejected, expected) => {
                return Err(format!(
                    "conclusion differs: antecedent lists {rejected:?}, pairwise {expected:?}"
                ));
            }
        }
        if shadow.of.len() != self.entries.len() {
            return Err(format!(
                "{} artifacts, {} bound",
                self.entries.len(),
                shadow.of.len()
            ));
        }
        let mut sets = SupportSets::over(self.metadata.iter().chain(&pairwise.metadata));
        let mut classes: Vec<ArtifactContext> = Vec::new();
        let context_class =
            |classes: &mut Vec<ArtifactContext>, context: &ArtifactContext| -> u32 {
                classes
                    .iter()
                    .position(|known| known == context)
                    .unwrap_or_else(|| {
                        classes.push(context.clone());
                        classes.len() - 1
                    }) as u32
            };
        let mut pair: Vec<(u32, u32)> = Vec::with_capacity(pairwise.entries.len());
        for (index, entry) in pairwise.entries.iter().enumerate() {
            let context = context_class(&mut classes, &pairwise.contexts[entry.context() as usize]);
            let set = if entry.right.is_local() {
                sets.leaf(&pairwise.metadata[entry.left.raw() as usize])
            } else {
                let (left, right) = entry.parents();
                let (left, right) = (left.raw() as usize, right.raw() as usize);
                if left >= index || right >= index {
                    return Err(format!("pairwise entry {index} depends on a later entry"));
                }
                sets.union(pair[left].0, pair[right].0)
            };
            pair.push((set, context));
            if sets.over_budget() {
                return Err("support comparison exceeds its memory budget".into());
            }
        }
        let mut joined: FxHashMap<(u32, u32), u32> = FxHashMap::default();
        let mut lists: Vec<(u32, u32)> = Vec::with_capacity(self.entries.len());
        let mut audit = ShadowAudit {
            comparisons: 1,
            artifacts: self.entries.len(),
            pairwise_entries: pairwise.entries.len(),
            ..ShadowAudit::ZERO
        };
        for (index, entry) in self.entries.iter().enumerate() {
            let value = if entry.right.is_local() {
                (
                    sets.leaf(&self.metadata[entry.left.raw() as usize]),
                    context_class(&mut classes, &self.contexts[entry.context() as usize]),
                )
            } else {
                audit.joins += 1;
                let antecedents = self
                    .antecedents(entry)
                    .map_err(|error| format!("join {index}: {error:?}"))?;
                audit.antecedents += antecedents.len();
                let mut value: Option<(u32, u32)> = None;
                for antecedent in antecedents {
                    let (set, context) = lists[antecedent.raw() as usize];
                    value = Some(match value {
                        None => (set, context),
                        Some((current_set, current_context)) => {
                            let context = if current_context == context {
                                context
                            } else {
                                let key = (current_context, context);
                                match joined.get(&key) {
                                    Some(&context) => context,
                                    None => {
                                        let composed = classes[current_context as usize]
                                            .joined(&classes[context as usize])
                                            .map_err(|error| format!("join {index}: {error:?}"))?;
                                        let composed = context_class(&mut classes, &composed);
                                        joined.insert(key, composed);
                                        composed
                                    }
                                }
                            };
                            (sets.union(current_set, set), context)
                        }
                    });
                }
                value.ok_or_else(|| format!("join {index} has no antecedent"))?
            };
            lists.push(value);
            if sets.over_budget() {
                return Err("support comparison exceeds its memory budget".into());
            }
        }
        let describe = |value: (u32, u32)| {
            format!(
                "{} assertions under {:?}",
                sets.size(value.0),
                classes[value.1 as usize]
            )
        };
        let known = |id: ArtifactId| {
            pair.get(id.raw() as usize)
                .copied()
                .ok_or_else(|| format!("unknown pairwise {id:?}"))
        };
        for (index, &value) in lists.iter().enumerate() {
            let expected = known(shadow.of[index])?;
            if value != expected {
                return Err(format!(
                    "artifact {index} (pairwise {}): {} vs {}",
                    shadow.of[index].raw(),
                    describe(value),
                    describe(expected),
                ));
            }
            let discipline = classes[value.1 as usize].validity.discipline();
            if pairwise.discipline(shadow.of[index]) != Ok(discipline) {
                return Err(format!(
                    "artifact {index}: discipline {discipline:?} differs"
                ));
            }
        }
        for &(bound, composed) in &shadow.equivalent {
            let (bound_value, composed_value) = (known(bound)?, known(composed)?);
            if bound_value != composed_value {
                return Err(format!(
                    "returned an artifact with {} where pair composition gives {}",
                    describe(bound_value),
                    describe(composed_value),
                ));
            }
        }
        let total = self.entries.len();
        let sample: Box<dyn Iterator<Item = usize>> = if total <= MATERIALIZE_ALL {
            Box::new(0..total)
        } else {
            Box::new(
                (0..total)
                    .step_by(total / MATERIALIZE_SAMPLE)
                    .chain(total - MATERIALIZE_SAMPLE / 4..total),
            )
        };
        for index in sample {
            let id = ArtifactId(index as u32);
            let materialized = self
                .try_get(id)
                .map_err(|error| format!("{id:?}: {error:?}"))?;
            let expected = pairwise
                .try_get(shadow.of[index])
                .map_err(|error| format!("pairwise {:?}: {error:?}", shadow.of[index]))?;
            if materialized != expected {
                return Err(format!(
                    "artifact {index}: materialized {materialized:?}, pairwise {expected:?}"
                ));
            }
            if self.discipline(id) != pairwise.discipline(shadow.of[index]) {
                return Err(format!("artifact {index}: discipline differs"));
            }
            audit.materialized += 1;
        }
        Ok(audit)
    }
}
