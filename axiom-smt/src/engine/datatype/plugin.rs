use std::rc::Rc;

use crate::engine::euf::NodeId;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{AtomId, IrId};
use crate::engine::lit::Lit;
use crate::engine::theory::*;
use crate::term::Sort;

use super::check::{Schema, Witness};
use super::Input;

type CycleEdges = Vec<(usize, usize, usize)>;

/// A rewrite of a witness the plugin records.
pub(crate) type WitnessPlant = fn(&Input, &mut Witness);

thread_local! {
    /// A rewrite of every witness the plugin records, so a test can plant a corrupt one and see
    /// the checker refuse it.
    pub(crate) static WITNESS_PLANT: std::cell::Cell<Option<WitnessPlant>> =
        const { std::cell::Cell::new(None) };
}

#[derive(Clone, Default)]
pub(crate) struct ModelSnapshot {
    pub(crate) roots: FxHashMap<IrId, NodeId>,
    pub(crate) constructors: FxHashMap<NodeId, usize>,
    pub(crate) testers: Vec<Option<bool>>,
    pub(crate) sorts: FxHashMap<IrId, Sort>,
}

struct Reason {
    witness: Witness,
    antecedents: Vec<Lit>,
}

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct Cost {
    pub(crate) checks: usize,
    pub(crate) conflicts: usize,
    pub(crate) propagations: usize,
    pub(crate) splits: usize,
}

pub(crate) struct DatatypePlugin {
    id: PluginId,
    input: Rc<Input>,
    bindings: FxHashMap<AtomId, Lit>,
    terms: FxHashMap<IrId, SharedTermView>,
    reasons: Vec<Reason>,
    cases: FxHashSet<usize>,
    levels: usize,
    stopped: Option<IncompleteKind>,
    snapshot: Option<ModelSnapshot>,
    cost: Cost,
    watch: incremental::Watch,
    /// Whether the cardinality lemmas were sought.
    cardinality: bool,
    /// The colour testers to offer as decisions, once the colouring pass ran.
    colours: Option<Vec<Lit>>,
    /// The first colour tester that may be open.
    colour_next: usize,
}

impl DatatypePlugin {
    pub(crate) fn new(id: PluginId, input: Rc<Input>) -> Self {
        Self {
            id,
            input,
            bindings: FxHashMap::default(),
            terms: FxHashMap::default(),
            reasons: Vec::new(),
            cases: FxHashSet::default(),
            levels: 0,
            stopped: None,
            snapshot: None,
            cost: Cost::default(),
            watch: incremental::Watch::default(),
            cardinality: false,
            colours: None,
            colour_next: 0,
        }
    }

    pub(crate) fn levels(&self) -> usize {
        self.levels
    }

    pub(crate) fn cost(&self) -> Cost {
        self.cost
    }

    pub(crate) fn model_snapshot(&self) -> Option<&ModelSnapshot> {
        self.snapshot.as_ref()
    }

    pub(crate) fn witness_record(&self, key: ExplanationKey, clause: &[Lit]) -> Option<&Witness> {
        let witness = &self.reasons.get(usize::try_from(key.0).ok()?)?.witness;
        let mut stored = witness.clause.clone();
        let mut consumed = clause.to_vec();
        stored.sort_unstable();
        consumed.sort_unstable();
        (stored == consumed).then_some(witness)
    }

    fn root(&self, term: IrId, cx: &PluginCtx<'_, '_>) -> NodeId {
        cx.root(self.terms[&term].node)
    }

    fn literal(&self, atom: AtomId) -> Lit {
        #[cfg(test)]
        incremental::work::lookup();
        self.bindings[&atom]
    }

    fn equality(
        &self,
        left: IrId,
        right: IrId,
        cx: &mut PluginCtx<'_, '_>,
        antecedents: &mut Vec<Lit>,
        equalities: &mut Vec<(IrId, IrId)>,
    ) {
        assert_eq!(self.root(left, cx), self.root(right, cx));
        cx.explain_eq(self.terms[&left].node, self.terms[&right].node, antecedents);
        equalities.push((left, right));
    }

    fn deduplicate(literals: &mut Vec<Lit>) {
        let mut seen = FxHashSet::default();
        literals.retain(|literal| seen.insert(*literal));
    }

    pub(crate) fn remember(
        &mut self,
        mut witness: Witness,
        antecedents: Vec<Lit>,
    ) -> ExplanationKey {
        if let Some(plant) = WITNESS_PLANT.get() {
            plant(&self.input, &mut witness);
        }
        let key = ExplanationKey(u32::try_from(self.reasons.len()).expect("reason capacity"));
        self.reasons.push(Reason {
            witness,
            antecedents,
        });
        key
    }

    fn imply(
        &mut self,
        conclusion: Lit,
        mut antecedents: Vec<Lit>,
        schema: Schema,
        equalities: Vec<(IrId, IrId)>,
        cx: &mut PluginCtx<'_, '_>,
    ) -> bool {
        if cx.value(conclusion).is_true() {
            return false;
        }
        Self::deduplicate(&mut antecedents);
        assert!(antecedents
            .iter()
            .all(|literal| cx.value(*literal).is_true()));
        let mut clause = vec![conclusion];
        clause.extend(antecedents.iter().map(|literal| !*literal));
        let conflict = cx.value(conclusion).is_false();
        if conflict {
            antecedents.insert(0, !conclusion);
        }
        let key = self.remember(
            Witness {
                schema,
                clause: clause.clone(),
                equalities,
            },
            antecedents,
        );
        if conflict {
            self.cost.conflicts += 1;
            cx.conflict_with_key(key, &clause);
        } else {
            self.cost.propagations += 1;
            cx.propagate(conclusion, key);
        }
        true
    }

    fn contradict(
        &mut self,
        mut antecedents: Vec<Lit>,
        schema: Schema,
        equalities: Vec<(IrId, IrId)>,
        cx: &mut PluginCtx<'_, '_>,
    ) {
        Self::deduplicate(&mut antecedents);
        assert!(antecedents
            .iter()
            .all(|literal| cx.value(*literal).is_true()));
        let clause: Vec<_> = antecedents.iter().map(|literal| !*literal).collect();
        let key = self.remember(
            Witness {
                schema,
                clause: clause.clone(),
                equalities,
            },
            antecedents,
        );
        self.cost.conflicts += 1;
        cx.conflict_with_key(key, &clause);
    }

    fn constructor_classes(
        &mut self,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Option<FxHashMap<NodeId, usize>> {
        let mut classes = FxHashMap::<NodeId, usize>::default();
        for (index, constructor) in self.input.constructors.iter().enumerate() {
            if index.is_multiple_of(1024) {
                if let Err(reason) = cx.check_control().poll() {
                    self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                    return None;
                }
            }
            let root = self.root(constructor.id, cx);
            if let Some(&first) = classes.get(&root) {
                let first_constructor = &self.input.constructors[first];
                if first_constructor.sort_index != constructor.sort_index
                    || first_constructor.constructor_index != constructor.constructor_index
                {
                    let mut antecedents = Vec::new();
                    let mut equalities = Vec::new();
                    self.equality(
                        first_constructor.id,
                        constructor.id,
                        cx,
                        &mut antecedents,
                        &mut equalities,
                    );
                    self.contradict(
                        antecedents,
                        Schema::Disjoint {
                            first,
                            second: index,
                        },
                        equalities,
                        cx,
                    );
                    return None;
                }
            } else {
                classes.insert(root, index);
            }
        }
        Some(classes)
    }

    fn evaluate_testers(
        &mut self,
        constructors: &FxHashMap<NodeId, usize>,
        cx: &mut PluginCtx<'_, '_>,
    ) -> bool {
        let mut positive = FxHashMap::<NodeId, usize>::default();
        for (index, tester) in self.input.testers.iter().enumerate() {
            if index.is_multiple_of(1024) {
                if let Err(reason) = cx.check_control().poll() {
                    self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                    return false;
                }
            }
            let root = self.root(tester.argument, cx);
            let literal = self.literal(tester.id);
            if let Some(&constructor_index) = constructors.get(&root) {
                let constructor = &self.input.constructors[constructor_index];
                let desired = if constructor.constructor_index == tester.constructor_index {
                    literal
                } else {
                    !literal
                };
                if !cx.value(desired).is_true() {
                    let mut antecedents = Vec::new();
                    let mut equalities = Vec::new();
                    self.equality(
                        tester.argument,
                        constructor.id,
                        cx,
                        &mut antecedents,
                        &mut equalities,
                    );
                    return self.imply(
                        desired,
                        antecedents,
                        Schema::Tester {
                            tester: index,
                            constructor: constructor_index,
                        },
                        equalities,
                        cx,
                    );
                }
            }
            if cx.value(literal).is_true() {
                if let Some(&first) = positive.get(&root) {
                    let first_tester = &self.input.testers[first];
                    if first_tester.constructor_index != tester.constructor_index {
                        let mut antecedents = vec![self.literal(first_tester.id), literal];
                        let mut equalities = Vec::new();
                        self.equality(
                            first_tester.argument,
                            tester.argument,
                            cx,
                            &mut antecedents,
                            &mut equalities,
                        );
                        self.contradict(
                            antecedents,
                            Schema::Unique {
                                first,
                                second: index,
                            },
                            equalities,
                            cx,
                        );
                        return true;
                    }
                } else {
                    positive.insert(root, index);
                }
            }
        }
        false
    }

    fn reconstruct_and_exhaust(&mut self, cx: &mut PluginCtx<'_, '_>) -> bool {
        for base_index in 0..self.input.bases.len() {
            if let Err(reason) = cx.check_control().poll() {
                self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                return false;
            }
            let choices = &self.input.bases[base_index].choices;
            let mut false_choices = Vec::new();
            let mut unresolved = Vec::new();
            for (choice_index, choice) in choices.iter().enumerate() {
                if choice_index.is_multiple_of(1024) {
                    if let Err(reason) = cx.check_control().poll() {
                        self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                        return false;
                    }
                }
                let tester = self.literal(choice.tester);
                if cx.value(tester).is_true() {
                    let equality = self.literal(choice.equality);
                    if !cx.value(equality).is_true() {
                        return self.imply(
                            equality,
                            vec![tester],
                            Schema::Constructor {
                                base: base_index,
                                choice: choice_index,
                            },
                            Vec::new(),
                            cx,
                        );
                    }
                } else if cx.value(tester).is_false() {
                    false_choices.push(!tester);
                } else {
                    unresolved.push(tester);
                }
            }
            if false_choices.len() == choices.len() {
                self.contradict(
                    false_choices,
                    Schema::Cases { base: base_index },
                    Vec::new(),
                    cx,
                );
                return true;
            }
            if false_choices.len() + 1 == choices.len() && unresolved.len() == 1 {
                return self.imply(
                    unresolved[0],
                    false_choices,
                    Schema::Cases { base: base_index },
                    Vec::new(),
                    cx,
                );
            }
        }
        false
    }

    fn split(
        &mut self,
        constructors: &FxHashMap<NodeId, usize>,
        cx: &mut PluginCtx<'_, '_>,
    ) -> PluginCheck {
        for base_index in 0..self.input.bases.len() {
            if let Err(reason) = cx.check_control().poll() {
                self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                return PluginCheck::Incomplete(self.stopped.unwrap());
            }
            let base = &self.input.bases[base_index];
            if constructors.contains_key(&self.root(base.id, cx)) {
                continue;
            }
            if base
                .choices
                .iter()
                .any(|choice| cx.value(self.literal(choice.tester)).is_true())
            {
                continue;
            }
            let remaining_finite = base
                .choices
                .iter()
                .filter(|choice| !cx.value(self.literal(choice.tester)).is_false())
                .all(|choice| {
                    self.input.signature.sorts[base.sort_index].constructors
                        [choice.constructor_index]
                        .finite
                });
            if !base.original_demand && !remaining_finite {
                continue;
            }
            if !self.cases.insert(base_index) {
                return PluginCheck::Incomplete(IncompleteKind::DatatypeUnresolvedSplit);
            }
            let clause: Vec<_> = base
                .choices
                .iter()
                .map(|choice| self.literal(choice.tester))
                .collect();
            let key = self.remember(
                Witness {
                    schema: Schema::Cases { base: base_index },
                    clause: clause.clone(),
                    equalities: Vec::new(),
                },
                Vec::new(),
            );
            let guard = cx
                .global_guard()
                .expect("datatype check owns a global guard");
            cx.add_guarded_clause_with_key(Some(guard), &clause, key)
                .expect("datatype cases clause belongs to the active check");
            self.cost.splits += 1;
            return PluginCheck::Progress;
        }
        PluginCheck::Done
    }

    fn save_model(&mut self, constructors: FxHashMap<NodeId, usize>, cx: &PluginCtx<'_, '_>) {
        let roots = self
            .terms
            .iter()
            .map(|(&id, term)| (id, cx.root(term.node)))
            .collect();
        let sorts = self
            .terms
            .iter()
            .map(|(&id, term)| (id, term.sort))
            .collect();
        let testers = self
            .input
            .testers
            .iter()
            .map(|tester| {
                let value = cx.value(self.literal(tester.id));
                if value.is_true() {
                    Some(true)
                } else if value.is_false() {
                    Some(false)
                } else {
                    None
                }
            })
            .collect();
        self.snapshot = Some(ModelSnapshot {
            roots,
            constructors,
            testers,
            sorts,
        });
    }
}

impl TheoryPlugin for DatatypePlugin {
    fn id(&self) -> PluginId {
        self.id
    }

    fn internalize_atom(
        &mut self,
        atom: AtomView,
        cx: &mut PluginBuildCtx,
    ) -> Result<AtomInterest, HubError> {
        assert_eq!(cx.plugin(), self.id);
        if self
            .bindings
            .get(&atom.id)
            .is_some_and(|previous| *previous != atom.lit)
        {
            return Err(HubError::AtomIdentityConflict(atom.id));
        }
        self.bindings.insert(atom.id, atom.lit);
        Ok(AtomInterest::Observe)
    }

    fn internalize_shared_term(
        &mut self,
        term: SharedTermView,
        cx: &mut PluginBuildCtx,
    ) -> Result<(), HubError> {
        assert_eq!(cx.plugin(), self.id);
        if self
            .terms
            .get(&term.id)
            .is_some_and(|previous| *previous != term)
        {
            return Err(HubError::TermIdentityConflict(term.id));
        }
        self.terms.insert(term.id, term);
        Ok(())
    }

    fn assert_fact(&mut self, atom: AtomId, _value: bool, cx: &mut PluginCtx<'_, '_>) {
        assert_eq!(
            self.levels,
            usize::try_from(cx.level()).expect("level capacity")
        );
        if !cx.in_conflict() {
            self.tester_fact(atom, cx);
        }
    }

    fn on_merge(&mut self, event: MergeEvent, cx: &mut PluginCtx<'_, '_>) {
        if !cx.in_conflict() {
            self.constructor_merge(event, cx);
        }
    }

    fn on_disequality(&mut self, _event: DisequalityEvent, _cx: &mut PluginCtx<'_, '_>) {}

    fn check(&mut self, effort: CheckEffort, cx: &mut PluginCtx<'_, '_>) -> PluginCheck {
        assert_eq!(
            self.levels,
            usize::try_from(cx.level()).expect("level capacity")
        );
        if let Some(stopped) = self.stopped {
            return PluginCheck::Incomplete(stopped);
        }
        if let Err(reason) = cx.check_control().poll() {
            let stopped = IncompleteKind::DatatypeStopped(reason);
            self.stopped = Some(stopped);
            return PluginCheck::Incomplete(stopped);
        }
        self.enumeration_lemmas(cx);
        self.cardinality_lemmas(cx);
        self.colour_hint(cx);
        if let Some(stopped) = self.stopped {
            return PluginCheck::Incomplete(stopped);
        }
        // Facts and merges are handled as they arrive; the passes over every term run at the
        // final check.
        if effort != CheckEffort::Final {
            return PluginCheck::Done;
        }
        self.cost.checks += 1;
        let Some(constructors) = self.constructor_classes(cx) else {
            return self
                .stopped
                .map(PluginCheck::Incomplete)
                .unwrap_or(PluginCheck::Progress);
        };
        if self.evaluate_testers(&constructors, cx) {
            return PluginCheck::Progress;
        }
        if let Some(stopped) = self.stopped {
            return PluginCheck::Incomplete(stopped);
        }
        if self.reconstruct_and_exhaust(cx) {
            return PluginCheck::Progress;
        }
        if let Some(stopped) = self.stopped {
            return PluginCheck::Incomplete(stopped);
        }
        let edges = match self.cycle(&constructors, cx) {
            Ok(edges) => edges,
            Err(reason) => {
                let stopped = IncompleteKind::DatatypeStopped(reason);
                self.stopped = Some(stopped);
                return PluginCheck::Incomplete(stopped);
            }
        };
        if let Some(edges) = edges {
            let mut antecedents = Vec::new();
            let mut equalities = Vec::new();
            for &(source, field, target) in &edges {
                self.equality(
                    self.input.constructors[source].arguments[field],
                    self.input.constructors[target].id,
                    cx,
                    &mut antecedents,
                    &mut equalities,
                );
            }
            self.contradict(antecedents, Schema::Cycle { edges }, equalities, cx);
            return PluginCheck::Progress;
        }
        let result = self.split(&constructors, cx);
        if result == PluginCheck::Done {
            self.save_model(constructors, cx);
        }
        result
    }

    fn explain(&mut self, reason: ExplanationKey, out: &mut Vec<Lit>) {
        out.extend_from_slice(
            &self.reasons[usize::try_from(reason.0).expect("reason index")].antecedents,
        );
    }

    fn value(&self, term: IrId) -> Option<TheoryValue> {
        let snapshot = self.snapshot.as_ref()?;
        let sort = *snapshot.sorts.get(&term)?;
        if !self
            .input
            .signature
            .sorts
            .iter()
            .any(|datatype| datatype.sort == sort)
        {
            return None;
        }
        Some(TheoryValue {
            sort,
            kind: TheoryValueKind::EClass(*snapshot.roots.get(&term)?),
        })
    }

    fn push_level(&mut self) {
        self.levels += 1;
        self.watch_push_level();
    }

    fn pop_levels(&mut self, levels: u32) {
        let levels = usize::try_from(levels).expect("level capacity");
        self.levels = self
            .levels
            .checked_sub(levels)
            .expect("datatype levels restore within the stack");
        self.watch_pop_levels(levels);
        self.colour_next = 0;
    }
}

mod cardinality;
mod colour;
mod cycle;
mod incremental;

#[cfg(test)]
mod tests;
