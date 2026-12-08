use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::certify::lra_farkas::LraSide;
use crate::certify::real_arithmetic::RealArithmeticRefusal;
use crate::certify::real_arithmetic::{
    RealArithmeticEvidence, RealBound, RealBoundRecipe, RealPremise, RealRelation, RealRow,
    RealSource,
};
use crate::certify::{AtomRef, Clause, Literal as CertificateLiteral, SatLiteral};
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{AtomId, AtomKind, IrId};
use crate::engine::lit::Lit;
use crate::engine::lra::atoms::normalize::Normalized;
use crate::engine::lra::atoms::solver::Explanation;
use crate::engine::lra::atoms::table::Bound;
use crate::engine::lra::tableau::Side;

use super::original::OriginalProblem;
use super::*;

#[derive(Default)]
pub(super) struct AdmissionQueue {
    pub(super) control_change: Option<Rc<crate::check_control::CheckControl>>,
    pub(super) bindings: Vec<(RealSource, SatLiteral)>,
    pub(super) recipes: Vec<RealBoundRecipe>,
    pub(super) integers: Vec<crate::certify::real_arithmetic::IntegerAtomRecord>,
}

#[derive(Default)]
pub(super) struct SplitRecovery {
    pending: Option<(Vec<Literal>, Vec<Lit>)>,
    cursor: usize,
    active: bool,
    seen: FxHashSet<Vec<Lit>>,
}

pub(super) struct Certificates {
    pub(super) recovery: Option<SplitRecovery>,
    sources: FxHashMap<AtomId, RealSource>,
    primary: BTreeMap<u32, RealSource>,
    bound_bindings: FxHashSet<AtomId>,
    recipes: BTreeSet<u32>,
    /// How many of the plugin's bindings and physical atoms, in the order
    /// each first was, the admissions have covered: both only grow, so the
    /// entries past these counts are the new ones.
    synchronized_bindings: usize,
    synchronized_physical: usize,
    /// Physical atoms past the table's atom count when last read.
    deferred_physical: Vec<u32>,
    /// The first position of each atom in the input's atoms then its fresh
    /// atoms: the order a walk of the input meets the bindings in.
    positions: FxHashMap<AtomId, usize>,
    /// The table's bounds by literal and the first bounded variable of each
    /// term vector, for `bound_count` bounds.
    bound_index: BoundIndex,
    records: Vec<crate::engine::theory::TheoryWitnessRecord>,
    control: Rc<crate::check_control::CheckControl>,
    pub(super) pending: Rc<RefCell<AdmissionQueue>>,
    pub(super) legacy_accepted: usize,
    pub(super) legacy_refused: usize,
}

#[derive(Default)]
struct BoundIndex {
    bounds: usize,
    by_literal: FxHashMap<u32, Vec<u32>>,
    rows: FxHashMap<Vec<(u32, crate::exact::ExactRational)>, Option<u32>>,
}

impl BoundIndex {
    /// Indexes the bounds added since the last refresh: each bound of the
    /// table once in a run, a count bounded by the table the census built.
    fn refresh(&mut self, plugin: &LraPlugin) {
        let table = plugin.solver.table();
        for tag in self.bounds..table.bound_count() {
            let tag = u32::try_from(tag).unwrap();
            let bound = table.bound(tag).unwrap();
            self.by_literal
                .entry(bound.literal.0)
                .or_default()
                .push(tag);
            self.rows
                .entry(bound.terms.clone())
                .or_insert(bound.variable);
        }
        self.bounds = table.bound_count();
    }
}

/// The source node of every input atom, in the input's order: a Boolean
/// atom is its own node; an equality atom is the native `=` among the
/// Boolean nodes over its two sides, else a fresh real equality. Each loop
/// step polls the caller's control.
pub(super) fn source_nodes(
    input: &Input,
    control: &CheckControl,
) -> Result<Vec<IrId>, RealArithmeticRefusal> {
    use crate::engine::ir::IrKind;
    use crate::term::Operator;
    let mut native = FxHashMap::default();
    {
        let arena = input.arena.borrow();
        for &node in &input.boolean_nodes {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            let view = arena
                .view(node)
                .map_err(|_| RealArithmeticRefusal::SourceTable)?;
            if view.kind != IrKind::Ground(Operator::Equal) {
                continue;
            }
            let arguments: Vec<_> = view.arguments().collect();
            if let [left, right] = arguments[..] {
                native.entry((left, right)).or_insert(node);
                native.entry((right, left)).or_insert(node);
            }
        }
    }
    input
        .atoms
        .iter()
        .map(|&(_, kind)| {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            Ok(match kind {
                AtomKind::Boolean(node) => node,
                AtomKind::Equality(left, right) => match native.get(&(left, right)) {
                    Some(&node) => node,
                    None => input
                        .arena
                        .borrow_mut()
                        .intern_real_equal(left, right)
                        .map_err(|_| RealArithmeticRefusal::SourceTable)?,
                },
            })
        })
        .collect()
}

pub(super) fn clause(literals: &[Lit]) -> Clause {
    literals
        .iter()
        .map(|literal| CertificateLiteral {
            atom: AtomRef::SatVariable(literal.var().0),
            positive: !literal.is_negated(),
        })
        .collect()
}

fn relation(value: Relation) -> RealRelation {
    match value {
        Relation::LessEqual => RealRelation::LessEqual,
        Relation::Less => RealRelation::Less,
        Relation::GreaterEqual => RealRelation::GreaterEqual,
        Relation::Greater => RealRelation::Greater,
        Relation::Equal => RealRelation::Equal,
        Relation::Distinct => RealRelation::Distinct,
    }
}

/// Each split branch of an original equality or distinct, by its
/// normalized atom: the first original in input order is its source. Each
/// atom's step polls the caller's control.
fn split_branches(
    plugin: &LraPlugin,
    sources: &FxHashMap<AtomId, RealSource>,
    control: &CheckControl,
) -> Result<BTreeMap<Normalized, RealSource>, RealArithmeticRefusal> {
    let mut branches = BTreeMap::new();
    for &(atom, kind) in &plugin.input.atoms {
        control.poll().map_err(RealArithmeticRefusal::Stopped)?;
        let (left, original_relation, right) =
            comparison(&plugin.input, kind).map_err(|_| RealArithmeticRefusal::SourceTable)?;
        if !matches!(original_relation, Relation::Equal | Relation::Distinct) {
            continue;
        }
        let (RealSource::Original(origin) | RealSource::Lemma(origin)) = sources[&atom] else {
            unreachable!()
        };
        for branch in [Relation::Less, Relation::Greater, Relation::Equal] {
            let normalized = normalize(
                &left,
                branch,
                &right,
                plugin.solver.table().problem_variables(),
            )
            .map_err(|_| RealArithmeticRefusal::SourceTable)?;
            branches.entry(normalized).or_insert(RealSource::Split {
                origin,
                relation: relation(branch),
            });
        }
    }
    Ok(branches)
}

impl Certificates {
    pub(super) fn begin_solve(&mut self, control: Rc<crate::check_control::CheckControl>) {
        if Rc::ptr_eq(&self.control, &control) {
            return;
        }
        if let Some(recovery) = self.recovery.as_mut() {
            recovery.cursor = 0;
            recovery.active = true;
            recovery.seen.clear();
        }
        self.control = control.clone();
        self.primary.clear();
        self.bound_bindings.clear();
        self.recipes.clear();
        self.synchronized_bindings = 0;
        self.synchronized_physical = 0;
        self.deferred_physical.clear();
        let mut pending = self.pending.borrow_mut();
        pending.bindings.clear();
        pending.integers.clear();
        pending.recipes.clear();
        pending.control_change = Some(control);
    }

    pub(super) fn replay_splits(
        &mut self,
        plugin: &mut LraPlugin,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Result<bool, crate::check_control::StopReason> {
        if !self
            .recovery
            .as_ref()
            .is_some_and(|recovery| recovery.active)
        {
            return Ok(false);
        }
        let pending = self.recovery.as_ref().unwrap().pending.clone();
        if let Some((local, physical)) = pending {
            self.integer_split(plugin, &local, &physical)?;
            let (first, second) = if local[0].0 < local[1].0 {
                (local[0].0, local[1].0)
            } else {
                (local[1].0, local[0].0)
            };
            let gap = if local.len() == 2 {
                plugin.bound_pairs.insert((first, second));
                plugin.cost.splits += 1;
                plugin.cost.bound_clauses += 1;
                1
            } else {
                plugin.cost.disequality += 1;
                2
            };
            plugin.cost.checked_clauses += 1;
            plugin.split_admissions.push((first, second, gap));
        }
        self.synchronize(plugin)?;
        let recovery = self.recovery.as_mut().unwrap();
        let mut queued = false;
        while let Some(record) = self.records.get(recovery.cursor) {
            self.control.poll()?;
            recovery.cursor += 1;
            if record.explanation.is_some() || !recovery.seen.insert(record.emitted_clause.clone())
            {
                continue;
            }
            // Root assignments survive resumed solves, so these clauses cannot supply SAT progress.
            if cx.level() == 0
                && record
                    .emitted_clause
                    .iter()
                    .any(|&literal| cx.value(literal).is_true())
            {
                continue;
            }
            let guard = cx.global_guard().expect("inside the callback");
            cx.add_guarded_clause(Some(guard), &record.emitted_clause)
                .expect("replayed split clause admission");
            queued = true;
        }
        recovery.active = false;
        Ok(queued)
    }

    /// The sources of every atom and split companion, each loop step polling
    /// the caller's control; an atom the source table cannot read is the
    /// typed `SourceTable` refusal.
    pub(super) fn new(
        plugin: &LraPlugin,
        originals: &OriginalProblem,
        definitions: &FxHashMap<AtomId, RealSource>,
        control: Rc<CheckControl>,
    ) -> Result<Self, RealArithmeticRefusal> {
        let mut sources = FxHashMap::default();
        let nodes = source_nodes(&plugin.input, &control)?;
        for (&(atom, _), node) in plugin.input.atoms.iter().zip(nodes) {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            if let Some(&source) = definitions.get(&atom) {
                sources.insert(atom, source);
                continue;
            }
            let index = originals
                .node_index(node)
                .ok_or(RealArithmeticRefusal::SourceTable)?;
            let source = if originals.lemma_only(index) {
                RealSource::Lemma(index)
            } else {
                RealSource::Original(index)
            };
            sources.insert(atom, source);
        }
        let branches = split_branches(plugin, &sources, &control)?;
        for &(fresh, kind) in &plugin.input.fresh {
            control.poll().map_err(RealArithmeticRefusal::Stopped)?;
            if sources.contains_key(&fresh)
                || (plugin.integer_mode
                    && plugin.input.integer_vars.len() == plugin.input.variables.len())
            {
                continue;
            }
            let (fresh_left, fresh_relation, fresh_right) =
                comparison(&plugin.input, kind).map_err(|_| RealArithmeticRefusal::SourceTable)?;
            let target = normalize(
                &fresh_left,
                fresh_relation,
                &fresh_right,
                plugin.solver.table().problem_variables(),
            )
            .map_err(|_| RealArithmeticRefusal::SourceTable)?;
            let source = *branches
                .get(&target)
                .ok_or(RealArithmeticRefusal::SourceTable)?;
            sources.insert(fresh, source);
        }
        let mut positions = FxHashMap::default();
        for (position, &(atom, _)) in plugin
            .input
            .atoms
            .iter()
            .chain(&plugin.input.fresh)
            .enumerate()
        {
            positions.entry(atom).or_insert(position);
        }
        let mut certificates = Self {
            recovery: None,
            sources,
            primary: BTreeMap::new(),
            bound_bindings: FxHashSet::default(),
            recipes: BTreeSet::new(),
            synchronized_bindings: 0,
            synchronized_physical: 0,
            deferred_physical: Vec::new(),
            positions,
            bound_index: BoundIndex::default(),
            records: Vec::new(),
            control,
            pending: Rc::new(RefCell::new(AdmissionQueue::default())),
            legacy_accepted: 0,
            legacy_refused: 0,
        };
        certificates
            .synchronize(plugin)
            .map_err(RealArithmeticRefusal::Stopped)?;
        Ok(certificates)
    }

    fn bound(&self, plugin: &LraPlugin, bound: &Bound) -> RealBound {
        RealBound {
            tag: bound.tag,
            source: self.primary[&bound.literal.atom()],
            literal: plugin.physical(bound.literal).into(),
            variable: bound.variable,
            terms: bound.terms.clone().into_boxed_slice(),
            side: match bound.side {
                Side::Lower => LraSide::Lower,
                Side::Upper => LraSide::Upper,
            },
            value: bound.value.clone(),
            strict: bound.strict,
        }
    }

    pub(super) fn synchronize(
        &mut self,
        plugin: &LraPlugin,
    ) -> Result<(), crate::check_control::StopReason> {
        self.control.poll()?;
        let new_bindings = &plugin.binding_order[self.synchronized_bindings..];
        let new_physical = &plugin.physical_order[self.synchronized_physical..];
        if new_bindings.is_empty() && new_physical.is_empty() {
            return Ok(());
        }
        self.bound_index.refresh(plugin);
        // The new bindings in the input's order, and the new physical atoms in
        // the table's: the order a walk of the whole input and table meets
        // them, a walk the atoms admitted before leave unchanged.
        let mut bound: Vec<(usize, AtomId)> = new_bindings
            .iter()
            .filter_map(|atom| Some((*self.positions.get(atom)?, *atom)))
            .collect();
        bound.sort_unstable_by_key(|&(position, _)| position);
        let atom_count = plugin.solver.table().atom_count();
        let mut physical = self.deferred_physical.clone();
        physical.extend_from_slice(new_physical);
        physical.sort_unstable();
        physical.dedup();
        let (physical, deferred): (Vec<u32>, Vec<u32>) = physical
            .into_iter()
            .partition(|&atom| usize::try_from(atom).unwrap() < atom_count);
        for (_, atom) in bound {
            self.control.poll()?;
            let binding = &plugin.bindings[&atom];
            let source = self.sources[&atom];
            self.primary.entry(binding.local.atom()).or_insert(source);
            if self.bound_bindings.insert(atom)
                && !self.queue_integer_original(plugin, atom, source, binding.physical.into())?
            {
                self.pending
                    .borrow_mut()
                    .bindings
                    .push((source, binding.physical.into()));
            }
        }
        for atom in physical {
            self.control.poll()?;
            if !self.primary.contains_key(&atom) {
                self.queue_integer_synthetic(plugin, atom);
            }
            for positive in [true, false] {
                let local = Literal(atom * 2 + u32::from(!positive));
                if !self.recipes.insert(local.0) {
                    continue;
                }
                let bounds: Vec<_> = self
                    .bound_index
                    .by_literal
                    .get(&local.0)
                    .into_iter()
                    .flatten()
                    .map(|&tag| self.bound(plugin, plugin.solver.table().bound(tag).unwrap()))
                    .collect();
                let normalized = plugin.solver.table().normalized(local).unwrap();
                let row = if normalized.terms.is_empty() {
                    None
                } else {
                    self.bound_index
                        .rows
                        .get(&normalized.terms)
                        .copied()
                        .flatten()
                };
                self.pending.borrow_mut().recipes.push(RealBoundRecipe {
                    source: self.primary[&atom],
                    literal: plugin.physical(local).into(),
                    row,
                    bounds: bounds.into_boxed_slice(),
                });
            }
        }
        self.deferred_physical = deferred;
        self.synchronized_bindings = plugin.binding_order.len();
        self.synchronized_physical = plugin.physical_order.len();
        Ok(())
    }

    pub(super) fn conflict(
        &mut self,
        plugin: &LraPlugin,
        explanation: &Explanation,
        key: ExplanationKey,
        physical: &[Lit],
    ) -> Result<(), crate::check_control::StopReason> {
        self.synchronize(plugin)?;
        #[cfg(test)]
        self.recheck_conflict(plugin, explanation);
        let evidence =
            self.conflict_evidence(plugin, &explanation.conflict.premises, physical, None);
        self.records
            .push(crate::engine::theory::TheoryWitnessRecord {
                owner: plugin.id,
                explanation: Some(key),
                emitted_clause: physical.to_vec(),
                clause: physical.to_vec(),
                permutation: (0..physical.len()).collect(),
                evidence: crate::engine::theory::TheoryWitnessEvidence::Arithmetic(Box::new(
                    evidence,
                )),
            });
        Ok(())
    }

    /// Records the evidence of an integer cut conflict: `premises` is the Farkas combination `lp` found over
    /// the plugin's asserted bounds and the cuts in `combinations`, each cut by its tag in `lp` with the
    /// combination of asserted bounds it rounds.
    pub(super) fn cut_conflict(
        &mut self,
        plugin: &LraPlugin,
        lp: &crate::engine::lra::atoms::solver::AtomSolver,
        premises: &[(u32, crate::exact::ExactRational)],
        combinations: &[(u32, Vec<(u32, crate::exact::ExactRational)>)],
        key: ExplanationKey,
        physical: &[Lit],
    ) -> Result<(), crate::check_control::StopReason> {
        self.synchronize(plugin)?;
        let table = plugin.solver.table();
        let cut_tags: BTreeSet<u32> = combinations.iter().map(|(tag, _)| *tag).collect();
        let mut rows = BTreeMap::new();
        let mut bounds = Vec::new();
        let mut tags = BTreeSet::new();
        let original_tags = premises
            .iter()
            .map(|(tag, _)| *tag)
            .filter(|tag| !cut_tags.contains(tag))
            .chain(
                combinations
                    .iter()
                    .flat_map(|(_, combination)| combination.iter().map(|(tag, _)| *tag))
                    .filter(|tag| !cut_tags.contains(tag)),
            );
        for tag in original_tags {
            if !tags.insert(tag) {
                continue;
            }
            let bound = table.bound(tag).unwrap();
            assert!(plugin.solver.asserted().contains(&bound.literal));
            if let Some(variable) = bound.variable {
                if variable >= table.problem_variables() {
                    rows.entry(variable).or_insert_with(|| RealRow {
                        slack: variable,
                        terms: bound.terms.clone().into_boxed_slice(),
                    });
                }
            }
            bounds.push(self.bound(plugin, bound));
        }
        let cuts = combinations
            .iter()
            .map(|(tag, combination)| {
                let bound = lp.table().bound(*tag).unwrap();
                crate::certify::real_arithmetic::RealCut {
                    tag: *tag,
                    terms: bound.terms.clone().into_boxed_slice(),
                    side: match bound.side {
                        Side::Lower => LraSide::Lower,
                        Side::Upper => LraSide::Upper,
                    },
                    value: bound.value.clone(),
                    combination: combination
                        .iter()
                        .map(|(tag, multiplier)| RealPremise {
                            tag: *tag,
                            multiplier: multiplier.clone(),
                        })
                        .collect(),
                }
            })
            .collect();
        let evidence = RealArithmeticEvidence::CutConflict {
            clause: clause(physical),
            rows: rows.into_values().collect(),
            bounds: bounds.into_boxed_slice(),
            cuts,
            premises: premises
                .iter()
                .map(|(tag, multiplier)| RealPremise {
                    tag: *tag,
                    multiplier: multiplier.clone(),
                })
                .collect(),
        };
        self.records
            .push(crate::engine::theory::TheoryWitnessRecord {
                owner: plugin.id,
                explanation: Some(key),
                emitted_clause: physical.to_vec(),
                clause: physical.to_vec(),
                permutation: (0..physical.len()).collect(),
                evidence: crate::engine::theory::TheoryWitnessEvidence::Arithmetic(Box::new(
                    evidence,
                )),
            });
        Ok(())
    }

    pub(super) fn propagation(
        &mut self,
        plugin: &LraPlugin,
        target: Literal,
        premises: &[(u32, crate::exact::ExactRational)],
        physical: &[Lit],
    ) -> Result<RealArithmeticEvidence, crate::check_control::StopReason> {
        self.synchronize(plugin)?;
        assert_ne!(
            plugin.solver.table().normalized(target).unwrap().relation,
            Relation::Equal
        );
        assert!(self
            .bound_index
            .by_literal
            .get(&target.complement().0)
            .is_some_and(|bounds| !bounds.is_empty()));
        Ok(self.conflict_evidence(plugin, premises, physical, Some(target.complement())))
    }

    fn conflict_evidence(
        &self,
        plugin: &LraPlugin,
        premises: &[(u32, crate::exact::ExactRational)],
        physical: &[Lit],
        hypothetical: Option<Literal>,
    ) -> RealArithmeticEvidence {
        // The evidence holds the premises' bounds and the rows of their
        // slack variables: what the Farkas combination reads.
        let table = plugin.solver.table();
        let mut rows = BTreeMap::new();
        let mut bounds = Vec::new();
        let mut tags = BTreeSet::new();
        for (tag, _) in premises {
            if !tags.insert(*tag) {
                continue;
            }
            let bound = table.bound(*tag).unwrap();
            assert!(
                Some(bound.literal) == hypothetical
                    || plugin.solver.asserted().contains(&bound.literal)
            );
            if let Some(variable) = bound.variable {
                if variable >= table.problem_variables() {
                    rows.entry(variable).or_insert_with(|| RealRow {
                        slack: variable,
                        terms: bound.terms.clone().into_boxed_slice(),
                    });
                }
            }
            bounds.push(self.bound(plugin, bound));
        }
        let premises = premises
            .iter()
            .map(|(tag, multiplier)| RealPremise {
                tag: *tag,
                multiplier: multiplier.clone(),
            })
            .collect();
        RealArithmeticEvidence::Conflict {
            clause: clause(physical),
            rows: rows.into_values().collect(),
            bounds: bounds.into_boxed_slice(),
            premises,
        }
    }

    pub(super) fn split(
        &mut self,
        plugin: &LraPlugin,
        local: &[Literal],
        physical: &[Lit],
    ) -> Result<(), crate::check_control::StopReason> {
        self.synchronize(plugin)?;
        let sources = [
            self.primary[&local[0].atom()],
            self.primary[&local[1].atom()],
            self.primary[&local[2].atom()],
        ];
        let literals = [physical[0].into(), physical[1].into(), physical[2].into()];
        self.records
            .push(crate::engine::theory::TheoryWitnessRecord {
                owner: plugin.id,
                explanation: None,
                emitted_clause: physical.to_vec(),
                clause: physical.to_vec(),
                permutation: (0..physical.len()).collect(),
                evidence: crate::engine::theory::TheoryWitnessEvidence::Arithmetic(Box::new(
                    RealArithmeticEvidence::Split {
                        clause: clause(physical),
                        sources: sources.into(),
                        literals: literals.into(),
                    },
                )),
            });
        Ok(())
    }

    pub(super) fn witness_record(
        &self,
        physical: &[Lit],
    ) -> Option<crate::engine::theory::TheoryWitnessRecord> {
        self.records
            .iter()
            .rev()
            .find_map(|record| record.for_consumption(physical))
    }
}

#[cfg(test)]
impl Certificates {
    /// The independent Farkas cross-check of a certified conflict, counted in
    /// the legacy tallies: a test oracle beside the certificate, which alone
    /// decides acceptance.
    fn recheck_conflict(&mut self, plugin: &LraPlugin, explanation: &Explanation) {
        if crate::engine::recompute_switch::gate_farkas_recheck() {
            if crate::engine::lra::atoms::tests::accepts(&plugin.solver, explanation) {
                self.legacy_accepted += 1;
            } else {
                self.legacy_refused += 1;
            }
        }
    }
}

#[path = "checked_integer.rs"]
mod integer;

#[cfg(test)]
#[path = "checked_integration_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "checked_solve_tests.rs"]
mod solve_tests;

#[cfg(test)]
#[path = "checked_branch_tests.rs"]
mod branch_tests;
