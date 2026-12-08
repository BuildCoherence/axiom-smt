//! The plugin's integer branch-and-bound surface: the all-integer
//! preparation the atom census runs, the pure-Real construction of the
//! input, and the split rule the final check applies to a feasible
//! model.

use std::collections::{BTreeMap, BTreeSet};

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{AtomId, AtomKind, IrId};
use crate::engine::lra::atoms::solver::Model;
use crate::engine::lra::atoms::{AtomTable, Literal};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::Sort;

use super::super::plugin::{AtomView, ExplanationKey, IncompleteKind, PluginCheck, PluginCtx};
use super::{Input, LraPlugin};

/// Explanation keys of integer cut conflicts carry this bit; solver keys stay below it.
const CUT_REASON_BIT: u32 = 1 << 29;

/// The census: every input atom interned, all-integer atoms scaled and
/// rounded first, with the complement record for every all-integer row.
pub(super) type Prepared = (
    AtomTable,
    FxHashMap<AtomId, Literal>,
    BTreeMap<u32, super::super::lia::IntegerAtom>,
    Vec<(Literal, Literal)>,
);

pub(super) fn prepare(input: &Input) -> Prepared {
    prepare_inner(input, None).expect("unlimited preparation cannot stop")
}

pub(super) fn prepare_controlled(
    input: &Input,
    control: &CheckControl,
) -> Result<Prepared, StopReason> {
    prepare_inner(input, Some(control))
}

fn prepare_inner(input: &Input, control: Option<&CheckControl>) -> Result<Prepared, StopReason> {
    let mut work = control.map(super::super::lia::WorkPoll::new).transpose()?;
    let variable_capacity = u32::try_from(input.variables.len()).expect("variable capacity");
    let mut table = AtomTable::new(variable_capacity).unwrap();
    if !input.integer_vars.is_empty() && input.integer_vars.len() == input.variables.len() {
        table.round_integer_bounds();
    }
    let mut prepared = FxHashMap::default();
    let mut records = BTreeMap::new();
    let mut equality_rows = 0usize;
    let mut has_binary_inequality = false;
    for &(atom, kind) in &input.atoms {
        if let Some(work) = &mut work {
            work.tick()?;
        }
        let (left, relation, right) = super::comparison(input, kind).unwrap();
        let normalized = if input.integer_vars.is_empty() {
            None
        } else {
            Some(match control {
                Some(control) => super::super::lia::normalize_all_integer_atom_controlled(
                    &left,
                    relation,
                    &right,
                    variable_capacity,
                    &input.integer_vars,
                    control,
                )?,
                None => super::super::lia::normalize_all_integer_atom(
                    &left,
                    relation,
                    &right,
                    variable_capacity,
                    &input.integer_vars,
                ),
            })
        };
        let (left, relation, right) = match normalized.as_ref() {
            Some(super::super::lia::IntegerAtom::Mixed) => (left, relation, right),
            Some(normalized) => super::super::lia::atom_solver_form(normalized),
            None => (left, relation, right),
        };
        let local = table.intern(&left, relation, &right).unwrap();
        if let Some(atom @ super::super::lia::IntegerAtom::Atom { .. }) = normalized {
            equality_rows += usize::from(matches!(
                &atom,
                super::super::lia::IntegerAtom::Atom {
                    terms,
                    relation: crate::engine::lra::atoms::Relation::Equal
                        | crate::engine::lra::atoms::Relation::Distinct,
                    ..
                } if terms.len() > 1
            ));
            has_binary_inequality |= matches!(
                &atom,
                super::super::lia::IntegerAtom::Atom {
                    terms,
                    relation: crate::engine::lra::atoms::Relation::LessEqual
                        | crate::engine::lra::atoms::Relation::Less
                        | crate::engine::lra::atoms::Relation::GreaterEqual
                        | crate::engine::lra::atoms::Relation::Greater,
                    ..
                } if terms.len() == 2
            );
            record_atom(&mut records, local, atom);
        }
        prepared.insert(atom, local);
    }
    let candidates = match control {
        Some(control)
            if input.integer_branching == super::integer_join::Branching::Combinations
                && input.branch_budget > 0
                && (equality_rows >= 2 || has_binary_inequality)
                && input.integer_vars.len() == input.variables.len() =>
        {
            super::integer_combinations::candidates(&records, input.variables.len(), control)?
        }
        _ => Vec::new(),
    };
    let mut combination_splits = Vec::with_capacity(candidates.len());
    for (upper, lower) in candidates {
        if let Some(control) = control {
            control.poll()?;
        }
        let mut intern = |atom: super::super::lia::IntegerAtom| {
            let (left, relation, right) = super::super::lia::atom_solver_form(&atom);
            let local = table.intern(&left, relation, &right).unwrap();
            record_atom(&mut records, local, atom);
            local
        };
        combination_splits.push((intern(upper), intern(lower)));
    }
    Ok((table, prepared, records, combination_splits))
}

fn record_atom(
    records: &mut BTreeMap<u32, super::super::lia::IntegerAtom>,
    literal: Literal,
    atom: super::super::lia::IntegerAtom,
) {
    use super::super::lia::IntegerAtom;
    if records.contains_key(&literal.0) {
        return;
    }
    let complement = match &atom {
        IntegerAtom::Atom {
            terms,
            value,
            relation,
        } => IntegerAtom::Atom {
            terms: terms.clone(),
            value: value.clone(),
            relation: relation.complement(),
        },
        IntegerAtom::True => IntegerAtom::False,
        IntegerAtom::False => IntegerAtom::True,
        IntegerAtom::Mixed => IntegerAtom::Mixed,
    };
    records.insert(literal.0, atom);
    records.insert(literal.complement().0, complement);
}

impl Input {
    /// The pure-Real construction: `integer_vars` empty (integer mode
    /// dormant, the real path runs as before) and the stated branch
    /// budget default of zero (integer queries answer the typed
    /// `LiaBranchBudget` unknown instead of branching).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn pure_real(
        arena: std::cell::RefCell<crate::engine::ir::IrArena>,
        real: Sort,
        boolean: Sort,
        variables: Vec<IrId>,
        terms: Vec<IrId>,
        forms: FxHashMap<IrId, super::Form>,
        atoms: Vec<(AtomId, AtomKind)>,
        fresh: Vec<(AtomId, AtomKind)>,
        boolean_nodes: Vec<IrId>,
    ) -> Self {
        Self {
            arena,
            real,
            boolean,
            variables,
            terms,
            forms,
            atoms,
            fresh,
            boolean_nodes,
            integer_vars: BTreeSet::new(),
            branch_budget: 0,
            integer_branching: super::integer_join::Branching::Combinations,
            lazy_disequalities: false,
        }
    }
}

impl LraPlugin {
    /// A stop the certificate read: the check ends incomplete with it.
    pub(in crate::engine::theory::lra) fn certificate_stop(
        &mut self,
        reason: crate::check_control::StopReason,
    ) -> PluginCheck {
        self.confirmed = false;
        let kind = IncompleteKind::LraStopped(reason);
        self.interrupted = Some(kind);
        PluginCheck::Incomplete(kind)
    }
}

impl LraPlugin {
    #[cfg(test)]
    pub fn lia_evidence(&self) -> super::super::lia::Evidence {
        super::super::lia::Evidence {
            checks: self.cost.checks,
            pivots: self.cost.pivots,
            conflicts: self.cost.conflicts,
            accepted: self.cost.accepted,
            splits: self.cost.splits,
            branches: self.cost.branches,
            disequality: self.cost.disequality,
            bound_clauses: self.cost.bound_clauses,
            checked_clauses: self.cost.checked_clauses,
            budget: self.cost.budget,
            admissions: self.split_admissions.clone(),
            records: self.integer_records.clone(),
            confirmed: self.confirmed,
            point: self
                .integer_point
                .as_ref()
                .map(|point| point.values.clone()),
        }
    }

    /// The solver's model rebuilt now, beside the point value readout publishes.
    #[cfg(test)]
    pub fn rebuilt_point(&self) -> Option<Vec<crate::exact::ExactRational>> {
        self.solver.model().ok().map(|model| model.values)
    }

    pub(super) fn new_atom_id(&mut self) -> AtomId {
        let base = self
            .synthetic_base
            .expect("synthetic atoms need an input atom");
        let index = self.synthetic_next;
        self.synthetic_next = index.wrapping_add(1);
        base.sibling(u32::MAX - index)
    }

    pub(super) fn intern_recorded(&mut self, atom: &super::super::lia::IntegerAtom) -> Literal {
        let (left, relation, right) = super::super::lia::atom_solver_form(atom);
        let literal = self
            .solver
            .intern(&left, relation, &right)
            .expect("all-integer atom names problem variables");
        record_atom(&mut self.integer_records, literal, atom.clone());
        literal
    }

    fn combination_branch(
        &self,
        control: &CheckControl,
    ) -> Result<
        Option<(
            super::super::lia::IntegerAtom,
            super::super::lia::IntegerAtom,
        )>,
        StopReason,
    > {
        if self.combination_splits.is_empty() {
            return Ok(None);
        }
        let model = self.solver.model().expect("a feasible integer relaxation");
        for &(upper, _) in &self.combination_splits {
            control.poll()?;
            let super::super::lia::IntegerAtom::Atom { terms, .. } =
                &self.integer_records[&upper.0]
            else {
                unreachable!("a prepared combination upper bound")
            };
            let mut value = ExactRational::from_integer(ExactInteger::from(0));
            for (variable, coefficient) in terms {
                control.poll()?;
                value =
                    value.add(&coefficient.mul(&model.values[usize::try_from(*variable).unwrap()]));
            }
            if value.denominator() != ExactInteger::from(1) {
                return Ok(Some(super::super::lia::form_branch_cut(
                    terms.clone(),
                    &value,
                )));
            }
        }
        Ok(None)
    }

    pub(super) fn alloc_physical(&mut self, local: Literal, cx: &mut PluginCtx<'_, '_>) {
        if self.physical.contains_key(&local.atom()) {
            return;
        }
        let guard = cx.global_guard().expect("inside the callback");
        let variable = cx.new_atom(Some(guard)).unwrap();
        let view = AtomView {
            id: self.new_atom_id(),
            kind: self.synthetic_kind,
            lit: variable.lit(!local.positive()),
            owner: self.id,
        };
        self.bind(view, local).unwrap();
        cx.bind_fresh_atom(view);
    }

    pub(super) fn repair_difference_model(
        &mut self,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        if !self.integer_mode
            || !self.integer_patching
            || !self.solver.uses_difference()
            || self.cost.splits != 0
            || !self.integer_flags.iter().all(|flag| *flag)
        {
            return Ok(false);
        }
        let found = match &self.integer_point {
            Some(point) => super::super::lia::rechecked_point(
                point.values.clone(),
                &self.solver,
                &self.integer_flags,
                control,
            )?,
            None => super::super::lia::patched_point(&self.solver, &self.integer_flags, control)?,
        };
        control.poll()?;
        if let Some(values) = found {
            self.integer_point = Some(Model { values });
            self.confirmed = true;
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn lia_feasible(&mut self, cx: &mut PluginCtx<'_, '_>) -> PluginCheck {
        match super::super::lia::step_with_bounds(
            &self.solver,
            &self.integer_flags,
            self.branch_remaining,
            cx.check_control(),
            self.integer_bounds
                .as_ref()
                .expect("integer mode has bounds"),
            &mut self.split_draws,
        ) {
            super::super::lia::LiaStep::IntegerModel(model) => {
                self.integer_point = Some(model);
                self.confirmed = true;
                PluginCheck::Done
            }
            super::super::lia::LiaStep::Stopped(reason) => {
                let kind = IncompleteKind::LraStopped(reason);
                self.interrupted = Some(kind);
                PluginCheck::Incomplete(kind)
            }
            super::super::lia::LiaStep::Budget => {
                self.cost.budget += 1;
                let kind = IncompleteKind::LiaBranchBudget {
                    branch_budget: self.input.branch_budget,
                };
                self.interrupted = Some(kind);
                PluginCheck::Incomplete(kind)
            }
            super::super::lia::LiaStep::Branch {
                variable,
                value,
                model,
            } => {
                // An integer point near the relaxation's point ends the search before a branch; the
                // cube test copies the solver, so it runs at the first branch and then at every
                // doubling of the branch count.
                let found = super::super::lia::rounded_model_point(
                    model.values,
                    &self.solver,
                    &self.integer_flags,
                    cx.check_control(),
                    &mut self.rounding_violation,
                )
                .and_then(|found| match found {
                    None if self.integer_patching
                        && (self.cost.branches == 0 || self.cost.branches.is_power_of_two()) =>
                    {
                        super::super::lia::patched_point(
                            &self.solver,
                            &self.integer_flags,
                            cx.check_control(),
                        )
                    }
                    found => Ok(found),
                })
                .and_then(|found| match found {
                    None if self.cost.branches == 0 || self.cost.branches.is_power_of_two() => {
                        super::super::lia::cube_point(
                            &self.solver,
                            &self.integer_flags,
                            cx.check_control(),
                            self.pivot_budget,
                        )
                    }
                    found => Ok(found),
                });
                match found {
                    Ok(Some(values)) => {
                        self.integer_point = Some(Model { values });
                        self.confirmed = true;
                        return PluginCheck::Done;
                    }
                    Ok(None) => {}
                    Err(reason) => {
                        let kind = IncompleteKind::LraStopped(reason);
                        self.interrupted = Some(kind);
                        return PluginCheck::Incomplete(kind);
                    }
                }
                if self.cost.branches == 0 || self.cost.branches.is_power_of_two() {
                    match self.cut_conflict(cx) {
                        Ok(true) => return PluginCheck::Progress,
                        Ok(false) => {}
                        Err(reason) => return self.certificate_stop(reason),
                    }
                }
                let branch = match self.combination_branch(cx.check_control()) {
                    Ok(Some(branch)) => branch,
                    Ok(None) => super::super::lia::branch_cut(variable, &value),
                    Err(reason) => return self.certificate_stop(reason),
                };
                self.branch_remaining -= 1;
                self.cost.branches += 1;
                let branch = match self.difference_branch(cx.check_control()) {
                    Ok(Some(branch)) => branch,
                    Ok(None) => branch,
                    Err(reason) => return self.certificate_stop(reason),
                };
                let (upper_atom, lower_atom) = branch;
                let upper = self.intern_recorded(&upper_atom);
                let lower = self.intern_recorded(&lower_atom);
                let (first, second) = if upper.0 < lower.0 {
                    (upper.0, lower.0)
                } else {
                    (lower.0, upper.0)
                };
                if self.bound_pairs.insert((first, second)) {
                    assert!(
                        super::super::lia::split_clause_is_valid(
                            &self.integer_records[&upper.0],
                            &self.integer_records[&lower.0],
                            &super::super::lia::one(),
                        ),
                        "a branch clause left the split shape"
                    );
                    self.alloc_physical(upper, cx);
                    self.alloc_physical(lower, cx);
                    let physical = [self.physical(upper), self.physical(lower)];
                    if let Some(mut checked) = self.checked.take() {
                        let result = checked.integer_split(self, &[upper, lower], &physical);
                        self.checked = Some(checked);
                        if let Err(reason) = result {
                            self.bound_pairs.remove(&(first, second));
                            return self.certificate_stop(reason);
                        }
                    }
                    let guard = cx.global_guard().expect("inside the callback");
                    cx.add_guarded_clause(Some(guard), &physical)
                        .expect("branch clause admission");
                    self.cost.splits += 1;
                    self.cost.bound_clauses += 1;
                    self.cost.checked_clauses += 1;
                    self.split_admissions.push((first, second, 1));
                }
                PluginCheck::Progress
            }
        }
    }

    /// The clause of the integer cut conflict behind `reason`, when it names one.
    pub(super) fn cut_reason(&self, reason: ExplanationKey) -> Option<&[Literal]> {
        if reason.0 & CUT_REASON_BIT == 0 || reason.0 & super::propagation::REASON_TAG != 0 {
            return None;
        }
        self.cut_reasons
            .get(usize::try_from(reason.0 & !CUT_REASON_BIT).ok()?)
            .map(Vec::as_slice)
    }

    /// Refutes the asserted literals with integer cuts from equality elimination: when the relaxation
    /// plus the cuts is infeasible, emits that conflict and returns true. Proposals that find no conflict
    /// change nothing.
    fn cut_conflict(&mut self, cx: &mut PluginCtx<'_, '_>) -> Result<bool, StopReason> {
        use super::super::lia::cuts::cuts;
        use super::super::lia::gomory;
        use crate::engine::lra::atoms::solver::Check;
        use crate::engine::lra::atoms::{Expression, Relation};
        use crate::engine::lra::tableau::Side;
        if self.solver.uses_difference() || !self.integer_flags.iter().all(|flag| *flag) {
            return Ok(false);
        }
        let control = cx.check_control();
        let mut work = super::super::lia::WorkPoll::new(control)?;
        let table = self.solver.table();
        let constraint = |tag: u32| bound_constraint(table.bound(tag).expect("an asserted bound"));
        let mut inequalities = Vec::new();
        let mut inequality_tags = Vec::new();
        let mut equalities = Vec::new();
        let mut equality_tags = Vec::new();
        for &literal in self.solver.assertion_order() {
            work.tick()?;
            let Some(tags) = table.literal_bounds(literal) else {
                continue;
            };
            if tags
                .iter()
                .any(|&tag| table.bound(tag).expect("a bound").strict)
            {
                continue;
            }
            if let &[first, second] = tags {
                let (lower, upper) = (table.bound(first).unwrap(), table.bound(second).unwrap());
                if lower.side == Side::Lower
                    && upper.side == Side::Upper
                    && lower.terms == upper.terms
                    && lower.value == upper.value
                {
                    equalities.push(constraint(second));
                    equality_tags.push((first, second));
                    continue;
                }
            }
            for &tag in tags {
                inequalities.push(constraint(tag));
                inequality_tags.push(tag);
            }
        }
        let mut found = cuts(&inequalities, &equalities, &mut work)?;
        // Tableau cuts open the rounds only after the first branch: a point one split refutes needs none.
        if found.is_empty() && self.cost.branches > 0 {
            found = gomory::tableau_cuts(
                table,
                &inequalities,
                &inequality_tags,
                &equalities,
                &equality_tags,
                &mut work,
            )?;
        }
        if found.is_empty() {
            return Ok(false);
        }
        let mut lp = self.solver.clone();
        lp.unseal_rows();
        let mut cut_literals = BTreeMap::new();
        // The asserted cuts restated as inequalities, listed after the asserted inequalities, for later rounds.
        let asserted_inequalities = inequalities.len();
        let mut inequality_cuts: Vec<usize> = Vec::new();
        let mut asserted_cuts = 0;
        let mut round = 0;
        let start_pivots = lp.table().tableau().pivots();
        let mut scanned = 0usize;
        let explanation = loop {
            for (index, cut) in found.iter().enumerate().skip(asserted_cuts) {
                work.tick()?;
                let left = Expression {
                    terms: cut
                        .terms
                        .iter()
                        .map(|(variable, coefficient)| {
                            (
                                *variable,
                                ExactRational::from_rug(rug::Rational::from(coefficient)),
                            )
                        })
                        .collect(),
                    constant: ExactRational::from_integer(ExactInteger::from(0)),
                };
                let right = Expression {
                    terms: Vec::new(),
                    constant: ExactRational::from_rug(rug::Rational::from(&cut.bound)),
                };
                let Ok(literal) = lp.intern(&left, Relation::LessEqual, &right) else {
                    continue;
                };
                if self.solver.asserted().contains(&literal) || cut_literals.contains_key(&literal)
                {
                    continue;
                }
                if lp.assert(literal).is_err() {
                    return Ok(false);
                }
                cut_literals.insert(literal, index);
                if let Some(&[tag]) = lp.table().literal_bounds(literal) {
                    let bound = lp.table().bound(tag).expect("an asserted cut bound");
                    if !bound.strict {
                        inequalities.push(bound_constraint(bound));
                        inequality_tags.push(tag);
                        inequality_cuts.push(index);
                    }
                }
            }
            asserted_cuts = found.len();
            match lp.check(control, self.pivot_budget) {
                Ok(Check::Conflict { explanation, .. }) => break explanation,
                Ok(Check::Stopped(reason)) => return Err(reason),
                Ok(Check::Feasible) => {}
                _ => return Ok(false),
            }
            // Later rounds read cuts off the tableau the earlier ones leave, while the rounds' pivots and the
            // variables their tableau scans read stay small.
            round += 1;
            let pivots = lp.table().tableau().pivots() - start_pivots;
            scanned = scanned.saturating_add(lp.table().tableau().variable_count());
            if round >= gomory::ROUNDS
                || pivots > gomory::ROUND_PIVOTS
                || scanned > gomory::ROUND_VARIABLES
            {
                return Ok(false);
            }
            let more = gomory::tableau_cuts(
                lp.table(),
                &inequalities,
                &inequality_tags,
                &equalities,
                &equality_tags,
                &mut work,
            )?;
            if more.is_empty() {
                return Ok(false);
            }
            found.extend(more);
        };
        let premises = explanation.conflict.premises;
        let mut originals = BTreeSet::new();
        let mut used_cuts = BTreeMap::new();
        for (tag, _) in &premises {
            let literal = lp.table().bound(*tag).expect("a premise bound").literal;
            if let Some(&index) = cut_literals.get(&literal) {
                used_cuts.insert(index, *tag);
            } else {
                assert!(self.solver.asserted().contains(&literal));
                originals.insert(literal);
            }
        }
        if used_cuts.is_empty() {
            return Ok(false);
        }
        // The earlier cuts that used cuts combine, with their tags.
        let mut pending: Vec<usize> = used_cuts.keys().copied().collect();
        while let Some(index) = pending.pop() {
            for (inequality, _) in &found[index].inequalities {
                let Some(position) = inequality.checked_sub(asserted_inequalities) else {
                    continue;
                };
                let earlier = inequality_cuts[position];
                if let std::collections::btree_map::Entry::Vacant(entry) = used_cuts.entry(earlier)
                {
                    entry.insert(inequality_tags[*inequality]);
                    pending.push(earlier);
                }
            }
        }
        let cut_tags: BTreeSet<u32> = used_cuts.values().copied().collect();
        // Each cut's combination of asserted bounds and earlier cuts, by tag, in the order the cuts were made:
        // equalities take their upper or lower bound by sign.
        let mut combinations = Vec::with_capacity(used_cuts.len());
        for (&index, &tag) in &used_cuts {
            let cut = &found[index];
            let mut combination: Vec<(u32, rug::Rational)> = Vec::new();
            for (inequality, multiplier) in &cut.inequalities {
                combination.push((inequality_tags[*inequality], multiplier.clone()));
            }
            for (equality, multiplier) in &cut.equalities {
                let (lower, upper) = equality_tags[*equality];
                if *multiplier > 0 {
                    combination.push((upper, multiplier.clone()));
                } else {
                    combination.push((lower, rug::Rational::from(-multiplier)));
                }
            }
            for (bound, _) in &combination {
                if !cut_tags.contains(bound) {
                    originals.insert(self.solver.table().bound(*bound).unwrap().literal);
                }
            }
            combinations.push((
                tag,
                combination
                    .into_iter()
                    .map(|(bound, multiplier)| (bound, ExactRational::from_rug(multiplier)))
                    .collect::<Vec<_>>(),
            ));
        }
        let clause: Vec<Literal> = originals
            .iter()
            .map(|literal| literal.complement())
            .collect();
        let index = u32::try_from(self.cut_reasons.len()).expect("cut reason capacity");
        assert!(index < CUT_REASON_BIT && index & super::propagation::REASON_TAG == 0);
        let key = ExplanationKey(index | CUT_REASON_BIT);
        let physical: Vec<_> = clause
            .iter()
            .map(|literal| self.physical(*literal))
            .collect();
        if let Some(mut checked) = self.checked.take() {
            let result = checked.cut_conflict(self, &lp, &premises, &combinations, key, &physical);
            self.checked = Some(checked);
            result?;
        }
        self.cut_reasons.push(clause);
        let mut explained = Vec::new();
        super::super::plugin::TheoryPlugin::explain(self, key, &mut explained);
        assert_eq!(explained, physical);
        self.cost.conflicts += 1;
        self.cost.accepted += 1;
        cx.conflict_with_key(key, &physical);
        Ok(true)
    }

    pub(super) fn lia_trichotomy(
        &mut self,
        clause: &[Literal],
        cx: &mut PluginCtx<'_, '_>,
    ) -> Result<(), StopReason> {
        let equal = clause[2];
        let disequality = equal.complement();
        let Some(atom) = self.integer_records.get(&disequality.0).cloned() else {
            return Ok(());
        };
        let super::super::lia::IntegerAtom::Atom { terms, value, .. } = atom else {
            return Ok(());
        };
        let (upper_atom, lower_atom) = super::super::lia::trichotomy(terms, value);
        let upper = self.intern_recorded(&upper_atom);
        let lower = self.intern_recorded(&lower_atom);
        assert!(
            super::super::lia::split_clause_is_valid(
                &self.integer_records[&upper.0],
                &self.integer_records[&lower.0],
                &super::super::lia::two(),
            ),
            "a split clause left the split shape"
        );
        self.alloc_physical(upper, cx);
        self.alloc_physical(lower, cx);
        let physical = [
            self.physical(upper),
            self.physical(lower),
            self.physical(equal),
        ];
        if let Some(mut checked) = self.checked.take() {
            let result = checked.integer_split(self, &[upper, lower, equal], &physical);
            self.checked = Some(checked);
            result?;
        }
        let guard = cx.global_guard().expect("inside the callback");
        cx.add_guarded_clause(Some(guard), &physical)
            .expect("trichotomy clause admission");
        self.cost.disequality += 1;
        self.cost.checked_clauses += 1;
        let (first, second) = if upper.0 < lower.0 {
            (upper.0, lower.0)
        } else {
            (lower.0, upper.0)
        };
        self.split_admissions.push((first, second, 2));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::atoms::solver::Check;
    use crate::engine::theory::lra::integer_combinations::tests::{
        control, coupled_problem, equality, q,
    };

    #[test]
    fn variable_branching_preserves_rows_without_combination_candidates() {
        let control = control();
        let problem = coupled_problem(1, false);
        let mut input = super::super::integer_join::input(&problem, &control, true, 256)
            .unwrap_or_else(|_| panic!("integer input"));
        let combined = prepare_controlled(&input, &control).unwrap();
        assert!(!combined.3.is_empty());
        std::rc::Rc::get_mut(&mut input).unwrap().integer_branching =
            super::super::integer_join::Branching::Variables;
        let baseline = prepare(&input);
        let variable = prepare_controlled(&input, &control).unwrap();
        assert!(variable.3.is_empty());
        assert_eq!(variable.0.row_count(), baseline.0.row_count());
        assert_eq!(variable.2.len(), baseline.2.len());
    }

    #[test]
    fn combination_endpoints_follow_the_live_model_instead_of_prepared_values() {
        let control = control();
        let problem = coupled_problem(1, false);
        let input = super::super::integer_join::input(&problem, &control, true, 1)
            .unwrap_or_else(|_| panic!("integer input"));
        let mut plugin =
            LraPlugin::new_controlled(super::super::tests::ID, input, 100_000, &control).unwrap();
        for atom in [
            equality(&[(0, 1), (2, 1)], 0),
            equality(&[(0, 1), (1, 2), (2, -1)], 201),
        ] {
            let local = plugin.intern_recorded(&atom);
            plugin.solver.assert(local).unwrap();
        }
        assert_eq!(
            plugin.solver.check(&control, 100_000).unwrap(),
            Check::Feasible
        );
        let (upper, lower) = plugin.combination_branch(&control).unwrap().unwrap();
        let super::super::super::lia::IntegerAtom::Atom { value: upper, .. } = upper else {
            unreachable!()
        };
        let super::super::super::lia::IntegerAtom::Atom { value: lower, .. } = lower else {
            unreachable!()
        };
        assert_eq!(upper, q("100"));
        assert_eq!(lower, q("101"));
    }
}

#[cfg(test)]
#[path = "integer_cut_tests.rs"]
mod cut_tests;

/// A bound as `terms . x <= value` over the problem variables: a lower bound negated.
fn bound_constraint(
    bound: &crate::engine::lra::atoms::table::Bound,
) -> super::super::lia::cuts::Constraint {
    let sign = match bound.side {
        crate::engine::lra::tableau::Side::Upper => rug::Rational::from(1),
        crate::engine::lra::tableau::Side::Lower => rug::Rational::from(-1),
    };
    super::super::lia::cuts::Constraint {
        terms: bound
            .terms
            .iter()
            .map(|(variable, coefficient)| (*variable, coefficient.to_rug() * &sign))
            .collect(),
        value: bound.value.to_rug() * sign,
    }
}
