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

use super::super::plugin::{AtomView, IncompleteKind, PluginCheck, PluginCtx};
use super::{Input, LraPlugin};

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
