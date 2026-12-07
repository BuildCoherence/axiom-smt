use crate::check_control::{CheckControl, StopReason};
use crate::engine::euf::FuncId;
use crate::engine::lit::Var;

use super::super::hub::{Combined, TheoryHub};
use super::*;

impl LraPlugin {
    pub(super) fn difference_incomplete(&mut self, reason: DifferenceIncomplete) -> PluginCheck {
        let kind = match reason {
            DifferenceIncomplete::UnsupportedBound => IncompleteKind::LraDifferenceUnsupportedBound,
            DifferenceIncomplete::WorkBudget => IncompleteKind::LraDifferenceWorkBudget,
        };
        self.interrupted = Some(kind);
        PluginCheck::Incomplete(kind)
    }

    pub(super) fn finish_feasible(
        &mut self,
        effort: CheckEffort,
        cx: &mut PluginCtx<'_, '_>,
    ) -> PluginCheck {
        if let Some(result) = self.propagate_registered_bounds(cx) {
            return result;
        }
        #[cfg(not(feature = "certify"))]
        if let Some(result) = self.propagate_difference(cx) {
            return result;
        }
        if let (CheckEffort::Final, Some(suggestions)) = (effort, self.model_suggestions.as_ref()) {
            self.suggestion_turn = !self.suggestion_turn;
            if self.suggestion_turn {
                *suggestions.point.borrow_mut() = Some(self.point().unwrap());
                suggestions.pause.set(true);
                return PluginCheck::Incomplete(IncompleteKind::NoProgress);
            }
        }
        if self.integer_mode && effort == CheckEffort::Final {
            if self.confirmed && self.integer_point.is_some() {
                return PluginCheck::Done;
            }
            return self.lia_feasible(cx);
        }
        PluginCheck::Done
    }

    pub(in crate::engine::theory) fn new(
        id: PluginId,
        input: Rc<Input>,
        pivot_budget: usize,
    ) -> Self {
        Self::from_prepared(
            id,
            input.clone(),
            pivot_budget,
            super::integer::prepare(&input),
        )
    }

    pub(in crate::engine::theory) fn use_blands_rule(&mut self) {
        self.solver.use_blands_rule();
        self.model_phases = false;
    }

    pub(in crate::engine::theory) fn new_controlled(
        id: PluginId,
        input: Rc<Input>,
        pivot_budget: usize,
        control: &CheckControl,
    ) -> Result<Self, StopReason> {
        let prepared = super::integer::prepare_controlled(&input, control)?;
        let mut plugin = Self::from_prepared(id, input, pivot_budget, prepared);
        plugin.integer_patching = true;
        if !plugin.input.integer_vars.is_empty()
            && plugin.input.integer_vars.len() == plugin.input.variables.len()
            && plugin.input.integer_branching == super::integer_join::Branching::Combinations
        {
            plugin.enable_bound_propagation();
            plugin.model_phases = true;
        }
        Ok(plugin)
    }

    fn from_prepared(
        id: PluginId,
        input: Rc<Input>,
        pivot_budget: usize,
        prepared: super::integer::Prepared,
    ) -> Self {
        let (table, prepared, integer_records, combination_splits) = prepared;
        let integer_bounds = (!input.integer_vars.is_empty()).then(|| {
            super::super::lia::DirectBounds::new(
                usize::try_from(table.problem_variables()).unwrap(),
            )
        });
        let mut solver = AtomSolver::new(table);
        if input.lazy_disequalities {
            solver.split_disequalities_lazily();
        }
        Self {
            id,
            solver: Box::new(solver),
            prepared,
            bindings: FxHashMap::default(),
            physical: BTreeMap::new(),
            binding_order: Vec::new(),
            physical_order: Vec::new(),
            terms: FxHashMap::default(),
            real_nodes: FxHashSet::default(),
            incomplete: None,
            interrupted: None,
            solve_control: None,
            marks: Vec::new(),
            emitted_splits: BTreeSet::new(),
            pivot_budget,
            attempt_pivot_budget: None,
            model_phases: false,
            cost: Cost::default(),
            calls: std::array::from_fn(|_| std::cell::Cell::new(0)),
            checked: None,
            propagation: None,
            #[cfg(not(feature = "certify"))]
            path_reasons: Vec::new(),
            #[cfg(not(feature = "certify"))]
            path_marks: Vec::new(),
            dynamic_atoms: false,
            model_suggestions: None,
            suggestion_turn: false,
            integer_mode: !input.integer_vars.is_empty(),
            integer_patching: false,
            integer_flags: (0..input.variables.len())
                .map(|index| input.integer_vars.contains(&u32::try_from(index).unwrap()))
                .collect(),
            integer_bounds,
            integer_records,
            combination_splits,
            branch_remaining: input.branch_budget,
            confirmed: false,
            integer_point: None,
            rounding_violation: None,
            split_draws: super::super::lia::SplitDraws::new(),
            cut_reasons: Vec::new(),
            bound_pairs: BTreeSet::new(),
            split_admissions: Vec::new(),
            fresh_forms: FreshForms::default(),
            synthetic_base: input.atoms.first().map(|&(atom, _)| atom),
            synthetic_next: 0,
            synthetic_kind: AtomKind::Boolean(
                input
                    .boolean_nodes
                    .first()
                    .copied()
                    .or_else(|| input.terms.first().copied())
                    .unwrap_or_else(|| {
                        input
                            .arena
                            .borrow_mut()
                            .intern_ground(
                                crate::term::Operator::BoolConst(true),
                                input.boolean,
                                &[],
                            )
                            .expect("a Boolean constant is well sorted")
                    }),
            ),
            input,
        }
    }

    // A fresh caller control starts a solve; reusing one retains its latched stops.
    pub(super) fn bind_solve_control(&mut self, cx: &PluginCtx<'_, '_>) {
        let Some(control) = cx.control_handle() else {
            return;
        };
        if self
            .solve_control
            .as_ref()
            .is_none_or(|previous| !Rc::ptr_eq(previous, &control))
        {
            if let Some(checked) = self.checked.as_mut() {
                checked.begin_solve(control.clone());
            }
            self.branch_remaining = self.input.branch_budget;
            self.bound_pairs.clear();
            self.emitted_splits.clear();
            self.interrupted = None;
            self.confirmed = false;
            self.solve_control = Some(control);
        }
    }
}

pub(super) fn controlled_hub(
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<TheoryHub<Combined>, StopReason> {
    let id = super::ARITHMETIC;
    let plugin = LraPlugin::new_controlled(id, input.clone(), pivot_budget, &control)?;
    let mut hub =
        TheoryHub::<Combined>::new_combined(vec![PluginSlot::Lra(Box::new(plugin))]).unwrap();
    hub.bind_arithmetic(input.clone(), control.clone());
    for (index, &term) in input.terms.iter().enumerate() {
        control.poll()?;
        hub.intern_term(
            term,
            input.real,
            ENodeRole::Shared,
            FuncId(u32::try_from(index).unwrap()),
            &[],
        )
        .unwrap();
    }
    for &term in &input.terms {
        control.poll()?;
        hub.internalize_shared_term(id, term).unwrap();
    }
    for &(atom, kind) in &input.atoms {
        control.poll()?;
        let local = hub.arithmetic(id).prepared[&atom];
        let literal = Var(local.atom()).lit(!local.positive());
        hub.claim_atom(atom, kind, literal, id).unwrap();
        hub.internalize_atom(id, atom).unwrap();
    }
    Ok(hub)
}

pub(super) fn controlled_default_integer_hub(
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<TheoryHub<Combined>, StopReason> {
    let hub = controlled_hub(input, control.clone(), pivot_budget)?;
    #[cfg(not(feature = "certify"))]
    let hub = {
        let mut hub = hub;
        let plugin = hub.arithmetic_mut(ARITHMETIC);
        plugin.select_integer_difference(&control)?;
        if plugin.solver.uses_difference() {
            plugin.propagation = None;
        }
        hub
    };
    Ok(hub)
}

#[derive(Clone, Copy)]
pub(super) enum Search {
    LeastFill(Option<usize>),
    SavedPhases,
    ModelPhases(Option<usize>),
    /// `ModelPhases`, and the checked difference graph where the atoms' profile admits it.
    DifferenceModelPhases(Option<usize>),
    FirstEligible,
}

impl Search {
    pub(super) fn configure(self, plugin: &mut LraPlugin) {
        match self {
            Self::LeastFill(limit) => plugin.attempt_pivot_budget = limit,
            Self::SavedPhases => plugin.model_phases = false,
            Self::ModelPhases(limit) | Self::DifferenceModelPhases(limit) => {
                plugin.attempt_pivot_budget = limit;
                plugin.model_phases = true;
            }
            Self::FirstEligible => plugin.use_blands_rule(),
        }
    }
}

pub(super) fn exhausted_attempt<F>(
    reason: Option<&crate::engine::sat::SolveUnknown<HubIncompleteReason, F>>,
    pivots: usize,
    limit: Option<usize>,
) -> bool {
    limit.is_some_and(|limit| pivots >= limit)
        && matches!(
            reason,
            Some(crate::engine::sat::SolveUnknown::Incomplete(
                HubIncompleteReason {
                    plugin: ARITHMETIC,
                    kind: IncompleteKind::LraPivotBudget { .. },
                }
            ))
        )
}

#[cfg(test)]
mod search_tests {
    use super::*;
    use crate::engine::sat::SolveUnknown;

    #[test]
    fn only_exhausted_attempt_pivots_request_another_search() {
        let pivot: SolveUnknown<HubIncompleteReason, ()> =
            SolveUnknown::Incomplete(HubIncompleteReason {
                plugin: ARITHMETIC,
                kind: IncompleteKind::LraPivotBudget { pivot_budget: 2 },
            });
        assert!(exhausted_attempt(Some(&pivot), 3, Some(3)));
        assert!(exhausted_attempt(Some(&pivot), 0, Some(0)));
        assert!(!exhausted_attempt(Some(&pivot), 2, Some(3)));
        assert!(!exhausted_attempt(Some(&pivot), 3, None));
        assert!(!exhausted_attempt::<()>(None, 3, Some(3)));
        for reason in [
            SolveUnknown::Stopped,
            SolveUnknown::NoProgress,
            SolveUnknown::Certificate(()),
            SolveUnknown::Incomplete(HubIncompleteReason {
                plugin: ARITHMETIC,
                kind: IncompleteKind::RealMerge,
            }),
            SolveUnknown::Incomplete(HubIncompleteReason {
                plugin: PluginId::EUF,
                kind: IncompleteKind::LraPivotBudget { pivot_budget: 2 },
            }),
        ] {
            assert!(!exhausted_attempt(Some(&reason), 3, Some(3)), "{reason:?}");
        }
    }
}
