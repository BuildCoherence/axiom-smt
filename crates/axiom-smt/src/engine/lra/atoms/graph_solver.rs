use super::*;

#[derive(Clone, Debug)]
pub(super) struct DifferenceState {
    graph: super::super::difference::Graph,
    model: Option<Model>,
    incomplete: bool,
    levels: Vec<DifferenceLevel>,
}

#[derive(Clone, Copy, Debug)]
struct DifferenceLevel {
    mark: super::super::difference::Mark,
    incomplete: bool,
}

#[cfg_attr(feature = "certify", allow(dead_code))]
impl AtomSolver {
    pub(crate) fn uses_difference(&self) -> bool {
        self.difference.is_some()
    }

    pub(crate) fn enable_difference(&mut self, control: &CheckControl) -> Result<(), StopReason> {
        assert!(self.asserted.is_empty() && self.levels.is_empty());
        if self.table.is_difference(control)? {
            self.difference = Some(Box::new(DifferenceState {
                graph: super::super::difference::Graph::new(self.table.problem_variables()),
                model: None,
                incomplete: false,
                levels: Vec::new(),
            }));
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn limit_difference_work(
        &mut self,
        limit: usize,
    ) -> Option<std::rc::Rc<super::super::difference::DifferenceBudget>> {
        assert!(self.asserted.is_empty() && self.levels.is_empty());
        self.difference
            .as_mut()
            .map(|state| state.graph.limit_work(limit))
    }

    #[cfg(not(feature = "certify"))]
    pub(crate) fn path_propagations(
        &mut self,
        control: &CheckControl,
    ) -> Result<Vec<(Literal, Vec<Literal>)>, StopReason> {
        match self.difference.as_mut() {
            Some(state) => state
                .graph
                .propagations(&self.table, &self.asserted, control),
            None => Ok(Vec::new()),
        }
    }

    pub(crate) fn path_propagation_conflicts(
        &mut self,
        control: &CheckControl,
        remaining: &mut usize,
    ) -> Result<Vec<(Literal, Conflict)>, StopReason> {
        match self.difference.as_mut() {
            Some(state) => {
                state
                    .graph
                    .propagation_conflicts(&self.table, &self.asserted, control, remaining)
            }
            None => Ok(Vec::new()),
        }
    }

    pub(super) fn invalidate_difference_model(&mut self) {
        if let Some(state) = self.difference.as_mut() {
            state.model = None;
        }
    }

    pub(super) fn assert_difference_bound(&mut self, tag: u32) -> bool {
        let Some(state) = self.difference.as_mut() else {
            return false;
        };
        state.model = None;
        state.incomplete |= !state
            .graph
            .assert(self.table.bound(tag).expect("prepared bound"));
        true
    }

    pub(super) fn check_difference(
        &mut self,
        control: &CheckControl,
        test: DisequalityTest,
    ) -> Option<Result<Check, Error>> {
        let state = self.difference.as_mut()?;
        if state.incomplete {
            return Some(Ok(Check::DifferenceIncomplete(
                DifferenceIncomplete::UnsupportedBound,
            )));
        }
        let result = (|| {
            if let Some(conflict) = state.graph.check(control, &self.table)? {
                return Ok(Some(conflict));
            }
            if test == DisequalityTest::Model && state.model.is_none() {
                state.model = Some(Model {
                    values: state.graph.model(control)?,
                });
            }
            Ok(None)
        })();
        Some(match result {
            Ok(Some(conflict)) => self.conflict(conflict),
            Ok(None) => match test {
                DisequalityTest::Model => self.test_disequalities(),
                DisequalityTest::SplitOnly => self.split_new_disequality(),
            },
            Err(super::super::difference::Stop::Control(reason)) => Ok(Check::Stopped(reason)),
            Err(super::super::difference::Stop::Budget) => Ok(Check::DifferenceIncomplete(
                DifferenceIncomplete::WorkBudget,
            )),
        })
    }

    pub(super) fn model_takes_value(
        &self,
        terms: &[(u32, ExactRational)],
        value: &ExactRational,
        epsilon: &mut Option<ExactRational>,
    ) -> Result<bool, Error> {
        match &self.difference {
            Some(state) => {
                let model = state.model.as_ref().ok_or(Error::ModelUnavailable)?;
                Ok(model.evaluate(&Expression {
                    terms: terms.to_vec(),
                    constant: rational(0),
                })? == *value)
            }
            None => Ok(self.table.kernel.takes_value(terms, value, epsilon)?),
        }
    }

    pub(super) fn push_difference(&mut self) {
        if let Some(state) = self.difference.as_mut() {
            state.levels.push(DifferenceLevel {
                mark: state.graph.mark(),
                incomplete: state.incomplete,
            });
        }
    }

    pub(super) fn restore_difference(&mut self, keep: usize) {
        if let Some(state) = self.difference.as_mut() {
            let level = state.levels[keep];
            state.graph.backtrack(level.mark);
            state.incomplete = level.incomplete;
            state.levels.truncate(keep);
            state.model = None;
        }
    }

    pub(super) fn difference_model(&self) -> Option<Result<Model, Error>> {
        self.difference
            .as_ref()
            .map(|state| state.model.clone().ok_or(Error::ModelUnavailable))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::atoms::tests::{expression, intern};
    use crate::engine::lra::tests::control;

    #[test]
    fn graph_levels_restore_bounds_and_clone_independently() {
        let mut table = AtomTable::new(1).unwrap();
        let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "-1");
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        solver.assert(lower).unwrap();
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        solver.push();
        solver.assert(upper).unwrap();
        solver.push();
        let mut other = solver.clone();
        solver.pop(2).unwrap();
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        other.pop(1).unwrap();
        assert!(matches!(
            other.check(&control(), 100).unwrap(),
            Check::Conflict { .. }
        ));
        other.pop(1).unwrap();
        assert_eq!(other.check(&control(), 100).unwrap(), Check::Feasible);
        assert_eq!(solver.model().unwrap(), other.model().unwrap());
        solver.assert(upper).unwrap();
        solver.push();
        solver.pop(1).unwrap();
        assert!(matches!(
            solver.check(&control(), 100).unwrap(),
            Check::Conflict { .. }
        ));
    }

    #[test]
    fn graph_levels_restore_refusals_and_invalidate_models() {
        let mut solver = AtomSolver::new(AtomTable::new(2).unwrap());
        solver.enable_difference(&control()).unwrap();
        let bad = solver
            .intern_root(
                &expression(&[(0, "1"), (1, "1")], "0"),
                Relation::LessEqual,
                &Expression::zero(),
            )
            .unwrap();
        let bound = solver
            .intern_root(
                &expression(&[(0, "1"), (1, "-1")], "0"),
                Relation::LessEqual,
                &expression(&[], "-1"),
            )
            .unwrap();
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        assert_eq!(
            solver.model().unwrap().values,
            vec![rational(0), rational(0)]
        );
        solver.push();
        solver.assert(bad).unwrap();
        solver.push();
        solver.pop(1).unwrap();
        assert_eq!(
            solver.check(&control(), 100).unwrap(),
            Check::DifferenceIncomplete(DifferenceIncomplete::UnsupportedBound)
        );
        assert_eq!(solver.model(), Err(Error::ModelUnavailable));
        solver.pop(1).unwrap();
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        solver.assert(bound).unwrap();
        assert_eq!(solver.model(), Err(Error::ModelUnavailable));
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        let model = solver.model().unwrap();
        assert!(model.values[0].sub(&model.values[1]) <= rational(-1));
    }

    #[test]
    fn conflict_keys_reserve_the_graph_explanation_bit() {
        assert_eq!(AtomSolver::conflict_key((1 << 29) - 1), Ok((1 << 29) - 1));
        assert_eq!(AtomSolver::conflict_key(1 << 29), Err(Error::Capacity));
        assert_eq!(AtomSolver::conflict_key(1 << 31), Err(Error::Capacity));
        assert_eq!(AtomSolver::conflict_key(usize::MAX), Err(Error::Capacity));
    }

    #[test]
    fn a_bound_added_after_graph_selection_reports_its_unsupported_shape() {
        let table = AtomTable::new(2).unwrap();
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        let literal = solver
            .intern_root(
                &expression(&[(0, "1"), (1, "1")], "0"),
                Relation::LessEqual,
                &Expression::zero(),
            )
            .unwrap();
        solver.assert(literal).unwrap();
        assert_eq!(
            solver.check(&control(), 100).unwrap(),
            Check::DifferenceIncomplete(DifferenceIncomplete::UnsupportedBound)
        );
        assert_eq!(solver.model(), Err(Error::ModelUnavailable));
    }

    #[test]
    fn local_graph_work_exhaustion_reports_work_instead_of_pivots() {
        let mut table = AtomTable::new(1).unwrap();
        let literal = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        solver.limit_difference_work(0).unwrap();
        solver.assert(literal).unwrap();
        assert_eq!(
            solver.check(&control(), 100).unwrap(),
            Check::DifferenceIncomplete(DifferenceIncomplete::WorkBudget)
        );
    }
}

#[cfg(test)]
mod model_tests {
    use super::*;
    use crate::engine::lra::atoms::tests::intern;
    use crate::engine::lra::tests::control;

    #[test]
    fn graph_value_tests_require_a_current_graph_model() {
        let mut table = AtomTable::new(1).unwrap();
        let bound = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "2");
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        let terms = [(0, rational(1))];
        assert_eq!(
            solver.model_takes_value(&terms, &rational(0), &mut None),
            Err(Error::ModelUnavailable)
        );
        solver.assert(bound).unwrap();
        assert_eq!(
            solver.model_takes_value(&terms, &rational(0), &mut None),
            Err(Error::ModelUnavailable)
        );
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        assert_eq!(
            solver.model_takes_value(&terms, &rational(0), &mut None),
            Ok(false)
        );
        solver.push();
        solver.pop(1).unwrap();
        assert_eq!(
            solver.model_takes_value(&terms, &rational(0), &mut None),
            Err(Error::ModelUnavailable)
        );
    }
}
