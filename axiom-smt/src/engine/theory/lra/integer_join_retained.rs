use super::super::integer_join_preparation::{ArenaPreparation, IntegerPreparation};
use super::*;
use crate::check_control::ResourceKind;

pub(crate) struct NativeIntegerSearch<P: std::ops::Deref<Target = Problem> = Rc<Problem>> {
    pub(super) problem: P,
    pub(super) input: Option<Rc<super::super::super::Input>>,
    pub(super) solver: Option<DefaultSolver>,
    pub(super) previous: Option<Rc<CheckControl>>,
    pub(super) pending: Option<SolveResult>,
    pub(super) first: Option<JoinRun>,
    pub(super) branches: usize,
    pub(super) pivots: usize,
    pub(super) secondary: bool,
    pub(super) done: bool,
    preparation: Option<IntegerPreparation>,
    pending_preparation: Option<ArenaPreparation>,
    started: bool,
}

impl<P: std::ops::Deref<Target = Problem>> NativeIntegerSearch<P> {
    pub(crate) fn new(problem: P, branches: usize, pivots: usize) -> Self {
        Self {
            problem,
            input: None,
            solver: None,
            previous: None,
            pending: None,
            first: None,
            branches,
            pivots,
            secondary: false,
            done: false,
            preparation: None,
            pending_preparation: None,
            started: false,
        }
    }

    pub(crate) fn with_preparation(
        problem: P,
        branches: usize,
        pivots: usize,
        preparation: IntegerPreparation,
    ) -> Self {
        let mut search = Self::new(problem, branches, pivots);
        search.preparation = Some(preparation);
        search
    }

    pub(crate) fn into_preparation(mut self) -> IntegerPreparation {
        if self.done || !self.started {
            self.preparation
                .take()
                .unwrap_or_else(IntegerPreparation::new)
        } else {
            IntegerPreparation::new()
        }
    }

    pub(crate) fn completed(&self) -> bool {
        self.done
    }

    #[cfg(test)]
    pub(crate) fn has_prepared_input(&self) -> bool {
        self.input.is_some()
    }

    pub(crate) fn advance(&mut self, control: Rc<CheckControl>) -> JoinRun {
        self.started = true;
        let result = self.run(&control);
        let run = match result {
            Ok(run) => run,
            Err(error) => JoinRun {
                answer: failure(error),
                raw: SolveResult::Unknown,
                costs: [0; 4],
                budget: None,
            },
        };
        let local_stop = control.work_stopped()
            && (self.preparation.is_none()
                || matches!(
                    run.answer,
                    JoinAnswer::Stopped(StopReason::ResourceExhausted(ResourceKind::Steps))
                ));
        self.previous = Some(control);
        if !local_stop {
            self.done = true;
            self.solver = None;
            if let Some(preparation) = self.preparation.as_mut() {
                if matches!(run.answer, JoinAnswer::Stopped(_) | JoinAnswer::Defect(_)) {
                    *preparation = IntegerPreparation::new();
                } else if let Some((pending, input)) =
                    self.pending_preparation.take().zip(self.input.take())
                {
                    preparation.retain(pending, input);
                }
                self.pending_preparation = None;
            }
            self.input = None;
        }
        run
    }

    fn run(&mut self, control: &Rc<CheckControl>) -> Result<JoinRun, BuildFailure> {
        if self.done {
            return Err(defect("completed native integer search"));
        }
        control.poll()?;
        if self.input.is_none() {
            self.input = Some(if let Some(preparation) = self.preparation.as_mut() {
                let (pending, input) =
                    preparation.prepare(&self.problem, control, self.branches)?;
                self.pending_preparation = Some(pending);
                input
            } else {
                input(&self.problem, control, true, self.branches)?
            });
        }
        if self.input.as_ref().unwrap().variables.is_empty() {
            return Ok(
                constant_run(&self.problem, control)?.unwrap_or_else(|| JoinRun {
                    answer: JoinAnswer::Incomplete {
                        detail: "EmptyInputUnsupported".into(),
                    },
                    raw: SolveResult::Unknown,
                    costs: [0; 4],
                    budget: None,
                }),
            );
        }
        loop {
            if let Some(solver) = self.solver.as_mut() {
                if self.pending.is_none() {
                    let previous = self
                        .previous
                        .as_ref()
                        .ok_or_else(|| defect("native continuation has no preceding work slice"))?;
                    if !previous.work_stopped() {
                        return Err(defect("native continuation did not stop on polling work"));
                    }
                    resume_native(solver, self.input.as_ref().unwrap(), control.clone())?;
                }
            } else {
                self.solver = Some(prepare_default_solver(
                    &self.problem,
                    control,
                    self.input.as_ref().unwrap().clone(),
                    self.pivots,
                    self.secondary,
                )?);
            }
            if self.pending.is_none() {
                let raw = self
                    .solver
                    .as_mut()
                    .unwrap()
                    .solve(&[], &mut || control.poll().is_err());
                if control.work_stopped() {
                    return Err(StopReason::ResourceExhausted(ResourceKind::Steps).into());
                }
                self.pending = Some(raw);
            }
            let result = read_default_result(
                &self.problem,
                control,
                self.solver.as_ref().unwrap(),
                self.pending.unwrap(),
            )?;
            self.pending = None;
            if !self.secondary && matches!(result.budget, Some(JoinBudget::Branches(1..))) {
                self.first = Some(result);
                self.solver = None;
                self.previous = None;
                Rc::get_mut(self.input.as_mut().unwrap())
                    .ok_or_else(|| defect("native model probe retained primary input"))?
                    .branch_budget = self.branches.div_ceil(2);
                self.secondary = true;
                continue;
            }
            let Some(first) = self.first.take() else {
                return Ok(result);
            };
            let mut costs = first.costs;
            for (total, second) in costs.iter_mut().zip(result.costs) {
                *total = total.saturating_add(second);
            }
            let mut selected = if matches!(result.answer, JoinAnswer::DefaultSat { .. }) {
                result
            } else {
                first
            };
            selected.costs = costs;
            return Ok(selected);
        }
    }
}

pub(super) fn resume_native(
    solver: &mut DefaultSolver,
    input: &Rc<super::super::super::Input>,
    control: Rc<CheckControl>,
) -> Result<(), BuildFailure> {
    control.poll()?;
    let hub = solver.theory_mut();
    let plugin = hub.arithmetic_mut(super::super::super::ARITHMETIC);
    if !Rc::ptr_eq(&plugin.input, input) || plugin.checked.is_some() {
        return Err(defect("native continuation input or policy mismatch"));
    }
    if !matches!(
        plugin.interrupted,
        None | Some(IncompleteKind::LraStopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    ) {
        return Err(defect("native continuation contains a global stop"));
    }
    // axiom-smt-theory-i11: a work slice retains the native attempt's allowances.
    plugin.interrupted = None;
    plugin.confirmed = false;
    plugin.solve_control = Some(control.clone());
    hub.bind_arithmetic(input.clone(), control);
    Ok(())
}
