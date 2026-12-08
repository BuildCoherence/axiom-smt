//! The certified route of the integer join: the checked pipeline over the
//! Boolean problem, a model accepted only on the exact evaluation of the
//! originals, read back as integral values.

use std::rc::Rc;

use crate::certify::real_arithmetic::RealArithmeticRefusal;
use crate::certify::real_eval::{RealEvalValue, RealModel, RealSort};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::sat::{SolveResult, SolveUnknown};
use crate::engine::theory::lra::problem::Problem;
use crate::exact::{ExactInteger, ExactRational};

use super::super::super::plugin::IncompleteKind;
use super::super::original::OriginalError;
use super::super::pipeline::{self, Answer, Failure, IncompleteReason};
use super::integer_join_preparation::{ArenaPreparation, IntegerPreparation};
use super::{defect, failure, input, Branching, BuildFailure, JoinAnswer, JoinBudget, JoinRun};

pub(super) fn model(
    model: &RealModel,
    variables: u32,
    control: &CheckControl,
    integer: bool,
) -> Result<Vec<ExactRational>, BuildFailure> {
    let variables = usize::try_from(variables).map_err(defect)?;
    if model.symbols.len() != variables || model.symbol_values.len() != variables {
        return Err(defect("model declaration count"));
    }
    let mut values = Vec::with_capacity(variables);
    for (symbol, value) in model.symbols.iter().zip(model.symbol_values.iter()) {
        control.poll()?;
        if symbol.result_sort != RealSort::Real || !symbol.argument_sorts.is_empty() {
            return Err(defect("nonconstant Real model symbol"));
        }
        let value = value.ok_or_else(|| defect("missing model value"))?;
        let value = model
            .values
            .get(usize::try_from(value).map_err(defect)?)
            .ok_or_else(|| defect("model value index"))?;
        let RealEvalValue::Real(value) = value else {
            return Err(defect("non-Real model value"));
        };
        let numerator =
            ExactRational::from_integer(ExactInteger::from_rug(value.numerator().clone()));
        let denominator =
            ExactRational::from_integer(ExactInteger::from_rug(value.denominator().clone()));
        let value = numerator.div(&denominator).map_err(defect)?;
        if integer && value.denominator() != ExactInteger::from(1) {
            return Err(defect("fractional integer model value"));
        }
        values.push(value);
    }
    control.poll()?;
    Ok(values)
}

pub(crate) fn check(problem: &Problem, control: Rc<CheckControl>, pivot_budget: usize) -> JoinRun {
    run(
        problem,
        control,
        false,
        0,
        pivot_budget,
        false,
        None,
        Branching::Combinations,
        false,
        false,
    )
    .0
}

pub(crate) fn check_integer(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
) -> JoinRun {
    run(
        problem,
        control,
        true,
        branch_budget,
        pivot_budget,
        false,
        None,
        Branching::Combinations,
        false,
        false,
    )
    .0
}

/// `check_integer` searching for a model: disequalities split only once the model takes their excluded value, so a
/// refutation can come later.
pub(crate) fn check_integer_lazily(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
) -> JoinRun {
    run(
        problem,
        control,
        true,
        branch_budget,
        pivot_budget,
        false,
        None,
        Branching::Combinations,
        false,
        true,
    )
    .0
}

pub(crate) fn check_integer_saved_phases(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
) -> JoinRun {
    run(
        problem,
        control,
        true,
        branch_budget,
        pivot_budget,
        false,
        None,
        Branching::Combinations,
        true,
        false,
    )
    .0
}

pub(crate) fn check_integer_for_core(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
) -> (JoinRun, Option<Vec<usize>>) {
    run(
        problem,
        control,
        true,
        branch_budget,
        pivot_budget,
        true,
        None,
        Branching::Combinations,
        false,
        false,
    )
}

pub(crate) fn check_integer_full(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
    binding: Rc<()>,
) -> JoinRun {
    check_integer_full_with_branching(
        problem,
        control,
        branch_budget,
        pivot_budget,
        binding,
        Branching::Combinations,
    )
}

pub(crate) fn check_integer_full_with_branching(
    problem: &Problem,
    control: Rc<CheckControl>,
    branch_budget: usize,
    pivot_budget: usize,
    binding: Rc<()>,
    branching: Branching,
) -> JoinRun {
    run(
        problem,
        control,
        true,
        branch_budget,
        pivot_budget,
        false,
        Some(binding),
        branching,
        false,
        false,
    )
    .0
}

fn budget(answer: &Answer) -> Option<JoinBudget> {
    let Answer::Incomplete(IncompleteReason::Search(SolveUnknown::Incomplete(reason))) = answer
    else {
        return None;
    };
    match reason.kind {
        IncompleteKind::LiaBranchBudget { branch_budget } => {
            Some(JoinBudget::Branches(branch_budget))
        }
        IncompleteKind::LraPivotBudget { pivot_budget } => Some(JoinBudget::Pivots(pivot_budget)),
        _ => None,
    }
}

/// Converts a checked answer, preserving Full receipts and evaluating integral model values.
pub(super) fn join_answer(
    answer: Answer,
    variables: u32,
    control: &CheckControl,
    integer: bool,
) -> JoinAnswer {
    match answer {
        Answer::CheckedSat(candidate) => match model(&candidate, variables, control, integer) {
            Ok(values) => JoinAnswer::CheckedSat { values },
            Err(error) => failure(error),
        },
        Answer::CheckedUnsat {
            level: UnsatEvidenceLevel::Lemma,
        } => JoinAnswer::CheckedUnsat,
        Answer::CheckedUnsat { level } => JoinAnswer::Incomplete {
            detail: format!("unchecked level {level:?}"),
        },
        Answer::FullUnsat { receipt } => JoinAnswer::FullUnsat { receipt },
        Answer::Stopped(reason) => JoinAnswer::Stopped(reason),
        Answer::Incomplete(reason) => JoinAnswer::Incomplete {
            detail: format!("{reason:?}"),
        },
        Answer::Rejected(reason) => JoinAnswer::Defect(format!("rejected model {reason:?}")),
        Answer::Refused(reason) => JoinAnswer::Defect(format!("refused evidence {reason:?}")),
    }
}

#[allow(clippy::too_many_arguments)]
fn run(
    problem: &Problem,
    control: Rc<CheckControl>,
    integer: bool,
    branch_budget: usize,
    pivot_budget: usize,
    observe_support: bool,
    binding: Option<Rc<()>>,
    branching: Branching,
    saved_phases: bool,
    lazy_disequalities: bool,
) -> (JoinRun, Option<Vec<usize>>) {
    let mut input = match input(problem, &control, integer, branch_budget) {
        Ok(input) => input,
        Err(error) => {
            return (
                JoinRun {
                    answer: failure(error),
                    raw: SolveResult::Unknown,
                    costs: [0; 4],
                    budget: None,
                },
                None,
            )
        }
    };
    let fresh = Rc::get_mut(&mut input).expect("fresh arithmetic input is unshared");
    fresh.integer_branching = branching;
    fresh.lazy_disequalities = lazy_disequalities;
    run_prepared(
        problem,
        control,
        integer,
        pivot_budget,
        observe_support,
        binding,
        input,
        saved_phases,
    )
}

pub(super) fn check_prepared(
    problem: &Problem,
    control: Rc<CheckControl>,
    input: Rc<super::Input>,
    pivots: usize,
) -> JoinRun {
    run_prepared(problem, control, true, pivots, false, None, input, false).0
}

#[allow(clippy::too_many_arguments)]
fn run_prepared(
    problem: &Problem,
    control: Rc<CheckControl>,
    integer: bool,
    pivot_budget: usize,
    observe_support: bool,
    binding: Option<Rc<()>>,
    input: Rc<super::Input>,
    saved_phases: bool,
) -> (JoinRun, Option<Vec<usize>>) {
    let run = if let Some(binding) = binding.as_ref() {
        pipeline::check_terms_full(
            problem,
            input,
            control.clone(),
            pivot_budget,
            binding.clone(),
        )
    } else if saved_phases {
        pipeline::check_terms_saved_phases(problem, input, control.clone(), pivot_budget)
    } else if observe_support {
        pipeline::check_terms_with_support(problem, input, control.clone(), pivot_budget, true)
    } else {
        pipeline::check_terms(problem, input, control.clone(), pivot_budget)
    };
    match run {
        Ok(run) => {
            let budget = budget(&run.answer);
            let answer = join_answer(run.answer, problem.variables, &control, integer);
            let answer = match answer {
                JoinAnswer::FullUnsat { receipt } => {
                    if binding
                        .as_ref()
                        .is_some_and(|binding| receipt.verifies(binding, &control))
                    {
                        JoinAnswer::FullUnsat { receipt }
                    } else {
                        JoinAnswer::Defect("invalid integer receipt binding".into())
                    }
                }
                answer => answer,
            };
            let answer = match control.poll() {
                Ok(()) => answer,
                Err(reason) => JoinAnswer::Stopped(reason),
            };
            let support = matches!(answer, JoinAnswer::CheckedUnsat)
                .then_some(run.support)
                .flatten();
            (
                JoinRun {
                    answer,
                    raw: run.raw,
                    costs: run.costs,
                    budget,
                },
                support,
            )
        }
        Err(error) => {
            let answer = match error {
                Failure::Original(OriginalError::Stopped(reason))
                | Failure::Arithmetic(RealArithmeticRefusal::Stopped(reason)) => {
                    JoinAnswer::Stopped(reason)
                }
                other => JoinAnswer::Defect(format!("{other:?}")),
            };
            (
                JoinRun {
                    answer,
                    raw: SolveResult::Unknown,
                    costs: [0; 4],
                    budget: None,
                },
                None,
            )
        }
    }
}

pub(crate) struct CheckedIntegerSearch<'a> {
    problem: &'a Problem,
    input: Option<Rc<super::Input>>,
    search: Option<pipeline::LemmaSearch>,
    ready: Option<pipeline::Run>,
    branches: usize,
    pivots: usize,
    done: bool,
    preparation: Option<IntegerPreparation>,
    pending_preparation: Option<ArenaPreparation>,
    started: bool,
}

impl<'a> CheckedIntegerSearch<'a> {
    #[cfg(test)]
    pub(super) fn has_prepared_input(&self) -> bool {
        self.input.is_some()
    }

    pub(crate) fn new(problem: &'a Problem, branches: usize, pivots: usize) -> Self {
        Self {
            problem,
            input: None,
            search: None,
            ready: None,
            branches,
            pivots,
            done: false,
            preparation: None,
            pending_preparation: None,
            started: false,
        }
    }

    pub(crate) fn with_preparation(
        problem: &'a Problem,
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
                    JoinAnswer::Stopped(crate::check_control::StopReason::ResourceExhausted(
                        crate::check_control::ResourceKind::Steps
                    ))
                ));
        if !local_stop {
            self.done = true;
            if let Some(preparation) = self.preparation.as_mut() {
                self.search = None;
                self.ready = None;
                if matches!(run.answer, JoinAnswer::Stopped(_) | JoinAnswer::Defect(_)) {
                    *preparation = IntegerPreparation::new();
                } else if let Some((pending, input)) =
                    self.pending_preparation.take().zip(self.input.take())
                {
                    preparation.retain(pending, input);
                }
                self.pending_preparation = None;
                self.input = None;
            }
        }
        run
    }

    fn run(&mut self, control: &Rc<CheckControl>) -> Result<JoinRun, BuildFailure> {
        if self.done {
            return Err(defect("completed checked integer search"));
        }
        control.poll()?;
        if self.input.is_none() {
            self.input = Some(if let Some(preparation) = self.preparation.as_mut() {
                let (pending, input) = preparation.prepare(self.problem, control, self.branches)?;
                self.pending_preparation = Some(pending);
                input
            } else {
                input(self.problem, control, true, self.branches)?
            });
        }
        if self.search.is_none() {
            self.search = Some(
                pipeline::LemmaSearch::new(
                    self.problem,
                    self.input.as_ref().unwrap().clone(),
                    control.clone(),
                    self.pivots,
                )
                .map_err(retained_failure)?,
            );
        }
        if self.ready.is_none() {
            let run = self
                .search
                .as_mut()
                .unwrap()
                .advance(self.problem, control.clone())
                .map_err(retained_failure)?;
            if control.work_stopped() && matches!(run.answer, Answer::Stopped(_)) {
                return Err(crate::check_control::StopReason::ResourceExhausted(
                    crate::check_control::ResourceKind::Steps,
                )
                .into());
            }
            self.ready = Some(run);
        }
        let run = self.ready.as_ref().unwrap();
        let values = match &run.answer {
            Answer::CheckedSat(candidate) => {
                Some(model(candidate, self.problem.variables, control, true)?)
            }
            _ => None,
        };
        control.poll()?;
        let run = self.ready.take().unwrap();
        let budget = budget(&run.answer);
        let answer = if let Some(values) = values {
            JoinAnswer::CheckedSat { values }
        } else {
            join_answer(run.answer, self.problem.variables, control, true)
        };
        Ok(JoinRun {
            answer,
            raw: run.raw,
            costs: run.costs,
            budget,
        })
    }
}

fn retained_failure(error: Failure) -> BuildFailure {
    match error {
        Failure::Original(OriginalError::Stopped(reason))
        | Failure::Arithmetic(RealArithmeticRefusal::Stopped(reason)) => reason.into(),
        other => defect(other),
    }
}

#[cfg(test)]
mod retained_tests {
    use super::*;
    use crate::check_control::{ResourceKind, StopReason};
    use crate::engine::lra::atoms::loop_tests::InputAtom;
    use crate::engine::lra::atoms::{Expression, Relation};
    use crate::query::{CancellationToken, CheckLimits};

    fn parent() -> Rc<CheckControl> {
        Rc::new(CheckControl::new(&CheckLimits::default()))
    }

    fn fractional() -> Problem {
        crate::engine::lra::atoms::loop_tests::parse_problem(
            "fractional\tconjunctions\t4\tE:2,0,0,0:0:0,1,0,0:1;E:0,0,2,0:0:0,0,0,1:1\ta,0;a,1\t0,1\tsat")
    }

    fn integral(values: &[ExactRational]) {
        let q = |text| ExactRational::parse(text).unwrap();
        for index in [0, 2] {
            assert_eq!(values[index].denominator(), ExactInteger::from(1));
            assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
        }
    }

    fn sweep(problem: &Problem, branches: usize) -> usize {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let parent = parent();
        for work in 0..20_000 {
            let mut search = CheckedIntegerSearch::new(problem, branches, 100_000);
            let child = Rc::new(parent.within_work(work));
            let first = search.advance(child.clone());
            if !child.work_stopped() {
                let JoinAnswer::CheckedSat { values } = first.answer else {
                    panic!("work {work}: {first:?}")
                };
                integral(&values);
                let counts = search.search.as_ref().unwrap().reservation_counts();
                assert!(counts.0 > 0 && counts.0 <= branches, "{counts:?}");
                if problem.atoms.len() == 3 {
                    assert!(counts.1 > 0, "the fixture did not exercise trichotomy");
                }
                return work;
            }
            assert!(
                matches!(
                    first.answer,
                    JoinAnswer::Stopped(StopReason::ResourceExhausted(ResourceKind::Steps))
                ),
                "work {work}: {first:?}"
            );
            let recovered = search.advance(parent.clone());
            let JoinAnswer::CheckedSat { values } = recovered.answer else {
                panic!("work {work}: {recovered:?}")
            };
            integral(&values);
            assert!(
                search.search.as_ref().unwrap().reservation_counts().0 <= branches,
                "work {work}"
            );
            assert!(parent.poll().is_ok());
        }
        panic!("the fixed check exceeded the polling sweep bound");
    }

    #[test]
    fn checked_unsat_continuation_preserves_refutations_at_every_poll() {
        let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
            "branch_refutation\tconjunctions\t2\tL:2,-1:0:0,0:0;G:2,-1:0:0,0:0;L:0,1:0:0,0:1;G:0,1:0:0,0:1\ta,0;a,1;a,2;a,3\t0,1,2,3\tunsat",
        );
        let parent = parent();
        let mut split_interrupted = false;
        for work in 0..20_000 {
            let mut search = CheckedIntegerSearch::new(&problem, 2, 100_000);
            let child = Rc::new(parent.within_work(work));
            let first = search.advance(child.clone());
            let result = if child.work_stopped() {
                assert!(
                    matches!(
                        first.answer,
                        JoinAnswer::Stopped(StopReason::ResourceExhausted(ResourceKind::Steps))
                    ),
                    "work {work}: {first:?}"
                );
                split_interrupted |= search
                    .search
                    .as_ref()
                    .is_some_and(|search| search.reservation_counts().0 > 0);
                search.advance(parent.clone())
            } else {
                first
            };
            assert!(
                matches!(result.answer, JoinAnswer::CheckedUnsat),
                "work {work}: {result:?}"
            );
            assert_eq!(result.raw, SolveResult::Unsat, "work {work}");
            assert!(
                result.costs[3] > 0 && result.costs[2] >= 2,
                "work {work}: {result:?}"
            );
            assert!(search.search.as_ref().unwrap().reservation_counts().0 <= 2);
            assert!(parent.poll().is_ok());
            if !child.work_stopped() {
                assert!(
                    split_interrupted,
                    "no interrupted split in {work} polling points"
                );
                return;
            }
        }
        panic!("the fixed refutation exceeded the polling sweep bound");
    }

    #[test]
    fn checked_continuation_replays_binary_cuts_at_every_poll_with_the_same_branch_allowance() {
        assert!(sweep(&fractional(), 2) > 100);
    }

    #[test]
    fn checked_continuation_replays_all_three_disequality_literals_at_every_poll() {
        let mut problem = fractional();
        let q = |text| ExactRational::parse(text).unwrap();
        problem.atoms.push(InputAtom {
            left: Expression {
                terms: vec![(0, q("1"))],
                constant: q("0"),
            },
            relation: Relation::Distinct,
            right: Expression {
                terms: Vec::new(),
                constant: q("0"),
            },
        });
        problem
            .nodes
            .push(crate::engine::theory::lra::problem::Node::Atom(2));
        problem.assertions.push(2);
        assert!(sweep(&problem, 2) > 100);
    }

    #[test]
    fn checked_continuation_preserves_a_genuine_branch_limit_and_rejects_reuse() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let problem = fractional();
        let mut search = CheckedIntegerSearch::new(&problem, 1, 100_000);
        let result = search.advance(parent());
        assert_eq!(result.budget, Some(JoinBudget::Branches(1)));
        assert!(matches!(result.answer, JoinAnswer::Incomplete { .. }));
        assert!(matches!(
            search.advance(parent()).answer,
            JoinAnswer::Defect(_)
        ));
    }

    #[test]
    fn checked_continuation_does_not_resume_a_global_cancellation() {
        let problem = fractional();
        let token = CancellationToken::new();
        let control = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(token.clone()),
            timeout: None,
        }));
        token.cancel();
        let mut search = CheckedIntegerSearch::new(&problem, 2, 100_000);
        assert!(matches!(
            search.advance(control).answer,
            JoinAnswer::Stopped(StopReason::Cancelled)
        ));
        assert!(matches!(
            search.advance(parent()).answer,
            JoinAnswer::Defect(_)
        ));
    }

    #[test]
    fn checked_search_preserves_reservations_across_repeated_doubling_work_slices() {
        let problem = fractional();
        let parent = parent();
        let mut search = CheckedIntegerSearch::new(&problem, 2, 100_000);
        for shift in 0..20 {
            let child = Rc::new(parent.within_work(1 << shift));
            let result = search.advance(child.clone());
            if child.work_stopped() {
                continue;
            }
            let JoinAnswer::CheckedSat { values } = result.answer else {
                panic!("{result:?}")
            };
            integral(&values);
            assert!(search.search.as_ref().unwrap().reservation_counts().0 <= 2);
            return;
        }
        panic!("the fixed search did not finish in doubling work slices");
    }
}
