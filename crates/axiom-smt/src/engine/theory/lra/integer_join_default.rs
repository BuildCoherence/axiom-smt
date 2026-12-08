use super::super::super::plugin::IncompleteKind;
use super::*;
use crate::engine::sat::{SolveUnknown, Solver};
use crate::engine::theory::lra::problem::encode_boolean_problem_checked;

pub(crate) fn check_integer_default(
    problem: &Problem,
    control: Rc<CheckControl>,
    branches: usize,
    pivots: usize,
) -> JoinRun {
    match run_default_with_model_probe(problem, &control, branches, pivots, false) {
        Ok(result) => result,
        Err(error) => failed_run(error, [0; 4]),
    }
}

/// `check_integer_default` searching for a model: disequalities split only once the model takes their excluded
/// value, so a refutation can come later.
pub(crate) fn check_integer_default_lazily(
    problem: &Problem,
    control: Rc<CheckControl>,
    branches: usize,
    pivots: usize,
) -> JoinRun {
    match run_default_with_model_probe(problem, &control, branches, pivots, true) {
        Ok(result) => result,
        Err(error) => failed_run(error, [0; 4]),
    }
}

fn failed_run(error: BuildFailure, costs: [usize; 4]) -> JoinRun {
    JoinRun {
        answer: failure(error),
        raw: SolveResult::Unknown,
        costs,
        budget: None,
    }
}

#[cfg(not(feature = "certify"))]
const INITIAL_SEARCH_WORK: usize = 2_000;

#[derive(Clone, Copy)]
enum Backend {
    Native,
    #[cfg(not(feature = "certify"))]
    Difference,
}

struct Slice {
    polls: Option<usize>,
    pivots: Option<usize>,
    capped: bool,
    unavailable: bool,
    #[cfg(not(feature = "certify"))]
    native_only: bool,
}

impl Slice {
    fn new(work: Option<usize>) -> Self {
        Self {
            polls: work,
            pivots: work,
            capped: false,
            unavailable: false,
            #[cfg(not(feature = "certify"))]
            native_only: false,
        }
    }

    fn poll(&mut self, control: &CheckControl) -> bool {
        if control.poll().is_err() {
            return true;
        }
        if let Some(polls) = &mut self.polls {
            if *polls == 0 {
                self.capped = true;
                return true;
            }
            *polls -= 1;
        }
        false
    }
}

fn add_costs(total: &mut [usize; 4], costs: [usize; 4]) {
    for (total, cost) in total.iter_mut().zip(costs) {
        *total = total.saturating_add(cost);
    }
}

fn run_default_with_model_probe(
    problem: &Problem,
    control: &Rc<CheckControl>,
    branches: usize,
    pivots: usize,
    lazy_disequalities: bool,
) -> Result<JoinRun, BuildFailure> {
    let mut prepared = input(problem, control, true, branches)?;
    Rc::get_mut(&mut prepared)
        .expect("fresh arithmetic input is unshared")
        .lazy_disequalities = lazy_disequalities;
    run_prepared_with_model_probe(problem, control, &mut prepared, pivots)
}

pub(super) fn run_prepared_with_model_probe(
    problem: &Problem,
    control: &Rc<CheckControl>,
    prepared: &mut Rc<Input>,
    pivots: usize,
) -> Result<JoinRun, BuildFailure> {
    #[cfg(feature = "certify")]
    {
        run_probe(
            problem,
            control,
            prepared,
            pivots,
            Backend::Native,
            &mut Slice::new(None),
        )
    }
    #[cfg(not(feature = "certify"))]
    {
        if control.difference_search_enabled() {
            run_slices(problem, control, prepared, pivots, INITIAL_SEARCH_WORK)
        } else {
            run_probe(
                problem,
                control,
                prepared,
                pivots,
                Backend::Native,
                &mut Slice::new(None),
            )
        }
    }
}

#[cfg(not(feature = "certify"))]
fn run_slices(
    problem: &Problem,
    control: &Rc<CheckControl>,
    prepared: &mut Rc<super::super::Input>,
    pivots: usize,
    initial_work: usize,
) -> Result<JoinRun, BuildFailure> {
    schedule(control, initial_work, |backend, slice| {
        run_probe(problem, control, prepared, pivots, backend, slice)
    })
}

#[cfg(not(feature = "certify"))]
fn schedule(
    control: &CheckControl,
    initial_work: usize,
    mut attempt: impl FnMut(Backend, &mut Slice) -> Result<JoinRun, BuildFailure>,
) -> Result<JoinRun, BuildFailure> {
    let mut terminal: [Option<JoinRun>; 2] = [None, None];
    let mut costs = [0; 4];
    let mut work = initial_work.max(1);
    let outcome = (|| loop {
        for (index, backend) in [Backend::Native, Backend::Difference]
            .into_iter()
            .enumerate()
        {
            if terminal[index].is_some() {
                continue;
            }
            control.poll()?;
            let mut slice = Slice::new((work < usize::MAX).then_some(work));
            let mut result = attempt(backend, &mut slice)?;
            add_costs(&mut costs, result.costs);
            if matches!(backend, Backend::Difference) && result.raw != SolveResult::Unknown {
                control.difference_succeeded();
            }
            if slice.native_only {
                result.costs = costs;
                return Ok(result);
            }
            if slice.unavailable {
                result = if let Some(native) = terminal[0].take() {
                    native
                } else {
                    let native = attempt(Backend::Native, &mut Slice::new(None))?;
                    add_costs(&mut costs, native.costs);
                    native
                };
                result.costs = costs;
                return Ok(result);
            }
            if result.raw != SolveResult::Unknown
                || matches!(
                    result.answer,
                    JoinAnswer::Stopped(_) | JoinAnswer::Defect(_)
                )
            {
                result.costs = costs;
                return Ok(result);
            }
            if !slice.capped {
                terminal[index] = Some(result);
                if terminal.iter().all(Option::is_some) {
                    let mut result = terminal[0].take().expect("native terminal result");
                    result.costs = costs;
                    return Ok(result);
                }
            }
            work = work.saturating_mul(2);
        }
    })();
    Ok(outcome.unwrap_or_else(|error| failed_run(error, costs)))
}

fn run_probe(
    problem: &Problem,
    control: &Rc<CheckControl>,
    prepared: &mut Rc<super::super::Input>,
    pivots: usize,
    backend: Backend,
    slice: &mut Slice,
) -> Result<JoinRun, BuildFailure> {
    let first = run_default(
        problem,
        control,
        prepared.clone(),
        pivots,
        false,
        backend,
        slice,
    )?;
    let first_costs = first.costs;
    let outcome = (|| {
        if !slice.capped
            && !slice.unavailable
            && matches!(first.budget, Some(JoinBudget::Branches(1..)))
        {
            control.poll()?;
            let branches = prepared.branch_budget;
            Rc::get_mut(prepared)
                .ok_or_else(|| defect("native integer model probe retained input"))?
                .branch_budget = branches.div_ceil(2);
            let second = run_default(
                problem,
                control,
                prepared.clone(),
                pivots,
                true,
                backend,
                slice,
            );
            Rc::get_mut(prepared)
                .ok_or_else(|| defect("native integer model probe retained input"))?
                .branch_budget = branches;
            let second = second?;
            let mut costs = first.costs;
            add_costs(&mut costs, second.costs);
            let mut selected = if matches!(
                second.answer,
                JoinAnswer::DefaultSat { .. } | JoinAnswer::Stopped(_) | JoinAnswer::Defect(_)
            ) {
                second
            } else {
                first
            };
            selected.costs = costs;
            Ok(selected)
        } else {
            Ok(first)
        }
    })();
    Ok(outcome.unwrap_or_else(|error| failed_run(error, first_costs)))
}

fn run_default(
    problem: &Problem,
    control: &Rc<CheckControl>,
    input: Rc<super::super::Input>,
    pivots: usize,
    first_eligible: bool,
    backend: Backend,
    slice: &mut Slice,
) -> Result<JoinRun, BuildFailure> {
    if input.variables.is_empty() {
        if let Some(run) = constant_run(problem, control)? {
            return Ok(run);
        }
        return Ok(JoinRun {
            answer: JoinAnswer::Incomplete {
                detail: "EmptyInputUnsupported".into(),
            },
            raw: SolveResult::Unknown,
            costs: [0; 4],
            budget: None,
        });
    }
    control.poll()?;
    let mut hub = match backend {
        Backend::Native => {
            let hub =
                super::super::runtime::controlled_hub(input.clone(), control.clone(), pivots)?;
            #[cfg(not(feature = "certify"))]
            if slice.polls.is_some()
                && !hub
                    .arithmetic(super::super::ARITHMETIC)
                    .difference_eligible(control)?
            {
                slice.polls = None;
                slice.pivots = None;
                slice.native_only = true;
            }
            hub
        }
        #[cfg(not(feature = "certify"))]
        Backend::Difference => {
            let hub = super::super::runtime::controlled_default_integer_hub(
                input.clone(),
                control.clone(),
                pivots,
            )?;
            if !hub
                .arithmetic(super::super::ARITHMETIC)
                .solver
                .uses_difference()
            {
                slice.unavailable = true;
                return Ok(JoinRun {
                    answer: JoinAnswer::Incomplete {
                        detail: "DifferenceUnavailable".into(),
                    },
                    raw: SolveResult::Unknown,
                    costs: [0; 4],
                    budget: None,
                });
            }
            hub
        }
    };
    super::super::runtime::Search::LeastFill(slice.pivots)
        .configure(hub.arithmetic_mut(super::super::ARITHMETIC));
    if first_eligible {
        super::super::runtime::Search::FirstEligible
            .configure(hub.arithmetic_mut(super::super::ARITHMETIC));
    }
    let mut solver = prepare_default_hub(problem, control, input, hub)?;
    run_prepared_default(problem, control, &mut solver, slice)
}

type DefaultHub = super::super::super::hub::TheoryHub<super::super::super::hub::Combined>;
type DefaultSolver = Solver<DefaultHub, crate::engine::sat::certificate::UnplacedSink>;

fn prepare_default_solver(
    problem: &Problem,
    control: &Rc<CheckControl>,
    input: Rc<super::super::Input>,
    pivots: usize,
    first_eligible: bool,
) -> Result<DefaultSolver, BuildFailure> {
    control.poll()?;
    let mut hub = super::super::runtime::controlled_hub(input.clone(), control.clone(), pivots)?;
    if first_eligible {
        super::super::runtime::Search::FirstEligible
            .configure(hub.arithmetic_mut(super::super::ARITHMETIC));
    }
    prepare_default_hub(problem, control, input, hub)
}

fn prepare_default_hub(
    problem: &Problem,
    control: &Rc<CheckControl>,
    input: Rc<super::super::Input>,
    hub: DefaultHub,
) -> Result<DefaultSolver, BuildFailure> {
    control.poll()?;
    let count = hub
        .arithmetic(super::super::ARITHMETIC)
        .solver
        .table()
        .atom_count();
    let mut atoms = Vec::new();
    for &(atom, _) in &input.atoms {
        control.poll()?;
        let plugin = hub.arithmetic(super::super::ARITHMETIC);
        atoms.push(plugin.physical(plugin.prepared[&atom]));
    }
    let mut solver =
        Solver::new_with_certificate(hub, crate::engine::sat::certificate::UnplacedSink);
    for index in 0..count {
        control.poll()?;
        let variable = solver.new_var();
        if variable.0 != u32::try_from(index).map_err(defect)? {
            return Err(defect("native SAT variable order"));
        }
        solver.set_theory_var(variable);
    }
    encode_boolean_problem_checked(problem, &atoms, &mut solver, |_, _| control.poll())?;
    control.poll()?;
    Ok(solver)
}

fn run_prepared_default(
    problem: &Problem,
    control: &Rc<CheckControl>,
    solver: &mut DefaultSolver,
    slice: &mut Slice,
) -> Result<JoinRun, BuildFailure> {
    let raw = solver.solve(&[], &mut || slice.poll(control));
    let plugin = solver.theory().arithmetic(super::super::ARITHMETIC);
    let costs = [
        plugin.cost.checks,
        plugin.cost.pivots,
        plugin.cost.conflicts,
        plugin.cost.splits,
    ];
    if super::super::runtime::exhausted_attempt(
        solver.unknown_reason().as_ref(),
        costs[1],
        slice.pivots,
    ) {
        slice.capped = true;
    }
    if let Some(remaining) = &mut slice.pivots {
        *remaining = remaining.saturating_sub(costs[1]);
    }
    Ok(read_default_result(problem, control, solver, raw)
        .unwrap_or_else(|error| failed_run(error, costs)))
}

fn read_default_result(
    problem: &Problem,
    control: &Rc<CheckControl>,
    solver: &DefaultSolver,
    raw: SolveResult,
) -> Result<JoinRun, BuildFailure> {
    control.poll()?;
    let plugin = solver.theory().arithmetic(super::super::ARITHMETIC);
    let costs = [
        plugin.cost.checks,
        plugin.cost.pivots,
        plugin.cost.conflicts,
        plugin.cost.splits,
    ];
    let mut budget = None;
    let answer = match raw {
        SolveResult::Sat => {
            let candidate = plugin.point().map_err(defect)?;
            if candidate.values.len() != usize::try_from(problem.variables).map_err(defect)? {
                return Err(defect("integer model declaration count"));
            }
            let mut values = Vec::new();
            for value in candidate.values {
                control.poll()?;
                if value.denominator() != ExactInteger::from(1) {
                    return Err(defect("fractional integer model value"));
                }
                values.push(value);
            }
            JoinAnswer::DefaultSat { values }
        }
        SolveResult::Unsat => JoinAnswer::DefaultUnsat,
        SolveResult::Unknown => match solver.unknown_reason() {
            Some(SolveUnknown::Incomplete(reason)) => match reason.kind {
                IncompleteKind::LraStopped(reason) => JoinAnswer::Stopped(reason),
                kind => {
                    budget = match kind {
                        IncompleteKind::LiaBranchBudget { branch_budget } => {
                            Some(JoinBudget::Branches(branch_budget))
                        }
                        IncompleteKind::LraPivotBudget { pivot_budget } => {
                            Some(JoinBudget::Pivots(pivot_budget))
                        }
                        _ => None,
                    };
                    JoinAnswer::Incomplete {
                        detail: format!("{kind:?}"),
                    }
                }
            },
            other => JoinAnswer::Incomplete {
                detail: format!("{other:?}"),
            },
        },
    };
    control.poll()?;
    Ok(JoinRun {
        answer,
        raw,
        costs,
        budget,
    })
}

/// A problem without variables decided by exact evaluation: every atom compares two constants, so
/// the asserted nodes are true or false at the empty assignment. True is the empty model, which the
/// caller still evaluates on the originals; false is a refutation. `None` when an atom names a
/// variable.
fn constant_run(
    problem: &Problem,
    control: &CheckControl,
) -> Result<Option<JoinRun>, BuildFailure> {
    let mut truth: Vec<bool> = Vec::with_capacity(problem.nodes.len());
    for node in &problem.nodes {
        control.poll()?;
        let value = match *node {
            Node::Atom(atom) => {
                let atom = &problem.atoms[atom];
                if !atom.left.terms.is_empty() || !atom.right.terms.is_empty() {
                    return Ok(None);
                }
                let (left, right) = (&atom.left.constant, &atom.right.constant);
                match atom.relation {
                    Relation::LessEqual => left <= right,
                    Relation::Less => left < right,
                    Relation::GreaterEqual => left >= right,
                    Relation::Greater => left > right,
                    Relation::Equal => left == right,
                    Relation::Distinct => left != right,
                }
            }
            Node::Not(a) => !truth[a],
            Node::And(a, b) => truth[a] && truth[b],
            Node::Or(a, b) => truth[a] || truth[b],
            Node::Implies(a, b) => !truth[a] || truth[b],
            Node::Xor(a, b) => truth[a] != truth[b],
        };
        truth.push(value);
    }
    let holds = problem.assertions.iter().all(|&node| truth[node]);
    Ok(Some(JoinRun {
        answer: if holds {
            JoinAnswer::DefaultSat { values: Vec::new() }
        } else {
            JoinAnswer::DefaultUnsat
        },
        raw: if holds {
            SolveResult::Sat
        } else {
            SolveResult::Unsat
        },
        costs: [0; 4],
        budget: None,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::atoms::loop_tests::InputAtom;
    use crate::query::CheckLimits;

    #[test]
    fn slices_count_solver_polls_and_preserve_caller_stops() {
        let control = CheckControl::new(&CheckLimits::default());
        let mut slice = Slice::new(Some(2));
        assert!(!slice.poll(&control));
        assert!(!slice.poll(&control));
        assert!(slice.poll(&control));
        assert!(slice.capped);
        let control = CheckControl::new(&CheckLimits::default()).within_work(0);
        let mut slice = Slice::new(Some(0));
        assert!(slice.poll(&control));
        assert!(!slice.capped);
        let control = CheckControl::new(&CheckLimits::default());
        let mut slice = Slice::new(None);
        for _ in 0..10 {
            assert!(!slice.poll(&control));
        }
        assert!(!slice.capped);
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn unavailable_difference_leaves_native_search_unsliced() {
        let problem = source();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut prepared =
            input(&problem, &control, true, 2).unwrap_or_else(|_| panic!("integer setup"));
        let mut slice = Slice::new(Some(1));
        let first = run_probe(
            &problem,
            &control,
            &mut prepared,
            100_000,
            Backend::Native,
            &mut slice,
        )
        .unwrap_or_else(|_| panic!("integer setup"));
        assert_eq!(first.raw, SolveResult::Sat);
        assert!(!slice.capped);
        assert!(slice.native_only);
        assert_eq!((slice.polls, slice.pivots), (None, None));
        let result = run_slices(&problem, &control, &mut prepared, 100_000, 1)
            .unwrap_or_else(|_| panic!("integer setup"));
        let JoinAnswer::DefaultSat { values } = result.answer else {
            panic!("{result:?}")
        };
        let q = |text| ExactRational::parse(text).unwrap_or_else(|_| panic!("integer setup"));
        for index in [0, 2] {
            assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
        }
        assert_eq!(result.costs, first.costs);
        assert_eq!(prepared.branch_budget, 2);
        assert_eq!(Rc::strong_count(&prepared), 1);
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn sliced_searches_keep_terminal_limits_and_restore_model_probe_input() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let problem = source();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut prepared =
            input(&problem, &control, true, 1).unwrap_or_else(|_| panic!("integer setup"));
        let result = run_slices(
            &problem,
            &control,
            &mut prepared,
            100_000,
            INITIAL_SEARCH_WORK,
        )
        .unwrap_or_else(|_| panic!("integer setup"));
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Branches(1)));
        assert_eq!(result.costs[3], 2);
        assert_eq!(prepared.branch_budget, 1);
    }

    #[cfg(not(feature = "certify"))]
    fn difference_cycle(bound: &str, expected: SolveResult) -> Problem {
        let q = |text| ExactRational::parse(text).unwrap();
        Problem {
            identity: "cycle".into(),
            group: "native".into(),
            variables: 3,
            atoms: [(0, 1, "0"), (1, 2, "0"), (2, 0, bound)]
                .into_iter()
                .map(|(a, b, bound)| InputAtom {
                    left: Expression {
                        terms: vec![(a, q("1")), (b, q("-1"))],
                        constant: q("0"),
                    },
                    relation: Relation::LessEqual,
                    right: Expression {
                        terms: Vec::new(),
                        constant: q(bound),
                    },
                })
                .collect(),
            nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
            assertions: vec![0, 1, 2],
            expected,
        }
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn sliced_difference_search_decides_after_a_capped_native_search() {
        for (bound, expected) in [("-1", SolveResult::Unsat), ("0", SolveResult::Sat)] {
            let problem = difference_cycle(bound, expected);
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut prepared =
                input(&problem, &control, true, 8).unwrap_or_else(|_| panic!("integer setup"));
            let mut first = Slice::new(Some(0));
            let native = run_probe(
                &problem,
                &control,
                &mut prepared,
                1,
                Backend::Native,
                &mut first,
            )
            .unwrap_or_else(|_| panic!("integer setup"));
            assert_eq!(native.raw, SolveResult::Unknown);
            let result = run_slices(&problem, &control, &mut prepared, 1, 1)
                .unwrap_or_else(|_| panic!("integer setup"));
            assert_eq!(result.raw, expected, "{result:?}");
            if let JoinAnswer::DefaultSat { values } = result.answer {
                let point = crate::engine::lra::atoms::solver::Model { values };
                for atom in &problem.atoms {
                    assert!(
                        point.evaluate(&atom.left).unwrap() <= point.evaluate(&atom.right).unwrap()
                    );
                }
            } else {
                assert!(matches!(result.answer, JoinAnswer::DefaultUnsat));
            }
            assert_eq!(prepared.branch_budget, 8);
        }
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn session_backoff_uses_native_search_and_keeps_the_first_difference_answer() {
        let problem = difference_cycle("-1", SolveResult::Unsat);
        let mut session = crate::check_control::DifferenceSession::default();
        for _ in 0..5 {
            let control = session.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
            session.finish(&control);
        }
        let control = session.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
        assert!(!control.difference_search_enabled());
        let native = run_default_with_model_probe(&problem, &control, 8, 1, false)
            .unwrap_or_else(|_| panic!("integer setup"));
        assert_eq!(native.raw, SolveResult::Unknown);
        let fresh = crate::check_control::DifferenceSession::default();
        let control = fresh.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
        let first = run_default_with_model_probe(&problem, &control, 8, 1, false)
            .unwrap_or_else(|_| panic!("integer setup"));
        assert_eq!(first.raw, SolveResult::Unsat);
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn only_decisive_difference_attempts_count_as_useful() {
        for raw in [SolveResult::Sat, SolveResult::Unsat, SolveResult::Unknown] {
            let mut session = crate::check_control::DifferenceSession::default();
            let control = session.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
            let result = schedule(&control, 1, |backend, _| {
                let raw = if matches!(backend, Backend::Difference) {
                    raw
                } else {
                    SolveResult::Unknown
                };
                Ok(JoinRun {
                    answer: match raw {
                        SolveResult::Sat => JoinAnswer::DefaultSat { values: Vec::new() },
                        SolveResult::Unsat => JoinAnswer::DefaultUnsat,
                        SolveResult::Unknown => JoinAnswer::Incomplete {
                            detail: "search limit".into(),
                        },
                    },
                    raw,
                    costs: [0; 4],
                    budget: None,
                })
            })
            .unwrap_or_else(|_| panic!("search schedule"));
            assert_eq!(result.raw, raw);
            session.finish(&control);
            for _ in 0..4 {
                let control = session.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
                session.finish(&control);
            }
            let control = session.begin(Rc::new(CheckControl::new(&CheckLimits::default())));
            assert_eq!(
                control.difference_search_enabled(),
                raw != SolveResult::Unknown
            );
        }
    }

    #[test]
    fn model_probe_shares_the_cumulative_pivot_slice() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let problem = source();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut prepared =
            input(&problem, &control, true, 1).unwrap_or_else(|_| panic!("integer setup"));
        let primary = run_default(
            &problem,
            &control,
            prepared.clone(),
            100_000,
            false,
            Backend::Native,
            &mut Slice::new(None),
        )
        .unwrap_or_else(|_| panic!("integer setup"));
        let complete = run_probe(
            &problem,
            &control,
            &mut prepared,
            100_000,
            Backend::Native,
            &mut Slice::new(None),
        )
        .unwrap_or_else(|_| panic!("integer setup"));
        let allowance = primary.costs[1] + 1;
        assert!(complete.costs[1] > allowance);
        let mut slice = Slice::new(None);
        slice.pivots = Some(allowance);
        let limited = run_probe(
            &problem,
            &control,
            &mut prepared,
            100_000,
            Backend::Native,
            &mut slice,
        )
        .unwrap_or_else(|_| panic!("integer setup"));
        assert!(slice.capped);
        assert!(limited.costs[1] <= allowance);
        assert_eq!(limited.raw, SolveResult::Unknown);
        assert_eq!(limited.budget, Some(JoinBudget::Branches(1)));
        assert_eq!(prepared.branch_budget, 1);
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn sliced_search_returns_the_native_limit_when_both_backends_are_incomplete() {
        let control = CheckControl::new(&CheckLimits::default());
        let mut calls = Vec::new();
        let result = schedule(&control, 2, |backend, slice| {
            calls.push((matches!(backend, Backend::Native), slice.polls));
            Ok(JoinRun {
                answer: JoinAnswer::Incomplete {
                    detail: "limit".into(),
                },
                raw: SolveResult::Unknown,
                costs: [1, 2, 3, 4],
                budget: Some(JoinBudget::Pivots(if matches!(backend, Backend::Native) {
                    7
                } else {
                    9
                })),
            })
        })
        .unwrap_or_else(|_| panic!("integer search"));
        assert_eq!(calls, [(true, Some(2)), (false, Some(4))]);
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Pivots(7)));
        assert_eq!(result.costs, [2, 4, 6, 8]);
    }

    #[test]
    #[cfg(not(feature = "certify"))]
    fn sliced_search_doubles_remaining_work_and_preserves_costs_on_stop() {
        let control = CheckControl::new(&CheckLimits::default());
        let mut calls = Vec::new();
        let result = schedule(&control, 2, |backend, slice| {
            let native = matches!(backend, Backend::Native);
            calls.push((native, slice.polls));
            slice.capped = !native && slice.polls != Some(16);
            Ok(JoinRun {
                answer: if slice.capped || native {
                    JoinAnswer::Incomplete {
                        detail: "limit".into(),
                    }
                } else {
                    JoinAnswer::DefaultSat { values: Vec::new() }
                },
                raw: if slice.capped || native {
                    SolveResult::Unknown
                } else {
                    SolveResult::Sat
                },
                costs: [1; 4],
                budget: None,
            })
        })
        .unwrap_or_else(|_| panic!("integer search"));
        assert_eq!(
            calls,
            [
                (true, Some(2)),
                (false, Some(4)),
                (false, Some(8)),
                (false, Some(16))
            ]
        );
        assert_eq!(result.raw, SolveResult::Sat);
        assert_eq!(result.costs, [4; 4]);
        let control = CheckControl::new(&CheckLimits::default()).within_work(1);
        let result = schedule(&control, 2, |_, slice| {
            slice.capped = true;
            Ok(JoinRun {
                answer: JoinAnswer::Incomplete {
                    detail: "slice".into(),
                },
                raw: SolveResult::Unknown,
                costs: [3; 4],
                budget: None,
            })
        })
        .unwrap_or_else(|_| panic!("integer search"));
        assert!(matches!(result.answer, JoinAnswer::Stopped(_)));
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.costs, [3; 4]);
    }

    #[test]
    fn stopped_search_keeps_completed_arithmetic_costs() {
        let mut observed = false;
        for work in [64, 128, 256, 512, 1024, 2048] {
            let control = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
            let result = check_integer_default(&source(), control, 1, 100_000);
            if matches!(result.answer, JoinAnswer::Stopped(_)) && result.costs[0] > 0 {
                observed = true;
                assert_eq!(result.raw, SolveResult::Unknown);
                assert_eq!(result.budget, None);
                break;
            }
        }
        assert!(observed);
    }

    fn source() -> Problem {
        let q = |text| ExactRational::parse(text).unwrap();
        Problem {
            identity: "source".into(),
            group: "native".into(),
            variables: 4,
            atoms: [0, 2]
                .into_iter()
                .map(|index| InputAtom {
                    left: Expression {
                        terms: vec![(index, q("2"))],
                        constant: q("0"),
                    },
                    relation: Relation::Equal,
                    right: Expression {
                        terms: vec![(index + 1, q("1"))],
                        constant: q("1"),
                    },
                })
                .collect(),
            nodes: vec![Node::Atom(0), Node::Atom(1)],
            assertions: vec![0, 1],
            expected: SolveResult::Unknown,
        }
    }

    #[test]
    fn default_native_branch_model_is_integral_and_satisfies_original_equations() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let result = check_integer_default(
            &source(),
            Rc::new(CheckControl::new(&CheckLimits::default())),
            2,
            100_000,
        );
        let JoinAnswer::DefaultSat { values } = result.answer else {
            panic!("{result:?}");
        };
        assert_eq!(result.raw, SolveResult::Sat);
        for value in &values {
            assert_eq!(value.denominator(), ExactInteger::from(1));
        }
        let q = |text| ExactRational::parse(text).unwrap();
        for index in [0, 2] {
            assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
        }
        assert!(result.costs[3] >= 2);
    }

    #[test]
    fn default_native_zero_branch_budget_preserves_typed_limit() {
        let result = check_integer_default(
            &source(),
            Rc::new(CheckControl::new(&CheckLimits::default())),
            0,
            100_000,
        );
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Branches(0)));
        assert!(
            matches!(result.answer, JoinAnswer::Incomplete { detail } if detail.contains("LiaBranchBudget"))
        );
    }

    #[test]
    fn default_native_model_probe_respects_each_attempts_branch_allowance() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let Ok(prepared) = input(&source(), &control, true, 1) else {
            panic!("native integer setup failed");
        };
        let Ok(primary) = run_default(
            &source(),
            &control,
            prepared,
            100_000,
            false,
            Backend::Native,
            &mut Slice::new(None),
        ) else {
            panic!("native integer setup failed");
        };
        let result = check_integer_default(
            &source(),
            Rc::new(CheckControl::new(&CheckLimits::default())),
            1,
            100_000,
        );
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Branches(1)));
        assert_eq!(result.costs[3], 2);
        assert!(result.costs[0] > primary.costs[0]);
    }

    #[test]
    fn default_native_unsuccessful_probe_preserves_the_original_branch_limit() {
        let _patching = crate::engine::theory::lia::patch_test::without_patching();
        let mut problem = source();
        let branches = 128usize;
        let pairs = branches + 1;
        problem.variables = u32::try_from(pairs * 2).unwrap();
        for pair in 2..pairs {
            let variable = u32::try_from(pair * 2).unwrap();
            let mut atom = problem.atoms[0].clone();
            atom.left.terms[0].0 = variable;
            atom.right.terms[0].0 = variable + 1;
            problem.atoms.push(atom);
            problem.nodes.push(Node::Atom(pair));
            problem.assertions.push(pair);
        }
        let result = check_integer_default(
            &problem,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            branches,
            100_000,
        );
        assert_eq!(result.raw, SolveResult::Unknown);
        assert_eq!(result.budget, Some(JoinBudget::Branches(branches)));
        assert_eq!(result.costs[3], branches + branches.div_ceil(2));
    }

    /// The default route's independent Farkas recheck of each conflict is a
    /// test oracle: it runs unless the test-recompute switch is set, and the
    /// answer is the same either way.
    #[test]
    fn default_conflict_recheck_follows_the_recompute_switch() {
        let q = |text| ExactRational::parse(text).unwrap();
        let atom = |terms: Vec<(u32, ExactRational)>, relation, value| InputAtom {
            left: Expression {
                terms,
                constant: q("0"),
            },
            relation,
            right: Expression {
                terms: Vec::new(),
                constant: q(value),
            },
        };
        let problem = Problem {
            identity: "row conflict".into(),
            group: "native".into(),
            variables: 2,
            atoms: vec![
                atom(vec![(0, q("1")), (1, q("1"))], Relation::GreaterEqual, "2"),
                atom(vec![(0, q("1"))], Relation::LessEqual, "0"),
                atom(vec![(1, q("1"))], Relation::LessEqual, "0"),
            ],
            nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
            assertions: vec![0, 1, 2],
            expected: SolveResult::Unsat,
        };
        for off in [false, true] {
            let _switch = crate::engine::recompute_switch::set_off_for_test(off);
            let before = crate::engine::recompute_switch::farkas_rechecks();
            let checks = crate::engine::lra::atoms::tests::cross_checks();
            let result = check_integer_default(
                &problem,
                Rc::new(CheckControl::new(&CheckLimits::default())),
                2,
                100_000,
            );
            let rechecks = crate::engine::recompute_switch::farkas_rechecks() - before;
            let checks = crate::engine::lra::atoms::tests::cross_checks() - checks;
            assert!(
                matches!(result.answer, JoinAnswer::DefaultUnsat),
                "{result:?}"
            );
            assert_eq!(
                (rechecks > 0, checks > 0),
                (!off, !off),
                "switch off {off}: {rechecks} gated rechecks, {checks} cross-checks"
            );
        }
    }

    /// The integer lane builds its forms from the one frozen problem: a check freezes no atom's cone again, and
    /// every form it holds is the one `affine_form` builds from that atom's own frozen cone.
    #[test]
    fn integer_lane_forms_come_from_the_one_frozen_problem() {
        fn q(text: &str) -> ExactRational {
            ExactRational::parse(text).unwrap()
        }
        let side = |terms: Vec<(u32, &str)>, constant: &str| Expression {
            terms: terms.into_iter().map(|(v, c)| (v, q(c))).collect(),
            constant: q(constant),
        };
        let atom = |left, relation, right| InputAtom {
            left,
            relation,
            right,
        };
        let problem = Problem {
            identity: "forms".into(),
            group: "native".into(),
            variables: 3,
            atoms: vec![
                atom(
                    side(vec![(0, "2")], "0"),
                    Relation::Equal,
                    side(vec![(1, "1")], "1"),
                ),
                atom(
                    side(vec![(0, "1"), (2, "1")], "0"),
                    Relation::LessEqual,
                    side(vec![], "5"),
                ),
                atom(
                    side(vec![(2, "1")], "0"),
                    Relation::Distinct,
                    side(vec![], "3"),
                ),
                atom(
                    side(vec![(1, "1"), (2, "-1")], "0"),
                    Relation::GreaterEqual,
                    side(vec![], "-4"),
                ),
            ],
            nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2), Node::Atom(3)],
            assertions: vec![0, 1, 2, 3],
            expected: SolveResult::Sat,
        };
        let cold = || super::super::super::COLD_FORMS.with(|count| count.get());
        let before = cold();
        let result = check_integer_default(
            &problem,
            Rc::new(CheckControl::new(&CheckLimits::default())),
            16,
            100_000,
        );
        assert!(
            matches!(result.answer, JoinAnswer::DefaultSat { .. }),
            "{result:?}"
        );
        assert_eq!(cold() - before, 0, "a check froze an atom's cone again");

        let control = CheckControl::new(&CheckLimits::default());
        let mut input =
            Rc::try_unwrap(input(&problem, &control, true, 16).unwrap_or_else(|_| panic!("input")))
                .unwrap_or_else(|_| panic!("one owner"));
        let built = std::mem::take(&mut input.forms);
        let mut wanted = input.terms.clone();
        for &(_, kind) in input.atoms.iter().chain(&input.fresh) {
            match kind {
                crate::engine::ir::AtomKind::Boolean(node) => wanted.push(node),
                crate::engine::ir::AtomKind::Equality(left, right) => wanted.extend([left, right]),
            }
        }
        assert_eq!(
            built.len(),
            wanted
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        );
        let before = cold();
        for node in &wanted {
            let from_cone = super::super::super::affine_form(&input, *node).unwrap();
            match (&built[node], &from_cone) {
                (super::super::super::Form::Term(left), super::super::super::Form::Term(right)) => {
                    assert_eq!(left, right)
                }
                (
                    super::super::super::Form::Atom(a, r, b),
                    super::super::super::Form::Atom(c, s, d),
                ) => assert_eq!((a, r, b), (c, s, d)),
                _ => panic!("form kinds differ at {node:?}"),
            }
        }
        assert_eq!(cold() - before, wanted.len());
    }
    mod retained_tests {
        use super::super::retained::resume_native;
        use super::*;
        use crate::check_control::ResourceKind;
        use crate::engine::lra::atoms::{Expression, Relation};
        use crate::query::{CancellationToken, CheckLimits};

        fn source(pairs: usize) -> Rc<Problem> {
            let q = |text| ExactRational::parse(text).unwrap();
            let mut problem = Problem {
                identity: "native continuation".into(),
                group: "native".into(),
                variables: 4,
                atoms: [0, 2]
                    .into_iter()
                    .map(|index| crate::engine::lra::atoms::loop_tests::InputAtom {
                        left: Expression {
                            terms: vec![(index, q("2"))],
                            constant: q("0"),
                        },
                        relation: Relation::Equal,
                        right: Expression {
                            terms: vec![(index + 1, q("1"))],
                            constant: q("1"),
                        },
                    })
                    .collect(),
                nodes: vec![Node::Atom(0), Node::Atom(1)],
                assertions: vec![0, 1],
                expected: SolveResult::Unknown,
            };
            problem.variables = u32::try_from(pairs * 2).unwrap();
            for pair in 2..pairs {
                let variable = u32::try_from(pair * 2).unwrap();
                let mut atom = problem.atoms[0].clone();
                atom.left.terms[0].0 = variable;
                atom.right.terms[0].0 = variable + 1;
                problem.atoms.push(atom);
                problem.nodes.push(Node::Atom(pair));
                problem.assertions.push(pair);
            }
            Rc::new(problem)
        }

        fn parent() -> Rc<CheckControl> {
            Rc::new(CheckControl::new(&CheckLimits::default()))
        }

        #[test]
        fn native_unsat_continuation_preserves_refutations_at_every_poll() {
            let problem = Rc::new(crate::engine::lra::atoms::loop_tests::parse_problem(
                "branch_refutation\tconjunctions\t2\tL:2,-1:0:0,0:0;G:2,-1:0:0,0:0;L:0,1:0:0,0:1;G:0,1:0:0,0:1\ta,0;a,1;a,2;a,3\t0,1,2,3\tunsat",
            ));
            let parent = parent();
            let mut split_interrupted = false;
            for work in 0..20_000 {
                let mut search = NativeIntegerSearch::new(problem.clone(), 2, 100_000);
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
                    split_interrupted |= search.solver.as_ref().is_some_and(|solver| {
                        solver
                            .theory()
                            .arithmetic(super::super::super::super::ARITHMETIC)
                            .cost
                            .splits
                            > 0
                    });
                    search.advance(parent.clone())
                } else {
                    first
                };
                assert!(
                    matches!(result.answer, JoinAnswer::DefaultUnsat),
                    "work {work}: {result:?}"
                );
                assert_eq!(result.raw, SolveResult::Unsat, "work {work}");
                assert!(
                    result.costs[3] > 0 && result.costs[2] >= 2,
                    "work {work}: {result:?}"
                );
                assert!(search.done);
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
        fn native_setup_retries_a_local_stop_and_returns_an_integral_model() {
            let parent = parent();
            let problem = source(2);
            let mut search = NativeIntegerSearch::new(problem, 2, 100_000);
            let child = Rc::new(parent.within_work(1));
            assert!(matches!(
                search.advance(child.clone()).answer,
                JoinAnswer::Stopped(_)
            ));
            assert!(child.work_stopped());
            assert!(search.solver.is_none());
            let result = search.advance(parent.clone());
            let JoinAnswer::DefaultSat { values } = result.answer else {
                panic!("{result:?}");
            };
            let q = |text| ExactRational::parse(text).unwrap();
            for index in [0, 2] {
                assert_eq!(values[index].denominator(), ExactInteger::from(1));
                assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
            }
            assert!(child.work_stopped());
            assert!(parent.poll().is_ok());
        }

        #[test]
        fn native_continuation_retains_splits_without_refunding_the_branch_allowance() {
            let _patching = crate::engine::theory::lia::patch_test::without_patching();
            let parent = parent();
            let mut search = NativeIntegerSearch::new(source(129), 128, 100_000);
            let setup = Rc::new(parent.within_work(1 << 20));
            let input =
                input(&search.problem, &setup, true, 128).unwrap_or_else(|_| panic!("input"));
            let solver =
                prepare_default_solver(&search.problem, &setup, input.clone(), 100_000, false)
                    .unwrap_or_else(|_| panic!("solver"));
            while setup.poll().is_ok() {}
            assert!(setup.work_stopped());
            search.input = Some(input);
            search.solver = Some(solver);
            search.previous = Some(setup);
            let mut work = 64usize;
            let mut retained = None;
            let mut saw_split_stop = false;
            let mut visits = Vec::new();
            let result = loop {
                let child = Rc::new(parent.within_work(work));
                let result = search.advance(child.clone());
                if !child.work_stopped() {
                    break result;
                }
                if let Some(solver) = &search.solver {
                    let plugin = solver
                        .theory()
                        .arithmetic(super::super::super::super::ARITHMETIC);
                    visits.push((work, search.secondary, plugin.cost.splits));
                    if !search.secondary && plugin.cost.splits != 0 {
                        saw_split_stop = true;
                        let remaining = plugin.branch_remaining;
                        if let Some((old_remaining, old_splits)) = retained {
                            assert!(remaining <= old_remaining);
                            assert!(plugin.cost.splits >= old_splits);
                        }
                        retained = Some((remaining, plugin.cost.splits));
                    }
                }
                work = work.checked_mul(2).unwrap();
                assert!(work <= 1 << 25);
            };
            assert!(saw_split_stop, "{visits:?}");
            assert_eq!(result.raw, SolveResult::Unknown);
            assert_eq!(result.budget, Some(JoinBudget::Branches(128)));
            assert!(matches!(result.answer, JoinAnswer::Incomplete { .. }));
            assert!(result.costs[3] <= 128 + 128usize.div_ceil(2));
            assert!(search.done);
        }

        #[test]
        fn native_completed_search_is_not_restarted() {
            let _patching = crate::engine::theory::lia::patch_test::without_patching();
            let parent = parent();
            let mut search = NativeIntegerSearch::new(source(2), 1, 100_000);
            let result = search.advance(parent.clone());
            assert_eq!(result.budget, Some(JoinBudget::Branches(1)));
            assert_eq!(result.costs[3], 2);
            assert!(matches!(
                search.advance(parent).answer,
                JoinAnswer::Defect(_)
            ));
        }

        #[test]
        fn native_cancellation_is_terminal_even_with_a_fresh_control() {
            let token = CancellationToken::new();
            let limits = CheckLimits {
                cancellation: Some(token.clone()),
                ..CheckLimits::default()
            };
            let control = Rc::new(CheckControl::new(&limits));
            token.cancel();
            let mut search = NativeIntegerSearch::new(source(2), 2, 100_000);
            assert!(matches!(
                search.advance(control).answer,
                JoinAnswer::Stopped(StopReason::Cancelled)
            ));
            assert!(search.done);
            assert!(matches!(
                search.advance(parent()).answer,
                JoinAnswer::Defect(_)
            ));
        }

        #[test]
        fn native_resume_rejects_another_input_and_a_global_interruption() {
            let control = parent();
            let problem = source(2);
            let input = input(&problem, &control, true, 2).unwrap_or_else(|_| panic!("input"));
            let mut solver =
                prepare_default_solver(&problem, &control, input.clone(), 100_000, false)
                    .unwrap_or_else(|_| panic!("solver"));
            let other = super::super::input(&problem, &control, true, 2)
                .unwrap_or_else(|_| panic!("other input"));
            assert!(resume_native(&mut solver, &other, parent()).is_err());
            solver
                .theory_mut()
                .arithmetic_mut(super::super::super::super::ARITHMETIC)
                .interrupted = Some(IncompleteKind::LraStopped(StopReason::Cancelled));
            assert!(resume_native(&mut solver, &input, parent()).is_err());
        }

        #[test]
        fn native_memory_and_deadline_stops_are_terminal() {
            let memory = parent();
            let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
            assert_eq!(memory.exhaust(ResourceKind::Memory), Err(reason));
            let timeout = Rc::new(CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(std::time::Duration::from_secs(1)),
                    ..CheckLimits::default()
                },
                || std::time::Duration::from_secs(2),
            ));
            for (control, reason) in [(memory, reason), (timeout, StopReason::TimedOut)] {
                let mut search = NativeIntegerSearch::new(source(2), 2, 100_000);
                assert!(
                    matches!(search.advance(control).answer, JoinAnswer::Stopped(actual) if actual == reason)
                );
                assert!(search.done);
                assert!(matches!(
                    search.advance(parent()).answer,
                    JoinAnswer::Defect(_)
                ));
            }
        }

        #[test]
        fn native_constant_results_match_the_one_shot_search() {
            for relation in [Relation::Equal, Relation::Distinct] {
                let mut problem =
                    Rc::try_unwrap(source(2)).unwrap_or_else(|_| panic!("one source owner"));
                problem.variables = 0;
                problem.atoms.truncate(1);
                problem.atoms[0].left.terms.clear();
                problem.atoms[0].right.terms.clear();
                problem.atoms[0].relation = relation;
                problem.nodes = vec![Node::Atom(0)];
                problem.assertions = vec![0];
                let control = parent();
                let expected = check_integer_default(&problem, control.clone(), 0, 0);
                let actual = NativeIntegerSearch::new(Rc::new(problem), 0, 0).advance(control);
                assert_eq!(actual.raw, expected.raw);
                assert!(matches!(
                    (actual.answer, expected.answer),
                    (JoinAnswer::DefaultSat { .. }, JoinAnswer::DefaultSat { .. })
                        | (JoinAnswer::DefaultUnsat, JoinAnswer::DefaultUnsat)
                ));
            }
        }

        fn prepared_search(parent: &Rc<CheckControl>, branches: usize) -> NativeIntegerSearch {
            let mut search = NativeIntegerSearch::new(source(2), branches, 100_000);
            let input =
                input(&search.problem, parent, true, branches).unwrap_or_else(|_| panic!("input"));
            let solver =
                prepare_default_solver(&search.problem, parent, input.clone(), 100_000, false)
                    .unwrap_or_else(|_| panic!("solver"));
            let stopped = Rc::new(parent.within_work(0));
            assert!(stopped.poll().is_err());
            search.input = Some(input);
            search.solver = Some(solver);
            search.previous = Some(stopped);
            search
        }

        #[test]
        fn a_retained_native_search_reads_an_integral_model_after_work_stops() {
            let parent = parent();
            let mut search = prepared_search(&parent, 2);
            let mut work = 4usize;
            let mut stops = 0;
            let result = loop {
                let child = Rc::new(parent.within_work(work));
                let result = search.advance(child.clone());
                if !child.work_stopped() {
                    break result;
                }
                stops += 1;
                assert!(search.solver.is_some());
                work = work.checked_mul(4).unwrap();
                assert!(work <= 1 << 20);
            };
            assert!(stops != 0);
            let JoinAnswer::DefaultSat { values } = result.answer else {
                panic!("{result:?}");
            };
            let q = |text| ExactRational::parse(text).unwrap();
            for index in [0, 2] {
                assert_eq!(values[index].denominator(), ExactInteger::from(1));
                assert_eq!(values[index].mul(&q("2")), values[index + 1].add(&q("1")));
            }
            assert_eq!(parent.poll(), Ok(()));
        }

        #[test]
        fn a_terminal_branch_result_survives_the_first_post_search_work_stop() {
            let _patching = crate::engine::theory::lia::patch_test::without_patching();
            const WORK: usize = 1 << 16;
            let parent = parent();
            let mut measured = prepared_search(&parent, 1);
            let control = Rc::new(parent.within_work(WORK));
            control.poll().unwrap();
            resume_native(
                measured.solver.as_mut().unwrap(),
                measured.input.as_ref().unwrap(),
                control.clone(),
            )
            .unwrap_or_else(|_| panic!("resume"));
            let raw = measured
                .solver
                .as_mut()
                .unwrap()
                .solve(&[], &mut || control.poll().is_err());
            assert_eq!(raw, SolveResult::Unknown);
            assert!(!control.work_stopped());
            let remaining = (0..WORK).take_while(|_| control.poll().is_ok()).count();
            let before_publication = WORK - remaining;

            let mut search = prepared_search(&parent, 1);
            let child = Rc::new(parent.within_work(before_publication));
            assert!(matches!(
                search.advance(child.clone()).answer,
                JoinAnswer::Stopped(_)
            ));
            assert!(child.work_stopped());
            assert_eq!(search.pending, Some(SolveResult::Unknown));
            assert!(!search.secondary);
            let plugin = search
                .solver
                .as_ref()
                .unwrap()
                .theory()
                .arithmetic(super::super::super::super::ARITHMETIC);
            assert!(matches!(
                plugin.interrupted,
                Some(IncompleteKind::LiaBranchBudget { .. })
            ));
            let result = search.advance(parent);
            assert_eq!(result.budget, Some(JoinBudget::Branches(1)));
            assert_eq!(result.costs[3], 2);
            assert!(search.secondary);
        }
    }
}

#[path = "integer_join_retained.rs"]
mod retained;
pub(crate) use retained::NativeIntegerSearch;
