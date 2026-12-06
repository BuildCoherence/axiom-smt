//! The uncertified route of the join: the same problem and graph encoding
//! as the certified route, with no step, conflict or refutation admitted by
//! a certifier. An UNSAT answer is the solver's refutation, trusted as the
//! default build trusts its QF_UF refutations; a SAT answer counts only after
//! the exact evaluation of the original assertions on the model, as a QF_UF
//! model counts only after the model check of the originals.

use std::rc::Rc;

use crate::certify::real_eval::{RealEvaluation, RealLimits, RealModel};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{IrArena, IrId, RealProblem};
use crate::engine::lit::{LBool, Lit};
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::engine::theory::plugin::{HubIncompleteReason, IncompleteKind};
use crate::term::Sort;

use super::super::graph::{self, EncodeFailure};
use super::super::original::{OriginalError, OriginalProblem, OriginalRoots};
use super::super::{runtime, ARITHMETIC};
use super::{build, Built, Decision, Declared, JoinRefusal, Phase};

/// A planted defect of the uncertified route, for its tests.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Plant {
    Faithful,
    /// The atom at this position of the input is bound to a fresh Boolean
    /// variable instead of its theory literal: the theory never raises a
    /// conflict over it, so its constraint goes unchecked by the search.
    UnboundAtom(usize),
}

/// The uncertified decision on the lowered arena, with the model the
/// originals were evaluated true on beside a `CheckedSat` decision: a form
/// with no gate or atom is a typed refusal, a stop in any phase is `Stopped`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_lowered_default_model(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    policy: super::SearchPolicy,
) -> Result<(Decision, Option<RealModel>), JoinRefusal> {
    let mut model = None;
    let decision = match build(boolean, arena, roots, declared, frozen, &control)? {
        Ok(built) => {
            let attempt_pivots = super::first_attempt_pivots(
                built.input.forms.values(),
                policy.first_attempt_allowance,
            );
            let mut exhausted = false;
            let first = run(
                &built,
                roots,
                &control,
                pivot_budget,
                policy.first_search(attempt_pivots),
                policy.lazy_disequalities,
                |_, atoms| atoms,
                &mut model,
                &mut exhausted,
            );
            if exhausted {
                run(
                    &built,
                    roots,
                    &control,
                    pivot_budget,
                    runtime::Search::FirstEligible,
                    policy.lazy_disequalities,
                    |_, atoms| atoms,
                    &mut model,
                    &mut false,
                )
            } else {
                first
            }
        }
        Err(reason) => Decision::Stopped(Phase::Setup, reason),
    };
    Ok((decision, model))
}

/// `check_lowered_default_model`'s decision with one planted defect.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_lowered_default_planted(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    plant: Plant,
) -> Result<Decision, JoinRefusal> {
    Ok(
        match build(boolean, arena, roots, declared, frozen, &control)? {
            Ok(built) => run(
                &built,
                roots,
                &control,
                pivot_budget,
                runtime::Search::LeastFill(None),
                false,
                |solver, mut atoms| {
                    if let Plant::UnboundAtom(position) = plant {
                        atoms[position] = solver.new_var().pos();
                    }
                    atoms
                },
                &mut None,
                &mut false,
            ),
            Err(reason) => Decision::Stopped(Phase::Setup, reason),
        },
    )
}

type DefaultSolver = Solver<
    crate::engine::theory::hub::TheoryHub<crate::engine::theory::hub::Combined>,
    crate::engine::sat::certificate::UnplacedSink,
>;

#[allow(clippy::too_many_arguments)]
fn run(
    built: &Built,
    roots: &[IrId],
    control: &Rc<CheckControl>,
    pivot_budget: usize,
    search: runtime::Search,
    lazy_disequalities: bool,
    bind: impl FnOnce(&mut DefaultSolver, Vec<Lit>) -> Vec<Lit>,
    evaluated: &mut Option<RealModel>,
    attempt_exhausted: &mut bool,
) -> Decision {
    let Built {
        input,
        declared,
        constants,
        graph,
    } = built;
    let input = input.clone();
    let boolean = input.boolean;
    let originals = match OriginalProblem::capture_with_sources(
        &input.arena.borrow(),
        constants,
        OriginalRoots {
            assertions: roots,
            assumptions: &[],
            sources: &input.boolean_nodes,
            lemmas: &[],
        },
        input.real,
        boolean,
        control,
    ) {
        Ok(originals) => originals,
        Err(OriginalError::Stopped(reason)) => return Decision::Stopped(Phase::Setup, reason),
        Err(reason) => return Decision::Refused(format!("original: {reason:?}")),
    };
    let mut hub = match runtime::controlled_hub(input.clone(), control.clone(), pivot_budget) {
        Ok(hub) => hub,
        Err(reason) => return Decision::Stopped(Phase::Setup, reason),
    };
    search.configure(hub.arithmetic_mut(ARITHMETIC));
    if lazy_disequalities {
        hub.arithmetic_mut(ARITHMETIC)
            .solver
            .split_disequalities_lazily();
    }
    let count = hub.arithmetic(ARITHMETIC).solver.table().atom_count();
    let plugin = hub.arithmetic(ARITHMETIC);
    let atoms: Vec<Lit> = input
        .atoms
        .iter()
        .map(|(atom, _)| plugin.physical(plugin.prepared[atom]))
        .collect();
    let bounds: Vec<Lit> = graph
        .definitions
        .iter()
        .map(|definition| plugin.physical(plugin.prepared[&definition.atom]))
        .collect();
    let mut solver =
        Solver::new_with_certificate(hub, crate::engine::sat::certificate::UnplacedSink);
    for index in 0..count {
        let variable = solver.new_var();
        assert_eq!(variable.0, u32::try_from(index).unwrap());
        solver.set_theory_var(variable);
    }
    let atoms = bind(&mut solver, atoms);
    let booleans = match graph::encode(
        graph,
        &originals,
        &atoms,
        &bounds,
        &mut solver,
        control,
        |_, _| Ok(()),
    ) {
        Ok(booleans) => booleans,
        Err(EncodeFailure::Stopped(reason)) => return Decision::Stopped(Phase::Setup, reason),
        Err(EncodeFailure::Step(reason)) => {
            return Decision::Refused(format!("encoding: {reason}"))
        }
    };
    let mut stopped = None;
    let raw = solver.solve(&[], &mut || match control.poll() {
        Ok(()) => false,
        Err(stop) => {
            stopped = Some(stop);
            true
        }
    });
    // A stop the search's theory read and the Boolean search outran is
    // still the caller's stop: the control is read once more after the search.
    if stopped.is_none() {
        stopped = control.poll().err();
    }
    let limit = match search {
        runtime::Search::LeastFill(limit)
        | runtime::Search::ModelPhases(limit)
        | runtime::Search::DifferenceModelPhases(limit) => limit,
        runtime::Search::FirstEligible | runtime::Search::SavedPhases => None,
    };
    *attempt_exhausted = runtime::exhausted_attempt(
        solver.unknown_reason().as_ref(),
        solver.theory().arithmetic(ARITHMETIC).cost.pivots,
        limit,
    ) && stopped.is_none();
    match (raw, stopped) {
        (SolveResult::Sat, None) => {
            let plugin = solver.theory().arithmetic(ARITHMETIC);
            assert!(plugin.incomplete.is_none() && plugin.interrupted.is_none());
            let point = plugin.solver.model().unwrap();
            // A Boolean constant the encoding never reached is unconstrained:
            // false is one value, and the evaluation of the originals judges it.
            let literals: FxHashMap<IrId, Lit> = booleans.into_iter().collect();
            let values: Vec<(IrId, bool)> = constants
                .iter()
                .filter(|constant| constant.sort == boolean)
                .map(|constant| {
                    let value = literals
                        .get(&constant.node)
                        .is_some_and(|&literal| solver.model_value(literal) == LBool::True);
                    (constant.node, value)
                })
                .collect();
            // The model the evaluator judges names the declared constants only:
            // every `ite` column is projected out, and the originals evaluate
            // each `ite` as written.
            let model = match originals.model(
                &input.variables[..*declared],
                &point.values[..*declared],
                &values,
                control,
            ) {
                Ok(model) => model,
                Err(OriginalError::Stopped(reason)) => {
                    return Decision::Stopped(Phase::Model, reason)
                }
                Err(reason) => return Decision::Refused(format!("original: {reason:?}")),
            };
            match originals.evaluate(&model, &RealLimits::unbounded(), control) {
                RealEvaluation::Decided(verdict)
                    if verdict.first_false.is_none()
                        && verdict.assertions.iter().all(|&value| value)
                        && verdict.assumptions.iter().all(|&value| value) =>
                {
                    *evaluated = Some(model);
                    Decision::CheckedSat
                }
                RealEvaluation::Stopped(reason) => Decision::Stopped(Phase::Evaluation, reason),
                RealEvaluation::Incomplete(bound) => {
                    Decision::Incomplete(format!("Evaluation({bound:?})"))
                }
                verdict => Decision::Rejected(format!("{verdict:?}")),
            }
        }
        (SolveResult::Unsat, None) => Decision::UncertifiedUnsat,
        (_, stopped) => match (solver.unknown_reason(), stopped) {
            (
                Some(SolveUnknown::Incomplete(HubIncompleteReason {
                    kind: IncompleteKind::LraStopped(reason),
                    ..
                })),
                _,
            )
            | (_, Some(reason)) => Decision::Stopped(Phase::Solve, reason),
            (Some(other), None) => Decision::Incomplete(format!("Search({other:?})")),
            (None, None) => Decision::Incomplete("Search(none)".to_string()),
        },
    }
}
