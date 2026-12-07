//! The certified route of the join: every gate, atom, definition and
//! conflict admitted by the certifier, the refutation concluded on checked
//! evidence, and a model accepted only on the exact evaluation of the
//! originals.

use std::rc::Rc;

use crate::certify::real_arithmetic::RealArithmeticRefusal;
use crate::certify::real_eval::RealModel;
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrId, RealProblem};
use crate::term::Sort;

use super::super::original::{OriginalError, OriginalRoots};
use super::super::pipeline::{self, Answer, Encoding, Failure, Run};
use super::{build, Built, Decision, Declared, JoinRefusal, Phase};

fn decision_from_run(run: Run) -> Decision {
    match run.answer {
        Answer::CheckedSat(_) => Decision::CheckedSat,
        Answer::CheckedUnsat {
            level: UnsatEvidenceLevel::Lemma,
        } => Decision::CheckedUnsat,
        Answer::CheckedUnsat { level } => {
            Decision::Incomplete(format!("unchecked level {level:?}"))
        }
        Answer::Incomplete(reason) => Decision::Incomplete(format!("{reason:?}")),
        Answer::Stopped(reason) => Decision::Stopped(
            run.stopped_in.expect("a stopped answer names its phase"),
            reason,
        ),
        Answer::Rejected(verdict) => Decision::Rejected(format!("{verdict:?}")),
        Answer::Refused(reason) => Decision::Refused(format!("{reason:?}")),
        Answer::FullUnsat { .. } => Decision::Refused("unexpected integer receipt".into()),
    }
}

fn decision_from_failure(failure: Failure) -> Decision {
    match failure {
        Failure::Arithmetic(RealArithmeticRefusal::Stopped(reason))
        | Failure::Original(OriginalError::Stopped(reason)) => {
            Decision::Stopped(Phase::Setup, reason)
        }
        Failure::Arithmetic(RealArithmeticRefusal::Incomplete) => {
            Decision::Incomplete("arithmetic bound".to_string())
        }
        Failure::Arithmetic(reason) => Decision::Refused(format!("{reason:?}")),
        Failure::Original(reason) => Decision::Refused(format!("original: {reason:?}")),
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Mode {
    Faithful,
    #[cfg(all(test, feature = "certify"))]
    AllInteger,
    #[cfg(all(test, feature = "certify"))]
    ColumnsReversed,
}

/// `check_lowered` with every real variable marked integer: the checked
/// path's all-integer mode on the same join.
#[cfg(all(test, feature = "certify"))]
pub(crate) fn check_lowered_all_integer(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Decision, JoinRefusal> {
    check_lowered_as(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        Mode::AllInteger,
    )
}

/// `check_lowered` with the `ite` columns in reverse node order: an order
/// the certifier does not number them in, which can only be refused.
#[cfg(all(test, feature = "certify"))]
pub(crate) fn check_lowered_columns_reversed(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Decision, JoinRefusal> {
    check_lowered_as(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        Mode::ColumnsReversed,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_lowered_as(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    mode: Mode,
) -> Result<Decision, JoinRefusal> {
    check_lowered_as_model(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        mode,
        super::SearchPolicy::default(),
    )
    .map(|(decision, _)| decision)
}

/// `check_lowered_as` with the model the originals were evaluated true on,
/// beside a `CheckedSat` decision.
#[allow(clippy::too_many_arguments)]
pub(super) fn check_lowered_as_model(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    mode: Mode,
    policy: super::SearchPolicy,
) -> Result<(Decision, Option<RealModel>), JoinRefusal> {
    check_lowered_observed(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        mode,
        false,
        policy,
    )
    .map(|observed| (observed.decision, observed.model))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_lowered_for_core(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    policy: super::SearchPolicy,
) -> Result<Observed, JoinRefusal> {
    check_lowered_observed(
        boolean,
        arena,
        roots,
        declared,
        frozen,
        control,
        pivot_budget,
        Mode::Faithful,
        true,
        policy,
    )
}

/// A decision, the model the originals were evaluated true on beside a `CheckedSat`, and the
/// sources a checked refutation drew on when they were observed.
pub(crate) struct Observed {
    pub(crate) decision: Decision,
    pub(crate) model: Option<RealModel>,
    pub(crate) support: Option<Vec<usize>>,
}

#[allow(clippy::too_many_arguments)]
fn check_lowered_observed(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    mode: Mode,
    observe_support: bool,
    policy: super::SearchPolicy,
) -> Result<Observed, JoinRefusal> {
    let Built {
        input,
        declared,
        constants,
        graph,
    } = match build(boolean, arena, roots, declared, frozen, &control)? {
        Ok(built) => built,
        Err(reason) => {
            return Ok(Observed {
                decision: Decision::Stopped(Phase::Setup, reason),
                model: None,
                support: None,
            })
        }
    };
    let mut input = input;
    if policy.lazy_disequalities {
        Rc::get_mut(&mut input)
            .expect("fresh arithmetic input is unshared")
            .lazy_disequalities = true;
    }
    #[cfg(all(test, feature = "certify"))]
    if mode == Mode::ColumnsReversed {
        Rc::get_mut(&mut input).unwrap().variables[declared..].reverse();
    }
    #[cfg(all(test, feature = "certify"))]
    if mode == Mode::AllInteger {
        let count = u32::try_from(input.variables.len()).expect("variable capacity");
        Rc::get_mut(&mut input).unwrap().integer_vars = (0..count).collect();
    }
    #[cfg(not(all(test, feature = "certify")))]
    let _ = (mode, declared);
    let attempt_pivots =
        super::first_attempt_pivots(input.forms.values(), policy.first_attempt_allowance);
    let boolean_nodes = input.boolean_nodes.clone();
    let attempt = |search| {
        #[cfg(test)]
        super::policy_test::attempt();
        pipeline::check_with_search(
            Encoding::Graph(&graph),
            input.clone(),
            &constants,
            OriginalRoots {
                assertions: roots,
                assumptions: &[],
                sources: &boolean_nodes,
                lemmas: &[],
            },
            control.clone(),
            pivot_budget,
            observe_support,
            search,
            policy.bound_propagation,
        )
    };
    let first = attempt(policy.first_search(attempt_pivots));
    let exhausted = match &first {
        Ok(run) => {
            let reason = match &run.answer {
                Answer::Incomplete(pipeline::IncompleteReason::Search(reason)) => Some(reason),
                _ => None,
            };
            super::super::runtime::exhausted_attempt(reason, run.costs[1], attempt_pivots)
        }
        Err(_) => false,
    };
    let run = if exhausted {
        attempt(super::super::runtime::Search::FirstEligible)
    } else {
        first
    };
    Ok(match run {
        Ok(mut run) => {
            let support = run.support.take();
            let model = match &run.answer {
                Answer::CheckedSat(model) => Some(RealModel::clone(model)),
                _ => None,
            };
            Observed {
                decision: decision_from_run(run),
                model,
                support,
            }
        }
        Err(failure) => Observed {
            decision: decision_from_failure(failure),
            model: None,
            support: None,
        },
    })
}

/// The certified decision on original roots and the theory lemmas a route
/// re-derived for them: the last `lemmas` of `roots` are lemma roots. Only
/// the graph nodes the original roots reach are original sources; a lemma's
/// atoms are admitted as lemma sources, and its unit clause as a lemma step.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_lowered_refinement_model(
    boolean: Sort,
    arena: IrArena,
    roots: &[IrId],
    lemmas: usize,
    declared: &[Declared],
    frozen: &RealProblem,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<(Decision, Option<RealModel>), JoinRefusal> {
    let originals_count = roots
        .len()
        .checked_sub(lemmas)
        .filter(|&count| count > 0)
        .ok_or(JoinRefusal::NoAssertion)?;
    let Built {
        input,
        declared: _,
        constants,
        graph,
    } = match build(boolean, arena, roots, declared, frozen, &control)? {
        Ok(built) => built,
        Err(reason) => return Ok((Decision::Stopped(Phase::Setup, reason), None)),
    };
    // The graph's closure from the original roots alone.
    let mut reached = vec![false; graph.nodes.len()];
    let mut pending: Vec<usize> = graph.assertions[..originals_count].to_vec();
    while let Some(at) = pending.pop() {
        if !std::mem::replace(&mut reached[at], true) {
            pending.extend(super::super::graph::arguments(&graph.nodes[at].1));
        }
    }
    let sources: Vec<IrId> = graph
        .nodes
        .iter()
        .zip(&reached)
        .filter(|(_, &reached)| reached)
        .map(|(&(node, _), _)| node)
        .collect();
    let run = pipeline::check(
        Encoding::Graph(&graph),
        input,
        &constants,
        OriginalRoots {
            assertions: &roots[..originals_count],
            assumptions: &[],
            sources: &sources,
            lemmas: &roots[originals_count..],
        },
        control,
        pivot_budget,
    );
    Ok(match run {
        Ok(run) => {
            let model = match &run.answer {
                Answer::CheckedSat(model) => Some(RealModel::clone(model)),
                _ => None,
            };
            (decision_from_run(run), model)
        }
        Err(failure) => (decision_from_failure(failure), None),
    })
}

#[cfg(all(test, feature = "certify"))]
#[path = "join_checked_tests.rs"]
mod tests;
