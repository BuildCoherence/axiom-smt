//! The Real lane's entry: script text through the reader, the lowering and
//! the join to a decision on one route. A stop in any phase is `Stopped`
//! with its phase, a budget is `Incomplete`, a form outside the lane is
//! `Refused`.

use std::io::Read;
use std::rc::Rc;

use super::binding;
use super::pipe::{lower_prepared, prepare, read, Parsed, PipeFailure, Prepared};
use super::{Breakage, Failure as LoweringFailure};
use crate::certify::real_eval::RealModel;
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::theory::lra::join::{self, Decision, Declared, Phase};

/// The node budget of the reader's preparation and of the lowering.
pub(crate) const NODE_BUDGET: usize = 2_000_000;

fn decision_from_pipe(error: PipeFailure, phase: Phase) -> Decision {
    match error {
        PipeFailure::Stopped(reason) | PipeFailure::Lowering(LoweringFailure::Stopped(reason)) => {
            Decision::Stopped(phase, reason)
        }
        PipeFailure::Incomplete { bound }
        | PipeFailure::Lowering(LoweringFailure::Incomplete { bound }) => {
            Decision::Incomplete(format!("node budget {bound}"))
        }
        other => Decision::Refused(format!("pipe: {other:?}")),
    }
}

/// The join's routes, selected by the build policy or the refinement evidence requirement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Route {
    /// Every step and conflict admitted by the certifier.
    Certified,
    /// The solver's refutation trusted; a model still evaluated exactly.
    Uncertified,
}

impl Route {
    /// This build's route.
    #[cfg(feature = "certify")]
    pub(crate) const BUILD: Self = Self::Certified;
    /// This build's route.
    #[cfg(not(feature = "certify"))]
    pub(crate) const BUILD: Self = Self::Uncertified;
}

/// One script through every phase to its decision, on this build's route.
pub(crate) fn decide(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Decision {
    decide_on(input, control, pivot_budget, Route::BUILD)
}

pub(crate) fn decide_for_core(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
    bound_propagation: bool,
) -> (Decision, Option<RealModel>, Option<Vec<usize>>) {
    decide_within_observed_budget(
        input,
        control,
        pivot_budget,
        Route::BUILD,
        NODE_BUDGET,
        observe_support,
        None,
        FirstAttempt::InputSize,
        bound_propagation,
        false,
    )
}

/// One script through every phase to its decision, on `route`.
pub(crate) fn decide_on(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
) -> Decision {
    decide_within(input, control, pivot_budget, route, NODE_BUDGET)
}

/// `decide_on` with the preparation's and the lowering's node budget.
pub(crate) fn decide_within(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
    node_budget: usize,
) -> Decision {
    decide_within_model(input, control, pivot_budget, route, node_budget).0
}

/// `decide` with the model the originals were evaluated true on, beside a
/// `CheckedSat` decision.
pub(crate) fn decide_model(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> (Decision, Option<RealModel>) {
    decide_within_model(input, control, pivot_budget, Route::BUILD, NODE_BUDGET)
}

/// `decide_model` searching for a model: disequalities split only once the model takes their excluded value, so a
/// refutation can come later than `decide_model`'s.
pub(crate) fn propose_model(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> (Decision, Option<RealModel>) {
    let (decision, model, _) = decide_within_observed_budget(
        input,
        control,
        pivot_budget,
        Route::BUILD,
        NODE_BUDGET,
        false,
        None,
        FirstAttempt::InputSize,
        false,
        true,
    );
    (decision, model)
}

pub(crate) fn decide_model_with_bounds(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    bound_propagation: bool,
) -> (Decision, Option<RealModel>) {
    let (decision, model, _) =
        decide_for_core(input, control, pivot_budget, false, bound_propagation);
    (decision, model)
}

/// `decide_within` with the model the originals were evaluated true on,
/// beside a `CheckedSat` decision.
fn decide_within_model(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
    node_budget: usize,
) -> (Decision, Option<RealModel>) {
    let (decision, model, _) = decide_within_observed(
        input,
        control,
        pivot_budget,
        route,
        node_budget,
        false,
        None,
    );
    (decision, model)
}

/// The binding a relaxed script's caller runs on the preparation that script's refutation was lowered from; an `Err` is
/// the decision that stands instead of the refutation.
pub(crate) type RelaxationBinding<'a> =
    &'a dyn Fn(&Parsed, &Prepared, &CheckControl) -> Result<(), Decision>;

/// A refutation of a relaxed script that its caller's binding accepted; only `decide_relaxation` builds one.
pub(crate) struct BoundRefutation(());

/// Whether `decision` is a refutation on either route.
fn refutes(decision: &Decision) -> bool {
    matches!(
        decision,
        Decision::CheckedUnsat | Decision::UncertifiedUnsat
    )
}

/// `decide_model` for a relaxed script: this build's refutation stands only once `binding` accepts the very
/// preparation it was lowered from, and then only as a `BoundRefutation`.
pub(crate) fn decide_relaxation(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    binding: RelaxationBinding<'_>,
) -> Result<BoundRefutation, (Decision, Option<RealModel>)> {
    let (decision, model, _) = decide_within_observed(
        input,
        control,
        pivot_budget,
        Route::BUILD,
        NODE_BUDGET,
        false,
        Some(binding),
    );
    if refutes(&decision) {
        Ok(BoundRefutation(()))
    } else {
        Err((decision, model))
    }
}

/// A relaxed script's refutation stands only once its binding accepts the preparation; every other decision passes.
fn bound_relaxation(
    relaxation: Option<RelaxationBinding<'_>>,
    parsed: &Parsed,
    prepared: &Prepared,
    control: &CheckControl,
    (decision, model): (Decision, Option<RealModel>),
) -> (Decision, Option<RealModel>) {
    match relaxation {
        Some(binding) if refutes(&decision) => match binding(parsed, prepared, control) {
            Ok(()) => (decision, model),
            Err(instead) => (instead, None),
        },
        _ => (decision, model),
    }
}

/// `decide_within_model`, with the sources a checked refutation drew on when
/// `observe_support` asks for them on the certified route, and a relaxed
/// script's refutation bound by `relaxation`.
fn decide_within_observed(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
    node_budget: usize,
    observe_support: bool,
    relaxation: Option<RelaxationBinding<'_>>,
) -> (Decision, Option<RealModel>, Option<Vec<usize>>) {
    decide_within_observed_budget(
        input,
        control,
        pivot_budget,
        route,
        node_budget,
        observe_support,
        relaxation,
        FirstAttempt::InputSize,
        false,
        false,
    )
}

enum FirstAttempt {
    InputSize,
    #[cfg(test)]
    Bounded(usize),
    Unbounded,
}

#[allow(clippy::too_many_arguments)]
fn decide_within_observed_budget(
    input: &mut impl Read,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
    node_budget: usize,
    observe_support: bool,
    relaxation: Option<RelaxationBinding<'_>>,
    first_attempt_allowance: FirstAttempt,
    bound_propagation: bool,
    lazy_disequalities: bool,
) -> (Decision, Option<RealModel>, Option<Vec<usize>>) {
    let parsed = match read(input, &control) {
        Ok(parsed) => parsed,
        Err(error) => return (decision_from_pipe(error, Phase::Reader), None, None),
    };
    let prepared = match prepare(&parsed, &control, node_budget) {
        Ok(prepared) => prepared,
        Err(error) => return (decision_from_pipe(error, Phase::Reader), None, None),
    };
    let (context, arena, lowered, problem) = match lower_prepared(
        &parsed,
        &prepared,
        &control,
        node_budget,
        Breakage::Faithful,
    ) {
        Ok(lowered) => lowered,
        Err(error) => return (decision_from_pipe(error, Phase::Lowering), None, None),
    };
    // The lowered roots must state the assertions as read, before any check reads them.
    let bound = match binding::bind(&parsed, &context, &arena, &lowered.roots, &control) {
        Ok(bound) => bound,
        Err(binding::Unbound::Stopped) => {
            let reason = control
                .poll()
                .err()
                .unwrap_or(crate::check_control::StopReason::Cancelled);
            return (Decision::Stopped(Phase::Lowering, reason), None, None);
        }
        Err(unbound) => {
            return (
                Decision::Refused(format!("binding: {unbound:?}")),
                None,
                None,
            )
        }
    };
    let declared: Vec<Declared> = lowered
        .variables
        .iter()
        .map(|variable| Declared {
            name: variable.name.clone(),
            node: variable.node,
            real: variable.sort == RealSyntaxSort::Real,
        })
        .collect();
    // QF_RDL is real arithmetic over difference atoms: it takes the QF_LRA search policy, and its model-phase
    // search still selects the checked difference graph when the atoms' profile admits it.
    let difference_logic =
        parsed.environment().logic == super::super::RealSyntaxLogic::QfRdl && relaxation.is_none();
    if difference_logic {
        if let Some(model) = super::schedule::candidate(
            &arena,
            context.bool_sort(),
            &lowered.roots,
            &declared,
            &control,
        ) {
            let (decision, model) = judged(&bound, &parsed, Decision::CheckedSat, Some(model));
            return (decision, model, None);
        }
    }
    let native_real = matches!(
        parsed.environment().logic,
        super::super::RealSyntaxLogic::QfLra | super::super::RealSyntaxLogic::QfRdl
    ) && relaxation.is_none();
    // Projection calls propose_model on a smaller query. That route uses
    // lazy disequalities and must never start another projection.
    if native_real
        && !difference_logic
        && !lazy_disequalities
        && (128..=131_072).contains(&declared.len())
        && lowered.roots.len() >= 4
    {
        if let Some(model) = super::candidate::checked(
            &arena,
            context.bool_sort(),
            &lowered.roots,
            &declared,
            &control,
            |original| super::projection::propose(original, &control, pivot_budget),
        ) {
            let (decision, model) = judged(&bound, &parsed, Decision::CheckedSat, Some(model));
            return (decision, model, None);
        }
    }
    let attempt_allowance = match first_attempt_allowance {
        FirstAttempt::InputSize => Some(problem.nodes().len().max(1).saturating_pow(2)),
        #[cfg(test)]
        FirstAttempt::Bounded(work) => Some(work),
        FirstAttempt::Unbounded => None,
    }
    .filter(|_| native_real);
    let search_policy = join::SearchPolicy {
        first_attempt_allowance: attempt_allowance,
        model_phases: native_real,
        bound_propagation: bound_propagation && native_real && route == Route::Certified,
        difference_graph: difference_logic,
        lazy_disequalities,
    };
    let held = Rc::clone(&control);
    #[cfg(feature = "certify")]
    if observe_support && route == Route::Certified {
        return match join::check_lowered_for_core(
            context.bool_sort(),
            arena,
            &lowered.roots,
            &declared,
            &problem,
            control,
            pivot_budget,
            search_policy,
        ) {
            Ok(observed) => {
                let judged = judged(&bound, &parsed, observed.decision, observed.model);
                let (decision, model) =
                    bound_relaxation(relaxation, &parsed, &prepared, &held, judged);
                (decision, model, observed.support)
            }
            Err(refusal) => (Decision::Refused(format!("join: {refusal:?}")), None, None),
        };
    }
    #[cfg(not(feature = "certify"))]
    let _ = observe_support;
    let check = match route {
        Route::Certified => join::check_lowered_model,
        Route::Uncertified => join::check_lowered_default_model,
    };
    match check(
        context.bool_sort(),
        arena,
        &lowered.roots,
        &declared,
        &problem,
        control,
        pivot_budget,
        search_policy,
    ) {
        Ok((decision, model)) => {
            let judged = judged(&bound, &parsed, decision, model);
            let (decision, model) = bound_relaxation(relaxation, &parsed, &prepared, &held, judged);
            (decision, model, None)
        }
        Err(refusal) => (Decision::Refused(format!("join: {refusal:?}")), None, None),
    }
}

/// One refinement round through every phase to its decision, on this build's route: the script's
/// last `lemmas` assertions are theory lemmas the caller re-derived for the assertions before them.
/// Every assertion, lemma or original, is bound to its lowered root before any check reads it. The
/// certified route admits the lemmas as lemma roots, never as originals; the uncertified route
/// decides every root alike, and its refutation is the solver's.
pub(crate) fn decide_refinement(
    input: &mut impl Read,
    lemmas: usize,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    required: crate::certify::UnsatEvidenceLevel,
) -> (Decision, Option<RealModel>) {
    let route =
        if cfg!(feature = "certify") || required != crate::certify::UnsatEvidenceLevel::Trusted {
            Route::Certified
        } else {
            Route::Uncertified
        };
    if lemmas == 0 {
        let (decision, model, _) = decide_within_observed_budget(
            input,
            control,
            pivot_budget,
            route,
            NODE_BUDGET,
            false,
            None,
            FirstAttempt::Unbounded,
            false,
            false,
        );
        return (decision, model);
    }
    let parsed = match read(input, &control) {
        Ok(parsed) => parsed,
        Err(error) => return (decision_from_pipe(error, Phase::Reader), None),
    };
    if lemmas >= parsed.forms.len() {
        return (
            Decision::Refused("refinement: no original assertion".to_string()),
            None,
        );
    }
    let prepared = match prepare(&parsed, &control, NODE_BUDGET) {
        Ok(prepared) => prepared,
        Err(error) => return (decision_from_pipe(error, Phase::Reader), None),
    };
    let (context, arena, lowered, problem) = match lower_prepared(
        &parsed,
        &prepared,
        &control,
        NODE_BUDGET,
        Breakage::Faithful,
    ) {
        Ok(lowered) => lowered,
        Err(error) => return (decision_from_pipe(error, Phase::Lowering), None),
    };
    refinement_bound(
        &parsed,
        context,
        arena,
        &lowered,
        &problem,
        lemmas,
        control,
        pivot_budget,
        route,
    )
}

/// A zero-lemma producer query; the independent refutation checker keeps its own policy.
pub(crate) fn decide_quantified_candidate(
    input: &mut impl Read,
    control: Rc<CheckControl>,
) -> (Decision, Option<RealModel>) {
    let native = cfg!(feature = "certify");
    let first = if native {
        FirstAttempt::InputSize
    } else {
        FirstAttempt::Unbounded
    };
    let (decision, model, _) = decide_within_observed_budget(
        input,
        control,
        usize::MAX,
        Route::Certified,
        NODE_BUDGET,
        false,
        None,
        first,
        native,
        false,
    );
    (decision, model)
}

/// A schema-checked refinement paired with the Lemma contradiction for its own immutable preparation.
pub(in crate::elaboration::real_syntax) fn decide_checked_refinement(
    input: &mut impl Read,
    original: &crate::elaboration::real_syntax::int_lowering::original::Originals,
    claims: &[crate::certify::real_relaxation::refinement::Claim],
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<BoundRefutation, (Decision, Option<RealModel>)> {
    use crate::certify::real_relaxation::{refinement, RealGraph};
    use crate::elaboration::real_syntax::int_lowering::{original::Originals, Limits, Meter};
    let parsed =
        read(input, &control).map_err(|error| (decision_from_pipe(error, Phase::Reader), None))?;
    let prepared = prepare(&parsed, &control, NODE_BUDGET)
        .map_err(|error| (decision_from_pipe(error, Phase::Reader), None))?;
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut relaxed = Originals::new();
    for (ordinal, graph) in prepared.graphs().iter().enumerate() {
        relaxed
            .append(
                graph,
                prepared.definitions(),
                parsed.environment(),
                ordinal,
                &mut meter,
            )
            .map_err(|error| {
                (
                    Decision::Refused(format!("refinement capture: {error:?}")),
                    None,
                )
            })?;
    }
    let original_graph = RealGraph {
        nodes: &original.nodes,
        roots: &original.roots,
        symbols: &original.symbols,
    };
    let relaxed_graph = RealGraph {
        nodes: &relaxed.nodes,
        roots: &relaxed.roots,
        symbols: &relaxed.symbols,
    };
    let receipt = refinement::check(
        &original_graph,
        &relaxed_graph,
        claims,
        limits.work,
        limits.bits,
        &control,
    )
    .map_err(|error| {
        (
            Decision::Refused(format!("refinement schema: {error:?}")),
            None,
        )
    })?;
    let (context, arena, lowered, problem) = lower_prepared(
        &parsed,
        &prepared,
        &control,
        NODE_BUDGET,
        Breakage::Faithful,
    )
    .map_err(|error| (decision_from_pipe(error, Phase::Lowering), None))?;
    let held = Rc::clone(&control);
    let decided = refinement_bound(
        &parsed,
        context,
        arena,
        &lowered,
        &problem,
        claims.len(),
        control,
        pivot_budget,
        Route::Certified,
    );
    complete_refinement(
        &receipt,
        &original_graph,
        &relaxed_graph,
        claims,
        decided,
        &held,
    )
}

fn complete_refinement(
    receipt: &crate::certify::real_relaxation::refinement::SchemaReceipt<'_>,
    original: &crate::certify::real_relaxation::RealGraph<'_>,
    relaxed: &crate::certify::real_relaxation::RealGraph<'_>,
    claims: &[crate::certify::real_relaxation::refinement::Claim],
    decided: (Decision, Option<RealModel>),
    control: &CheckControl,
) -> Result<BoundRefutation, (Decision, Option<RealModel>)> {
    if !matches!(decided.0, Decision::CheckedUnsat) {
        return Err(decided);
    }
    if !receipt.matches(original, relaxed, claims) {
        return Err((
            Decision::Refused("refinement receipt mismatch".into()),
            None,
        ));
    }
    control
        .poll()
        .map_err(|reason| (Decision::Stopped(Phase::Lowering, reason), None))?;
    Ok(BoundRefutation(()))
}

/// `decide_refinement` past the lowering, on `route`.
#[allow(clippy::too_many_arguments)]
pub(super) fn refinement_bound(
    parsed: &super::pipe::Parsed,
    context: crate::term::Context,
    arena: crate::engine::ir::IrArena,
    lowered: &super::Lowered,
    problem: &crate::engine::ir::RealProblem,
    lemmas: usize,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    route: Route,
) -> (Decision, Option<RealModel>) {
    let bound = match binding::bind(parsed, &context, &arena, &lowered.roots, &control) {
        Ok(bound) => bound,
        Err(binding::Unbound::Stopped) => {
            let reason = control
                .poll()
                .err()
                .unwrap_or(crate::check_control::StopReason::Cancelled);
            return (Decision::Stopped(Phase::Lowering, reason), None);
        }
        Err(unbound) => return (Decision::Refused(format!("binding: {unbound:?}")), None),
    };
    let declared: Vec<Declared> = lowered
        .variables
        .iter()
        .map(|variable| Declared {
            name: variable.name.clone(),
            node: variable.node,
            real: variable.sort == RealSyntaxSort::Real,
        })
        .collect();
    let checked = match route {
        Route::Certified => join::check_lowered_refinement_model(
            context.bool_sort(),
            arena,
            &lowered.roots,
            lemmas,
            &declared,
            problem,
            control,
            pivot_budget,
        ),
        Route::Uncertified => join::check_lowered_default_model(
            context.bool_sort(),
            arena,
            &lowered.roots,
            &declared,
            problem,
            control,
            pivot_budget,
            join::SearchPolicy::default(),
        ),
    };
    match checked {
        Ok((decision, model)) => judged(&bound, parsed, decision, model),
        Err(refusal) => (Decision::Refused(format!("join: {refusal:?}")), None),
    }
}

/// A `CheckedSat` stands only with a model on which every assertion as read holds; the model is withheld otherwise.
pub(super) fn judged(
    bound: &binding::Bound,
    parsed: &super::pipe::Parsed,
    decision: Decision,
    model: Option<RealModel>,
) -> (Decision, Option<RealModel>) {
    if !matches!(decision, Decision::CheckedSat) {
        return (decision, model);
    }
    let Some(model) = model else {
        return (
            Decision::Rejected("binding: a sat without its model".to_string()),
            None,
        );
    };
    match bound.falsified(parsed, &model) {
        Ok(None) => (decision, Some(model)),
        Ok(Some(position)) => (
            Decision::Rejected(format!(
                "binding: the model falsifies assertion {position} as read"
            )),
            None,
        ),
        Err(reason) => (Decision::Rejected(format!("binding: {reason}")), None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    const PIVOT_SCRIPT: &str =
        "(declare-const x Real)(declare-const y Real)(declare-const z Real)(declare-const w Real)\
        (assert (>= (- x y) 1))(assert (>= (- x z) 0))(assert (>= (- x w) 0))(check-sat)";

    fn pivot_decision(
        logic: &str,
        route: Route,
        cap: usize,
        control: Rc<CheckControl>,
    ) -> (Decision, Option<RealModel>, Option<Vec<usize>>) {
        let script = format!("(set-logic {logic}){PIVOT_SCRIPT}");
        decide_within_observed_budget(
            &mut script.as_bytes(),
            control,
            usize::MAX,
            route,
            NODE_BUDGET,
            false,
            None,
            FirstAttempt::Bounded(cap),
            false,
            false,
        )
    }

    fn real_value(model: &RealModel, index: usize) -> crate::certify::real_eval::RealRational {
        let position = model.symbol_values[index].unwrap() as usize;
        match &model.values[position] {
            crate::certify::real_eval::RealEvalValue::Real(value) => value.clone(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn disjunctive_chains_require_a_checked_schedule_or_a_join_refutation() {
        for route in [Route::Certified, Route::Uncertified] {
            for (conflicts, optimum) in [
                (
                    "(or (>= (- d a) 2) (>= (- a d) 2))
                  (or (>= (- b c) 3) (>= (- c b) 3))",
                    6,
                ),
                // Both jobs go through the same two machines in order.
                (
                    "(or (>= (- c a) 2) (>= (- a c) 3))
                  (or (>= (- b d) 2) (>= (- d b) 3))",
                    7,
                ),
            ] {
                for limit in [optimum, optimum - 1] {
                    let script = format!(
                        "(set-logic QF_RDL)
                    (declare-const a Real)(declare-const b Real)
                    (declare-const c Real)(declare-const d Real)
                    (declare-const s Real)(declare-const t Real)
                    (assert (and (>= (- a s) 0) (>= (- c s) 0)
                        (>= (- b a) 2) (>= (- d c) 3)
                        (>= (- t b) 3) (>= (- t d) 2)
                        {conflicts}))
                    (assert (<= (- t s) {limit}))(check-sat)"
                    );
                    let (decision, model) = decide_within_model(
                        &mut script.as_bytes(),
                        Rc::new(super::super::tests::control()),
                        usize::MAX,
                        route,
                        NODE_BUDGET,
                    );
                    if limit == optimum {
                        assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
                        assert_eq!(
                            real_value(&model.unwrap(), 5),
                            crate::certify::real_eval::RealRational::parse(&optimum.to_string())
                                .unwrap()
                        );
                    } else {
                        assert!(model.is_none());
                        assert!(
                            matches!(
                                (route, &decision),
                                (Route::Certified, Decision::CheckedUnsat)
                                    | (Route::Uncertified, Decision::UncertifiedUnsat)
                            ),
                            "{decision:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn model_phases_are_enabled_only_for_direct_lra_and_rdl_searches() {
        for route in [Route::Certified, Route::Uncertified] {
            for logic in ["QF_LRA", "QF_RDL"] {
                for relaxed in [false, true] {
                    for allowance in [FirstAttempt::InputSize, FirstAttempt::Unbounded] {
                        let script = format!("(set-logic {logic})(declare-const x Real)(declare-const y Real)(assert (or (>= x 1) (<= x 0)))(assert (= y 0))");
                        let binding = |_: &Parsed, _: &Prepared, _: &CheckControl| {
                            panic!("a satisfying model needs no refutation binding")
                        };
                        let (decision, model, _) = decide_within_observed_budget(
                            &mut script.as_bytes(),
                            Rc::new(super::super::tests::control()),
                            usize::MAX,
                            route,
                            NODE_BUDGET,
                            false,
                            if relaxed { Some(&binding) } else { None },
                            allowance,
                            false,
                            false,
                        );
                        assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
                        let expected = if relaxed { "1" } else { "0" };
                        assert_eq!(
                            real_value(&model.unwrap(), 0),
                            crate::certify::real_eval::RealRational::parse(expected).unwrap()
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn exhausted_lra_retries_a_fresh_bland_model_on_both_routes() {
        for route in [Route::Certified, Route::Uncertified] {
            for cap in [0, 1] {
                let control = Rc::new(super::super::tests::control());
                let (decision, model, support) = pivot_decision("QF_LRA", route, cap, control);
                assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
                let model = model.unwrap();
                assert_eq!(
                    real_value(&model, 0),
                    crate::certify::real_eval::RealRational::parse("1").unwrap()
                );
                assert_eq!(
                    real_value(&model, 1),
                    crate::certify::real_eval::RealRational::parse("0").unwrap()
                );
                assert!(support.is_none());
            }
        }
    }

    #[test]
    fn successful_first_attempts_keep_their_models() {
        for route in [Route::Certified, Route::Uncertified] {
            for (logic, cap) in [("QF_LRA", 100), ("QF_RDL", 100)] {
                let control = Rc::new(super::super::tests::control());
                let (decision, model, _) = pivot_decision(logic, route, cap, control);
                assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
                let model = model.unwrap();
                assert_eq!(
                    real_value(&model, 0),
                    crate::certify::real_eval::RealRational::parse("0").unwrap()
                );
                assert_eq!(
                    real_value(&model, 1),
                    crate::certify::real_eval::RealRational::parse("-1").unwrap()
                );
            }
        }
    }

    #[test]
    fn relaxed_scripts_and_disabled_allowances_keep_least_fill() {
        for route in [Route::Certified, Route::Uncertified] {
            for relaxed in [false, true] {
                let script = format!("(set-logic QF_LRA){PIVOT_SCRIPT}");
                let control = Rc::new(super::super::tests::control());
                let binding = |_: &Parsed, _: &Prepared, _: &CheckControl| Ok(());
                let relaxation: Option<RelaxationBinding<'_>> = relaxed.then_some(&binding);
                let (decision, model, _) = decide_within_observed_budget(
                    &mut script.as_bytes(),
                    control,
                    usize::MAX,
                    route,
                    NODE_BUDGET,
                    false,
                    relaxation,
                    if relaxed {
                        FirstAttempt::Bounded(0)
                    } else {
                        FirstAttempt::Unbounded
                    },
                    false,
                    false,
                );
                assert!(matches!(decision, Decision::CheckedSat), "{decision:?}");
                assert_eq!(
                    real_value(&model.unwrap(), 0),
                    crate::certify::real_eval::RealRational::parse("0").unwrap()
                );
            }
        }
    }

    #[cfg(feature = "certify")]
    #[test]
    fn fresh_retry_supplies_its_checked_unsat_support() {
        let script = "(set-logic QF_LRA)(declare-const x Real)(assert (> x 0))(assert (< x 0))";
        let control = Rc::new(super::super::tests::control());
        let (decision, model, support) = decide_within_observed_budget(
            &mut script.as_bytes(),
            control,
            usize::MAX,
            Route::Certified,
            NODE_BUDGET,
            true,
            None,
            FirstAttempt::Bounded(0),
            false,
            false,
        );
        assert!(matches!(decision, Decision::CheckedUnsat), "{decision:?}");
        assert!(model.is_none());
        let support = support.unwrap();
        assert!(support.contains(&0) && support.contains(&1), "{support:?}");
    }

    #[test]
    fn retry_keeps_the_callers_clock_and_latched_stop() {
        use crate::check_control::StopReason;
        use crate::query::CheckLimits;
        use std::time::Duration;
        for route in [Route::Certified, Route::Uncertified] {
            let run = |stop_at: u64| {
                let polls = Rc::new(Cell::new(0u64));
                let count = polls.clone();
                let control = Rc::new(CheckControl::with_test_clock(
                    &CheckLimits {
                        timeout: Some(Duration::from_secs(1)),
                        ..CheckLimits::default()
                    },
                    move || {
                        count.set(count.get() + 1);
                        if count.get() >= stop_at {
                            Duration::from_secs(2)
                        } else {
                            Duration::ZERO
                        }
                    },
                ));
                let result = pivot_decision("QF_LRA", route, 0, control.clone());
                (result, polls.get(), control)
            };
            let ((decision, _, _), total, _) = run(u64::MAX);
            assert!(matches!(decision, Decision::CheckedSat));
            let ((decision, model, _), _, control) = run(total - 1);
            assert!(
                matches!(decision, Decision::Stopped(_, StopReason::TimedOut)),
                "{decision:?}"
            );
            assert!(model.is_none());
            assert_eq!(control.poll(), Err(StopReason::TimedOut));
        }
    }

    #[test]
    fn zero_lemma_rounds_keep_route_policy_and_original_evaluation() {
        for required in [
            crate::certify::UnsatEvidenceLevel::Trusted,
            crate::certify::UnsatEvidenceLevel::Lemma,
        ] {
            let control = Rc::new(super::super::tests::control());
            let (decision, model) = decide_refinement(
                &mut "(set-logic QF_LRA)".as_bytes(),
                0,
                control.clone(),
                usize::MAX,
                required,
            );
            assert!(matches!(decision, Decision::CheckedSat));
            assert!(model.unwrap().symbols.is_empty());
            let (decision, model) = decide_refinement(
                &mut "(set-logic QF_LRA)(assert false)".as_bytes(),
                0,
                control.clone(),
                usize::MAX,
                required,
            );
            if cfg!(feature = "certify") || required != crate::certify::UnsatEvidenceLevel::Trusted
            {
                assert!(matches!(decision, Decision::CheckedUnsat));
            } else {
                assert!(matches!(decision, Decision::UncertifiedUnsat));
            }
            assert!(model.is_none());

            let text = "(set-logic QF_LRA)(declare-fun p () Bool)(assert p)";
            let parsed = read(&mut text.as_bytes(), &control).unwrap();
            let prepared = prepare(&parsed, &control, NODE_BUDGET).unwrap();
            let (context, arena, lowered, _) = lower_prepared(
                &parsed,
                &prepared,
                &control,
                NODE_BUDGET,
                Breakage::Faithful,
            )
            .unwrap();
            let bound = binding::bind(&parsed, &context, &arena, &lowered.roots, &control).unwrap();
            let (decision, model) =
                decide_refinement(&mut text.as_bytes(), 0, control, usize::MAX, required);
            assert!(matches!(decision, Decision::CheckedSat));
            let mut model = model.unwrap();
            for value in model.values.iter_mut() {
                if let crate::certify::real_eval::RealEvalValue::Boolean(value) = value {
                    *value = false;
                }
            }
            assert!(matches!(
                judged(&bound, &parsed, Decision::CheckedSat, Some(model)),
                (Decision::Rejected(_), None)
            ));
        }
    }

    #[test]
    fn relaxation_binding_guards_both_routes() {
        for route in [Route::Certified, Route::Uncertified] {
            for observe_support in [false, true] {
                let calls = Cell::new(0);
                let binding = |_: &Parsed, _: &Prepared, _: &CheckControl| {
                    calls.set(calls.get() + 1);
                    Err(Decision::Refused("relaxation binding refused".into()))
                };
                let input =
                    "(set-logic QF_LRA)(declare-const x Real)(assert (> x 0))(assert (<= x 0))";
                let (decision, model, _) = decide_within_observed(
                    &mut input.as_bytes(),
                    Rc::new(super::super::tests::control()),
                    usize::MAX,
                    route,
                    NODE_BUDGET,
                    observe_support,
                    Some(&binding),
                );
                assert_eq!(calls.get(), 1, "{route:?}");
                assert!(
                    matches!(decision, Decision::Refused(reason) if reason == "relaxation binding refused")
                );
                assert!(model.is_none());
            }
        }
    }

    #[test]
    fn accepted_relaxation_binding_preserves_either_refutation() {
        for route in [Route::Certified, Route::Uncertified] {
            let calls = Cell::new(0);
            let binding = |_: &Parsed, _: &Prepared, _: &CheckControl| {
                calls.set(calls.get() + 1);
                Ok(())
            };
            let input = "(set-logic QF_LRA)(declare-const x Real)(assert (> x 0))(assert (<= x 0))";
            let (decision, model, _) = decide_within_observed(
                &mut input.as_bytes(),
                Rc::new(super::super::tests::control()),
                usize::MAX,
                route,
                NODE_BUDGET,
                false,
                Some(&binding),
            );
            assert_eq!(calls.get(), 1);
            match route {
                Route::Certified => assert!(matches!(decision, Decision::CheckedUnsat)),
                Route::Uncertified => assert!(matches!(decision, Decision::UncertifiedUnsat)),
            }
            assert!(model.is_none());
        }
    }

    #[test]
    fn relaxation_binding_leaves_sat_on_both_routes() {
        for route in [Route::Certified, Route::Uncertified] {
            let binding = |_: &Parsed, _: &Prepared, _: &CheckControl| {
                panic!("a model does not need a refutation binding")
            };
            let input = "(set-logic QF_LRA)(declare-const x Real)(assert (= x 0))";
            let (decision, model, _) = decide_within_observed(
                &mut input.as_bytes(),
                Rc::new(super::super::tests::control()),
                usize::MAX,
                route,
                NODE_BUDGET,
                false,
                Some(&binding),
            );
            assert!(matches!(decision, Decision::CheckedSat));
            assert!(model.is_some());
        }
    }

    #[test]
    fn unary_minus_of_a_constant_defined_function_folds_by_its_summary() {
        // `f` has a constant summary (-3) but lowers by expanding a body
        // that is arithmetic over another defined function, whose
        // template-mode nodes carry no constant: the expansion is a
        // non-constant `Add` node. Negating `f` must use the prepared
        // constant, not the lowered form.
        for route in [Route::Certified, Route::Uncertified] {
            let sat = "(set-logic QF_LRA)\
                (define-fun g () Real (- 2.0 6.0))\
                (define-fun f () Real (+ g 1.0))\
                (assert (= (- f) 3.0))";
            assert!(
                matches!(
                    decide_on(
                        &mut sat.as_bytes(),
                        Rc::new(super::super::tests::control()),
                        usize::MAX,
                        route
                    ),
                    Decision::CheckedSat
                ),
                "{route:?} sat"
            );
            let unsat = "(set-logic QF_LRA)\
                (define-fun g () Real (- 2.0 6.0))\
                (define-fun f () Real (+ g 1.0))\
                (assert (= (- f) (- 3.0)))";
            let unsat_decision = decide_on(
                &mut unsat.as_bytes(),
                Rc::new(super::super::tests::control()),
                usize::MAX,
                route,
            );
            assert!(
                matches!(
                    unsat_decision,
                    Decision::CheckedUnsat | Decision::UncertifiedUnsat
                ),
                "{route:?} unsat: {unsat_decision:?}"
            );
        }
    }
}

#[cfg(test)]
mod checked_refinement_tests {
    use super::*;
    use crate::certify::real_eval::{RealNode, RealNodeKind, RealRoot, RealSort};
    use crate::certify::real_relaxation::{refinement, RealGraph};
    use crate::query::{CancellationToken, CheckLimits};

    #[test]
    fn checked_refinement_publication_requires_terminal_acceptance_matching_receipt_and_live_control(
    ) {
        let nodes = [RealNode {
            kind: RealNodeKind::BoolLiteral(false),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        }];
        let roots = [RealRoot {
            node: 0,
            position: 0,
        }];
        let original = RealGraph {
            nodes: &nodes,
            roots: &roots,
            symbols: &[],
        };
        let relaxed_nodes = nodes.clone();
        let relaxed_roots = roots;
        let relaxed = RealGraph {
            nodes: &relaxed_nodes,
            roots: &relaxed_roots,
            symbols: &[],
        };
        let control = CheckControl::new(&CheckLimits::default());
        let receipt = refinement::check(&original, &relaxed, &[], 100, 100, &control).unwrap();
        assert!(complete_refinement(
            &receipt,
            &original,
            &relaxed,
            &[],
            (Decision::CheckedUnsat, None),
            &control
        )
        .is_ok());
        for decision in [
            Decision::UncertifiedUnsat,
            Decision::CheckedSat,
            Decision::Refused("terminal refusal".into()),
            Decision::Rejected("terminal rejection".into()),
            Decision::Incomplete("absent terminal contradiction".into()),
        ] {
            assert!(complete_refinement(
                &receipt,
                &original,
                &relaxed,
                &[],
                (decision, None),
                &control
            )
            .is_err());
        }
        let sibling_nodes = relaxed_nodes.clone();
        let sibling = RealGraph {
            nodes: &sibling_nodes,
            roots: &relaxed_roots,
            symbols: &[],
        };
        assert!(complete_refinement(
            &receipt,
            &original,
            &sibling,
            &[],
            (Decision::CheckedUnsat, None),
            &control
        )
        .is_err());
        let cancellation = CancellationToken::new();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation.clone()),
            ..CheckLimits::default()
        });
        cancellation.cancel();
        assert!(matches!(
            complete_refinement(
                &receipt,
                &original,
                &relaxed,
                &[],
                (Decision::CheckedUnsat, None),
                &stopped
            ),
            Err((
                Decision::Stopped(_, crate::check_control::StopReason::Cancelled),
                None
            ))
        ));
    }
}
