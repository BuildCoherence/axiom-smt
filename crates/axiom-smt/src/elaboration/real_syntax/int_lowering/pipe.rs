use std::io::Read;
use std::rc::Rc;

use super::super::file_driver::{read_events, FileFailure, PreparedEvent};
use super::super::lowering::pipe::{read_integer, Parsed, PipeFailure};
use super::super::lowering::{bind_integer, bind_integer_refinement, Bound, Unbound};
use super::super::model::{RealSyntaxLogic, RealSyntaxOutcome};
use super::{lower, original::Originals, Failure, Lowered, Meter, Refusal, RowSource};
use crate::certify::integer_refutation::IntegerReceipt;
use crate::certify::real_eval::{
    evaluate_originals, RealEvalValue, RealEvaluation, RealLimits, RealModel, RealRoots, RealSort,
};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::theory::lra::problem::Problem;
use crate::reader::SExpr;

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    pub(crate) work: usize,
    pub(crate) bits: usize,
    pub(crate) branches: usize,
    pub(crate) pivots: usize,
}

impl Limits {
    pub(crate) fn corpus() -> Self {
        Self {
            work: 20_000_000,
            bits: 1_048_576,
            // Branch and bound has no count of its own: the check's stop control and memory signal end it.
            branches: usize::MAX,
            pivots: 100_000,
        }
    }
}

/// How a relaxation's integer search runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IntegerSearch {
    Ordinary,
    /// Saved SAT phases instead of arithmetic-model preferences, for quantified candidates.
    SavedPhases,
    /// Disequalities split only once the model takes their excluded value: a search for models,
    /// whose refutations come later.
    LazyDisequalities,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    CheckedSat,
    Unsat,
    Refused(Refusal),
    ReaderRefused { kind: String, detail: String },
    Incomplete { stage: &'static str, bound: usize },
    EvaluationIncomplete(crate::certify::real_eval::RealIncomplete),
    Stopped(StopReason),
    Defect(String),
}

impl From<Failure> for Outcome {
    fn from(value: Failure) -> Self {
        match value {
            Failure::Refused(reason) => Self::Refused(reason),
            Failure::Stopped(reason) => Self::Stopped(reason),
            Failure::Incomplete { stage, bound } => Self::Incomplete { stage, bound },
            Failure::Defect(reason) => Self::Defect(reason),
        }
    }
}

pub(super) struct Prepared {
    pub(super) originals: Originals,
    pub(super) lowered: Lowered,
    pub(super) status: Option<String>,
    pub(super) prepared_nodes: usize,
}

pub(crate) struct ResultRow {
    pub(crate) outcome: Outcome,
    pub(crate) raw_answer: &'static str,
    pub(crate) model_verdict: String,
    pub(crate) declared_status: Option<String>,
    pub(crate) assertions: usize,
    pub(crate) prepared_nodes: usize,
    pub(crate) original_nodes: usize,
    pub(crate) integer_variables: u32,
    pub(crate) boolean_variables: u32,
    /// The model the originals were evaluated true on, beside a `CheckedSat` outcome.
    pub(crate) model: Option<RealModel>,
}

#[derive(Default)]
struct CoreObservation {
    checked_unsat: bool,
    seed: Option<Vec<usize>>,
    collect_seed: bool,
}

fn reader_failure<E: Into<Outcome>>(failure: FileFailure<E>) -> Outcome {
    match failure {
        FileFailure::Consumer(failure) => failure.into(),
        FileFailure::Reader(error) => Outcome::ReaderRefused {
            kind: format!("Reader::{:?}", error.kind),
            detail: format!("{error:?}"),
        },
        FileFailure::Preparation(outcome) => match outcome {
            RealSyntaxOutcome::Error(error) => Outcome::ReaderRefused {
                kind: super::super::file_driver::kind_name(&error.kind).into(),
                detail: format!("{error:?}"),
            },
            RealSyntaxOutcome::Stopped(reason) => Outcome::Stopped(reason),
            RealSyntaxOutcome::Incomplete { bound } => Outcome::Incomplete {
                stage: "preparation",
                bound,
            },
            RealSyntaxOutcome::Prepared(_) => Outcome::Defect("prepared graph in failure".into()),
        },
    }
}

type PreparationFailure = (Outcome, Option<String>, usize);

pub(super) fn read_originals(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    meter: &mut Meter<'_>,
) -> Result<(Originals, Option<String>, usize), PreparationFailure> {
    let mut originals = Originals::new();
    let mut queried = false;
    let mut definition_nodes = 0usize;
    let events = read_events(
        input,
        source,
        logic,
        meter.control,
        meter.bound,
        |event, env, defs| {
            meter.take(defs.graph.nodes.len().saturating_sub(definition_nodes))?;
            definition_nodes = defs.graph.nodes.len();
            match event {
                PreparedEvent::Assertion { ordinal, graph } if !queried => {
                    originals.append(&graph, &defs.graph, env, ordinal, meter)?;
                }
                PreparedEvent::CheckSat { assertions } => {
                    if originals.roots.len() != assertions {
                        return Err(Failure::Defect("assertion prefix mismatch".into()));
                    }
                    queried = true;
                }
                PreparedEvent::Definition { id } => {
                    if id >= defs.graph.definitions.len() {
                        return Err(Failure::Defect("definition event identity".into()));
                    }
                }
                _ => {}
            }
            Ok::<(), Failure>(())
        },
    );
    let status = events.stats.status;
    let prepared_nodes = events.stats.nodes;
    if let Err(failure) = events.result {
        return Err((reader_failure(failure), status, prepared_nodes));
    }
    if !queried {
        return Err((
            Outcome::Defect("missing check-sat".into()),
            status,
            prepared_nodes,
        ));
    }
    // The final environments belong to the command walker; the term table owns only reachable values.
    drop(events.environment);
    drop(events.definitions);
    Ok((originals, status, prepared_nodes))
}

pub(super) fn prepare(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    meter: &mut Meter<'_>,
) -> Result<Prepared, (Outcome, Option<String>, usize)> {
    let (originals, status, prepared_nodes) = read_originals(input, source, logic, meter)?;
    let lowered = lower(&originals, meter)
        .map_err(|failure| (failure.into(), status.clone(), prepared_nodes))?;
    Ok(Prepared {
        originals,
        lowered,
        status,
        prepared_nodes,
    })
}

pub(super) fn candidate(
    originals: &Originals,
    lowered: &Lowered,
    integers: &[crate::exact::ExactRational],
    booleans: &[bool],
    meter: &mut Meter<'_>,
) -> Result<RealModel, Failure> {
    for value in integers {
        meter.take(1)?;
        if value.denominator() != crate::exact::ExactInteger::from(1) {
            return Err(Failure::Defect("nonintegral Integer candidate".into()));
        }
        meter.value(value)?;
    }
    let mut values = Vec::new();
    let mut symbol_values = Vec::new();
    for (id, symbol) in originals.symbols.iter().enumerate() {
        meter.take(1)?;
        let id = u32::try_from(id).map_err(|_| Failure::Defect("model symbol capacity".into()))?;
        let value = match symbol.result_sort {
            RealSort::Int => {
                let variable = lowered
                    .integer_symbols
                    .get(&id)
                    .ok_or_else(|| Failure::Defect("Integer symbol binding".into()))?;
                let value = integers
                    .get(usize::try_from(*variable).unwrap())
                    .ok_or_else(|| Failure::Defect("Integer model index".into()))?;
                RealEvalValue::Int(value.numerator().to_rug())
            }
            RealSort::Boolean => {
                let variable = lowered
                    .boolean_symbols
                    .get(&id)
                    .ok_or_else(|| Failure::Defect("Boolean symbol binding".into()))?;
                let value = booleans
                    .get(usize::try_from(*variable).unwrap())
                    .ok_or_else(|| Failure::Defect("Boolean model index".into()))?;
                RealEvalValue::Boolean(*value)
            }
            _ => return Err(Failure::Defect("model symbol sort".into())),
        };
        let value_id = u32::try_from(values.len())
            .map_err(|_| Failure::Defect("model value capacity".into()))?;
        symbol_values.push(Some(value_id));
        values.push(value);
    }
    Ok(RealModel {
        symbols: originals.symbols.clone().into(),
        values: values.into(),
        symbol_values: symbol_values.into(),
        interpretations: vec![None; originals.symbols.len()].into(),
        exceptional: Box::new([]),
    })
}

pub(super) fn validate_candidate(
    originals: &Originals,
    model: &RealModel,
    limits: Limits,
    control: &CheckControl,
) -> Result<String, Outcome> {
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    #[cfg(feature = "test-panic-injection")]
    let raised;
    #[cfg(feature = "test-panic-injection")]
    let model = if crate::panic_injection::arithmetic_model_fault() {
        raised = model.raised();
        &raised
    } else {
        model
    };
    match evaluate_originals(
        &originals.nodes,
        &roots,
        model,
        &RealLimits {
            unique_nodes: limits.work,
            rational_bits: limits.bits,
        },
        control,
    ) {
        RealEvaluation::Decided(verdict) => {
            if verdict.first_false.is_some() || verdict.assertions.iter().any(|truth| !truth) {
                Err(Outcome::Defect(
                    "original assertion false on SAT model".into(),
                ))
            } else {
                control.poll().map_err(Outcome::Stopped)?;
                Ok(format!("{verdict:?}"))
            }
        }
        RealEvaluation::Stopped(reason) => Err(Outcome::Stopped(reason)),
        RealEvaluation::Incomplete(reason) => Err(Outcome::EvaluationIncomplete(reason)),
        RealEvaluation::Rejected(reason) => {
            Err(Outcome::Defect(format!("model rejected: {reason:?}")))
        }
    }
}

pub(super) fn boolean_values(
    first: u32,
    last: u32,
    values: &[crate::exact::ExactRational],
    meter: &mut Meter<'_>,
) -> Result<Vec<bool>, Failure> {
    let mut booleans = Vec::new();
    for variable in first..last {
        meter.take(1)?;
        let value = values
            .get(usize::try_from(variable).unwrap())
            .ok_or_else(|| Failure::Defect("missing Boolean proxy value".into()))?;
        if value == &super::q(0) {
            booleans.push(false);
        } else if value == &super::q(1) {
            booleans.push(true);
        } else {
            return Err(Failure::Defect("non-Boolean proxy value".into()));
        }
    }
    Ok(booleans)
}

/// The assertions as read, bound to the backend `problem`; the outcome to answer when they are not.
pub(super) fn bound(
    bytes: &[u8],
    logic: RealSyntaxLogic,
    originals: &Originals,
    lowered: &Lowered,
    problem: &Problem,
    control: &CheckControl,
) -> Result<(Parsed, Bound), Outcome> {
    let stopped = || Outcome::Stopped(control.poll().err().unwrap_or(StopReason::Cancelled));
    let parsed = match read_integer(&mut &bytes[..], control, logic) {
        Ok(parsed) => parsed,
        Err(PipeFailure::Stopped(reason)) => return Err(Outcome::Stopped(reason)),
        Err(failure) => {
            return Err(Outcome::Refused(Refusal::Unbound(format!(
                "binding: read {failure:?}"
            ))))
        }
    };
    match bind_integer(&parsed, lowered, &originals.symbols, problem, control) {
        Ok(bound) => Ok((parsed, bound)),
        Err(Unbound::Stopped) => Err(stopped()),
        Err(unbound) => Err(Outcome::Refused(Refusal::Unbound(format!(
            "binding: {unbound:?}"
        )))),
    }
}

/// `model`, unless it falsifies an assertion as read.
pub(super) fn judged(
    binding: &Bound,
    parsed: &Parsed,
    model: RealModel,
) -> Result<RealModel, Outcome> {
    match binding.falsified(parsed, &model) {
        Ok(None) => Ok(model),
        Ok(Some(position)) => Err(Outcome::Defect(format!(
            "binding: the model falsifies assertion {position} as read"
        ))),
        Err(reason) => Err(Outcome::Defect(format!("binding: {reason}"))),
    }
}

/// The build's route: certified with the `certify` feature, uncertified
/// without it.
pub(crate) fn run(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
) -> ResultRow {
    run_mode(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        None,
        None,
        None,
    )
}

pub(crate) fn run_script(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    limits: Limits,
    rewrite: &super::RewriteSession,
) -> ResultRow {
    run_mode_with_full(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        None,
        None,
        None,
        None,
        Some(rewrite),
        None,
        IntegerSearch::Ordinary,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_incremental(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    limits: Limits,
    rewrite: Option<&super::RewriteSession>,
    previous: Option<&RealModel>,
    preparation: &mut super::IncrementalPreparation,
) -> ResultRow {
    run_mode_with_full(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        None,
        None,
        None,
        None,
        rewrite,
        Some(IncrementalCheck {
            previous,
            preparation,
        }),
        IntegerSearch::Ordinary,
    )
}

/// Binds the parsed originals of a relaxation to the originals it relaxes before its
/// refutation publishes.
pub(in super::super) type RelaxationBinding<'a> =
    &'a dyn Fn(&Originals, &CheckControl) -> Result<(), Failure>;

/// The build's route on a relaxation: a refutation publishes only after `binding`, when one is
/// given, accepts the parsed originals.
pub(in super::super) fn run_relaxation(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
    binding: Option<RelaxationBinding<'_>>,
) -> ResultRow {
    run_relaxation_with_preparation(input, source, logic, control, limits, binding, None)
}

/// `run_relaxation` searching for a model: disequalities split only once the model takes their
/// excluded value, so a refutation can come later.
pub(in super::super) fn propose_relaxation(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
) -> ResultRow {
    run_mode_with_full(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        None,
        None,
        None,
        None,
        None,
        None,
        IntegerSearch::LazyDisequalities,
    )
}

/// Reuses preparation while preserving the caller's current relaxation binding.
pub(in super::super) fn run_relaxation_with_preparation(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    limits: Limits,
    binding: Option<RelaxationBinding<'_>>,
    preparation: Option<&mut super::IncrementalPreparation>,
) -> ResultRow {
    run_mode_with_full(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        None,
        binding,
        None,
        None,
        None,
        preparation.map(|preparation| IncrementalCheck {
            previous: None,
            preparation,
        }),
        IntegerSearch::Ordinary,
    )
}

pub(crate) fn run_for_core(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
    collect_seed: bool,
) -> (ResultRow, bool, Option<Vec<usize>>) {
    let mut observation = CoreObservation {
        collect_seed,
        ..CoreObservation::default()
    };
    let row = run_mode(
        input,
        source,
        logic,
        control,
        limits,
        !cfg!(feature = "certify"),
        Some(&mut observation),
        None,
        None,
    );
    (row, observation.checked_unsat, observation.seed)
}

#[cfg(any(test, not(feature = "certify")))]
pub(crate) fn run_default(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
) -> ResultRow {
    run_mode(
        input, source, logic, control, limits, true, None, None, None,
    )
}

fn bound_unsat(
    binding: Option<RelaxationBinding<'_>>,
    originals: &Originals,
    control: &CheckControl,
) -> Outcome {
    match binding.map_or(Ok(()), |binding| binding(originals, control)) {
        Ok(()) => Outcome::Unsat,
        Err(failure) => failure.into(),
    }
}

pub(crate) fn run_refinement(
    input: &mut impl Read,
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    control: std::rc::Rc<CheckControl>,
    required: UnsatEvidenceLevel,
) -> (ResultRow, Option<UnsatEvidenceLevel>) {
    run_refinement_mode(input, logic, lemmas, control, required, None)
}

pub(crate) fn run_quantified_candidate(
    input: &mut impl Read,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> ResultRow {
    let mut observation = CoreObservation::default();
    run_mode_with_full(
        input,
        "quantified candidate",
        logic,
        control,
        Limits::corpus(),
        false,
        Some(&mut observation),
        None,
        Some(&[]),
        None,
        None,
        None,
        IntegerSearch::SavedPhases,
    )
}

pub(crate) fn run_refinement_incremental(
    input: &mut impl Read,
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    control: Rc<CheckControl>,
    required: UnsatEvidenceLevel,
    preparation: &mut super::IncrementalPreparation,
) -> (ResultRow, Option<UnsatEvidenceLevel>) {
    run_refinement_mode(input, logic, lemmas, control, required, Some(preparation))
}

fn run_refinement_mode(
    input: &mut impl Read,
    logic: RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    control: Rc<CheckControl>,
    required: UnsatEvidenceLevel,
    preparation: Option<&mut super::IncrementalPreparation>,
) -> (ResultRow, Option<UnsatEvidenceLevel>) {
    let mut observation = CoreObservation::default();
    let default = !cfg!(feature = "certify") && required == UnsatEvidenceLevel::Trusted;
    let row = run_mode_with_full(
        input,
        "refinement",
        logic,
        control,
        Limits::corpus(),
        default,
        Some(&mut observation),
        None,
        Some(lemmas),
        None,
        None,
        preparation.map(|preparation| IncrementalCheck {
            previous: None,
            preparation,
        }),
        IntegerSearch::Ordinary,
    );
    let level = matches!(row.outcome, Outcome::Unsat).then_some(if observation.checked_unsat {
        UnsatEvidenceLevel::Lemma
    } else {
        UnsatEvidenceLevel::Trusted
    });
    (row, level)
}

struct FullObservation<'a> {
    binding: Rc<()>,
    receipt: Option<IntegerReceipt>,
    support: Option<Vec<usize>>,
    nonlinear: Option<nonlinear_refutation::Request<'a>>,
}

#[path = "nonlinear_refutation.rs"]
mod nonlinear_refutation;
pub(in crate::elaboration::real_syntax) use nonlinear_refutation::run_nonlinear_refinement;

pub(crate) fn run_refinement_full(
    input: &mut impl Read,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    binding: Rc<()>,
) -> (ResultRow, Option<IntegerReceipt>, Option<Vec<usize>>) {
    let mut full = FullObservation {
        binding,
        receipt: None,
        support: None,
        nonlinear: None,
    };
    let row = run_mode_with_full(
        input,
        "refinement",
        logic,
        control.clone(),
        Limits::corpus(),
        false,
        None,
        None,
        Some(&[]),
        Some(&mut full),
        None,
        None,
        IntegerSearch::Ordinary,
    );
    finish_full(row, full, &control)
}

fn finish_full(
    mut row: ResultRow,
    full: FullObservation<'_>,
    control: &CheckControl,
) -> (ResultRow, Option<IntegerReceipt>, Option<Vec<usize>>) {
    if matches!(row.outcome, Outcome::Unsat) {
        if let Err(reason) = control.poll() {
            row.outcome = Outcome::Stopped(reason);
        } else if !full
            .receipt
            .as_ref()
            .is_some_and(|receipt| receipt.verifies(&full.binding, control))
            || full.support.is_none()
        {
            row.outcome = Outcome::Defect("missing or invalid integer receipt".into());
        }
    }
    if matches!(row.outcome, Outcome::Unsat) {
        (row, full.receipt, full.support)
    } else {
        (row, None, None)
    }
}

fn full_support(
    positions: &[usize],
    sources: &[RowSource],
    originals: usize,
    control: &CheckControl,
) -> Result<Vec<usize>, Outcome> {
    let mut support = Vec::new();
    for &position in positions {
        control.poll().map_err(Outcome::Stopped)?;
        match sources.get(position) {
            Some(RowSource::Root(position)) if *position < originals => support.push(*position),
            Some(RowSource::Definition) => {}
            _ => return Err(Outcome::Defect("invalid integer receipt support".into())),
        }
    }
    support.sort_unstable();
    support.dedup();
    Ok(support)
}

#[allow(clippy::too_many_arguments)]
fn run_mode(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: std::rc::Rc<CheckControl>,
    limits: Limits,
    default: bool,
    observation: Option<&mut CoreObservation>,
    binding: Option<RelaxationBinding<'_>>,
    lemmas: Option<&[Vec<SExpr>]>,
) -> ResultRow {
    run_mode_with_full(
        input,
        source,
        logic,
        control,
        limits,
        default,
        observation,
        binding,
        lemmas,
        None,
        None,
        None,
        IntegerSearch::Ordinary,
    )
}

struct IncrementalCheck<'a> {
    previous: Option<&'a RealModel>,
    preparation: &'a mut super::IncrementalPreparation,
}

#[allow(clippy::too_many_arguments)]
fn run_mode_with_full(
    input: &mut impl Read,
    source: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    limits: Limits,
    default: bool,
    mut observation: Option<&mut CoreObservation>,
    binding: Option<RelaxationBinding<'_>>,
    lemmas: Option<&[Vec<SExpr>]>,
    mut full: Option<&mut FullObservation<'_>>,
    rewrite: Option<&super::RewriteSession>,
    mut incremental: Option<IncrementalCheck<'_>>,
    integer_search: IntegerSearch,
) -> ResultRow {
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut row = ResultRow {
        outcome: Outcome::Defect("unstarted".into()),
        raw_answer: "none",
        model_verdict: "not-run".into(),
        declared_status: None,
        assertions: 0,
        prepared_nodes: 0,
        original_nodes: 0,
        integer_variables: 0,
        boolean_variables: 0,
        model: None,
    };
    let mut bytes = Vec::new();
    if let Err(error) = input.read_to_end(&mut bytes) {
        row.outcome = Outcome::ReaderRefused {
            kind: "Reader::Io".into(),
            detail: error.to_string(),
        };
        return row;
    }
    let preparation = match lemmas {
        Some(lemmas) => match incremental.as_mut() {
            Some(state) => state
                .preparation
                .prepare_refinement(&bytes, logic, lemmas, &mut meter),
            None => super::refinement::prepare(&bytes, logic, lemmas, &mut meter)
                .map(Rc::new)
                .map_err(|error| (error.into(), None, 0)),
        },
        None => match incremental.as_mut() {
            Some(state) => {
                state
                    .preparation
                    .prepare(&mut bytes.as_slice(), source, logic, &mut meter)
            }
            None => prepare(&mut bytes.as_slice(), source, logic, &mut meter).map(Rc::new),
        },
    };
    let prepared = match preparation {
        Ok(prepared) => prepared,
        Err((outcome, status, nodes)) => {
            row.outcome = outcome;
            row.declared_status = status;
            row.prepared_nodes = nodes;
            return row;
        }
    };
    let Prepared {
        originals,
        lowered,
        status,
        prepared_nodes,
    } = &*prepared;
    row.declared_status = status.clone();
    row.prepared_nodes = *prepared_nodes;
    row.original_nodes = originals.nodes.len();
    row.assertions = originals.roots.len();
    row.integer_variables = lowered.input.integer_variables;
    row.boolean_variables = lowered.input.boolean_variables;

    let problem = match super::backend::problem(lowered, &mut meter) {
        Ok(problem) => problem,
        Err(failure) => {
            row.outcome = failure.into();
            return row;
        }
    };
    // The backend problem must state the assertions as read before any check reads it.
    let binding_result = if let Some(lemmas) = lemmas {
        read_integer(&mut bytes.as_slice(), &control, logic)
            .map_err(|error| {
                Outcome::Refused(Refusal::Unbound(format!("refinement read: {error:?}")))
            })
            .and_then(|parsed| {
                bind_integer_refinement(
                    &parsed,
                    lemmas,
                    lowered,
                    &originals.symbols,
                    &problem,
                    &super::backend::sources(lowered),
                    &control,
                )
                .map(|binding| (parsed, binding))
                .map_err(|error| match error {
                    Unbound::Stopped => {
                        Outcome::Stopped(control.poll().err().unwrap_or(StopReason::Cancelled))
                    }
                    other => Outcome::Refused(Refusal::Unbound(format!("binding: {other:?}"))),
                })
            })
    } else {
        bound(&bytes, logic, originals, lowered, &problem, &control)
    };
    let (parsed, read_binding) = match binding_result {
        Ok(bound) => bound,
        Err(outcome) => {
            row.outcome = outcome;
            return row;
        }
    };
    if let Some(request) = full.as_mut().and_then(|full| full.nonlinear.take()) {
        return request.run(
            row,
            prepared,
            problem,
            parsed,
            read_binding,
            control,
            limits,
        );
    }
    let previous = incremental.as_ref().and_then(|state| state.previous);
    let seed = if previous.is_none() && logic == RealSyntaxLogic::QfIdl {
        super::model_seed::colouring::propose(originals, limits, &control)
            .or_else(|| super::model_seed::cyclic::propose(originals, lowered, limits, &control))
            .or_else(|| super::model_seed::parallel::propose(originals, lowered, limits, &control))
    } else if previous.is_none() && logic == RealSyntaxLogic::QfLia && lemmas.is_none() {
        super::model_seed::dense::propose(originals, lowered, limits, &control)
            .or_else(|| super::model_seed::sums::propose(originals, lowered, limits, &control))
            .or_else(|| super::model_seed::digits::propose(originals, lowered, limits, &control))
            .or_else(|| super::model_seed::tropical::propose(originals, lowered, limits, &control))
    } else {
        None
    };
    if let Some(previous) = previous.or(seed.as_ref()) {
        match super::model_seed::try_model(
            originals,
            &parsed,
            &read_binding,
            previous,
            limits,
            &mut meter,
        ) {
            Ok(Some((model, verdict))) => {
                row.raw_answer = "sat";
                row.model_verdict = verdict;
                row.model = Some(model);
                row.outcome = Outcome::CheckedSat;
                return row;
            }
            Ok(None) => {}
            Err(outcome) => {
                row.outcome = outcome;
                return row;
            }
        }
    }
    // Only ordinary, source-bound integer checks can use a capacity proof.
    // Core extraction, refinements and Full receipts retain their own routes.
    if logic == RealSyntaxLogic::QfIdl
        && full.is_none()
        && observation.is_none()
        && lemmas.is_none()
        && binding.is_none()
        && super::overload::checked(&lowered.input, &problem, limits, &control)
    {
        row.raw_answer = "unsat";
        row.outcome = bound_unsat(binding, originals, &control);
        return row;
    }
    let mut raced_original = None;
    if rewrite.is_some()
        && full.is_none()
        && lemmas.is_none()
        && binding.is_none()
        && observation.is_none()
        && matches!(logic, RealSyntaxLogic::QfLia | RealSyntaxLogic::QfIdl)
    {
        if let Some(session) = rewrite.filter(|session| !session.disabled()) {
            use crate::engine::theory::lra::integer_join::{
                CheckedIntegerSearch, NativeIntegerSearch,
            };
            let mut native = NativeIntegerSearch::new(&problem, limits.branches, limits.pivots);
            let mut checked = CheckedIntegerSearch::new(&problem, limits.branches, limits.pivots);
            if let Some(state) = incremental.as_mut() {
                session.enable_preparation();
                let preparation = std::mem::replace(
                    &mut state.preparation.backend,
                    integer_join::IntegerPreparation::new(),
                );
                if default {
                    native = NativeIntegerSearch::with_preparation(
                        &problem,
                        limits.branches,
                        limits.pivots,
                        preparation,
                    );
                } else {
                    checked = CheckedIntegerSearch::with_preparation(
                        &problem,
                        limits.branches,
                        limits.pivots,
                        preparation,
                    );
                }
            }
            let attempt = super::rewrite_search::race_attempt(
                originals,
                &parsed,
                &read_binding,
                &control,
                limits,
                session,
                |child| {
                    if default {
                        native.advance(child)
                    } else {
                        checked.advance(child)
                    }
                },
            );
            if let Some(state) = incremental.as_mut() {
                state.preparation.backend = if default {
                    native.into_preparation()
                } else {
                    checked.into_preparation()
                };
            }
            match attempt {
                super::rewrite_search::Attempt::Sat { model, verdict } => {
                    row.raw_answer = "sat";
                    row.model_verdict = verdict;
                    row.model = Some(model);
                    row.outcome = Outcome::CheckedSat;
                    return row;
                }
                super::rewrite_search::Attempt::Unsat => {
                    if let Err(reason) = control.poll() {
                        row.outcome = Outcome::Stopped(reason);
                        return row;
                    }
                    row.raw_answer = "unsat";
                    row.outcome = Outcome::Unsat;
                    return row;
                }
                super::rewrite_search::Attempt::Stopped(reason) => {
                    row.outcome = Outcome::Stopped(reason);
                    return row;
                }
                super::rewrite_search::Attempt::Original(answer) => raced_original = Some(answer),
                super::rewrite_search::Attempt::Fallback => {}
            }
        }
    }
    use crate::engine::theory::lra::integer_join::{self, JoinAnswer, JoinBudget};
    // Congruence lemmas can introduce many argument disequalities. When
    // lemma groups outnumber the original assertions, defer splits until
    // the model equates those arguments. Keep ordinary branching on sparse
    // refinements, where the original constraints drive the search.
    let integer_search = if integer_search == IntegerSearch::Ordinary
        && lemmas.is_some_and(|groups| groups.len() > originals.roots.len())
    {
        IntegerSearch::LazyDisequalities
    } else {
        integer_search
    };
    let (answer, support) = if let Some(answer) = raced_original {
        (answer, None)
    } else if let Some(full) = full.as_ref() {
        (
            integer_join::check_integer_full(
                &problem,
                control.clone(),
                limits.branches,
                limits.pivots,
                full.binding.clone(),
            ),
            None,
        )
    } else if let Some(state) = incremental.as_mut() {
        (
            state.preparation.backend.check(
                &problem,
                control.clone(),
                limits.branches,
                limits.pivots,
                default,
            ),
            None,
        )
    } else if default {
        let check = if integer_search == IntegerSearch::LazyDisequalities {
            integer_join::check_integer_default_lazily
        } else {
            integer_join::check_integer_default
        };
        (
            check(&problem, control.clone(), limits.branches, limits.pivots),
            None,
        )
    } else if integer_search == IntegerSearch::SavedPhases {
        (
            integer_join::check_integer_saved_phases(
                &problem,
                control.clone(),
                limits.branches,
                limits.pivots,
            ),
            None,
        )
    } else if observation.as_ref().is_some_and(|entry| entry.collect_seed) {
        integer_join::check_integer_for_core(
            &problem,
            control.clone(),
            limits.branches,
            limits.pivots,
        )
    } else {
        let check = if integer_search == IntegerSearch::LazyDisequalities {
            integer_join::check_integer_lazily
        } else {
            integer_join::check_integer
        };
        (
            check(&problem, control.clone(), limits.branches, limits.pivots),
            None,
        )
    };
    row.raw_answer = match answer.raw {
        crate::engine::sat::SolveResult::Sat => "sat",
        crate::engine::sat::SolveResult::Unsat => "unsat",
        crate::engine::sat::SolveResult::Unknown => "unknown",
    };
    row.outcome = match answer.answer {
        JoinAnswer::CheckedSat { values } | JoinAnswer::DefaultSat { values } => {
            let booleans = match boolean_values(
                lowered.input.integer_variables,
                problem.variables,
                &values,
                &mut meter,
            ) {
                Ok(values) => values,
                Err(failure) => {
                    row.outcome = failure.into();
                    return row;
                }
            };
            match candidate(originals, lowered, &values, &booleans, &mut meter) {
                Err(failure) => failure.into(),
                Ok(model) => match validate_candidate(originals, &model, limits, &control) {
                    Ok(verdict) => match judged(&read_binding, &parsed, model) {
                        Ok(model) => {
                            row.model_verdict = verdict;
                            row.model = Some(model);
                            Outcome::CheckedSat
                        }
                        Err(outcome) => outcome,
                    },
                    Err(outcome) => outcome,
                },
            }
        }
        JoinAnswer::CheckedUnsat => {
            if full.is_some() {
                row.outcome = Outcome::Defect("integer refutation lacks Full receipt".into());
                return row;
            }
            if let Some(observation) = observation.as_mut() {
                observation.checked_unsat = true;
                observation.seed = support.and_then(|positions| {
                    let first = lowered
                        .input
                        .assertions
                        .len()
                        .checked_sub(lowered.original_roots.len())?;
                    positions
                        .into_iter()
                        .map(|position| {
                            position
                                .checked_sub(first)
                                .filter(|&position| position < originals.roots.len())
                        })
                        .collect()
                });
            }
            bound_unsat(binding, originals, &control)
        }
        JoinAnswer::FullUnsat { receipt } => {
            let Some(full) = full.as_mut() else {
                row.outcome = Outcome::Defect("unexpected integer receipt".into());
                return row;
            };
            if !receipt.verifies(&full.binding, &control) {
                row.outcome = match control.poll() {
                    Err(reason) => Outcome::Stopped(reason),
                    Ok(()) => Outcome::Defect("invalid integer receipt binding".into()),
                };
                return row;
            }
            let support = match full_support(
                receipt.support(),
                &super::backend::sources(lowered),
                originals.roots.len(),
                &control,
            ) {
                Ok(support) => support,
                Err(outcome) => {
                    row.outcome = outcome;
                    return row;
                }
            };
            let outcome = bound_unsat(binding, originals, &control);
            if matches!(outcome, Outcome::Unsat) {
                full.receipt = Some(receipt);
                full.support = Some(support);
            }
            outcome
        }
        JoinAnswer::DefaultUnsat => {
            #[cfg(not(feature = "certify"))]
            {
                bound_unsat(binding, originals, &control)
            }
            #[cfg(feature = "certify")]
            {
                Outcome::Defect("uncertified integer UNSAT in certifying route".into())
            }
        }
        JoinAnswer::Stopped(reason) => Outcome::Stopped(reason),
        JoinAnswer::Incomplete { detail } => {
            row.model_verdict = detail;
            let (stage, bound) = match answer.budget {
                Some(JoinBudget::Branches(bound)) => ("integer-branches", bound),
                Some(JoinBudget::Pivots(bound)) => ("rational-pivots", bound),
                None => ("checked-pipeline", limits.work),
            };
            Outcome::Incomplete { stage, bound }
        }
        JoinAnswer::Defect(reason) => Outcome::Defect(reason),
    };
    row
}

#[cfg(test)]
#[path = "pipe_publication_tests.rs"]
mod publication_tests;

#[cfg(test)]
mod full_tests {
    include!("pipe_full_tests.rs");

    #[test]
    fn full_publication_refuses_missing_or_mismatched_authority() {
        let source = "(set-logic QF_LIA)(assert false)(check-sat)";
        for alteration in 0..3 {
            let control = control();
            let mut full = FullObservation {
                binding: Rc::new(()),
                receipt: None,
                support: None,
                nonlinear: None,
            };
            let row = run_mode_with_full(
                &mut source.as_bytes(),
                "test",
                RealSyntaxLogic::QfLia,
                control.clone(),
                Limits::corpus(),
                false,
                None,
                None,
                Some(&[]),
                Some(&mut full),
                None,
                None,
                IntegerSearch::Ordinary,
            );
            assert_eq!(row.outcome, Outcome::Unsat);
            assert!(full.receipt.is_some());
            match alteration {
                0 => full.receipt = None,
                1 => full.binding = Rc::new(()),
                2 => full.support = None,
                _ => unreachable!(),
            }
            let (row, receipt, support) = finish_full(row, full, &control);
            assert!(matches!(row.outcome, Outcome::Defect(_)));
            assert!(receipt.is_none());
            assert!(support.is_none());
        }
    }
}
