use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{Read, Write};
use std::time::Duration;

use super::*;
use crate::certify::bitblast::{check_bit_blast, BitBlast, BitRoot, BitWire, WireLit};
use crate::certify::bitblast_compare::{check_bv_op_circuit_controlled, CompareError};
use crate::certify::bitblast_ops::{check_bv_op, BvOp, BvOpError, BvOpRecord, BvResult};
use crate::engine::aig::{AigBudget, AigError};
use crate::engine::bv_compose::{
    check_compiled, compile_bv, decide_bv_with_limits, BvOutcome, Candidate, CompiledBv,
    ComposeError, ComposeLimits, Metrics,
};
#[cfg(feature = "certify")]
use crate::engine::bv_preprocess::decide_preprocessed_profiled;
#[cfg(not(feature = "certify"))]
use crate::engine::bv_preprocess::decide_preprocessed_with_limits;
use crate::engine::ir::{BvProblem, IrKind};
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

#[derive(Debug, Clone, Eq, PartialEq)]
pub(super) enum Admission {
    Width(u32),
    Kind(IrKind),
    WordIte,
    Operation { kind: IrKind, reason: BvOpError },
    Source(BvError),
    Check(ComposeError),
}

#[derive(Debug)]
pub(super) enum PipeFailure {
    Reader(String),
    Preparation(super::super::Failure),
    Lowering(Failure),
    NotAdmittedToday(Admission),
    Check(ComposeError),
    Stopped(StopReason),
    Certificate {
        reason: crate::engine::encode::bv_terminal::Reason,
        metrics: Box<Metrics>,
    },
    #[cfg(feature = "certify")]
    Measured {
        failure: Box<PipeFailure>,
        metrics: Box<Metrics>,
    },
    Incomplete,
    Budget(ComposeError),
    Model(String),
}

pub(super) struct Input {
    pub(super) environment: Environment,
    pub(super) graphs: Vec<Prepared>,
}

pub(super) fn read(
    input: &mut impl Read,
    control: &CheckControl,
    budget: usize,
) -> Result<Input, PipeFailure> {
    let mut reader = FormReader::new("input.smt2");
    let mut environment = Environment::default();
    let mut census = super::super::driver::Census::default();
    let mut graphs = Vec::new();
    let mut buffer = vec![0; 64 * 1024];
    loop {
        control.poll().map_err(PipeFailure::Stopped)?;
        match reader
            .next_form()
            .map_err(|error| PipeFailure::Reader(format!("{error:?}")))?
        {
            ReadOutcome::Item(form) => {
                if let Some(graph) = super::super::driver::command(
                    form,
                    &mut environment,
                    &mut census,
                    control,
                    budget,
                )
                .map_err(PipeFailure::Preparation)?
                {
                    graphs.push(graph);
                }
            }
            ReadOutcome::Eof => {
                return Ok(Input {
                    environment,
                    graphs,
                })
            }
            ReadOutcome::NeedMore => {
                let count = input
                    .read(&mut buffer)
                    .map_err(|error| PipeFailure::Reader(error.to_string()))?;
                if count == 0 {
                    reader.finish();
                } else {
                    reader
                        .feed(&buffer[..count])
                        .map_err(|error| PipeFailure::Reader(format!("{error:?}")))?;
                }
            }
        }
    }
}

pub(super) fn budget() -> AigBudget {
    AigBudget::CONTROLLED
}

fn source_error(error: BvError, arena: &IrArena) -> PipeFailure {
    let reason = match error {
        BvError::UnsupportedWidth(width) => Admission::Width(width),
        BvError::UnsupportedNode(id) => match arena.view(id) {
            Ok(view) => Admission::Kind(view.kind),
            Err(_) => Admission::Source(error),
        },
        BvError::Ir(IrError::SortMismatch { .. }) => Admission::WordIte,
        _ => Admission::Source(error),
    };
    PipeFailure::NotAdmittedToday(reason)
}

fn compose_error(error: ComposeError, arena: &IrArena) -> PipeFailure {
    let error = match error {
        ComposeError::ArityMismatch {
            node,
            expected,
            got,
        } => ComposeError::FirstLayer(node, BvOpError::ArityMismatch { expected, got }),
        error => error,
    };
    match error {
        error @ ComposeError::SourceChanged => PipeFailure::Check(error),
        ComposeError::Stopped(reason) => PipeFailure::Stopped(reason),
        ComposeError::Lower(AigError::Stopped(reason)) => PipeFailure::Stopped(reason),
        error @ ComposeError::Lower(AigError::Exhausted { .. }) => PipeFailure::Budget(error),
        ComposeError::IncompleteSolver => PipeFailure::Incomplete,
        error @ (ComposeError::NodeBudget { .. }
        | ComposeError::ModelNodeBudget { .. }
        | ComposeError::ModelIncomplete { .. }) => PipeFailure::Budget(error),
        error @ ComposeError::Compare(
            _,
            crate::certify::bitblast_compare::CompareError::Work(_),
        ) => PipeFailure::Budget(error),
        error @ (ComposeError::ValueMismatch(_)
        | ComposeError::RootFalse(_)
        | ComposeError::EvaluatorArtifact { .. }
        | ComposeError::GateCheck(_)
        | ComposeError::BindingRejected(_)
        | ComposeError::RootNormalization(_)
        | ComposeError::PayloadChanged
        | ComposeError::OperationBindingChanged
        | ComposeError::Compare(
            _,
            crate::certify::bitblast_compare::CompareError::ResultMismatch { .. },
        )
        | ComposeError::FirstLayer(_, BvOpError::WordMismatch { .. })
        | ComposeError::FirstLayer(_, BvOpError::PredicateMismatch { .. })) => {
            PipeFailure::Check(error)
        }
        ComposeError::UnsupportedNode(id) => match arena.view(id) {
            Ok(view) => PipeFailure::NotAdmittedToday(Admission::Kind(view.kind)),
            Err(_) => {
                PipeFailure::NotAdmittedToday(Admission::Check(ComposeError::UnsupportedNode(id)))
            }
        },
        ComposeError::FirstLayer(id, reason) => match arena.view(id) {
            Ok(view) => PipeFailure::NotAdmittedToday(Admission::Operation {
                kind: view.kind,
                reason,
            }),
            Err(_) => PipeFailure::NotAdmittedToday(Admission::Check(ComposeError::FirstLayer(
                id, reason,
            ))),
        },
        error => PipeFailure::NotAdmittedToday(Admission::Check(error)),
    }
}

pub(super) fn compile(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(IrArena, Lowered, BvProblem), PipeFailure> {
    let (arena, lowered, problem) = source_problem(input, control, node_budget)?;
    compile_bv(&problem, &budget(), control).map_err(|error| compose_error(error, &arena))?;
    Ok((arena, lowered, problem))
}

fn source_problem(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(IrArena, Lowered, BvProblem), PipeFailure> {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort())
        .map_err(|error| PipeFailure::Lowering(error.into()))?;
    let lowered = lower(
        &input.graphs,
        &input.environment,
        &mut context,
        &mut arena,
        control,
        node_budget,
    )
    .map_err(PipeFailure::Lowering)?;
    control.poll().map_err(PipeFailure::Stopped)?;
    let problem = arena
        .freeze_bv_problem(&lowered.roots)
        .map_err(|error| source_error(error, &arena))?;
    Ok((arena, lowered, problem))
}

pub(super) fn model(candidate: &Candidate, lowered: &Lowered) -> Result<String, PipeFailure> {
    model_controlled(
        candidate,
        lowered,
        &CheckControl::new(&CheckLimits::default()),
    )
}

fn model_controlled(
    candidate: &Candidate,
    lowered: &Lowered,
    control: &CheckControl,
) -> Result<String, PipeFailure> {
    let nodes: HashMap<_, _> = candidate
        .nodes
        .iter()
        .map(|node| (node.source, node))
        .collect();
    let mut text = String::new();
    for variable in &lowered.variables {
        control.poll().map_err(PipeFailure::Stopped)?;
        let value = nodes.get(&variable.node);
        let literal = match variable.sort {
            Sort::Array(_) | Sort::Uninterpreted(_) => {
                return Err(PipeFailure::Model(variable.name.clone()))
            }
            Sort::Bool => {
                if value.is_some_and(|node| node.width.is_some() || node.bits.len() != 1) {
                    return Err(PipeFailure::Model(variable.name.clone()));
                }
                if value.is_some_and(|node| node.bits[0]) {
                    "true".into()
                } else {
                    "false".into()
                }
            }
            Sort::BitVector(width) => {
                if value.is_some_and(|node| {
                    node.width != Some(width.get())
                        || node.bits.len() != usize::try_from(width.get()).unwrap()
                }) {
                    return Err(PipeFailure::Model(variable.name.clone()));
                }
                if let Some(value) = value {
                    let mut literal = String::from("#b");
                    for (index, &bit) in value.bits.iter().rev().enumerate() {
                        if index.is_multiple_of(256) {
                            control.poll().map_err(PipeFailure::Stopped)?;
                        }
                        literal.push(if bit { '1' } else { '0' });
                    }
                    literal
                } else {
                    format!("(_ bv0 {})", width.get())
                }
            }
        };
        text.push_str(&format!("(assert (= |{}| {literal}))", variable.name));
    }
    control.poll().map_err(PipeFailure::Stopped)?;
    Ok(text)
}

pub(super) fn answer(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(String, String), PipeFailure> {
    answer_profiled(input, control, node_budget).map(|(state, model, _)| (state, model))
}

fn requested_budget() -> AigBudget {
    let mut budget = budget();
    for (name, value) in [
        ("BV_WIDE_AIG_VARS", &mut budget.max_vars),
        ("BV_WIDE_AIG_CLAUSES", &mut budget.max_clauses),
        ("BV_WIDE_AIG_WORK", &mut budget.max_work),
    ] {
        if let Ok(requested) = std::env::var(name) {
            *value = requested.parse().expect("request budget");
        }
    }
    budget
}

fn answer_profiled(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(String, String, Metrics), PipeFailure> {
    let budget = requested_budget();
    let mut limits = ComposeLimits::for_budget(&budget);
    limits.max_nodes = limits.max_nodes.min(node_budget);
    if let Ok(work) = std::env::var("BV_WIDE_COMPARE_WORK") {
        limits.compare_work = work.parse().expect("compare budget");
    }
    if let Ok(nodes) = std::env::var("BV_WIDE_MODEL_NODES") {
        limits.model_nodes = nodes.parse().expect("model budget");
    }
    answer_with_limits(input, control, node_budget, &budget, &limits)
}

fn answer_with_limits(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
    budget: &AigBudget,
    limits: &ComposeLimits,
) -> Result<(String, String, Metrics), PipeFailure> {
    let (arena, lowered, problem) = source_problem(input, control, node_budget)?;
    #[cfg(feature = "certify")]
    let (outcome, metrics) = if std::env::var("BV_LOWER_NO_PREPROCESS").is_ok() {
        let started = std::time::Instant::now();
        let (result, mut metrics) = match decide_bv_with_limits(&problem, budget, limits, control) {
            Ok((outcome, metrics)) => (Ok(outcome), metrics),
            Err(error) => (Err(error), Metrics::default()),
        };
        metrics.decision_ns = started.elapsed().as_nanos();
        (result, metrics)
    } else {
        decide_preprocessed_profiled(&problem, budget, limits, control)
    };
    #[cfg(not(feature = "certify"))]
    let (outcome, metrics) = {
        let (outcome, metrics) = if std::env::var("BV_LOWER_NO_PREPROCESS").is_ok() {
            decide_bv_with_limits(&problem, budget, limits, control)
        } else {
            decide_preprocessed_with_limits(&problem, budget, limits, control)
        }
        .map_err(|error| compose_error(error, &arena))?;
        (Ok(outcome), metrics)
    };
    answer_from_outcome(outcome, metrics, &arena, &lowered, control)
}

fn answer_from_outcome(
    outcome: Result<BvOutcome, ComposeError>,
    metrics: Metrics,
    arena: &IrArena,
    lowered: &Lowered,
    control: &CheckControl,
) -> Result<(String, String, Metrics), PipeFailure> {
    let result = (|| match outcome.map_err(|error| compose_error(error, arena))? {
        BvOutcome::Satisfiable(candidate) => Ok((
            "sat".into(),
            model_controlled(&candidate, lowered, control)?,
            metrics,
        )),
        BvOutcome::Unsatisfiable => Ok(("unsat".into(), String::new(), metrics)),
        BvOutcome::Unknown(reason) => {
            #[cfg(feature = "certify")]
            {
                Err(PipeFailure::Certificate {
                    reason: crate::engine::encode::bv_terminal::Reason::Stopped(reason),
                    metrics: Box::new(metrics),
                })
            }
            #[cfg(not(feature = "certify"))]
            Err(PipeFailure::Stopped(reason))
        }
        BvOutcome::CertificateUnknown(reason) => Err(PipeFailure::Certificate {
            reason,
            metrics: Box::new(metrics),
        }),
    })();
    #[cfg(feature = "certify")]
    let result = result.map_err(|failure| match failure {
        PipeFailure::Certificate { .. } => failure,
        failure => PipeFailure::Measured {
            failure: Box::new(failure),
            metrics: Box::new(metrics),
        },
    });
    result
}

fn detail(error: &PipeFailure) -> String {
    match error {
        PipeFailure::Reader(message) => format!("reader: {message}"),
        PipeFailure::Preparation(error) => format!("preparation: {error:?}"),
        PipeFailure::Lowering(error) => format!("lowering: {error:?}"),
        PipeFailure::NotAdmittedToday(reason) => format!("not admitted today: {reason:?}"),
        PipeFailure::Check(error) => format!("check: {error:?}"),
        PipeFailure::Stopped(reason) => format!("stopped: {reason:?}"),
        PipeFailure::Certificate { reason, metrics } => {
            format!("certificate: {reason:?}; metrics={}", metrics.json())
        }
        #[cfg(feature = "certify")]
        PipeFailure::Measured { failure, metrics } => {
            format!("{}; metrics={}", detail(failure), metrics.json())
        }
        PipeFailure::Incomplete => "incomplete".into(),
        PipeFailure::Budget(error) => format!("budget: {error:?}"),
        PipeFailure::Model(name) => format!("model: {name}"),
    }
}

fn status(error: &PipeFailure) -> &'static str {
    match error {
        #[cfg(feature = "certify")]
        PipeFailure::Measured { failure, .. } => status(failure),
        PipeFailure::Lowering(Failure::Refused(_)) => "REFUSED_BY_LOWERING",
        PipeFailure::NotAdmittedToday(_) => "NOT_ADMITTED_TODAY",
        PipeFailure::Check(_) => "DEFECT",
        PipeFailure::Certificate { .. } => "UNKNOWN_CERTIFICATE",
        PipeFailure::Stopped(_)
        | PipeFailure::Incomplete
        | PipeFailure::Budget(_)
        | PipeFailure::Preparation(
            super::super::Failure::Stopped(_) | super::super::Failure::Incomplete { .. },
        )
        | PipeFailure::Lowering(Failure::Stopped(_) | Failure::Incomplete { .. }) => "STOPPED",
        _ => "DEFECT",
    }
}

fn parameter_usage(
    input: &Input,
    control: &CheckControl,
) -> Result<Vec<HashSet<usize>>, PipeFailure> {
    let mut usage: Vec<HashSet<usize>> = Vec::new();
    for definition in &input.environment.definitions {
        let graph = &definition.body;
        let mut used = HashSet::new();
        let mut visited = HashSet::new();
        let mut pending = vec![graph.root];
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            control.poll().map_err(PipeFailure::Stopped)?;
            match &graph.nodes[id].kind {
                Kind::Parameter(index) => {
                    used.insert(*index);
                }
                Kind::Apply { arguments, .. } => pending.extend(arguments.iter().copied()),
                Kind::Call {
                    definition,
                    arguments,
                } => {
                    for &index in &usage[*definition] {
                        pending.push(arguments[index]);
                    }
                }
                _ => {}
            }
        }
        usage.push(used);
    }
    Ok(usage)
}

fn collect_causes(
    input: &Input,
    control: &CheckControl,
    usage: Option<&[HashSet<usize>]>,
    causes: &mut BTreeSet<String>,
) -> Result<(), PipeFailure> {
    let mut visited = HashSet::new();
    let mut graphs: Vec<_> = input.graphs.iter().collect();
    let mut used_definitions = HashSet::new();
    while let Some(graph) = graphs.pop() {
        visited.clear();
        let mut pending = vec![graph.root];
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            control.poll().map_err(PipeFailure::Stopped)?;
            let node = &graph.nodes[id];
            match &node.kind {
                Kind::Apply {
                    operator,
                    arguments,
                } => {
                    if usage.is_some() && *operator == Operator::Distinct && arguments.len() > 3 {
                        causes.insert("distinct-arity".into());
                    }
                    pending.extend(arguments.iter().copied());
                }
                Kind::Call {
                    definition,
                    arguments,
                } => {
                    if let Some(usage) = usage {
                        for &index in &usage[*definition] {
                            pending.push(arguments[index]);
                        }
                    } else {
                        pending.extend(arguments.iter().copied());
                    }
                    if used_definitions.insert(*definition) {
                        graphs.push(&input.environment.definitions[*definition].body);
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn reachable_causes(
    input: &Input,
    control: &CheckControl,
) -> Result<BTreeSet<String>, PipeFailure> {
    let mut causes = BTreeSet::new();
    let usage = parameter_usage(input, control)?;
    collect_causes(input, control, None, &mut causes)?;
    collect_causes(input, control, Some(&usage), &mut causes)?;
    Ok(causes)
}

#[test]
#[ignore]
fn whole_files() {
    let list = std::env::var("BV_LOWER_PATHS").expect("path list");
    let output_path = std::env::var("BV_LOWER_OUTPUT").expect("output path");
    let decide = std::env::var("BV_LOWER_DECIDE").is_ok_and(|value| value == "1");
    let node_budget = std::env::var("BV_LOWER_NODE_BUDGET")
        .ok()
        .map(|value| value.parse().unwrap())
        .unwrap_or(usize::MAX);
    let seconds = std::env::var("BV_LOWER_SECONDS")
        .ok()
        .map(|value| value.parse().unwrap())
        .unwrap_or(120);
    let duration = std::env::var("BV_LOWER_MILLISECONDS")
        .ok()
        .map(|value| Duration::from_millis(value.parse().unwrap()))
        .unwrap_or_else(|| Duration::from_secs(seconds));
    let mut previous = std::fs::read_to_string(&output_path).unwrap_or_default();
    if !previous.is_empty() && !previous.ends_with('\n') {
        let complete = previous.rfind('\n').map_or(0, |index| index + 1);
        previous.truncate(complete);
        std::fs::OpenOptions::new()
            .write(true)
            .open(&output_path)
            .unwrap()
            .set_len(u64::try_from(complete).unwrap())
            .unwrap();
    }
    let done: HashSet<_> = previous
        .lines()
        .filter(|line| line.split('\t').count() == 5)
        .filter_map(|line| line.split_once('\t').map(|(path, _)| path.to_owned()))
        .collect();
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&output_path)
        .unwrap();
    for path in std::fs::read_to_string(list).unwrap().lines() {
        if done.contains(path) {
            continue;
        }
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(duration),
            ..CheckLimits::default()
        });
        let mut file = std::fs::File::open(path).unwrap();
        let parsed = read(&mut file, &control, node_budget);
        let (causes, result) = match parsed {
            Ok(input) => {
                let causes = reachable_causes(&input, &control);
                let result = if decide {
                    answer_profiled(&input, &control, node_budget).map(|(state, model, metrics)| {
                        (state, model, format!("metrics={}", metrics.json()))
                    })
                } else {
                    compile(&input, &control, node_budget)
                        .map(|_| ("LOWERED".into(), String::new(), String::new()))
                };
                (
                    causes
                        .unwrap_or_default()
                        .into_iter()
                        .collect::<Vec<_>>()
                        .join(";"),
                    result,
                )
            }
            Err(error) => (String::new(), Err(error)),
        };
        let (state, model, reason) = match result {
            Ok((state, model, reason)) => (state, model, reason),
            Err(error) => (status(&error).into(), String::new(), detail(&error)),
        };
        let model = model
            .replace('\t', "\\t")
            .replace('\n', "\\n")
            .replace('\r', "\\r");
        writeln!(
            output,
            "{path}\t{state}\t{causes}\t{model}\t{}",
            reason.replace(['\n', '\t'], " ")
        )
        .unwrap();
        output.flush().unwrap();
    }
}

include!("pipe_tests.rs");

#[path = "signature_tests.rs"]
mod signature_tests;

#[cfg(test)]
#[path = "census.rs"]
mod census;
