//! Word-level preprocessing and reconstruction for the bounded bit-vector path.

use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{
    decide_bv_with_limits, BvOutcome, Candidate, CertifiedBvOutcome, ComposeError, ComposeLimits,
    Metrics,
};
use crate::engine::encode::bv_terminal::BveRemains;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{BvProblem, IrId};

mod algebra;
#[cfg(feature = "certify")]
mod checked_rewrites;
mod checked_roots;
#[cfg(test)]
mod expanded_paths;
mod passes;
mod reconstruction;
mod substitution;
#[cfg(test)]
mod substitution_session_tests;
use passes::*;
use reconstruction::{guard, reconstruct, GuardOutcome};

#[derive(Debug)]
pub(super) struct CheckedPreprocessing {
    source: BvProblem,
    target: BvProblem,
}

impl CheckedPreprocessing {
    pub(super) fn source(&self) -> &BvProblem {
        &self.source
    }

    pub(super) fn matches_target(&self, target: &BvProblem) -> bool {
        self.target == *target
    }
}

pub(crate) struct Walk<'a> {
    control: &'a CheckControl,
    visits: usize,
}

impl<'a> Walk<'a> {
    pub(crate) fn new(control: &'a CheckControl) -> Self {
        Self { control, visits: 0 }
    }

    pub(crate) fn visit(&mut self) -> Result<(), StopReason> {
        if self.visits.is_multiple_of(256) {
            self.control.poll()?;
        }
        self.visits = self.visits.wrapping_add(1);
        Ok(())
    }

    pub(crate) fn copy<T: Copy>(&mut self, source: &[T]) -> Result<Vec<T>, StopReason> {
        let mut result = Vec::with_capacity(source.len());
        for &value in source {
            self.visit()?;
            result.push(value);
        }
        Ok(result)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SubstitutionStep {
    pub(crate) variable: IrId,
    pub(crate) right_hand_side: IrId,
    pub(crate) constant: Option<bool>,
}

#[derive(Clone, Debug)]
pub(crate) struct SubstitutionRecord {
    pub(crate) steps: Vec<SubstitutionStep>,
    pub(crate) value_source: Vec<usize>,
    #[cfg(feature = "certify")]
    roots: Vec<crate::certify::bv_roots::Step<IrId>>,
    #[cfg(feature = "certify")]
    rewrites: Option<Box<checked_rewrites::Payload>>,
}

enum PreprocessOutcome {
    Transformed(BvProblem, SubstitutionRecord),
    Unsat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CheckedPasses {
    substitution: bool,
    embedded: bool,
}

#[cfg(feature = "certify")]
const CERTIFY_PASSES: CheckedPasses = CheckedPasses {
    substitution: true,
    embedded: true,
};

#[cfg(not(feature = "certify"))]
const DEFAULT_PASSES: CheckedPasses = CheckedPasses {
    substitution: true,
    embedded: true,
};

#[cfg(test)]
const ALL_CHECKED_PASSES: CheckedPasses = CheckedPasses {
    substitution: true,
    embedded: true,
};

#[cfg(test)]
fn checked_arm(value: &str) -> Result<CheckedPasses, ComposeError> {
    let (substitution, embedded) = match value {
        "flatten" => (false, false),
        "substitution" => (true, false),
        "embedded" => (false, true),
        "all" => (true, true),
        _ => {
            return Err(ComposeError::RootNormalization(
                crate::certify::bv_roots::Error::InvalidRecord,
            ));
        }
    };
    Ok(CheckedPasses {
        substitution,
        embedded,
    })
}

fn selected_checked_passes() -> Result<CheckedPasses, ComposeError> {
    #[cfg(test)]
    {
        if std::env::var("BV_LOWER_FLATTEN_ONLY").is_ok_and(|value| value == "1") {
            return checked_arm("flatten");
        }
        match std::env::var("BV_LOWER_CHECKED_ARM") {
            Ok(value) => return checked_arm(&value),
            Err(std::env::VarError::NotPresent) => {}
            Err(std::env::VarError::NotUnicode(_)) => return checked_arm(""),
        }
    }
    #[cfg(feature = "certify")]
    return Ok(CERTIFY_PASSES);
    #[cfg(not(feature = "certify"))]
    Ok(DEFAULT_PASSES)
}

fn identity(problem: BvProblem, walk: &mut Walk<'_>) -> Result<PreprocessOutcome, StopReason> {
    let mut value_source = Vec::with_capacity(problem.nodes().len());
    for index in 0..problem.nodes().len() {
        walk.visit()?;
        value_source.push(index);
    }
    Ok(PreprocessOutcome::Transformed(
        problem,
        SubstitutionRecord {
            steps: Vec::new(),
            value_source,
            #[cfg(feature = "certify")]
            roots: Vec::new(),
            #[cfg(feature = "certify")]
            rewrites: None,
        },
    ))
}

#[cfg(not(feature = "certify"))]
fn preprocess_unchecked(
    original: &BvProblem,
    control: &CheckControl,
    passes: CheckedPasses,
) -> Result<PreprocessOutcome, StopReason> {
    control.poll()?;
    let mut walk = Walk::new(control);
    let flattened = flatten_roots(original, &mut walk)?;
    let problem1 = original.with_roots(flattened, control)?;
    if !passes.substitution && !passes.embedded {
        return identity(problem1, &mut walk);
    }
    let outcome = {
        let (problem2, value_source2, mut steps) = if passes.substitution {
            let pos1 = positions(problem1.nodes(), &mut walk)?;
            let definitions = find_definitions(&problem1, problem1.roots(), &mut walk)?;
            let (redirect, drop_roots, steps) =
                build_substitution(&definitions, problem1.nodes(), &pos1, &mut walk)?;
            match problem1.substitute(&redirect, &drop_roots, control) {
                Ok((problem, image)) => (problem, image, steps),
                Err(ProducerFailure::Stopped(reason)) => return Err(reason),
                Err(ProducerFailure::Invalid(_)) => return identity(problem1, &mut walk),
            }
        } else {
            let mut image = Vec::with_capacity(problem1.nodes().len());
            for index in 0..problem1.nodes().len() {
                walk.visit()?;
                image.push(index);
            }
            (problem1, image, Vec::new())
        };
        if !passes.embedded {
            let (transformed, image) =
                match apply_embedded(&problem2, &FxHashMap::default(), &mut walk, control) {
                    Ok(result) => result,
                    Err(FoldFailure::Stopped(reason)) => return Err(reason),
                    Err(FoldFailure::Unsat) => return Ok(PreprocessOutcome::Unsat),
                };
            let mut value_source = Vec::with_capacity(value_source2.len());
            for position in value_source2 {
                walk.visit()?;
                value_source.push(image[position]);
            }
            return Ok(PreprocessOutcome::Transformed(
                transformed,
                SubstitutionRecord {
                    steps,
                    value_source,
                },
            ));
        }
        let pos2 = positions(problem2.nodes(), &mut walk)?;
        let embedded = (|| {
            let (redirect3, embedded_steps) = find_embedded(&problem2, &pos2, &mut walk)?;
            let (problem3, value_source3) =
                apply_embedded(&problem2, &redirect3, &mut walk, control)?;
            for step in embedded_steps {
                walk.visit()?;
                steps.push(step);
            }
            let mut value_source = Vec::with_capacity(value_source2.len());
            for &position in &value_source2 {
                walk.visit()?;
                value_source.push(value_source3[position]);
            }
            Ok(PreprocessOutcome::Transformed(
                problem3,
                SubstitutionRecord {
                    steps,
                    value_source,
                },
            ))
        })();
        match embedded {
            Ok(outcome) => outcome,
            Err(FoldFailure::Unsat) => PreprocessOutcome::Unsat,
            Err(FoldFailure::Stopped(reason)) => return Err(reason),
        }
    };
    control.poll()?;
    Ok(outcome)
}

fn root_error(error: crate::certify::bv_roots::Error, control: &CheckControl) -> ComposeError {
    use crate::certify::bv_roots::Error;
    match error {
        Error::Stopped(reason) => ComposeError::Stopped(reason),
        Error::WorkLimit { .. } => {
            let reason = control
                .exhaust(crate::check_control::ResourceKind::Steps)
                .expect_err("an exhausted allowance stops the check");
            ComposeError::Stopped(reason)
        }
        error => ComposeError::RootNormalization(error),
    }
}

fn preprocess_with_limit(
    original: &BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<PreprocessOutcome, ComposeError> {
    #[cfg(not(feature = "certify"))]
    {
        let _ = limit;
        preprocess_unchecked(original, control, selected_checked_passes()?)
            .map_err(ComposeError::Stopped)
    }
    #[cfg(feature = "certify")]
    {
        preprocess_with_passes(original, control, limit, selected_checked_passes()?)
    }
}

#[cfg(feature = "certify")]
fn preprocess_with_passes(
    original: &BvProblem,
    control: &CheckControl,
    limit: usize,
    passes: CheckedPasses,
) -> Result<PreprocessOutcome, ComposeError> {
    let outcome = preprocess_roots(original, control, limit)?;
    if !passes.substitution && !passes.embedded {
        return Ok(outcome);
    }
    checked_rewrites::preprocess(outcome, control, passes)
}

#[cfg(feature = "certify")]
fn preprocess_roots(
    original: &BvProblem,
    control: &CheckControl,
    limit: usize,
) -> Result<PreprocessOutcome, ComposeError> {
    let (roots, records) =
        normalize(original, control, limit).map_err(|error| root_error(error, control))?;
    let transformed = original
        .with_roots(roots, control)
        .map_err(ComposeError::Stopped)?;
    let mut walk = Walk::new(control);
    let PreprocessOutcome::Transformed(transformed, mut record) =
        identity(transformed, &mut walk).map_err(ComposeError::Stopped)?
    else {
        unreachable!("identity does not decide satisfiability");
    };
    record.roots = records;
    Ok(PreprocessOutcome::Transformed(transformed, record))
}

#[cfg(all(test, feature = "certify"))]
pub(crate) fn preprocessing_diagnostic(
    original: &BvProblem,
    arm: &str,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> String {
    let passes = checked_arm(arm).expect("the diagnostic arm is a checked pass selection");
    tests::diagnostics::run(original, passes, budget, limits, control)
}

#[cfg(test)]
fn preprocess(
    original: &BvProblem,
    control: &CheckControl,
) -> Result<PreprocessOutcome, ComposeError> {
    #[cfg(feature = "certify")]
    return preprocess_with_passes(
        original,
        control,
        crate::certify::bitblast_compare::DEFAULT_COMPARE_WORK,
        ALL_CHECKED_PASSES,
    );
    #[cfg(not(feature = "certify"))]
    preprocess_unchecked(original, control, ALL_CHECKED_PASSES).map_err(ComposeError::Stopped)
}

fn compile_input<'a>(
    original: &'a BvProblem,
    target: &'a BvProblem,
    record: &SubstitutionRecord,
    control: &CheckControl,
    limit: usize,
) -> Result<&'a BvProblem, ComposeError> {
    #[cfg(feature = "certify")]
    {
        use crate::certify::bv_roots;
        use checked_roots::View;
        let flattened = record
            .rewrites
            .as_ref()
            .map_or(target, |payload| &payload.flattened);
        let accepted = bv_roots::check(
            View(original),
            View(flattened),
            &record.roots,
            control,
            limit,
        )
        .map_err(|error| root_error(error, control))?;
        accepted
            .bind(View(original), View(flattened), control, limit)
            .map_err(|error| root_error(error, control))?;
        if let Some(payload) = &record.rewrites {
            checked_rewrites::check(payload, target, control, limit)
                .map_err(|error| root_error(error, control))?;
        }
        Ok(target)
    }
    #[cfg(not(feature = "certify"))]
    {
        let _ = (original, record, control, limit);
        Ok(target)
    }
}

pub(crate) fn decide_preprocessed(
    original: &BvProblem,
    budget: &AigBudget,
    control: &CheckControl,
) -> Result<BvOutcome, ComposeError> {
    decide_preprocessed_with_limits(
        original,
        budget,
        &ComposeLimits::for_budget(budget),
        control,
    )
    .map(|(outcome, _)| outcome)
}

pub(crate) fn decide_preprocessed_with_limits(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    #[cfg(feature = "certify")]
    {
        let (result, metrics) = decide_preprocessed_profiled(original, budget, limits, control);
        result.map(|outcome| (outcome, metrics))
    }
    #[cfg(not(feature = "certify"))]
    checked_result(decide_inner(original, budget, limits, control))
}

#[cfg(feature = "certify")]
pub(crate) fn decide_preprocessed_profiled(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> (Result<BvOutcome, ComposeError>, Metrics) {
    #[allow(clippy::disallowed_methods, reason = "R B124")]
    let started = std::time::Instant::now();
    let mut check_ns = 0;
    let result =
        preprocess_with_limit(original, control, limits.max_nodes).and_then(|preprocessed| {
            decide_checked(
                original,
                budget,
                limits,
                control,
                preprocessed,
                &mut check_ns,
            )
        });
    finish_profiled(result, check_ns, started)
}

#[cfg(feature = "certify")]
#[allow(clippy::disallowed_methods, reason = "R B125")]
fn finish_profiled(
    result: Result<(BvOutcome, Metrics), ComposeError>,
    check_ns: u128,
    started: std::time::Instant,
) -> (Result<BvOutcome, ComposeError>, Metrics) {
    let (result, mut metrics) = match checked_result(result) {
        Ok((outcome, metrics)) => (Ok(outcome), metrics),
        Err(error) => (Err(error), Metrics::default()),
    };
    metrics.preprocess_check_ns += check_ns;
    metrics.decision_ns = started.elapsed().as_nanos();
    (result, metrics)
}

fn checked_result(
    result: Result<(BvOutcome, Metrics), ComposeError>,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    match result {
        Err(ComposeError::Stopped(reason)) => Ok((BvOutcome::Unknown(reason), Metrics::default())),
        #[cfg(feature = "certify")]
        Err(ComposeError::RootNormalization(_)) => Ok((
            BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(
                crate::certify::TransientCertificateFailure::rejected(
                    crate::certify::CertificateError::InvalidRewrite,
                ),
            )),
            Metrics::default(),
        )),
        result => result,
    }
}

#[cfg(not(feature = "certify"))]
fn decide_inner(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    let preprocessed = preprocess_with_limit(original, control, limits.max_nodes)?;
    decide_after_preprocess(original, budget, limits, control, preprocessed)
}

#[cfg(any(test, not(feature = "certify")))]
fn decide_after_preprocess(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
    preprocessed: PreprocessOutcome,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    #[cfg(feature = "certify")]
    let started = std::time::Instant::now();
    #[cfg(feature = "certify")]
    let mut check_ns = 0;
    let result = decide_checked(
        original,
        budget,
        limits,
        control,
        preprocessed,
        #[cfg(feature = "certify")]
        &mut check_ns,
    );
    #[cfg(feature = "certify")]
    {
        let (result, metrics) = finish_profiled(result, check_ns, started);
        result.map(|outcome| (outcome, metrics))
    }
    #[cfg(not(feature = "certify"))]
    checked_result(result)
}

fn decide_checked(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
    preprocessed: PreprocessOutcome,
    #[cfg(feature = "certify")] check_ns: &mut u128,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    match preprocessed {
        #[cfg(not(feature = "certify"))]
        PreprocessOutcome::Unsat => Ok((BvOutcome::Unsatisfiable, Metrics::default())),
        #[cfg(feature = "certify")]
        PreprocessOutcome::Unsat => Ok((
            BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(
                crate::certify::TransientCertificateFailure::MISSING_PAYLOAD,
            )),
            Metrics::default(),
        )),
        PreprocessOutcome::Transformed(transformed, record) => {
            #[allow(clippy::disallowed_methods, reason = "R B126")]
            #[cfg(feature = "certify")]
            let check_started = std::time::Instant::now();
            let input = compile_input(original, &transformed, &record, control, limits.max_nodes);
            #[allow(clippy::disallowed_methods, reason = "R B127")]
            #[cfg(feature = "certify")]
            {
                *check_ns += check_started.elapsed().as_nanos();
            }
            let input = input?;
            let (outcome, metrics) = decide_bv_with_limits(input, budget, limits, control)?;
            match outcome {
                BvOutcome::Satisfiable(candidate) => {
                    let reconstructed =
                        reconstruct(original, &transformed, &candidate, &record, control)
                            .map_err(ComposeError::Stopped)?;
                    match guard(original, &reconstructed, control) {
                        GuardOutcome::Accepted => {
                            Ok((BvOutcome::Satisfiable(reconstructed), metrics))
                        }
                        GuardOutcome::Rejected => {
                            decide_bv_with_limits(original, budget, limits, control)
                        }
                        GuardOutcome::Stopped(reason) => Ok((BvOutcome::Unknown(reason), metrics)),
                    }
                }
                outcome => Ok((outcome, metrics)),
            }
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) fn decide_preprocessed_checked_with_limits(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics), ComposeError> {
    decide_preprocessed_checked_with_remains(original, budget, limits, control)
        .map(|(outcome, metrics, _)| (outcome, metrics))
}

// A restriction is most useful when it simplifies most wide divisions.
// Don't count constant dividends towards the gain from that restriction.
fn shared_divisor(
    original: &BvProblem,
    control: &CheckControl,
) -> Result<Option<usize>, StopReason> {
    use crate::engine::ir::{BvKind, IrKind};
    const MIN_DIVISIONS: usize = 16;
    let nodes = original.nodes();
    if nodes.len() < MIN_DIVISIONS {
        return Ok(None);
    }
    let mut walk = Walk::new(control);
    let mut divisions = Vec::new();
    for node in nodes {
        walk.visit()?;
        if node.kind == IrKind::BitVector(BvKind::Udiv) && node.width.is_some_and(|w| w.get() >= 16)
        {
            let [a, b] = *node.arguments else {
                return Ok(None);
            };
            divisions.push((a, b));
        }
    }
    if divisions.len() < MIN_DIVISIONS {
        return Ok(None);
    }
    let pos = positions(nodes, &mut walk)?;
    let mut counts = FxHashMap::default();
    let total = divisions.len();
    for (a, b) in divisions {
        walk.visit()?;
        let Some(&index) = pos.get(&a) else {
            return Ok(None);
        };
        if nodes[index].constant.is_none() {
            *counts.entry(b).or_insert(0usize) += 1;
        }
    }
    for (divisor, count) in counts {
        walk.visit()?;
        if count >= MIN_DIVISIONS && count > total / 2 {
            let Some(&i) = pos.get(&divisor) else {
                return Ok(None);
            };
            return Ok(match (nodes[i].kind, nodes[i].arguments.as_ref()) {
                (IrKind::BitVector(BvKind::ZeroExtend(_)), &[inner]) => pos.get(&inner).copied(),
                _ => Some(i),
            });
        }
    }
    Ok(None)
}

/// [`decide_preprocessed_checked_with_limits`], also returning the decided check's remains for
/// the caller to free after the answer.
pub(crate) fn decide_preprocessed_checked_with_remains(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(BvOutcome, Metrics, Option<BveRemains>), ComposeError> {
    if let Some(divisor) = shared_divisor(original, control).map_err(ComposeError::Stopped)? {
        if let Some(restricted) = original
            .with_divisor_two(divisor, control)
            .map_err(ComposeError::Stopped)?
        {
            let probe = control.within_work(1 << 27);
            let candidate = propose_model(&restricted, budget, limits, &probe);
            control
                .propagate_stop(&probe)
                .map_err(ComposeError::Stopped)?;
            control.poll().map_err(ComposeError::Stopped)?;
            if let Ok(Some(candidate)) = candidate {
                return Ok((BvOutcome::Satisfiable(candidate), Metrics::default(), None));
            }
        }
    }
    let ((outcome, mut metrics, remains), root_check_ns) =
        with_checked_roots(original, control, limits.max_nodes, |input| {
            crate::engine::bv_compose::decide_bv_checked_with_remains(
                input, budget, limits, control,
            )
        })?;
    metrics.root_check_ns += root_check_ns;
    Ok((outcome, metrics, remains))
}

pub(super) fn decide_preprocessed_certified_with_limits(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<(CertifiedBvOutcome, Metrics), ComposeError> {
    let ((outcome, mut metrics), root_check_ns) =
        with_checked_roots(original, control, limits.max_nodes, |input| {
            crate::engine::bv_compose::decide_bv_certified_with_limits(
                input, budget, limits, control,
            )
        })?;
    metrics.root_check_ns += root_check_ns;
    Ok((outcome, metrics))
}

fn with_checked_roots<T: substitution::Output>(
    original: &BvProblem,
    control: &CheckControl,
    bound: usize,
    decide: impl FnOnce(&BvProblem) -> Result<T, ComposeError>,
) -> Result<(T, u128), ComposeError> {
    use crate::certify::bv_roots;
    use checked_roots::View;
    let (roots, records) =
        normalize(original, control, bound).map_err(|error| root_error(error, control))?;
    let target = original
        .with_roots(roots, control)
        .map_err(ComposeError::Stopped)?;
    #[allow(clippy::disallowed_methods, reason = "R B128")]
    let started = std::time::Instant::now();
    let accepted = bv_roots::check(View(original), View(&target), &records, control, bound)
        .map_err(|error| root_error(error, control))?;
    let input = accepted
        .bind(View(original), View(&target), control, bound)
        .map_err(|error| root_error(error, control))?;
    if let Some(substituted) =
        substitution::prepare(input.0, control, bound).map_err(ComposeError::Stopped)?
    {
        let folded =
            algebra::fold(substituted.problem(), control, bound).map_err(ComposeError::Stopped)?;
        control.poll().map_err(ComposeError::Stopped)?;
        #[allow(clippy::disallowed_methods, reason = "R B129")]
        let root_check_ns = started.elapsed().as_nanos();
        let outcome = decide(folded.problem())?;
        return substituted
            .finish(&folded, outcome, control, bound)
            .and_then(|outcome| outcome.bind_unsat(original, folded.problem()))
            .map(|outcome| (outcome, root_check_ns));
    }
    let input = algebra::fold(input.0, control, bound).map_err(ComposeError::Stopped)?;
    control.poll().map_err(ComposeError::Stopped)?;
    #[allow(clippy::disallowed_methods, reason = "R B129")]
    let root_check_ns = started.elapsed().as_nanos();
    decide(input.problem())
        .and_then(|outcome| outcome.bind_unsat(original, input.problem()))
        .map(|outcome| (outcome, root_check_ns))
}

/// The ordinary checked root target, searched only for a model proposal. No refutation leaves
/// this entry; its consumer must evaluate any candidate on the captured original query.
pub(crate) fn propose_model(
    original: &BvProblem,
    budget: &AigBudget,
    limits: &ComposeLimits,
    control: &CheckControl,
) -> Result<Option<Candidate>, ComposeError> {
    with_checked_roots(original, control, limits.max_nodes, |input| {
        crate::engine::bv_compose::propose_model(input, budget, limits, control)
    })
    .map(|(candidate, _)| candidate)
}
