use std::cell::RefCell;
use std::rc::Rc;

use crate::certify::integer_refutation::IntegerReceipt;
use crate::certify::real_arithmetic::{
    RealArithmeticContext, RealArithmeticEvidence, RealArithmeticRefusal, RealBooleanStep,
    RealSource,
};
use crate::certify::real_eval::{RealEvaluation, RealIncomplete, RealLimits, RealModel};
use crate::certify::{
    CertificateError, TransientCertificateFailure, TransientCertificateSink, TransientEvidence,
    TransientPayload, UnsatEvidenceLevel,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::IrId;
use crate::engine::lit::LBool;
use crate::engine::sat::certificate::ProofPolicy;
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::engine::theory::lra::problem::{
    encode_boolean_problem_checked, BooleanEncodingEvent, Node, Problem,
};

use super::super::hub::{Combined, TheoryHub};
use super::checked::{self, AdmissionQueue, Certificates};
use super::graph;
use super::join::Phase;
use super::original::{DeclaredConstant, OriginalError, OriginalProblem, OriginalRoots};
use super::*;

const CHECK_BUDGET: usize = 10_000_000;

#[path = "pipeline_support.rs"]
mod support;

#[path = "pipeline_mode.rs"]
mod mode;

use mode::{Full, Lemma, Mode};

#[path = "pipeline_retained.rs"]
mod retained;
pub(super) use retained::LemmaSearch;

#[derive(Clone, Debug, Default)]
pub(super) struct Stats {
    pub(super) conflicts: usize,
    pub(super) recorded: usize,
    pub(super) reordered: usize,
    pub(super) unique_conflicts: usize,
    pub(super) unique_splits: usize,
    pub(super) splits: usize,
    pub(super) recipes: usize,
    pub(super) boolean_steps: usize,
    pub(super) learned: usize,
    pub(super) terminals: usize,
    pub(super) accepted: usize,
    pub(super) rejected: usize,
    pub(super) refusal: Option<RealArithmeticRefusal>,
}

struct Sink<M = Lemma> {
    pending: Rc<RefCell<AdmissionQueue>>,
    stats: Rc<RefCell<Stats>>,
    mode: M,
}

impl<M: Mode> ProofPolicy for Sink<M> {
    type ProofClauses = M::ProofClauses;

    fn check_theory_witness_record(
        &mut self,
        record: &crate::engine::theory::TheoryWitnessRecord,
        actual: &[Lit],
    ) -> Result<(), CertificateError> {
        self.drain()
            .map_err(|_| CertificateError::InvalidTheoryLemma)?;
        if !record.is_bound_to(super::ARITHMETIC, actual) {
            self.refuse(RealArithmeticRefusal::ClauseMismatch);
            return Err(CertificateError::InvalidTheoryLemma);
        }
        let Some(evidence) = record.evidence.arithmetic() else {
            self.refuse(RealArithmeticRefusal::ClauseMismatch);
            return Err(CertificateError::InvalidTheoryLemma);
        };
        if let Err(reason) = self.mode.arithmetic(evidence, &checked::clause(actual)) {
            self.refuse(reason);
            return Err(CertificateError::InvalidTheoryLemma);
        }
        let mut stats = self.stats.borrow_mut();
        stats.accepted += 1;
        match evidence {
            RealArithmeticEvidence::Conflict { .. }
            | RealArithmeticEvidence::CutConflict { .. } => stats.conflicts += 1,
            RealArithmeticEvidence::Split { .. } => stats.splits += 1,
        }
        Ok(())
    }
}

impl<M: Mode> Sink<M> {
    fn with_mode(mode: M, pending: Rc<RefCell<AdmissionQueue>>, stats: Rc<RefCell<Stats>>) -> Self {
        Self {
            mode,
            pending,
            stats,
        }
    }

    fn refuse(&mut self, reason: RealArithmeticRefusal) -> TransientCertificateFailure {
        let mut stats = self.stats.borrow_mut();
        stats.rejected += 1;
        stats.refusal = Some(reason);
        TransientCertificateFailure::rejected(CertificateError::InvalidTheoryLemma)
    }

    fn drain(&mut self) -> Result<(), TransientCertificateFailure> {
        let mut pending = self.pending.borrow_mut();
        let control = pending.control_change.take();
        let bindings = std::mem::take(&mut pending.bindings);
        let recipes = std::mem::take(&mut pending.recipes);
        let integers = std::mem::take(&mut pending.integers);
        drop(pending);
        if let Some(control) = control {
            self.mode.context_mut().rebind_control(control);
            let mut stats = self.stats.borrow_mut();
            if matches!(stats.refusal, Some(RealArithmeticRefusal::Stopped(_))) {
                stats.refusal = None;
            }
        }
        for record in integers {
            if let Err(reason) = self.mode.context_mut().bind_integer_atom(&record) {
                return Err(self.refuse(reason));
            }
        }
        for (source, literal) in bindings {
            if let Err(reason) = self.mode.context_mut().bind_atom(source, literal) {
                return Err(self.refuse(reason));
            }
        }
        for recipe in recipes {
            if let Err(reason) = self.mode.context_mut().check_bound_recipe(&recipe) {
                return Err(self.refuse(reason));
            }
            let mut stats = self.stats.borrow_mut();
            stats.accepted += 1;
            stats.recipes += 1;
        }
        Ok(())
    }

    fn atom(
        &mut self,
        node: u32,
        literal: crate::certify::SatLiteral,
    ) -> Result<(), TransientCertificateFailure> {
        self.atom_from(RealSource::Original(node), literal)
    }

    fn atom_from(
        &mut self,
        source: RealSource,
        literal: crate::certify::SatLiteral,
    ) -> Result<(), TransientCertificateFailure> {
        self.drain()?;
        self.mode
            .context_mut()
            .bind_atom(source, literal)
            .map_err(|reason| self.refuse(reason))
    }

    fn boolean(&mut self, step: RealBooleanStep) -> Result<(), TransientCertificateFailure> {
        self.drain()?;
        if let Err(reason) = self.mode.boolean(&step) {
            return Err(self.refuse(reason));
        }
        let mut stats = self.stats.borrow_mut();
        stats.accepted += 1;
        stats.boolean_steps += 1;
        Ok(())
    }

    fn unsat(&mut self) -> Result<Answer, TransientCertificateFailure> {
        self.drain()?;
        let answer = self.mode.finish().map_err(|reason| self.refuse(reason))?;
        self.stats.borrow_mut().terminals += 1;
        Ok(answer)
    }
}

#[cfg(test)]
impl Sink<Lemma> {
    fn new(
        context: RealArithmeticContext,
        pending: Rc<RefCell<AdmissionQueue>>,
        stats: Rc<RefCell<Stats>>,
    ) -> Self {
        Self::with_mode(Lemma(context), pending, stats)
    }
}

impl<M: Mode> TransientCertificateSink for Sink<M> {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    const PLACED_PROPAGATION: bool = false;

    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Self::Failure> {
        self.drain()?;
        self.mode.transient(evidence)?;
        self.stats.borrow_mut().learned += 1;
        Ok(())
    }

    fn wants_rup(&self) -> bool {
        self.mode.wants_rup()
    }

    fn accepted_clause(
        &self,
        clause: &[crate::certify::SatLiteral],
    ) -> Option<crate::certify::AcceptedClauseId> {
        self.mode.accepted_clause(clause)
    }
}

#[derive(Debug)]
pub(crate) enum Answer {
    CheckedSat(Box<RealModel>),
    CheckedUnsat { level: UnsatEvidenceLevel },
    FullUnsat { receipt: IntegerReceipt },
    Incomplete(IncompleteReason),
    Stopped(StopReason),
    Rejected(RealEvaluation),
    Refused(RealArithmeticRefusal),
}

#[derive(Debug)]
pub(crate) enum IncompleteReason {
    BooleanRefutationUnchecked,
    ArithmeticBound,
    Evaluation(RealIncomplete),
    Search(SolveUnknown<HubIncompleteReason, TransientCertificateFailure>),
}

impl Answer {
    pub(super) fn logical_status(&self) -> Option<SolveResult> {
        match self {
            Self::CheckedSat(model) => {
                debug_assert_eq!(model.symbol_values.len(), model.symbols.len());
                Some(SolveResult::Sat)
            }
            Self::FullUnsat { .. } => Some(SolveResult::Unsat),
            Self::CheckedUnsat { level } if *level == UnsatEvidenceLevel::Lemma => {
                Some(SolveResult::Unsat)
            }
            _ => None,
        }
    }

    fn diagnostic(&self) -> Option<String> {
        match self {
            Self::CheckedSat(_) | Self::CheckedUnsat { .. } | Self::FullUnsat { .. } => None,
            Self::Incomplete(IncompleteReason::BooleanRefutationUnchecked) => {
                Some("BooleanRefutationUnchecked".to_owned())
            }
            Self::Incomplete(IncompleteReason::ArithmeticBound) => {
                Some("ArithmeticBound".to_owned())
            }
            Self::Incomplete(IncompleteReason::Evaluation(reason)) => {
                Some(format!("Evaluation({reason:?})"))
            }
            Self::Incomplete(IncompleteReason::Search(reason)) => Some(format!("{reason:?}")),
            Self::Stopped(reason) => Some(format!("Stopped({reason:?})")),
            Self::Rejected(reason) => Some(format!("Rejected({reason:?})")),
            Self::Refused(reason) => Some(format!("Refused({reason:?})")),
        }
    }
}

#[derive(Debug)]
pub(super) enum Failure {
    Original(OriginalError),
    Arithmetic(RealArithmeticRefusal),
}

impl std::fmt::Display for Failure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Original(reason) => write!(formatter, "original source: {reason:?}"),
            Self::Arithmetic(reason) => write!(formatter, "arithmetic source: {reason:?}"),
        }
    }
}

impl From<OriginalError> for Failure {
    fn from(error: OriginalError) -> Self {
        Self::Original(error)
    }
}

impl From<RealArithmeticRefusal> for Failure {
    fn from(error: RealArithmeticRefusal) -> Self {
        Self::Arithmetic(error)
    }
}

#[derive(Debug)]
pub(super) struct Run {
    pub(crate) answer: Answer,
    pub(super) support: Option<Vec<usize>>,
    pub(super) raw: SolveResult,
    pub(super) sat_originals: bool,
    pub(super) unsat_level: Option<UnsatEvidenceLevel>,
    pub(super) stats: Stats,
    pub(super) legacy_accepted: usize,
    pub(super) legacy_refused: usize,
    pub(super) costs: [usize; 4],
    pub(super) reason: Option<String>,
    /// The phase a `Stopped` answer stopped in.
    pub(super) stopped_in: Option<Phase>,
}

/// The Boolean structure the solver encodes over the input's atoms.
#[derive(Clone, Copy)]
pub(super) enum Encoding<'a> {
    /// Binary gates over the input atoms by index, each node one of
    /// `input.boolean_nodes`.
    Problem(&'a Problem),
    /// One gate per Boolean node of the original arena, in the certifier's
    /// gate shapes.
    Graph(&'a graph::BooleanGraph),
}

pub(super) fn check_terms(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Run, Failure> {
    check_terms_with_support(problem, input, control, pivot_budget, false)
}

pub(super) fn check_terms_with_support(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
) -> Result<Run, Failure> {
    check_terms_mode(
        problem,
        input,
        control,
        pivot_budget,
        observe_support,
        Lemma,
        runtime::Search::LeastFill(None),
    )
}

pub(super) fn check_terms_full(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    binding: Rc<()>,
) -> Result<Run, Failure> {
    let full_control = control.clone();
    check_terms_mode(
        problem,
        input,
        control,
        pivot_budget,
        false,
        move |context| Full::new(context, binding, full_control),
        runtime::Search::LeastFill(None),
    )
}

pub(super) fn check_terms_saved_phases(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Run, Failure> {
    check_terms_mode(
        problem,
        input,
        control,
        pivot_budget,
        false,
        Lemma,
        runtime::Search::SavedPhases,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_terms_mode<M: Mode>(
    problem: &Problem,
    input: Rc<Input>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
    make_mode: impl FnOnce(RealArithmeticContext) -> M,
    search: runtime::Search,
) -> Result<Run, Failure> {
    let mut source_nodes = input.boolean_nodes.clone();
    source_nodes.extend(checked::source_nodes(&input, &control)?);
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&index| input.boolean_nodes[index])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(index, &node)| DeclaredConstant {
            name: format!("x{index}"),
            node,
            sort: input.real,
        })
        .collect();
    check_with_mode(
        Encoding::Problem(problem),
        input,
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &source_nodes,
            lemmas: &[],
        },
        control,
        pivot_budget,
        observe_support,
        make_mode,
        search,
        false,
    )
}

/// The checked decision: the originals captured from the input's arena, the
/// encoding admitted step by step, the search under the caller's control,
/// and the answer accepted only on a checked refutation or an exact model of
/// the originals. `constants` names every declared constant of the originals:
/// the input's real variables and any Boolean constants.
pub(super) fn check(
    encoding: Encoding<'_>,
    input: Rc<Input>,
    constants: &[DeclaredConstant],
    roots: OriginalRoots<'_>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
) -> Result<Run, Failure> {
    check_with_support(
        encoding,
        input,
        constants,
        roots,
        control,
        pivot_budget,
        false,
    )
}

pub(super) fn check_with_support(
    encoding: Encoding<'_>,
    input: Rc<Input>,
    constants: &[DeclaredConstant],
    roots: OriginalRoots<'_>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
) -> Result<Run, Failure> {
    check_with_search(
        encoding,
        input,
        constants,
        roots,
        control,
        pivot_budget,
        observe_support,
        runtime::Search::LeastFill(None),
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_with_search(
    encoding: Encoding<'_>,
    input: Rc<Input>,
    constants: &[DeclaredConstant],
    roots: OriginalRoots<'_>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
    search: runtime::Search,
    bound_propagation: bool,
) -> Result<Run, Failure> {
    check_with_mode(
        encoding,
        input,
        constants,
        roots,
        control,
        pivot_budget,
        observe_support,
        Lemma,
        search,
        bound_propagation,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_with_mode<M: Mode>(
    encoding: Encoding<'_>,
    input: Rc<Input>,
    constants: &[DeclaredConstant],
    roots: OriginalRoots<'_>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    observe_support: bool,
    make_mode: impl FnOnce(RealArithmeticContext) -> M,
    search: runtime::Search,
    bound_propagation: bool,
) -> Result<Run, Failure> {
    let (mut prepared, encoded) = prepare_with_mode(
        encoding,
        input,
        constants,
        roots,
        control.clone(),
        pivot_budget,
        make_mode,
        search,
        bound_propagation,
    )?;
    let mut stopped = None;
    let mut phase = Phase::Setup;
    let (booleans, mut reason) = match encoded {
        Ok(booleans) => {
            phase = Phase::Solve;
            (booleans, None)
        }
        Err(graph::EncodeFailure::Stopped(stop)) => {
            stopped = Some(stop);
            (Vec::new(), Some(format!("Stopped({stop:?})")))
        }
        Err(graph::EncodeFailure::Step(failure)) => (Vec::new(), Some(failure)),
    };
    let mut refuted = false;
    if reason.is_none()
        && !observe_support
        && matches!(encoding, Encoding::Problem(_))
        && !prepared.input.integer_vars.is_empty()
    {
        match prepared.solver.with_artifacts_and_certificate(|_, sink| {
            sink.drain()?;
            sink.mode
                .refute_assertions()
                .map_err(|error| sink.refuse(error))
        }) {
            Ok(conflict) => refuted = conflict,
            Err(error) => reason = Some(format!("{error:?}")),
        }
    }
    let raw = if reason.is_some() {
        SolveResult::Unknown
    } else if refuted {
        SolveResult::Unsat
    } else {
        prepared.solver.solve(&[], &mut || match control.poll() {
            Ok(()) => false,
            Err(stop) => {
                stopped = Some(stop);
                true
            }
        })
    };
    read_result(
        &mut prepared,
        encoding,
        control,
        &booleans,
        raw,
        stopped,
        reason,
        phase,
        observe_support,
    )
}

struct Prepared<M: Mode> {
    solver: CheckedSolver<M>,
    input: Rc<Input>,
    originals: OriginalProblem,
    stats: Rc<RefCell<Stats>>,
    declared: usize,
    atoms: Vec<Lit>,
    count: usize,
}

type EncodedBoolean = Result<Vec<(IrId, Lit)>, graph::EncodeFailure>;

#[allow(clippy::too_many_arguments)]
fn prepare_with_mode<M: Mode>(
    encoding: Encoding<'_>,
    input: Rc<Input>,
    constants: &[DeclaredConstant],
    roots: OriginalRoots<'_>,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    make_mode: impl FnOnce(RealArithmeticContext) -> M,
    search: runtime::Search,
    bound_propagation: bool,
) -> Result<(Prepared<M>, EncodedBoolean), Failure> {
    let source_nodes = roots.sources;
    let boolean = input.boolean;
    let originals = OriginalProblem::capture_with_sources(
        &input.arena.borrow(),
        constants,
        roots,
        input.real,
        boolean,
        &control,
    )?;
    let (declared, definitions) = definition_sources(&encoding, &input, &originals)?;
    let mut hub = super::runtime::controlled_hub(input.clone(), control.clone(), pivot_budget)
        .map_err(RealArithmeticRefusal::Stopped)?;
    #[cfg(feature = "certify")]
    if !M::ENABLED
        && matches!(
            search,
            runtime::Search::LeastFill(_)
                | runtime::Search::SavedPhases
                | runtime::Search::DifferenceModelPhases(_)
        )
    {
        hub.arithmetic_mut(super::ARITHMETIC)
            .select_checked_difference(&control)
            .map_err(RealArithmeticRefusal::Stopped)?;
    }
    search.configure(hub.arithmetic_mut(super::ARITHMETIC));
    let certificates = Certificates::new(
        hub.arithmetic(super::ARITHMETIC),
        &originals,
        &definitions,
        control.clone(),
    )?;
    let pending = certificates.pending.clone();
    hub.arithmetic_mut(super::ARITHMETIC).checked = Some(Box::new(certificates));
    if bound_propagation || hub.arithmetic(super::ARITHMETIC).solver.uses_difference() {
        hub.arithmetic_mut(super::ARITHMETIC)
            .enable_checked_bound_propagation();
    }
    let count = hub
        .arithmetic(super::ARITHMETIC)
        .solver
        .table()
        .atom_count();
    let atoms: Vec<_> = input
        .atoms
        .iter()
        .map(|(atom, _)| {
            let plugin = hub.arithmetic(super::ARITHMETIC);
            plugin.physical(plugin.prepared[atom])
        })
        .collect();
    let mut context = RealArithmeticContext::new_with_lemmas(
        originals.nodes().to_vec(),
        originals.roots().clone(),
        originals.lemmas().into(),
        input.variables[..declared]
            .iter()
            .map(|&node| originals.symbol_index(node).unwrap())
            .collect(),
        source_nodes
            .iter()
            .map(|&node| originals.node_index(node).unwrap())
            .collect(),
        control.clone(),
        CHECK_BUDGET,
    )?;
    if !input.integer_vars.is_empty() {
        context.enable_integer_mode(input.integer_vars.clone())?;
    }
    let stats = Rc::new(RefCell::new(Stats::default()));
    let sink = Sink::with_mode(make_mode(context), pending, stats.clone());
    let mut solver = Solver::new_with_certificate(hub, sink);
    for index in 0..count {
        let variable = solver.new_var();
        assert_eq!(variable.0, u32::try_from(index).unwrap());
        solver.set_theory_var(variable);
    }
    let encoded = match encoding {
        Encoding::Problem(problem) => {
            encode_problem(problem, &input, &originals, &atoms, &mut solver)
                .map(|()| Vec::new())
                .map_err(graph::EncodeFailure::Step)
        }
        Encoding::Graph(graph) => {
            let plugin = solver.theory().arithmetic(super::ARITHMETIC);
            let bounds: Vec<Lit> = graph
                .definitions
                .iter()
                .map(|definition| plugin.physical(plugin.prepared[&definition.atom]))
                .collect();
            graph::encode(
                graph,
                &originals,
                &atoms,
                &bounds,
                &mut solver,
                &control,
                admit_step,
            )
        }
    };
    Ok((
        Prepared {
            solver,
            input,
            originals,
            stats,
            declared,
            atoms,
            count,
        },
        encoded,
    ))
}

#[allow(clippy::too_many_arguments)]
fn read_result<M: Mode>(
    prepared: &mut Prepared<M>,
    encoding: Encoding<'_>,
    control: Rc<CheckControl>,
    booleans: &[(IrId, Lit)],
    raw: SolveResult,
    mut stopped: Option<StopReason>,
    mut reason: Option<String>,
    mut phase: Phase,
    observe_support: bool,
) -> Result<Run, Failure> {
    let Prepared {
        solver,
        input,
        originals,
        stats,
        declared,
        atoms,
        count,
    } = prepared;
    let declared = *declared;
    let count = *count;
    let boolean = input.boolean;
    // A stop the search's theory read and the Boolean search outran is
    // still the caller's stop: the control is read once more after the search.
    if reason.is_none() && stopped.is_none() {
        stopped = control.poll().err();
    }
    if raw == SolveResult::Unknown && reason.is_none() {
        reason = Some(format!("{:?}", solver.unknown_reason()));
    }
    let mut answer = Answer::Incomplete(IncompleteReason::BooleanRefutationUnchecked);
    let mut sat_originals = false;
    let mut unsat_level = None;
    if stopped.is_none() && raw == SolveResult::Sat {
        let plugin = solver.theory().arithmetic(super::ARITHMETIC);
        assert!(plugin.incomplete.is_none() && plugin.interrupted.is_none());
        let point = plugin.point().unwrap();
        // A Boolean constant the encoding never reached is unconstrained:
        // false is one value, and the evaluation of the originals judges it.
        let literals: FxHashMap<IrId, Lit> = booleans.iter().copied().collect();
        let values: Vec<(IrId, bool)> = originals
            .constants()
            .iter()
            .filter(|constant| constant.sort == boolean)
            .map(|constant| {
                let value = literals
                    .get(&constant.node)
                    .is_some_and(|&literal| solver.model_value(literal) == LBool::True);
                (constant.node, value)
            })
            .collect();
        phase = Phase::Model;
        // The model the evaluator judges names the declared constants only:
        // every `ite` column is projected out, and the originals evaluate
        // each `ite` as written.
        match originals.model(
            &input.variables[..declared],
            &point.values[..declared],
            &values,
            &control,
        ) {
            Ok(model) => {
                phase = Phase::Evaluation;
                answer = sat_answer(
                    originals.evaluate(&model, &RealLimits::unbounded(), &control),
                    model,
                );
            }
            Err(OriginalError::Stopped(stop)) => answer = Answer::Stopped(stop),
            Err(error) => return Err(error.into()),
        }
        match &answer {
            Answer::CheckedSat(_) => sat_originals = true,
            Answer::Rejected(verdict) => reason = Some(format!("original model: {verdict:?}")),
            _ => {}
        }
    } else if stopped.is_none() && raw == SolveResult::Unsat {
        match solver.with_artifacts_and_certificate(|_, sink| sink.unsat()) {
            Ok(accepted) => {
                unsat_level = Some(match &accepted {
                    Answer::FullUnsat { .. } => UnsatEvidenceLevel::Full,
                    _ => UnsatEvidenceLevel::Lemma,
                });
                answer = accepted;
            }
            Err(failure) => reason = Some(format!("{failure:?}")),
        }
    }
    if raw == SolveResult::Unknown || stopped.is_some() {
        answer = match (solver.unknown_reason(), stopped) {
            (
                Some(SolveUnknown::Incomplete(HubIncompleteReason {
                    kind: IncompleteKind::LraStopped(reason),
                    ..
                })),
                _,
            ) => Answer::Stopped(reason),
            // The caller's control stopped the encoding or the search's own
            // stop closure: the reason it read is the answer.
            (_, Some(reason)) => Answer::Stopped(reason),
            (Some(SolveUnknown::Certificate(failure)), None)
                if M::ENABLED
                    && (failure.is_rejected()
                        || failure == TransientCertificateFailure::MISSING_PAYLOAD) =>
            {
                Answer::Refused(RealArithmeticRefusal::ClauseMismatch)
            }
            (Some(other), None) => Answer::Incomplete(IncompleteReason::Search(other)),
            (None, None) => answer,
        };
    }
    let plugin = solver.theory().arithmetic(super::ARITHMETIC);
    let certificates = plugin.checked.as_ref().unwrap();
    let cost = &plugin.cost;
    let mut captured = stats.borrow().clone();
    let records = solver.theory().consumption_witness_records();
    captured.recorded = records.len();
    captured.unique_conflicts = records
        .iter()
        .filter(|record| {
            !matches!(
                record.evidence,
                crate::engine::theory::TheoryWitnessEvidence::ArithmeticPropagation { .. }
            )
        })
        .filter_map(|record| record.explanation)
        .collect::<FxHashSet<_>>()
        .len();
    captured.unique_splits = records
        .iter()
        .filter(|record| record.explanation.is_none())
        .map(|record| record.emitted_clause.clone())
        .collect::<FxHashSet<_>>()
        .len();
    let witnessed: FxHashSet<_> = records
        .iter()
        .filter_map(|record| {
            record
                .explanation
                .map(|key| (record.owner, key, &record.emitted_clause))
        })
        .collect();
    let conflict_coverage = solver
        .theory()
        .conflict_explanations()
        .iter()
        .all(|(owner, key, emitted)| witnessed.contains(&(*owner, *key, emitted)));
    captured.reordered = records
        .iter()
        .filter(|record| record.clause != record.emitted_clause)
        .count();
    assert!(records
        .iter()
        .all(|record| record.is_bound_to(super::ARITHMETIC, &record.clause)));
    if let Some(refusal) = &captured.refusal {
        reason = Some(format!("{refusal:?}"));
        answer = match refusal {
            RealArithmeticRefusal::Stopped(reason) => Answer::Stopped(*reason),
            RealArithmeticRefusal::Incomplete => {
                Answer::Incomplete(IncompleteReason::ArithmeticBound)
            }
            other => Answer::Refused(other.clone()),
        };
    }
    if !conflict_coverage && answer.logical_status().is_some() {
        answer = Answer::Incomplete(IncompleteReason::BooleanRefutationUnchecked);
    }
    if reason.is_none() {
        reason = answer.diagnostic();
    }
    let stopped_in = matches!(answer, Answer::Stopped(_)).then_some(phase);
    let support = if let Answer::FullUnsat { receipt } = &answer {
        Some(receipt.support().to_vec())
    } else if observe_support
        && matches!(
            answer,
            Answer::CheckedUnsat {
                level: UnsatEvidenceLevel::Lemma
            }
        )
    {
        let boolean = match encoding {
            Encoding::Graph(graph)
                if originals.lemmas().is_empty() && originals.roots().assumptions.is_empty() =>
            {
                let bounds: Vec<_> = graph
                    .definitions
                    .iter()
                    .map(|definition| plugin.physical(plugin.prepared[&definition.atom]))
                    .collect();
                support::boolean_roots(
                    support::ReplayGraph {
                        graph,
                        atoms,
                        definitions: &bounds,
                        atom_count: count,
                    },
                    &records,
                    &control,
                    CHECK_BUDGET,
                )
                .and_then(|positions| {
                    positions
                        .into_iter()
                        .map(|position| {
                            originals
                                .roots()
                                .assertions
                                .get(position)
                                .map(|root| root.position)
                        })
                        .collect()
                })
            }
            _ => None,
        };
        boolean.or_else(|| support::candidate_roots(originals, &records, CHECK_BUDGET))
    } else {
        None
    };
    Ok(Run {
        answer,
        support,
        raw,
        sat_originals,
        unsat_level,
        stats: captured,
        legacy_accepted: certificates.legacy_accepted,
        legacy_refused: certificates.legacy_refused,
        costs: [cost.checks, cost.pivots, cost.conflicts, cost.splits],
        reason,
        stopped_in,
    })
}

/// The answer for a model of the originals: `CheckedSat` only when every
/// assertion and every assumption evaluates true.
pub(crate) fn sat_answer(evaluation: RealEvaluation, model: RealModel) -> Answer {
    match evaluation {
        RealEvaluation::Decided(verdict)
            if verdict.first_false.is_none()
                && verdict.assertions.iter().all(|&value| value)
                && verdict.assumptions.iter().all(|&value| value) =>
        {
            Answer::CheckedSat(Box::new(model))
        }
        RealEvaluation::Stopped(stop) => Answer::Stopped(stop),
        RealEvaluation::Incomplete(bound) => {
            Answer::Incomplete(IncompleteReason::Evaluation(bound))
        }
        verdict => Answer::Rejected(verdict),
    }
}

type CheckedSolver<M> = Solver<TheoryHub<Combined>, Sink<M>>;

/// The certifier's admission of one step of the graph encoding, before its
/// clauses enter the solver.
fn admit_step<M: Mode>(solver: &mut CheckedSolver<M>, step: graph::Step<'_>) -> Result<(), String> {
    let step = match step {
        graph::Step::Atom {
            source,
            literal,
            lemma,
        } => {
            let source = if lemma {
                RealSource::Lemma(source)
            } else {
                RealSource::Original(source)
            };
            return solver
                .with_artifacts_and_certificate(|_, sink| sink.atom_from(source, literal.into()))
                .map_err(|failure| format!("{failure:?}"));
        }
        graph::Step::Gate {
            source,
            output,
            arguments,
            clauses,
        } => RealBooleanStep::Gate {
            node: source,
            output: output.into(),
            arguments: arguments.iter().copied().map(Into::into).collect(),
            clauses: clauses
                .iter()
                .map(|clause| clause.iter().copied().map(Into::into).collect())
                .collect(),
        },
        graph::Step::Definition {
            source,
            definition,
            condition,
            bound,
            clause,
        } => RealBooleanStep::Definition {
            node: source,
            branch: definition.branch,
            relation: definitions::real_relation(definition.relation),
            condition: condition.into(),
            bound: bound.into(),
            clause: clause.iter().copied().map(Into::into).collect(),
        },
        graph::Step::Assertion { position, literal } => RealBooleanStep::Assertion {
            position,
            literal: literal.into(),
            clause: vec![literal.into()].into_boxed_slice(),
        },
        graph::Step::Lemma { position, literal } => RealBooleanStep::Lemma {
            position,
            literal: literal.into(),
            clause: vec![literal.into()].into_boxed_slice(),
        },
    };
    solver
        .with_artifacts_and_certificate(|_, sink| sink.boolean(step))
        .map_err(|failure| format!("{failure:?}"))
}

/// The fixture encoding: binary gates over the input atoms, each step
/// admitted by the certifier before its clauses enter the solver.
fn encode_problem<M: Mode>(
    problem: &Problem,
    input: &Input,
    originals: &OriginalProblem,
    atoms: &[Lit],
    solver: &mut CheckedSolver<M>,
) -> Result<(), String> {
    encode_boolean_problem_checked(problem, atoms, solver, |solver, event| {
        let step = match event {
            BooleanEncodingEvent::Node {
                index,
                output,
                arguments,
                clauses,
            } => {
                if matches!(problem.nodes[index], Node::Atom(_)) {
                    return solver.with_artifacts_and_certificate(|_, sink| {
                        sink.atom(
                            originals.node_index(input.boolean_nodes[index]).unwrap(),
                            output.into(),
                        )
                    });
                }
                RealBooleanStep::Gate {
                    node: originals.node_index(input.boolean_nodes[index]).unwrap(),
                    output: output.into(),
                    arguments: arguments.into_iter().map(Into::into).collect(),
                    clauses: clauses
                        .iter()
                        .map(|clause| clause.iter().copied().map(Into::into).collect())
                        .collect(),
                }
            }
            BooleanEncodingEvent::Assertion { position, literal } => RealBooleanStep::Assertion {
                position,
                literal: literal.into(),
                clause: vec![literal.into()].into_boxed_slice(),
            },
        };
        solver.with_artifacts_and_certificate(|_, sink| sink.boolean(step))
    })
    .map_err(|failure| format!("{failure:?}"))
}

#[path = "pipeline_definitions.rs"]
mod definitions;

use definitions::definition_sources;

#[cfg(test)]
#[path = "pipeline_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "pipeline_repeat_tests.rs"]
mod repeat_tests;

#[cfg(test)]
#[path = "pipeline_full_tests.rs"]
mod full_tests;

#[cfg(test)]
#[path = "pipeline_propagation_tests.rs"]
mod propagation_tests;

#[cfg(all(test, feature = "certify"))]
#[path = "checked_difference_tests.rs"]
mod difference_tests;
