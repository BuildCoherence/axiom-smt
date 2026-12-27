use super::*;
use crate::engine::aig::{AigBudget, AigError};
use crate::engine::bv_compose::{BvOutcome, Candidate, ComposeError, ComposeLimits, DecodedNode};
use crate::engine::encode::bv_terminal::Elimination;
use crate::engine::ir::{BvKind, IrKind};
use crate::engine::{bv_binding, bv_local_search, bv_preprocess, bv_query};
use crate::model::{certify_bit_vector, BitVectorModelError};
use crate::term::Operator;

const AIG_BUDGET: AigBudget = AigBudget::CONTROLLED;
const ZERO_MODEL_WORK: usize = 1024;
/// The fewest lowered nodes worth a local search; bit-blasting decides smaller problems at once.
const LOCAL_SEARCH_MIN_NODES: usize = 512;
/// The moves and node evaluations local search may spend before the bit-blasting search runs.
const LOCAL_SEARCH_MOVES: u64 = 1 << 22;
const LOCAL_SEARCH_EVALUATIONS: u64 = 1 << 22;

mod mask_model;

fn zero_candidate(
    snapshot: &QuerySnapshot,
    lowered: &bv_query::LoweredQuery,
    control: &CheckControl,
) -> Result<Option<Candidate>, ProducerFailure<FinalizeError>> {
    if lowered.problem.nodes().len() > ZERO_MODEL_WORK
        || !lowered.problem.nodes().iter().any(|node| {
            node.width.is_some_and(|width| width.get() > u64::BITS)
                && matches!(
                    node.kind,
                    IrKind::BitVector(
                        BvKind::Multiply
                            | BvKind::Udiv
                            | BvKind::Urem
                            | BvKind::Sdiv
                            | BvKind::Srem
                            | BvKind::Smod
                    )
                )
        })
    {
        return Ok(None);
    }
    let probe = control.within_work(ZERO_MODEL_WORK);
    let memory = |_| {
        ProducerFailure::Stopped(
            probe
                .exhaust(crate::check_control::ResourceKind::Memory)
                .unwrap_err(),
        )
    };
    let attempt = (|| -> Result<Candidate, ProducerFailure<BitVectorModelError>> {
        let mut nodes = Vec::new();
        nodes
            .try_reserve_exact(lowered.problem.nodes().len())
            .map_err(memory)?;
        for node in lowered.problem.nodes() {
            probe.poll().map_err(ProducerFailure::Stopped)?;
            let width = node.width.map(|width| width.get());
            let mut bits = Vec::new();
            bits.try_reserve_exact(width.unwrap_or(1) as usize)
                .map_err(memory)?;
            bits.resize(width.unwrap_or(1) as usize, false);
            nodes.push(DecodedNode {
                source: node.id,
                width,
                bits,
            });
        }
        let candidate = Candidate { nodes };
        certify_bit_vector(snapshot.clone(), &candidate, &lowered.terms, &probe)?;
        Ok(candidate)
    })();
    control
        .propagate_stop(&probe)
        .map_err(ProducerFailure::Stopped)?;
    control.poll().map_err(ProducerFailure::Stopped)?;
    match attempt {
        Ok(candidate) => Ok(Some(candidate)),
        Err(ProducerFailure::Stopped(_)) if probe.work_stopped() => Ok(None),
        Err(ProducerFailure::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        Err(ProducerFailure::Invalid(
            BitVectorModelError::Veto(_) | BitVectorModelError::Incomplete,
        )) => Ok(None),
        Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
            Err(FinalizeError::Model(error).into())
        }
    }
}

/// A model propagation-based local search finds within its move and evaluation budgets, once the
/// original evaluator accepts it; otherwise the search declines and the bit-blasting search runs.
fn local_search_candidate(
    snapshot: &QuerySnapshot,
    lowered: &bv_query::LoweredQuery,
    control: &CheckControl,
) -> Result<Option<Candidate>, ProducerFailure<FinalizeError>> {
    if lowered.problem.nodes().len() < LOCAL_SEARCH_MIN_NODES {
        return Ok(None);
    }
    let values = match bv_local_search::search(
        &lowered.problem,
        control,
        LOCAL_SEARCH_MOVES,
        LOCAL_SEARCH_EVALUATIONS,
    )
    .map_err(ProducerFailure::Stopped)?
    {
        Ok(bv_local_search::Outcome::Found(values)) => values,
        Ok(bv_local_search::Outcome::Exhausted) | Err(_) => return Ok(None),
    };
    let mut nodes = Vec::new();
    nodes
        .try_reserve_exact(lowered.problem.nodes().len())
        .map_err(|_| {
            ProducerFailure::Stopped(
                control
                    .exhaust(crate::check_control::ResourceKind::Memory)
                    .unwrap_err(),
            )
        })?;
    for (node, value) in lowered.problem.nodes().iter().zip(values) {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let width = node.width.map(|width| width.get());
        let bits = (0..width.unwrap_or(1))
            .map(|bit| bit < u64::BITS && (value >> bit) & 1 == 1)
            .collect();
        nodes.push(DecodedNode {
            source: node.id,
            width,
            bits,
        });
    }
    let candidate = Candidate { nodes };
    match certify_bit_vector(snapshot.clone(), &candidate, &lowered.terms, control) {
        Ok(_) => {
            #[cfg(test)]
            crate::engine::bv_compose::census::update(|counters| {
                counters.local_search_model = true;
            });
            Ok(Some(candidate))
        }
        Err(ProducerFailure::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        Err(ProducerFailure::Invalid(
            BitVectorModelError::Veto(_) | BitVectorModelError::Incomplete,
        )) => Ok(None),
        Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
            Err(FinalizeError::Model(error).into())
        }
    }
}

#[test]
fn public_construction_uses_runtime_control_instead_of_the_former_fixed_caps() {
    crate::engine::aig::resource_tests::assert_lowers_beyond_former_limits(&AIG_BUDGET);
}

pub(super) struct CheckedUnsat {
    snapshot: QuerySnapshot,
    evidence: crate::certify::UnsatEvidenceLevel,
    uf_receipt: Option<Box<crate::engine::uf_bv::AcceptedUfUnsat>>,
    quantified: Option<Box<crate::certify::quantified::QuantifiedRefutation>>,
    finite_domain: Option<Box<crate::certify::finite_domain_bv::Refutation>>,
}

impl CheckedUnsat {
    #[cfg(feature = "certify")]
    pub(super) fn refuting_problem(
        &self,
        snapshot: &QuerySnapshot,
    ) -> Option<&crate::engine::ir::BvProblem> {
        self.validate(snapshot).ok()?;
        Some(self.uf_receipt.as_ref()?.refuting_problem())
    }

    /// A refutation at `Lemma` level bound to this capture.
    pub(super) fn lemma(snapshot: &QuerySnapshot) -> Result<Self, ArtifactError> {
        let checked = Self {
            snapshot: snapshot.clone(),
            evidence: crate::certify::UnsatEvidenceLevel::Lemma,
            uf_receipt: None,
            quantified: None,
            finite_domain: None,
        };
        checked.validate(snapshot)?;
        Ok(checked)
    }

    pub(super) fn uf(
        snapshot: &QuerySnapshot,
        receipt: Box<crate::engine::uf_bv::AcceptedUfUnsat>,
        roots: &[crate::engine::ir::IrId],
        declarations: &[crate::term::Declaration],
        epoch: u64,
    ) -> Result<Self, ArtifactError> {
        if !receipt.matches(roots, declarations, epoch) {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        let checked = Self {
            snapshot: snapshot.clone(),
            evidence: crate::certify::UnsatEvidenceLevel::Lemma,
            uf_receipt: Some(receipt),
            quantified: None,
            finite_domain: None,
        };
        checked.validate(snapshot)?;
        Ok(checked)
    }

    pub(super) fn evidence_level(&self) -> crate::certify::UnsatEvidenceLevel {
        self.evidence
    }

    pub(super) fn quantified(
        snapshot: &QuerySnapshot,
        receipt: crate::certify::quantified::QuantifiedRefutation,
    ) -> Result<Self, ArtifactError> {
        if !receipt.has_bv_receipt() {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        let checked = Self {
            snapshot: snapshot.clone(),
            evidence: crate::certify::UnsatEvidenceLevel::Lemma,
            uf_receipt: None,
            quantified: Some(Box::new(receipt)),
            finite_domain: None,
        };
        checked.validate(snapshot)?;
        Ok(checked)
    }

    pub(super) fn finite_domain(
        snapshot: &QuerySnapshot,
        receipt: crate::certify::finite_domain_bv::Refutation,
    ) -> Result<Self, ArtifactError> {
        let checked = Self {
            snapshot: snapshot.clone(),
            evidence: crate::certify::UnsatEvidenceLevel::Lemma,
            uf_receipt: None,
            quantified: None,
            finite_domain: Some(Box::new(receipt)),
        };
        checked.validate(snapshot)?;
        Ok(checked)
    }

    pub(super) fn validates(&self) -> bool {
        self.validate(&self.snapshot).is_ok()
    }

    pub(super) fn validate(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        if !self.snapshot.same_capture(snapshot)
            || self.evidence != crate::certify::UnsatEvidenceLevel::Lemma
            || self
                .uf_receipt
                .as_ref()
                .is_some_and(|receipt| !receipt.validates())
            || self
                .quantified
                .as_ref()
                .is_some_and(|receipt| !receipt.refutes(snapshot))
            || self
                .finite_domain
                .as_ref()
                .is_some_and(|receipt| !receipt.refutes(snapshot))
        {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        Ok(())
    }
}

pub(super) fn incomplete() -> FinalDecision {
    FinalDecision::Proposed(ProposedResult::new(ResultKind::Unknown(
        UnknownReason::IncompleteReasoning,
    )))
}

pub(super) fn compose_error(
    error: ComposeError,
    control: &CheckControl,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    use ComposeError as E;
    match error {
        E::ModelProposal(reason) => match reason {
            crate::engine::encode::bv_terminal::Reason::Stopped(reason) => {
                Err(ProducerFailure::Stopped(reason))
            }
            crate::engine::encode::bv_terminal::Reason::Artifact(error) => {
                Err(FinalizeError::Artifact(error).into())
            }
            crate::engine::encode::bv_terminal::Reason::Certificate(_) => {
                Ok(FinalDecision::CertificateRejected)
            }
            crate::engine::encode::bv_terminal::Reason::Incomplete => Ok(incomplete()),
        },
        E::Stopped(reason) | E::Lower(AigError::Stopped(reason)) => {
            Err(ProducerFailure::Stopped(reason))
        }
        E::ArityMismatch { .. }
        | E::NodeBudget { .. }
        | E::ModelNodeBudget { .. }
        | E::Lower(AigError::Exhausted { .. })
        | E::IncompleteSolver
        | E::EvaluatorUnsupported(..)
        | E::ModelIncomplete { .. }
        | E::UnsupportedNode(_)
        | E::UnrepresentableOperation(_) => Ok(incomplete()),
        E::Compare(_, crate::certify::bitblast_compare::CompareError::Work(_)) => {
            match control.poll() {
                Err(reason) => Err(ProducerFailure::Stopped(reason)),
                Ok(()) => Ok(incomplete()),
            }
        }
        E::Word(crate::engine::bitblast::WordError::AllocationFailed) => {
            Err(ProducerFailure::Stopped(
                control
                    .exhaust(crate::check_control::ResourceKind::Memory)
                    .expect_err("allocation failure exhausts memory"),
            ))
        }
        E::EvaluatorArtifact { .. }
        | E::MissingVariable(_)
        | E::UndefinedBit(_)
        | E::ValueMismatch(_)
        | E::MissingNode(_)
        | E::MissingBit(_)
        | E::WidthMismatch(_) => Err(FinalizeError::BitVector(Box::new(error)).into()),
        _ => Ok(FinalDecision::CertificateRejected),
    }
}

fn mask_fragment(
    problem: &crate::engine::ir::BvProblem,
    control: &CheckControl,
) -> Result<bool, ProducerFailure<FinalizeError>> {
    let mut has_and = false;
    for node in problem.nodes() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        match node.kind {
            IrKind::BitVector(BvKind::And) => has_and = true,
            IrKind::BitVector(
                BvKind::Constant(_) | BvKind::Extract(_, _) | BvKind::BitSelect(_),
            ) => {}
            IrKind::Ground(Operator::BoolConst(_)) => {}
            IrKind::Ground(
                Operator::Equal | Operator::Distinct | Operator::And | Operator::Or | Operator::Not,
            ) => {}
            IrKind::Ground(Operator::Apply(_)) if node.arguments.is_empty() => {}
            _ => return Ok(false),
        }
    }
    Ok(has_and)
}

#[cold]
#[inline(never)]
/// A decided check parks its remains in `park`, the session's arena, which frees them at its next
/// check, after this answer is written.
pub(super) fn propose(
    snapshot: QuerySnapshot,
    elimination: Elimination,
    control: &CheckControl,
    stats: &mut CheckStats,
    park: Option<&RwLock<IrArena>>,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    let binding = snapshot.capture_identity();
    let lowered = match bv_query::lower(&snapshot, control) {
        Ok(lowered) => lowered,
        Err(bv_query::Error::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
        Err(bv_query::Error::Unsupported(_)) => return Ok(incomplete()),
        Err(bv_query::Error::Invalid(_)) => {
            return Err(FinalizeError::Artifact(ArtifactError::AnswerContextMismatch).into())
        }
    };
    let masks = mask_fragment(&lowered.problem, control)?;
    let elimination = if elimination == Elimination::Run && masks {
        Elimination::Skip
    } else {
        elimination
    };

    let limits = ComposeLimits {
        elimination,
        edge_pivots: true,
        ..ComposeLimits::for_budget(&AIG_BUDGET)
    };
    let mask_candidate = if masks {
        mask_model::propose(&snapshot, &lowered, control)?
    } else {
        None
    };
    let nodes = lowered.problem.nodes();
    let slices = nodes.len() <= 16_384
        && nodes
            .iter()
            .any(|node| matches!(node.kind, IrKind::BitVector(BvKind::Extract(..))))
        && nodes
            .iter()
            .any(|node| matches!(node.kind, IrKind::Ground(Operator::Or)));
    let result = if let Some(candidate) = mask_candidate {
        Ok((BvOutcome::Satisfiable(candidate), Default::default(), None))
    } else if slices
        && crate::certify::bv_slices::refutes(&snapshot, control)
            .map_err(ProducerFailure::Stopped)?
    {
        Ok((BvOutcome::Unsatisfiable, Default::default(), None))
    } else if let Some(candidate) = zero_candidate(&snapshot, &lowered, control)? {
        Ok((BvOutcome::Satisfiable(candidate), Default::default(), None))
    } else if let Some(candidate) = local_search_candidate(&snapshot, &lowered, control)? {
        Ok((BvOutcome::Satisfiable(candidate), Default::default(), None))
    } else {
        bv_preprocess::decide_preprocessed_checked_with_remains(
            &lowered.problem,
            &AIG_BUDGET,
            &limits,
            control,
        )
    };
    let (outcome, metrics, remains) = match result {
        Ok(result) => result,
        Err(error) => return compose_error(error, control),
    };
    stats.bit_vector = Some(Box::new(metrics));
    #[cfg(test)]
    let binding = {
        if FAULT.get() == Fault::AlienScope {
            FAULT.set(Fault::None);
            let foreign = Session::new()
                .prepare_query(&[], CheckLimits::default())
                .expect("foreign snapshot");
            foreign.capture_identity()
        } else {
            binding
        }
    };
    if !binding.same_capture(&snapshot) {
        return Err(FinalizeError::Artifact(ArtifactError::AnswerContextMismatch).into());
    }
    #[cfg(test)]
    let mut outcome = outcome;
    #[cfg(test)]
    if FAULT.get() == Fault::MalformedModel {
        FAULT.set(Fault::None);
        if let BvOutcome::Satisfiable(candidate) = &mut outcome {
            candidate.nodes.pop();
        }
    }
    #[allow(clippy::disallowed_methods, reason = "R B404")]
    let kind = match outcome {
        BvOutcome::Satisfiable(candidate) => {
            #[allow(clippy::disallowed_methods, reason = "R B403")]
            let started = Instant::now();
            let model = match certify_bit_vector(snapshot, &candidate, &lowered.terms, control) {
                Ok(model) => model,
                Err(ProducerFailure::Stopped(reason)) => {
                    return Err(ProducerFailure::Stopped(reason))
                }
                Err(ProducerFailure::Invalid(BitVectorModelError::Veto(_))) => {
                    return Ok(FinalDecision::CertificateRejected)
                }
                Err(ProducerFailure::Invalid(BitVectorModelError::Incomplete)) => {
                    return Ok(incomplete())
                }
                Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
                    return Err(FinalizeError::Model(error).into())
                }
            };
            stats.validate_time = started.elapsed();
            ResultKind::Sat(Box::new(BuiltModel::built(model)))
        }
        BvOutcome::Unsatisfiable => {
            // The refuted problem must state the captured query before its refutation is published.
            #[cfg(test)]
            let foreign = (FAULT.get() == Fault::UnboundProblem).then(|| {
                FAULT.set(Fault::None);
                Session::new()
                    .prepare_query(&[], CheckLimits::default())
                    .expect("foreign snapshot")
            });
            #[cfg(test)]
            let query = foreign.as_ref().unwrap_or(&snapshot);
            #[cfg(not(test))]
            let query = &snapshot;
            match bv_binding::bind(query, &lowered.problem, control) {
                Ok(()) => {}
                Err(bv_binding::Unbound::Stopped(reason)) => {
                    return Err(ProducerFailure::Stopped(reason))
                }
                Err(_) => return Ok(FinalDecision::CertificateRejected),
            }
            ResultKind::BitVectorUnsat(Box::new(
                CheckedUnsat::lemma(&snapshot).map_err(FinalizeError::Artifact)?,
            ))
        }
        BvOutcome::Unknown(reason) => return Err(ProducerFailure::Stopped(reason)),
        BvOutcome::CertificateUnknown(reason) => {
            use crate::engine::encode::bv_terminal::Reason;
            return match reason {
                Reason::Stopped(reason) => Err(ProducerFailure::Stopped(reason)),
                Reason::Artifact(error) => Err(FinalizeError::Artifact(error).into()),
                Reason::Certificate(_) => Ok(FinalDecision::CertificateRejected),
                Reason::Incomplete => Ok(incomplete()),
            };
        }
    };
    if let (Some(remains), Some(park)) = (remains, park) {
        park.write()
            .expect("IR arena lock poisoned")
            .park_check_remains(remains);
    }
    Ok(FinalDecision::Proposed(ProposedResult::new(kind)))
}

impl Session {
    /// Proposes a model for a private bounded integer encoding. This consumes one controlled
    /// capture without committing an answer or providing refutation authority.
    pub(crate) fn propose_integer_model(
        prepared: PreparedCheck,
    ) -> Result<Option<FiniteModel>, ProducerFailure<FinalizeError>> {
        let (snapshot, control) = match prepared.state {
            PreparedCheckState::Ready(ready) => (ready.snapshot, ready.control),
            PreparedCheckState::Stopped(reason) => return Err(ProducerFailure::Stopped(reason)),
            PreparedCheckState::Incomplete => return Ok(None),
        };
        let lowered = match bv_query::lower(&snapshot, &control) {
            Ok(lowered) => lowered,
            Err(bv_query::Error::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
            Err(bv_query::Error::Unsupported(_)) => return Ok(None),
            Err(bv_query::Error::Invalid(_)) => {
                return Err(FinalizeError::Artifact(ArtifactError::AnswerContextMismatch).into())
            }
        };
        let limits = ComposeLimits {
            edge_pivots: true,
            ..ComposeLimits::for_budget(&AIG_BUDGET)
        };
        let candidate =
            match bv_preprocess::propose_model(&lowered.problem, &AIG_BUDGET, &limits, &control) {
                Ok(Some(candidate)) => candidate,
                Ok(None) => return Ok(None),
                Err(error) => {
                    compose_error(error, &control)?;
                    return Ok(None);
                }
            };
        #[cfg(test)]
        let mut candidate = candidate;
        #[cfg(test)]
        match FAULT.replace(Fault::None) {
            Fault::MalformedModel => {
                candidate.nodes.pop();
            }
            Fault::FalseModel => {
                for node in &mut candidate.nodes {
                    for bit in &mut node.bits {
                        *bit = !*bit;
                    }
                }
            }
            _ => {}
        }
        match certify_bit_vector(snapshot, &candidate, &lowered.terms, &control) {
            Ok(model) => Ok(Some(model)),
            Err(ProducerFailure::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
            Err(ProducerFailure::Invalid(
                BitVectorModelError::Veto(_) | BitVectorModelError::Incomplete,
            )) => Ok(None),
            Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
                Err(FinalizeError::Model(error).into())
            }
        }
    }

    /// Solves `snapshot`, a fresh session's bit-vector query, through the public bit-vector route
    /// under `control`: unsat only when the route's checked decision refuted it, sat only with a
    /// certified model.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn isolated_bit_vector_answer(
        &self,
        snapshot: QuerySnapshot,
        control: &CheckControl,
    ) -> crate::engine::unsat_core::selfcheck::IsolatedAnswer {
        use crate::engine::unsat_core::selfcheck::IsolatedAnswer;
        let proposal = if snapshot.is_quantified() {
            self.propose_quantified_decision(&snapshot, control)
        } else if super::uf_bit_vector::has_functions(&snapshot) {
            let roles = self.captured_arrays(&snapshot);
            if self.fp_array_lowering {
                super::uf_bit_vector::propose_fp_arrays(
                    snapshot,
                    roles,
                    control,
                    &mut CheckStats::default(),
                )
            } else {
                super::uf_bit_vector::propose_arrays(
                    snapshot,
                    roles,
                    control,
                    &mut CheckStats::default(),
                )
            }
        } else {
            propose(
                snapshot,
                Elimination::Bounded,
                control,
                &mut CheckStats::default(),
                None,
            )
        };
        match proposal {
            Ok(FinalDecision::Proposed(proposed)) => match proposed.kind {
                ResultKind::BitVectorUnsat(checked) if checked.validates() => IsolatedAnswer::Unsat,
                kind if matches!(kind.status(), CheckStatus::Sat) => IsolatedAnswer::Sat,
                _ => IsolatedAnswer::Unknown,
            },
            Ok(FinalDecision::CertificateRejected) | Err(ProducerFailure::Invalid(_)) => {
                IsolatedAnswer::Unknown
            }
            Err(ProducerFailure::Stopped(_)) => IsolatedAnswer::Stopped,
        }
    }

    /// An unchecked first core of `snapshot`'s `named` assertions from a selector-guarded solve
    /// of its bit-vector CNF (see [`crate::engine::bv_compose::root_hint`]), as assertion ids in
    /// source order, and whether every name in it was found necessary; `None` when the snapshot
    /// does not lower or compile, or the first solve does not refute it within `limits`.
    #[cfg(feature = "certify")]
    pub(crate) fn bit_vector_root_hint(
        snapshot: &QuerySnapshot,
        named: &[AssertionId],
        control: &CheckControl,
        limits: crate::engine::bv_compose::HintLimits,
    ) -> Option<(Vec<AssertionId>, bool)> {
        let lowered = bv_query::lower(snapshot, control).ok()?;
        let assertions = snapshot.assertions();
        let named: crate::engine::hash::FxHashSet<_> = named.iter().copied().collect();
        let soft = |ordinal: u32| {
            assertions
                .get(ordinal as usize)
                .is_some_and(|assertion| named.contains(&assertion.id))
        };
        let hint = crate::engine::bv_compose::root_hint(
            &lowered.problem,
            &AIG_BUDGET,
            &ComposeLimits::for_budget(&AIG_BUDGET),
            control,
            &soft,
            limits,
        )?;
        let core = hint
            .core
            .iter()
            .map(|&ordinal| assertions[ordinal as usize].id)
            .collect();
        Some((core, hint.minimal))
    }

    /// Whether the hint's cone solver refutes `snapshot`'s unnamed assertions with the `guarded`
    /// named ones.
    #[cfg(all(test, feature = "certify"))]
    pub(crate) fn bit_vector_cone_refutes(
        snapshot: &QuerySnapshot,
        named: &[AssertionId],
        guarded: &[AssertionId],
    ) -> bool {
        let control = CheckControl::new(&CheckLimits::default());
        let lowered = bv_query::lower(snapshot, &control).unwrap();
        let assertions = snapshot.assertions();
        let in_list = |list: &[AssertionId], ordinal: u32| {
            assertions
                .get(ordinal as usize)
                .is_some_and(|assertion| list.contains(&assertion.id))
        };
        let guarded: Vec<u32> = (0..assertions.len() as u32)
            .filter(|&ordinal| in_list(guarded, ordinal))
            .collect();
        crate::engine::bv_compose::cone_refutes(
            &lowered.problem,
            &control,
            &|ordinal| in_list(named, ordinal),
            &guarded,
        )
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Eq, PartialEq)]
enum Fault {
    None,
    AlienScope,
    MalformedModel,
    UnboundProblem,
    FalseModel,
}
#[cfg(test)]
thread_local! { static FAULT: std::cell::Cell<Fault> = const { std::cell::Cell::new(Fault::None) }; }

#[cfg(test)]
#[path = "bit_vector_solve_tests.rs"]
mod tests;
