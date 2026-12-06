use super::bit_vector_solve::{compose_error, incomplete, CheckedUnsat};
use super::*;
use crate::certify::bv_eval::uf::UfError;
use crate::certify::bv_eval::uf::UfNode;
use crate::certify::uf_bv::CheckError as ReductionError;
use crate::engine::bv_query::{
    self, check_binding_arrays, lower_private_arrays, BindingError, CapturedArray,
};
use crate::engine::encode::bv_terminal::Reason;
use crate::engine::ir::IrKind;
use crate::engine::uf_bv::{self, CertifiedOutcome as Outcome, Limits, Original, Stats};
use crate::model::{certify_array_bit_vector, BitVectorModelError};

/// A capture with a live function of positive arity takes the function route; others the QF_BV path.
pub(super) fn has_functions(snapshot: &QuerySnapshot) -> bool {
    snapshot
        .live_declarations()
        .any(|(_, signature)| !signature.arguments.is_empty())
}

fn internal(error: uf_bv::Error) -> ProducerFailure<FinalizeError> {
    FinalizeError::FunctionBitVector(Box::new(error)).into()
}

fn solve_error(
    error: uf_bv::Error,
    control: &CheckControl,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    use uf_bv::Error as E;
    match error {
        E::Stopped(reason) | E::Model(UfError::Stopped(reason)) => {
            Err(ProducerFailure::Stopped(reason))
        }
        E::Check(ReductionError::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        E::Incomplete(_)
        | E::UnsupportedSort(_)
        | E::IdentitySpace
        | E::Check(ReductionError::Incomplete(_))
        | E::Model(UfError::Incomplete { .. }) => Ok(incomplete()),
        E::Compose(error) => compose_error(error, control),
        E::Certificate(Reason::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        E::Certificate(Reason::Incomplete) => Ok(incomplete()),
        E::Certificate(Reason::Certificate(_)) | E::Model(UfError::False { .. }) => {
            Ok(FinalDecision::CertificateRejected)
        }
        E::Check(
            ReductionError::InvalidIr(_)
            | ReductionError::InvalidDeclaration(_)
            | ReductionError::InvalidBitVector(_)
            | ReductionError::UnsupportedSort(_)
            | ReductionError::UnsupportedNode(_)
            | ReductionError::DuplicateOriginalDeclaration(_)
            | ReductionError::MissingOriginalDeclaration(_)
            | ReductionError::DeclarationMismatch(_)
            | ReductionError::DuplicateMapping(_)
            | ReductionError::ExtraMapping(_)
            | ReductionError::MissingMapping(_)
            | ReductionError::ChangedNode(_)
            | ReductionError::FreshResultRequired(_)
            | ReductionError::OriginalDeclarationReused(_)
            | ReductionError::SharedResult(_)
            | ReductionError::WrongRoots
            | ReductionError::MalformedLemma(_)
            | ReductionError::DifferentFunction(_)
            | ReductionError::WrongPremise(_)
            | ReductionError::DuplicatePair(_)
            | ReductionError::MissingPairs { .. }
            | ReductionError::ArrayRecord(_)
            | ReductionError::ArraySchema(_)
            | ReductionError::ArithmeticMapping(_)
            | ReductionError::ArithmeticSchema(_),
        ) => Ok(FinalDecision::CertificateRejected),
        error @ (E::Certificate(Reason::Artifact(_))
        | E::Ir(_)
        | E::Bv(_)
        | E::Declaration(_)
        | E::Model(UfError::Artifact { .. })
        | E::DuplicateFunction(_)
        | E::MissingFunction(_)
        | E::InvalidModel(_)
        | E::InvalidModelValue(_)
        | E::MissingNode(_)
        | E::InvalidOriginal(_)
        | E::InvalidCandidate(_)
        | E::ConflictingTable(_)
        | E::NoProgress) => Err(internal(error)),
        #[cfg(test)]
        error @ (E::InvalidModelShape | E::ModelValuesDiffer | E::InvalidModelSymbol(_)) => {
            Err(internal(error))
        }
    }
}

fn private_declarations(
    snapshot: &QuerySnapshot,
    images: &[(Declaration, Declaration)],
    roles: &[crate::certify::uf_bv::ArrayRole],
    control: &CheckControl,
) -> Result<(Vec<Declaration>, Vec<Declaration>), StopReason> {
    let role = |declaration: Declaration| {
        roles
            .iter()
            .any(|role| role.select == declaration || role.store == declaration)
    };
    let mut functions = Vec::new();
    let mut declarations = Vec::new();
    for &(captured, private) in images {
        control.poll()?;
        if snapshot
            .declaration(captured)
            .is_some_and(|signature| !signature.arguments.is_empty())
            && !role(private)
        {
            functions.push(private);
        }
        declarations.push(private);
    }
    Ok((functions, declarations))
}

/// Decides a QF_UFBV, QF_ABV or QF_AUFBV capture: lowered into a private context, bound back to
/// the capture, refined with checked congruence and array lemmas, and published only as a `Lemma`
/// refutation or a model whose own tables and arrays make every captured assertion and
/// assumption true.
#[cold]
#[inline(never)]
pub(super) fn propose_arrays(
    snapshot: QuerySnapshot,
    roles: Vec<CapturedArray>,
    control: &CheckControl,
    stats: &mut CheckStats,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    propose_arrays_with_limits(snapshot, roles, control, stats, &Limits::public())
}

pub(super) fn propose_fp_arrays(
    snapshot: QuerySnapshot,
    roles: Vec<CapturedArray>,
    control: &CheckControl,
    stats: &mut CheckStats,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    propose_arrays_with_limits(
        snapshot,
        roles,
        control,
        stats,
        &Limits {
            fp_arrays: true,
            ..Limits::public()
        },
    )
}

#[allow(clippy::disallowed_methods, reason = "R B433")]
fn propose_arrays_with_limits(
    snapshot: QuerySnapshot,
    roles: Vec<CapturedArray>,
    control: &CheckControl,
    stats: &mut CheckStats,
    limits: &Limits,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    let mut query = match lower_private_arrays(&snapshot, &roles, control) {
        Ok(query) => query,
        Err(bv_query::Error::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
        Err(bv_query::Error::Unsupported(_)) => {
            if let Some(receipt) = crate::certify::finite_domain_bv::refute(&snapshot, control) {
                let checked = CheckedUnsat::finite_domain(&snapshot, receipt)
                    .map_err(FinalizeError::Artifact)?;
                return Ok(FinalDecision::Proposed(ProposedResult::new(
                    ResultKind::BitVectorUnsat(Box::new(checked)),
                )));
            }
            control.poll().map_err(ProducerFailure::Stopped)?;
            return Ok(incomplete());
        }
        Err(bv_query::Error::Invalid(_)) => {
            return Err(FinalizeError::Artifact(ArtifactError::AnswerContextMismatch).into())
        }
    };
    match check_binding_arrays(&snapshot, &roles, &mut query, control) {
        Ok(()) => {}
        Err(BindingError::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
        Err(BindingError::Declarations | BindingError::Node(_) | BindingError::Roots) => {
            return Ok(FinalDecision::CertificateRejected)
        }
    }
    let private_roles: Vec<_> = query.arrays.iter().map(|&(_, role)| role).collect();
    let (functions, declarations) =
        private_declarations(&snapshot, &query.declarations, &private_roles, control)
            .map_err(ProducerFailure::Stopped)?;
    let mut solver = Stats::default();
    let outcome = uf_bv::solve_certified_with_arrays(
        &mut query.context,
        &mut query.arena,
        &Original {
            roots: &query.roots,
            functions: &functions,
            declarations: &declarations,
        },
        &private_roles,
        control,
        limits,
        &mut solver,
    );
    let (source, lifted) = match outcome {
        Ok(Outcome::Unsat(receipt)) => {
            let checked = CheckedUnsat::uf(
                &snapshot,
                receipt,
                &query.roots,
                &declarations,
                query.arena.epoch(),
            )
            .map_err(FinalizeError::Artifact)?;
            return Ok(FinalDecision::Proposed(ProposedResult::new(
                ResultKind::BitVectorUnsat(Box::new(checked)),
            )));
        }
        Ok(Outcome::Sat { source, model }) => (source, model),
        Err(error) => return solve_error(error, control),
    };
    #[allow(clippy::disallowed_methods, reason = "R B432")]
    let started = Instant::now();
    let captured: FxHashMap<Declaration, Declaration> = query
        .declarations
        .iter()
        .map(|&(captured, private)| (private, captured))
        .collect();
    let mut constants = FxHashMap::default();
    for &variable in &source.variables {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let IrKind::Ground(Operator::Apply(private)) = query
            .arena
            .view(variable)
            .map_err(|error| internal(error.into()))?
            .kind
        else {
            return Err(internal(uf_bv::Error::InvalidOriginal(variable)));
        };
        let value = source
            .positions
            .get(&variable)
            .and_then(|&position| lifted.values.get(position as usize).cloned().flatten())
            .ok_or_else(|| internal(uf_bv::Error::MissingNode(variable)))?;
        let declaration = *captured
            .get(&private)
            .ok_or_else(|| internal(uf_bv::Error::InvalidModel(private)))?;
        constants.insert(declaration, value);
    }
    let mut arrays = FxHashMap::default();
    for (&original, &position) in &source.positions {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let (UfNode::Array(_), Some(value)) = (
            &source.query.nodes[position as usize],
            source.arrays[position as usize].clone(),
        ) else {
            continue;
        };
        let IrKind::Ground(Operator::Apply(private)) = query
            .arena
            .view(original)
            .map_err(|error| internal(error.into()))?
            .kind
        else {
            return Err(internal(uf_bv::Error::InvalidOriginal(original)));
        };
        let declaration = *captured
            .get(&private)
            .ok_or_else(|| internal(uf_bv::Error::InvalidModel(private)))?;
        arrays.insert(declaration, value);
    }
    let mut tables = FxHashMap::default();
    for (function, interpretation) in source.functions.iter().zip(lifted.functions) {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let declaration = *captured
            .get(function)
            .ok_or_else(|| internal(uf_bv::Error::MissingFunction(*function)))?;
        let rows = interpretation
            .rows
            .into_iter()
            .map(|row| (row.arguments, row.result))
            .collect();
        tables.insert(declaration, (rows, interpretation.default));
    }
    let model = match certify_array_bit_vector(snapshot, roles, arrays, constants, tables, control)
    {
        Ok(model) => model,
        Err(ProducerFailure::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
        Err(ProducerFailure::Invalid(BitVectorModelError::Veto(_))) => {
            return Ok(FinalDecision::CertificateRejected)
        }
        Err(ProducerFailure::Invalid(BitVectorModelError::Incomplete)) => return Ok(incomplete()),
        Err(ProducerFailure::Invalid(BitVectorModelError::Artifact(error))) => {
            return Err(FinalizeError::Model(error).into())
        }
    };
    stats.validate_time = started.elapsed();
    Ok(FinalDecision::Proposed(ProposedResult::new(
        ResultKind::Sat(Box::new(BuiltModel::built(model))),
    )))
}

impl Session {
    /// Proposes named assertion ids from the current receipt, falling back to fresh refinement.
    #[cfg(feature = "certify")]
    pub(crate) fn current_function_bit_vector_root_hint(
        &self,
        snapshot: &QuerySnapshot,
        named: &[AssertionId],
        control: &CheckControl,
        limits: crate::engine::bv_compose::HintLimits,
    ) -> Option<(Vec<AssertionId>, bool)> {
        control.poll().ok()?;
        let retained = self.current_result().and_then(|result| match &result.kind {
            ResultKind::BitVectorUnsat(checked) => checked.refuting_problem(snapshot),
            _ => None,
        });
        if let Some(problem) = retained {
            function_root_hint(snapshot, named, problem, control, limits)
        } else {
            self.function_bit_vector_root_hint(snapshot, named, control, limits)
        }
    }

    /// Proposes named assertion ids from the function route's checked refuting round.
    #[cfg(feature = "certify")]
    pub(crate) fn function_bit_vector_root_hint(
        &self,
        snapshot: &QuerySnapshot,
        named: &[AssertionId],
        control: &CheckControl,
        limits: crate::engine::bv_compose::HintLimits,
    ) -> Option<(Vec<AssertionId>, bool)> {
        let roles = self.captured_arrays(snapshot);
        let mut query = lower_private_arrays(snapshot, &roles, control).ok()?;
        check_binding_arrays(snapshot, &roles, &mut query, control).ok()?;
        let private_roles: Vec<_> = query.arrays.iter().map(|&(_, role)| role).collect();
        let (functions, declarations) =
            private_declarations(snapshot, &query.declarations, &private_roles, control).ok()?;
        let budget = Limits::public();
        let roots = uf_bv::refuting_roots(
            &mut query.context,
            &mut query.arena,
            &Original {
                roots: &query.roots,
                functions: &functions,
                declarations: &declarations,
            },
            &private_roles,
            control,
            &budget,
            &mut Stats::default(),
        )
        .ok()??;
        let problem = query
            .arena
            .freeze_bv_problem_controlled(&roots, || control.poll().map_err(uf_bv::Error::Stopped))
            .ok()?;
        function_root_hint(snapshot, named, &problem, control, limits)
    }
}

#[cfg(feature = "certify")]
fn function_root_hint(
    snapshot: &QuerySnapshot,
    named: &[AssertionId],
    problem: &crate::engine::ir::BvProblem,
    control: &CheckControl,
    limits: crate::engine::bv_compose::HintLimits,
) -> Option<(Vec<AssertionId>, bool)> {
    let budget = Limits::public();
    let assertions = snapshot.assertions();
    let named: FxHashSet<_> = named.iter().copied().collect();
    let soft = |ordinal: u32| {
        assertions
            .get(ordinal as usize)
            .is_some_and(|assertion| named.contains(&assertion.id))
    };
    let hint = crate::engine::bv_compose::root_hint(
        problem,
        &budget.aig,
        &crate::engine::bv_compose::ComposeLimits::for_budget(&budget.aig),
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

#[cfg(test)]
fn propose(
    snapshot: QuerySnapshot,
    control: &CheckControl,
    stats: &mut CheckStats,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    propose_arrays(snapshot, Vec::new(), control, stats)
}

#[cfg(test)]
#[path = "uf_bit_vector_tests.rs"]
mod tests;
