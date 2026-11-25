use super::*;

use crate::certify::array_eval::{
    ArrayRole as EvalRole, ArrayRow, ArrayValue, EvalValue, EvaluationBudget, ModelEntry,
    RoleTable as EvalRoles, ScalarValue,
};
use crate::certify::array_handoff::{certify_array, ArrayCertification, FalseOriginal};
use crate::certify::array_instances::{
    self, ArrayRole as MatchRole, InstanceBudget, RoleTable as MatchRoles,
};
use crate::certify::candidate::ExactValue;
use crate::engine::array::admit::admit_live;
use crate::engine::array::lift::{lift, LiftBudget, LiftInput, LiftRefusal, LiftedModel};
use crate::engine::array::reduce::{reduce_with, WitnessCache};
use crate::engine::array::{ArrayBound, ArrayBudget, ArrayRefusal};
#[cfg(any(test, feature = "certify"))]
use crate::engine::unsat_core::selfcheck::IsolatedAnswer;

/// The array stage that withheld a conclusive answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArrayUnknownReason {
    NestedArray,
    InterpretedSort,
    ConstantArray,
    UnsupportedFunction,
    InvalidSignature,
    InvalidHandle,
    NodeBound,
    LemmaBound,
    LiftRejected,
    LiftBound,
    EvaluationRefused,
    EvaluationBound,
    FalseAssertion(usize),
    FalseAssumption(usize),
    InstanceRejected,
    InstanceBound,
}

#[derive(Default)]
pub(super) struct ArrayState {
    witnesses: WitnessCache,
    budget: ArrayBudget,
    /// The query the last array check refuted under `:produce-unsat-cores`: the original
    /// assertions with their own ids and names, then the unnamed lemmas. Boxed: a session moved
    /// onto a small thread stack carries this state inline.
    #[cfg(feature = "certify")]
    core_base: Option<Box<QuerySnapshot>>,
    #[cfg(test)]
    fault: ArrayFault,
    #[cfg(test)]
    trace: Box<ArrayTrace>,
}

#[cfg(test)]
#[derive(Clone, Copy, Default, Eq, PartialEq)]
enum ArrayFault {
    #[default]
    None,
    FalseAssertion,
    FalseAssumption,
    SwapLiftedRows,
    OmitModelEntry,
    AlterLemma,
    KeepAcrossPop,
}

#[cfg(test)]
#[derive(Default)]
struct ArrayTrace {
    evaluated: bool,
    matched: bool,
    matched_counts: [usize; 3],
    certified: bool,
    witnesses: usize,
    lemmas: [usize; 3],
    instances: u64,
    nodes: u64,
    stage: &'static str,
    engine_status: &'static str,
    arrays: usize,
    index_terms: usize,
    seconds: [f64; 9],
}

fn unknown(reason: ArrayUnknownReason) -> FinalDecision {
    FinalDecision::Proposed(ProposedResult::new(ResultKind::Unknown(
        UnknownReason::Array(reason),
    )))
}

fn admission_refusal(
    refusal: ArrayRefusal,
) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
    let reason = match refusal {
        ArrayRefusal::NestedArray { .. } => ArrayUnknownReason::NestedArray,
        ArrayRefusal::InterpretedSort { .. } => ArrayUnknownReason::InterpretedSort,
        ArrayRefusal::ConstantArray { .. } => ArrayUnknownReason::ConstantArray,
        ArrayRefusal::Function { .. } => ArrayUnknownReason::UnsupportedFunction,
        ArrayRefusal::Signature { .. } => ArrayUnknownReason::InvalidSignature,
        ArrayRefusal::InvalidHandle(_) => ArrayUnknownReason::InvalidHandle,
        ArrayRefusal::Incomplete {
            bound: ArrayBound::Nodes,
            ..
        } => ArrayUnknownReason::NodeBound,
        ArrayRefusal::Incomplete {
            bound: ArrayBound::Lemmas,
            ..
        } => ArrayUnknownReason::LemmaBound,
        ArrayRefusal::Stopped(reason) => return Err(ProducerFailure::Stopped(reason)),
    };
    Ok(unknown(reason))
}

impl Session {
    /// Declares the array vocabulary for one pair of live sorts.
    pub fn declare_array_sort(&mut self, index: Sort, element: Sort) -> Result<Sort, SessionError> {
        self.ensure_array_logic()?;
        self.intern_array_sort(index, element)
    }

    /// Constructs a read from a live array term.
    pub fn select(&mut self, array: Term, index: Term) -> Result<Term, SessionError> {
        self.ensure_array_logic()?;
        let sort = self.term_sort(array)?;
        let symbol = self
            .array_operator("select", sort)
            .ok_or(SessionError::NotArraySort(sort))?;
        self.apply(symbol, &[array, index])
    }

    /// Constructs an update of a live array term.
    pub fn store(&mut self, array: Term, index: Term, value: Term) -> Result<Term, SessionError> {
        self.ensure_array_logic()?;
        let sort = self.term_sort(array)?;
        let symbol = self
            .array_operator("store", sort)
            .ok_or(SessionError::NotArraySort(sort))?;
        self.apply(symbol, &[array, index, value])
    }

    fn ensure_array_logic(&self) -> Result<(), SessionError> {
        if self.config.logic != Logic::QfAx {
            return Err(SessionError::ArrayLogicRequired);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn enable_array_roles_for_test(
        &mut self,
        roles: Vec<ArrayRoles>,
    ) -> Result<(), SessionError> {
        let generation = self.next_query_generation()?;
        self.config.logic = Logic::QfAx;
        self.scopes.last_mut().expect("base scope").array_roles = roles;
        self.commit_mutation(generation);
        Ok(())
    }

    fn array_snapshot(
        &self,
        original: &QuerySnapshot,
        reduction: &crate::engine::array::reduce::ArrayReduction,
        control: &CheckControl,
    ) -> Result<QuerySnapshot, ProducerFailure<FinalizeError>> {
        // An array query holds no quantified syntax: its logic refuses quantifiers at admission.
        let (mut inputs, _) = self
            .collect_capture_inputs(
                ValidatedQueryInputs {
                    generation: original.generation(),
                    assumptions: original.assumptions().to_vec(),
                    assumption_sources: (0..original.assumptions().len())
                        .map(|ordinal| original.assumption_source(ordinal).cloned())
                        .collect(),
                    unsupported_assumptions: false,
                    limits: original.limits().clone(),
                },
                Some(control),
            )
            .map_err(ProducerFailure::Stopped)?;
        inputs.config.logic = Logic::QfUf;
        for (ordinal, lemma) in reduction.lemmas.iter().enumerate() {
            control.poll().map_err(ProducerFailure::Stopped)?;
            let index =
                self.next_assertion
                    .checked_add(ordinal as u64)
                    .ok_or(ProducerFailure::Invalid(FinalizeError::Session(
                        SessionError::QueryGenerationExhausted,
                    )))?;
            inputs.assertions.push(Assertion {
                id: AssertionId {
                    session: self.context.identity(),
                    index,
                },
                term: lemma.term,
                original_name: None,
                source: None,
            });
            if self.scopes.len() > 1 {
                inputs
                    .assertion_depths
                    .push(self.scopes.last().expect("base scope").identity.depth);
            }
        }
        inputs
            .signature
            .declarations
            .extend(reduction.witnesses.iter().map(|w| w.declaration));
        let high_water = self
            .next_assertion
            .checked_add(reduction.lemmas.len() as u64)
            .ok_or(ProducerFailure::Invalid(FinalizeError::Session(
                SessionError::QueryGenerationExhausted,
            )))?;
        QuerySnapshot::capture_controlled(&self.context, inputs, control, Arc::clone(&self.ir))
            .map(|snapshot| {
                snapshot
                    .with_mutation_epoch(original.mutation_epoch())
                    .with_assertion_high_water(high_water)
            })
            .map_err(|failure| {
                finalizer_failure(failure, |error| {
                    FinalizeError::Session(SessionError::InternalCapture(Box::new(error)))
                })
            })
    }

    pub(super) fn propose_array_decision(
        &mut self,
        original: QuerySnapshot,
        control: &CheckControl,
        stats: &mut CheckStats,
    ) -> Result<FinalDecision, ProducerFailure<FinalizeError>> {
        #[cfg(feature = "certify")]
        {
            self.array_state.core_base = None;
        }
        #[cfg(test)]
        {
            *self.array_state.trace = ArrayTrace {
                stage: "admission",
                ..ArrayTrace::default()
            };
        }
        let roles = self.array_roles().collect::<Vec<_>>();
        let assertions = original
            .assertions()
            .iter()
            .map(|a| a.term)
            .collect::<Vec<_>>();
        let assumptions = original
            .assumptions()
            .iter()
            .map(|a| a.term)
            .collect::<Vec<_>>();
        let declarations = original
            .live_declarations()
            .map(|(d, _)| d)
            .collect::<Vec<_>>();
        #[cfg(test)]
        let stage_started = Instant::now();
        let admitted = admit_live(
            &self.context,
            &assertions,
            &assumptions,
            &roles,
            &declarations,
            &self.array_state.budget,
            control,
        );
        #[cfg(test)]
        {
            self.array_state.trace.seconds[1] = stage_started.elapsed().as_secs_f64();
        }
        let shape = match admitted {
            Ok(shape) => shape,
            Err(refusal) => return admission_refusal(refusal),
        };
        #[cfg(test)]
        {
            self.array_state.trace.instances = shape.instances;
            self.array_state.trace.arrays = shape.arrays.iter().map(|a| a.terms.len()).sum();
            self.array_state.trace.index_terms = shape.indices.iter().map(|i| i.terms.len()).sum();
            self.array_state.trace.nodes = shape.nodes;
            self.array_state.trace.stage = "reduction";
        }
        #[cfg(test)]
        let stage_started = Instant::now();
        let reduced = reduce_with(
            &mut self.context,
            &shape,
            &mut self.array_state.witnesses,
            &self.array_state.budget,
            control,
        );
        #[cfg(test)]
        {
            self.array_state.trace.seconds[2] = stage_started.elapsed().as_secs_f64();
        }
        let reduction = match reduced {
            Ok(reduction) => reduction,
            Err(refusal) => return admission_refusal(refusal),
        };
        #[cfg(test)]
        {
            self.array_state.trace.witnesses = reduction.witnesses.len();
            for lemma in &reduction.lemmas {
                let index = match lemma.instance.class() {
                    crate::engine::array::reduce::LemmaClass::Extensionality => 0,
                    crate::engine::array::reduce::LemmaClass::SameIndex => 1,
                    crate::engine::array::reduce::LemmaClass::OtherIndex => 2,
                };
                self.array_state.trace.lemmas[index] += 1;
            }
            self.array_state.trace.stage = "engine";
        }
        #[cfg(test)]
        let stage_started = Instant::now();
        let check = self.array_snapshot(&original, &reduction, control)?;
        #[cfg(test)]
        let fault = std::mem::take(&mut self.array_state.fault);
        #[cfg(test)]
        if fault == ArrayFault::KeepAcrossPop {
            self.scopes
                .first_mut()
                .expect("base scope")
                .assertions
                .extend(check.assertions()[assertions.len()..].iter().cloned());
            self.next_assertion = check.assertion_high_water();
        }
        let (answer, evidence) = engine::encode::solve_checked(
            &check,
            control,
            stats.engine.insert(EngineStats::default()),
        );
        #[cfg(test)]
        {
            self.array_state.trace.seconds[3] = stage_started.elapsed().as_secs_f64();
        }
        match answer {
            EngineAnswer::Sat(candidate) => {
                #[cfg(test)]
                {
                    self.array_state.trace.engine_status = "sat";
                }
                let kind = Self::propose_engine_answer(
                    check.clone(),
                    control,
                    stats,
                    EngineAnswer::<crate::certify::TransientCertificateFailure>::Sat(candidate),
                )?;
                let ResultKind::Sat(model) = kind else {
                    return Ok(FinalDecision::Proposed(ProposedResult::new(kind)));
                };
                let mut witness_groups = HashMap::<Sort, Vec<Term>>::new();
                for witness in &reduction.witnesses {
                    let sort = self
                        .context
                        .term_sort(witness.term)
                        .map_err(SessionError::from)
                        .map_err(FinalizeError::Session)?;
                    witness_groups.entry(sort).or_default().push(witness.term);
                }
                let witnesses = witness_groups
                    .iter()
                    .map(|(&sort, terms)| (sort, terms.as_slice()))
                    .collect::<Vec<_>>();
                #[cfg(test)]
                {
                    self.array_state.trace.stage = "lift";
                }
                #[cfg(test)]
                let stage_started = Instant::now();
                let lifted = match lift(
                    &LiftInput {
                        context: &self.context,
                        roles: &roles,
                        shape: &shape,
                        original: &original,
                        check: &check,
                        witnesses: &witnesses,
                    },
                    model.get(),
                    &LiftBudget::default(),
                    control,
                ) {
                    Ok(lifted) => lifted,
                    Err(LiftRefusal::Stopped(reason)) => {
                        return Err(ProducerFailure::Stopped(reason))
                    }
                    Err(LiftRefusal::Incomplete { .. }) => {
                        return Ok(unknown(ArrayUnknownReason::LiftBound))
                    }
                    Err(_) => return Ok(unknown(ArrayUnknownReason::LiftRejected)),
                };
                #[cfg(test)]
                let lifted = {
                    let mut lifted = lifted;
                    if fault == ArrayFault::SwapLiftedRows {
                        let (first, rest) = lifted.arrays[0]
                            .arrays
                            .split_first_mut()
                            .expect("the fault needs two lifted arrays");
                        std::mem::swap(&mut first.rows, &mut rest[0].rows);
                    }
                    lifted
                };
                #[cfg(test)]
                {
                    self.array_state.trace.seconds[4] = stage_started.elapsed().as_secs_f64();
                }
                #[cfg(test)]
                let stage_started = Instant::now();
                let entries = array_entries(&mut self.context, &lifted, model.get(), control)?;
                #[cfg(test)]
                {
                    self.array_state.trace.seconds[5] = stage_started.elapsed().as_secs_f64();
                }
                #[cfg(test)]
                let entries = {
                    let mut entries = entries;
                    let false_term = match fault {
                        ArrayFault::FalseAssertion => assertions.first().copied(),
                        ArrayFault::FalseAssumption => assumptions.first().copied(),
                        _ => None,
                    };
                    if let Some(term) = false_term {
                        entries
                            .iter_mut()
                            .find(|entry| entry.constant == term)
                            .expect("the fault names a Boolean constant")
                            .value = EvalValue::Scalar(ScalarValue::Boolean(false));
                    }
                    if fault == ArrayFault::OmitModelEntry {
                        let term = assertions.first().expect("the fault names an assertion");
                        entries.retain(|entry| entry.constant != *term);
                    }
                    self.array_state.trace.stage = "evaluation";
                    entries
                };
                #[cfg(test)]
                let stage_started = Instant::now();
                let verdict = certify_array(
                    &self.context,
                    &assertions,
                    &assumptions,
                    EvalRoles::new(
                        roles
                            .iter()
                            .map(|r| EvalRole {
                                array_sort: r.array,
                                index_sort: r.index,
                                element_sort: r.element,
                                select: r.select,
                                store: r.store,
                                const_array: r.constant_array,
                            })
                            .collect(),
                    ),
                    entries,
                    EvaluationBudget::default(),
                    control,
                );
                #[cfg(test)]
                {
                    self.array_state.trace.seconds[6] = stage_started.elapsed().as_secs_f64();
                }
                match verdict {
                    ArrayCertification::Accepted(candidate) => {
                        #[cfg(test)]
                        {
                            self.array_state.trace.evaluated = true;
                        }
                        Ok(FinalDecision::Proposed(ProposedResult::new(
                            ResultKind::ArraySat(Box::new(array_model::ArrayReadbackModel::new(
                                candidate,
                            ))),
                        )))
                    }
                    ArrayCertification::Veto {
                        obligation: FalseOriginal::Assertion { position, .. },
                    } => Err(ProducerFailure::Invalid(FinalizeError::OriginalEvaluation(
                        ModelEvalError::FalseAssertion(original.assertions()[position].id),
                    ))),
                    ArrayCertification::Veto {
                        obligation: FalseOriginal::Assumption { position, .. },
                    } => Err(ProducerFailure::Invalid(FinalizeError::OriginalEvaluation(
                        ModelEvalError::FalseAssumption(position),
                    ))),
                    ArrayCertification::Refused(_) => {
                        Ok(unknown(ArrayUnknownReason::EvaluationRefused))
                    }
                    ArrayCertification::Incomplete(_) => {
                        Ok(unknown(ArrayUnknownReason::EvaluationBound))
                    }
                    ArrayCertification::Stopped(reason) => Err(ProducerFailure::Stopped(reason)),
                }
            }
            EngineAnswer::Unsat(artifacts) => {
                artifacts
                    .validate_for(&check)
                    .map_err(FinalizeError::Artifact)?;
                let Some(evidence) = evidence else {
                    return Ok(FinalDecision::CertificateRejected);
                };
                #[cfg(test)]
                {
                    self.array_state.trace.engine_status = "unsat";
                    self.array_state.trace.certified = true;
                    self.array_state.trace.stage = "matcher";
                }
                let finals = check
                    .assertions()
                    .iter()
                    .map(|a| a.term)
                    .collect::<Vec<_>>();
                #[cfg(test)]
                let finals = {
                    let mut finals = finals;
                    if fault == ArrayFault::AlterLemma {
                        let lemma = finals.get_mut(assertions.len()).expect("one added lemma");
                        *lemma = self
                            .context
                            .not(*lemma)
                            .map_err(SessionError::from)
                            .map_err(FinalizeError::Session)?;
                    }
                    finals
                };
                #[cfg(test)]
                let stage_started = Instant::now();
                let matched = array_instances::match_array_instances(
                    &self.context,
                    &assertions,
                    &assumptions,
                    &finals,
                    &MatchRoles::new(
                        roles
                            .iter()
                            .map(|r| MatchRole {
                                array_sort: r.array,
                                index_sort: r.index,
                                element_sort: r.element,
                                select: r.select,
                                store: r.store,
                            })
                            .collect(),
                    ),
                    InstanceBudget::unbounded(),
                    control,
                );
                #[cfg(test)]
                {
                    self.array_state.trace.seconds[7] = stage_started.elapsed().as_secs_f64();
                }
                match matched {
                    array_instances::Verdict::Accepted(counts) => {
                        let _ = &counts;
                        #[cfg(test)]
                        {
                            self.array_state.trace.matched = true;
                            self.array_state.trace.matched_counts =
                                [counts.extensionality, counts.same_index, counts.other_index];
                        }
                        #[cfg(feature = "certify")]
                        if self.produce_unsat_cores {
                            self.array_state.core_base = Some(Box::new(check));
                        }
                        Ok(FinalDecision::Proposed(ProposedResult::new(
                            ResultKind::CertifiedUnsat(Box::new(artifacts), evidence),
                        )))
                    }
                    array_instances::Verdict::Refused(_) => {
                        Ok(unknown(ArrayUnknownReason::InstanceRejected))
                    }
                    array_instances::Verdict::Incomplete { .. } => {
                        Ok(unknown(ArrayUnknownReason::InstanceBound))
                    }
                    array_instances::Verdict::Stopped(reason) => {
                        Err(ProducerFailure::Stopped(reason))
                    }
                }
            }
            answer => Self::propose_engine_decision(check, control, stats, answer),
        }
    }

    /// The query the array route refuted for `query`'s check: `query`'s assertions with their
    /// own ids and names, then only unnamed lemmas. `None` when the route kept none for it.
    /// Every captured query takes a new generation, so the generation names the check.
    #[cfg(feature = "certify")]
    pub(super) fn array_core_base(&self, query: &QuerySnapshot) -> Option<&QuerySnapshot> {
        self.array_state
            .core_base
            .as_deref()
            .filter(|base| base.generation() == query.generation())
    }

    /// Solves `snapshot`, a fresh session's array query, through the array route under
    /// `control`: unsat only when the route certified the refutation and matched every lemma.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn isolated_array_answer(
        &mut self,
        snapshot: QuerySnapshot,
        control: &CheckControl,
    ) -> IsolatedAnswer {
        match self.propose_array_decision(snapshot, control, &mut CheckStats::default()) {
            Ok(FinalDecision::Proposed(proposed)) => match proposed.kind {
                ResultKind::CertifiedUnsat(..) => IsolatedAnswer::Unsat,
                kind if matches!(kind.status(), CheckStatus::Sat) => IsolatedAnswer::Sat,
                _ => IsolatedAnswer::Unknown,
            },
            Ok(FinalDecision::CertificateRejected) | Err(ProducerFailure::Invalid(_)) => {
                IsolatedAnswer::Unknown
            }
            Err(ProducerFailure::Stopped(_)) => IsolatedAnswer::Stopped,
        }
    }
}

fn array_entries(
    context: &mut Context,
    lifted: &LiftedModel,
    model: &FiniteModel,
    control: &CheckControl,
) -> Result<Vec<ModelEntry>, ProducerFailure<FinalizeError>> {
    let mut scalars = HashMap::new();
    for domain in model.domains() {
        for (ordinal, &value) in domain.values().iter().enumerate() {
            control.poll().map_err(ProducerFailure::Stopped)?;
            let scalar = match value.as_bool() {
                Some(boolean) => ScalarValue::Boolean(boolean),
                None => ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                    sort: value.sort(),
                    ordinal: u32::try_from(ordinal).map_err(|_| {
                        ProducerFailure::Invalid(FinalizeError::Model(ModelError::UnknownValue))
                    })?,
                }),
            };
            scalars.insert(value, scalar);
        }
    }
    let scalar = |value: ModelValue| {
        scalars
            .get(&value)
            .copied()
            .ok_or(ProducerFailure::Invalid(FinalizeError::Model(
                ModelError::UnknownValue,
            )))
    };
    let mut arrays = HashMap::new();
    let mut unconstrained = Vec::new();
    for sort in &lifted.arrays {
        control.poll().map_err(ProducerFailure::Stopped)?;
        for array in &sort.arrays {
            let rows = array
                .rows
                .iter()
                .map(|&(index, element)| {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    Ok(ArrayRow {
                        index: scalar(index)?,
                        element: scalar(element)?,
                    })
                })
                .collect::<Result<Vec<_>, ProducerFailure<FinalizeError>>>()?;
            arrays.insert(
                array.value,
                ArrayValue::from_sample(scalar(sort.default)?, &rows),
            );
        }
        for array in &sort.unconstrained {
            unconstrained.push((
                array.declaration,
                ArrayValue::from_sample(scalar(sort.default)?, &[]),
            ));
        }
    }
    let mut entries = Vec::new();
    for &(declaration, value) in &lifted.constants {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let constant = context
            .apply(declaration, &[])
            .map_err(SessionError::from)
            .map_err(FinalizeError::Session)?;
        let value = match arrays.get(&value) {
            Some(array) => EvalValue::Array(array.clone()),
            None => EvalValue::Scalar(scalar(value)?),
        };
        entries.push(ModelEntry { constant, value });
    }
    for (declaration, array) in unconstrained {
        control.poll().map_err(ProducerFailure::Stopped)?;
        let constant = context
            .apply(declaration, &[])
            .map_err(SessionError::from)
            .map_err(FinalizeError::Session)?;
        entries.push(ModelEntry {
            constant,
            value: EvalValue::Array(array),
        });
    }
    Ok(entries)
}

#[cfg(test)]
mod tests;
