#[cfg(feature = "proofs")]
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::{Arc, Weak};

use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::congruence::{WitnessId, WitnessKind};
#[cfg(feature = "proofs")]
use crate::encoding::ClauseId;
use crate::encoding::{Literal, TheoryAtom, Variable};
use crate::encoding_check::CheckedEncoding;
use crate::proof_root::OwnedTerminal;
use crate::query::CheckLimits;
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::query::QuerySnapshot;
use crate::sat::{
    same_source, ClauseOrigin, OccurrenceId, ReasonError, RetainedClause, SatClauseId, SatKernel,
};
use crate::search::{AssumptionOrigin, AssumptionPosition, BlockedAssumption};
use crate::term::Term;
use crate::theory_clause::CheckedTheoryClause;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ConflictError {
    MissingConflict,
    InvalidConflict,
    InvalidLevel,
    InvalidReason,
    StaleOccurrence,
    InvalidCertificate,
    InvalidProof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheoryTransportError {
    WrongCapture,
    WrongClause,
    ChangedEnvironment,
    ChangedSource,
    ChangedSupport,
    UnrepresentableLiteral,
    InvalidCertificate,
    InvalidProof,
}

pub(crate) struct CheckedTheoryTransport {
    clause: RetainedClause,
    receiving: Arc<CheckedEncoding>,
    #[cfg(feature = "proofs")]
    proof: Option<RetainedProof>,
}

pub(crate) struct RetainedTheoryTransport {
    id: SatClauseId,
    theory: Option<Arc<CheckedTheoryClause>>,
    operational: Option<Vec<Literal>>,
    receiving: Arc<CheckedEncoding>,
    receiving_origin: Option<Weak<ClauseOrigin>>,
    #[cfg(feature = "proofs")]
    proof_node: Option<Arc<ProofNode>>,
}

impl RetainedTheoryTransport {
    pub(crate) fn same_receiving_capture(&self, checked: &CheckedEncoding) -> bool {
        std::ptr::eq(self.receiving.as_ref(), checked)
    }

    pub(crate) fn matches_clause(&self, clause: &RetainedClause) -> bool {
        self.id == clause.id()
            && self.operational.as_deref() == clause.operational()
            && clause
                .checked_theory()
                .zip(self.theory.as_ref())
                .is_some_and(|(current, expected)| Arc::ptr_eq(current, expected))
    }

    pub(crate) fn matches_origin(&self, origin: &Arc<ClauseOrigin>) -> bool {
        self.receiving_origin
            .as_ref()
            .is_some_and(|expected| Weak::ptr_eq(expected, &Arc::downgrade(origin)))
    }

    pub(crate) fn bind_origin(mut self, origin: Weak<ClauseOrigin>) -> Self {
        self.receiving_origin = Some(origin);
        self
    }
}

impl CheckedTheoryTransport {
    pub(crate) fn clause(&self) -> &RetainedClause {
        &self.clause
    }

    pub(crate) fn same_receiving_capture(&self, checked: &CheckedEncoding) -> bool {
        std::ptr::eq(self.receiving.as_ref(), checked)
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn proof(&self) -> Option<&RetainedProof> {
        self.proof.as_ref()
    }

    pub(crate) fn retain_controlled(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<RetainedTheoryTransport, StopReason> {
        if let Some(control) = control {
            control.poll()?;
        }
        let operational = match self.clause.operational() {
            Some(literals) => {
                let mut copied = Vec::with_capacity(literals.len());
                for &literal in literals {
                    if let Some(control) = control {
                        control.poll()?;
                    }
                    copied.push(literal);
                }
                Some(copied)
            }
            None => None,
        };
        Ok(RetainedTheoryTransport {
            id: self.clause.id(),
            theory: Some(Arc::clone(
                self.clause
                    .checked_theory()
                    .expect("checked theory transport"),
            )),
            operational,
            receiving: Arc::clone(&self.receiving),
            receiving_origin: None,
            #[cfg(feature = "proofs")]
            proof_node: self.proof.as_ref().map(|proof| Arc::clone(&proof.0)),
        })
    }
}

pub(crate) fn transport_checked_theory_controlled(
    clause: RetainedClause,
    #[cfg(feature = "proofs")] proof: Option<RetainedProof>,
    receiving: Arc<CheckedEncoding>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<CheckedTheoryTransport, ProducerFailure<TheoryTransportError>> {
    control.poll().map_err(ProducerFailure::Stopped)?;
    let next = receiving.encoding().snapshot();
    if !next.same_capture(snapshot) {
        return Err(TheoryTransportError::WrongCapture.into());
    }
    let theory = clause
        .checked_theory()
        .ok_or(TheoryTransportError::WrongClause)?;
    if !matches!(clause.id(), SatClauseId::DelayedTheory(_)) {
        return Err(TheoryTransportError::WrongClause.into());
    }
    let old = theory.evidence().checked();
    if !theory.prefix().same_capture(old) {
        return Err(TheoryTransportError::WrongClause.into());
    }
    theory
        .check_certificate_controlled(control)
        .map_err(|failure| match failure {
            ProducerFailure::Invalid(_) => TheoryTransportError::InvalidCertificate.into(),
            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
        })?;
    if !old
        .encoding()
        .snapshot()
        .compatible_retained_environment(next, control)
        .map_err(ProducerFailure::Stopped)?
    {
        return Err(TheoryTransportError::ChangedEnvironment.into());
    }
    let old_assertions = old.encoding().assertions();
    let new_assertions = receiving.encoding().assertions();
    if old_assertions.len() != new_assertions.len() {
        return Err(TheoryTransportError::ChangedSource.into());
    }
    for (old, new) in old_assertions.iter().zip(new_assertions) {
        control.poll().map_err(ProducerFailure::Stopped)?;
        if old != new {
            return Err(TheoryTransportError::ChangedSource.into());
        }
    }
    #[cfg(feature = "proofs")]
    let ancestors = {
        if next.config().proof_mode == ProofMode::Enabled {
            let retained = proof.as_ref().ok_or(TheoryTransportError::InvalidProof)?;
            if !retained
                .matches_clause_controlled(&clause, control)
                .map_err(transport_proof_error)?
            {
                return Err(TheoryTransportError::InvalidProof.into());
            }
            retained
                .check_controlled(old, control)
                .map_err(transport_proof_error)?;
            for id in retained
                .source_ancestors_controlled(control)
                .map_err(transport_proof_error)?
            {
                control.poll().map_err(ProducerFailure::Stopped)?;
                let mut old_source = None;
                for candidate in old.encoding().clauses() {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    if candidate.id == id {
                        old_source = Some(candidate);
                        break;
                    }
                }
                let mut new_source = None;
                for candidate in receiving.encoding().clauses() {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    if candidate.id == id {
                        new_source = Some(candidate);
                        break;
                    }
                }
                let (Some(old_source), Some(new_source)) = (old_source, new_source) else {
                    return Err(TheoryTransportError::ChangedSource.into());
                };
                if old_source.id != new_source.id
                    || old_source.literals.len() != new_source.literals.len()
                {
                    return Err(TheoryTransportError::ChangedSource.into());
                }
                for (&old_literal, &new_literal) in
                    old_source.literals.iter().zip(&new_source.literals)
                {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    if old_literal != new_literal {
                        return Err(TheoryTransportError::ChangedSource.into());
                    }
                }
                let mut matched_origin = false;
                let origins = receiving
                    .checked_origins()
                    .ok_or(TheoryTransportError::InvalidProof)?;
                for &origin in origins {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    matched_origin |= origin == id;
                }
                if !matched_origin {
                    return Err(TheoryTransportError::InvalidProof.into());
                }
            }
            retained
                .theory_ancestors_controlled(control)
                .map_err(transport_proof_error)?
        } else if proof.is_some() {
            return Err(TheoryTransportError::InvalidProof.into());
        } else {
            Vec::new()
        }
    };
    #[cfg(not(feature = "proofs"))]
    let ancestors: Vec<Arc<CheckedTheoryClause>> = Vec::new();
    check_transported_theory(theory, &receiving, control)?;
    for ancestor in &ancestors {
        control.poll().map_err(ProducerFailure::Stopped)?;
        validate_transported_theory(ancestor, &receiving, Some(control)).map_err(|failure| {
            match failure {
                ProducerFailure::Invalid(_) => TheoryTransportError::InvalidProof.into(),
                ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            }
        })?;
    }
    Ok(CheckedTheoryTransport {
        clause,
        receiving,
        #[cfg(feature = "proofs")]
        proof,
    })
}

#[cfg(feature = "proofs")]
fn transport_proof_error(
    failure: ProducerFailure<ConflictError>,
) -> ProducerFailure<TheoryTransportError> {
    match failure {
        ProducerFailure::Invalid(_) => TheoryTransportError::InvalidProof.into(),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

fn check_transported_theory(
    theory: &CheckedTheoryClause,
    receiving: &CheckedEncoding,
    control: &CheckControl,
) -> Result<(), ProducerFailure<TheoryTransportError>> {
    let old = theory.evidence().checked();
    let evidence = theory.evidence();
    if !theory.prefix().same_capture(old) {
        return Err(TheoryTransportError::InvalidCertificate.into());
    }
    theory
        .check_certificate_controlled(control)
        .map_err(|failure| match failure {
            ProducerFailure::Invalid(_) => TheoryTransportError::InvalidCertificate.into(),
            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
        })?;
    for &literal in theory.body() {
        check_transported_literal(old, receiving, literal, control)?;
    }
    for premise in evidence.premises() {
        check_transported_literal(old, receiving, premise.literal(), control)?;
    }
    for truth in evidence.truths() {
        check_transported_term(old, receiving, truth.term, control)?;
    }
    if let Some((left, right, _)) = evidence.disequality() {
        check_transported_term(old, receiving, left, control)?;
        check_transported_term(old, receiving, right, control)?;
    }
    let mut pending: Vec<WitnessId> = Vec::new();
    for path in evidence.paths() {
        for &id in path {
            control.poll().map_err(ProducerFailure::Stopped)?;
            pending.push(id);
        }
    }
    let mut seen = HashSet::new();
    while let Some(id) = pending.pop() {
        control.poll().map_err(ProducerFailure::Stopped)?;
        if !seen.insert(id) {
            continue;
        }
        let witness = evidence
            .witness(id)
            .ok_or(TheoryTransportError::InvalidCertificate)?;
        check_transported_term(old, receiving, witness.witness.left, control)?;
        check_transported_term(old, receiving, witness.witness.right, control)?;
        if let WitnessKind::Congruence { arguments, .. } = &witness.witness.kind {
            for argument in arguments {
                control.poll().map_err(ProducerFailure::Stopped)?;
                check_transported_term(old, receiving, argument.left, control)?;
                check_transported_term(old, receiving, argument.right, control)?;
                for &prior in &argument.prior_path {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    pending.push(prior);
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn validate_transported_theory(
    theory: &CheckedTheoryClause,
    receiving: &CheckedEncoding,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    let limits = CheckLimits::default();
    let unbounded = CheckControl::new(&limits);
    let control = control.unwrap_or(&unbounded);
    let old = theory.evidence().checked();
    if !old
        .encoding()
        .snapshot()
        .compatible_retained_environment(receiving.encoding().snapshot(), control)
        .map_err(ProducerFailure::Stopped)?
    {
        return Err(ConflictError::InvalidProof.into());
    }
    check_transported_theory(theory, receiving, control).map_err(|failure| match failure {
        ProducerFailure::Invalid(_) => ConflictError::InvalidProof.into(),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    })
}

fn check_transported_term(
    old: &CheckedEncoding,
    receiving: &CheckedEncoding,
    term: Term,
    control: &CheckControl,
) -> Result<(), ProducerFailure<TheoryTransportError>> {
    if !old
        .encoding()
        .snapshot()
        .same_retained_term_support(receiving.encoding().snapshot(), term, control)
        .map_err(ProducerFailure::Stopped)?
        || old.encoding().term_literal(term) != receiving.encoding().term_literal(term)
    {
        return Err(TheoryTransportError::ChangedSupport.into());
    }
    Ok(())
}

pub(crate) fn check_transported_literal(
    old: &CheckedEncoding,
    receiving: &CheckedEncoding,
    literal: Literal,
    control: &CheckControl,
) -> Result<(), ProducerFailure<TheoryTransportError>> {
    control.poll().map_err(ProducerFailure::Stopped)?;
    let encoded = receiving.encoding();
    match literal.variable {
        Variable::Theory(TheoryAtom::Equality(left, right)) => {
            check_transported_term(old, receiving, left, control)?;
            check_transported_term(old, receiving, right, control)?;
            if !encoded
                .theory_atoms()
                .contains(&TheoryAtom::Equality(left, right))
            {
                return Err(TheoryTransportError::UnrepresentableLiteral.into());
            }
        }
        Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
            check_transported_term(old, receiving, term, control)?;
            if !encoded
                .theory_atoms()
                .contains(&TheoryAtom::BooleanApplication(term))
            {
                return Err(TheoryTransportError::UnrepresentableLiteral.into());
            }
        }
        Variable::Definition(term) => {
            check_transported_term(old, receiving, term, control)?;
            if !encoded
                .term_literal(term)
                .is_some_and(|mapped| mapped.variable == literal.variable)
            {
                return Err(TheoryTransportError::UnrepresentableLiteral.into());
            }
        }
        Variable::DistinctPair { term, .. } => {
            check_transported_term(old, receiving, term, control)?;
            let mut found = false;
            for clause in encoded.clauses() {
                control.poll().map_err(ProducerFailure::Stopped)?;
                for present in &clause.literals {
                    control.poll().map_err(ProducerFailure::Stopped)?;
                    found |= present.variable == literal.variable;
                }
            }
            if !found {
                return Err(TheoryTransportError::UnrepresentableLiteral.into());
            }
        }
        Variable::Selector(id) => {
            let mut found = false;
            for assertion in encoded.assertions() {
                control.poll().map_err(ProducerFailure::Stopped)?;
                found |= assertion.id == id;
            }
            if !found {
                return Err(TheoryTransportError::UnrepresentableLiteral.into());
            }
        }
    }
    Ok(())
}

#[derive(Clone)]
pub(crate) struct ReasonUse {
    pub(crate) occurrence: OccurrenceId,
    pub(crate) clause: RetainedClause,
}

#[derive(Clone)]
pub(crate) struct AnalyzedConflict {
    pub(crate) conflict: RetainedClause,
    pub(crate) reasons: Vec<ReasonUse>,
    pub(crate) learned: Vec<Literal>,
    pub(crate) uip: Option<Literal>,
    pub(crate) backjump_level: usize,
    #[cfg(feature = "proofs")]
    pub(crate) proof: Option<ResolutionTrace>,
}

impl AnalyzedConflict {
    pub fn learned(&self) -> &[Literal] {
        &self.learned
    }

    pub fn uip(&self) -> Option<Literal> {
        self.uip
    }

    pub fn backjump_level(&self) -> usize {
        self.backjump_level
    }

    pub fn retained_premises(&self) -> impl Iterator<Item = SatClauseId> + '_ {
        std::iter::once(self.conflict.id())
            .chain(self.reasons.iter().map(|reason| reason.clause.id()))
    }
}

pub(crate) fn analyze(
    kernel: &SatKernel,
    conflict: SatClauseId,
    marked_empty_levels: &[usize],
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
) -> Result<AnalyzedConflict, ConflictError> {
    match analyze_inner(
        kernel,
        conflict,
        marked_empty_levels,
        #[cfg(feature = "proofs")]
        proof_store,
        None,
    ) {
        Ok(analyzed) => Ok(analyzed),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded analysis cannot stop"),
    }
}

pub(crate) fn analyze_controlled(
    kernel: &SatKernel,
    conflict: SatClauseId,
    marked_empty_levels: &[usize],
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: &CheckControl,
) -> Result<AnalyzedConflict, ProducerFailure<ConflictError>> {
    analyze_inner(
        kernel,
        conflict,
        marked_empty_levels,
        #[cfg(feature = "proofs")]
        proof_store,
        Some(control),
    )
}

fn analyze_inner(
    kernel: &SatKernel,
    conflict: SatClauseId,
    marked_empty_levels: &[usize],
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<AnalyzedConflict, ProducerFailure<ConflictError>> {
    poll(control)?;
    validate_levels_inner(kernel, marked_empty_levels, control)?;
    let origin = kernel
        .retain_clause(conflict)
        .ok_or(ConflictError::MissingConflict)?;
    if matches!(origin.id(), SatClauseId::DelayedTheory(_)) && origin.checked_theory().is_none() {
        return Err(ConflictError::InvalidProof.into());
    }
    let mut clause = normalize_inner(
        origin.operational().ok_or(ConflictError::InvalidConflict)?,
        control,
    )?;
    if !all_false_inner(kernel, &clause, control)? {
        return Err(ConflictError::InvalidConflict.into());
    }
    let mut reasons = Vec::new();
    #[cfg(feature = "proofs")]
    let mut proof = proof_store.map(|_| ResolutionTrace {
        start: ProofRef::Clause(conflict),
        steps: Vec::new(),
        conclusion: ProofRef::Clause(conflict),
    });
    let mut cursor = kernel.trail_len();

    if kernel.level() == 0 {
        while !clause.is_empty() {
            poll(control)?;
            let event = latest_falsifier_inner(kernel, &clause, None, &mut cursor, control)?;
            let reason = validated_reason_inner(kernel, event.occurrence, control)?;
            let next = resolve_inner(
                &clause,
                reason.operational().ok_or(ConflictError::InvalidReason)?,
                event.literal.variable,
                control,
            )?;
            #[cfg(feature = "proofs")]
            record_step(&mut proof, reason.id(), event.literal.variable, &next);
            reasons.push(ReasonUse {
                occurrence: event.occurrence,
                clause: reason,
            });
            clause = next;
        }
    } else {
        if count_at_level_inner(kernel, &clause, kernel.level(), control)? == 0 {
            return Err(ConflictError::InvalidConflict.into());
        }
        while count_at_level_inner(kernel, &clause, kernel.level(), control)? > 1 {
            poll(control)?;
            let event = latest_falsifier_inner(
                kernel,
                &clause,
                Some(kernel.level()),
                &mut cursor,
                control,
            )?;
            let reason = validated_reason_inner(kernel, event.occurrence, control)?;
            let next = resolve_inner(
                &clause,
                reason.operational().ok_or(ConflictError::InvalidReason)?,
                event.literal.variable,
                control,
            )?;
            #[cfg(feature = "proofs")]
            record_step(&mut proof, reason.id(), event.literal.variable, &next);
            reasons.push(ReasonUse {
                occurrence: event.occurrence,
                clause: reason,
            });
            clause = next;
        }
    }

    let (uip, backjump_level) = metadata_inner(kernel, &clause, control)?;
    let analyzed = AnalyzedConflict {
        conflict: origin,
        reasons,
        learned: clause,
        uip,
        backjump_level,
        #[cfg(feature = "proofs")]
        proof,
    };
    #[cfg(feature = "proofs")]
    if let Some(store) = proof_store {
        check_certificate_inner(kernel, &analyzed, marked_empty_levels, control)?;
        poll(control)?;
        match control {
            Some(control) => check_resolution_controlled(&analyzed, store, control)?,
            None => check_resolution(&analyzed, store)?,
        }
    }
    Ok(analyzed)
}

fn validate_levels(kernel: &SatKernel, marked_empty_levels: &[usize]) -> Result<(), ConflictError> {
    unbounded(validate_levels_inner(kernel, marked_empty_levels, None))
}

fn validate_levels_inner(
    kernel: &SatKernel,
    marked_empty_levels: &[usize],
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    let mut marked = HashSet::with_capacity(marked_empty_levels.len());
    for &level in marked_empty_levels {
        poll(control)?;
        marked.insert(level);
    }
    if marked.len() != marked_empty_levels.len() {
        return Err(ConflictError::InvalidLevel.into());
    }
    for &level in &marked {
        poll(control)?;
        if level == 0 || level > kernel.level() {
            return Err(ConflictError::InvalidLevel.into());
        }
    }
    let mut counts = vec![0usize; kernel.level() + 1];
    for index in 0..kernel.trail_len() {
        poll(control)?;
        let event = kernel
            .trail_event_at(index)
            .ok_or(ConflictError::InvalidLevel)?;
        if event.level > kernel.level() {
            return Err(ConflictError::InvalidLevel.into());
        }
        if event.reason.is_none() {
            if event.level == 0 {
                return Err(ConflictError::InvalidLevel.into());
            }
            counts[event.level] += 1;
        }
    }
    for (level, &decisions) in counts.iter().enumerate().skip(1) {
        poll(control)?;
        if marked.contains(&level) {
            if decisions != 0 {
                return Err(ConflictError::InvalidLevel.into());
            }
        } else if decisions != 1 {
            return Err(ConflictError::InvalidLevel.into());
        }
    }
    Ok(())
}

fn all_false(kernel: &SatKernel, clause: &[Literal]) -> bool {
    unbounded(all_false_inner(kernel, clause, None))
        .expect("all-false inspection cannot produce invalid evidence")
}

fn all_false_inner(
    kernel: &SatKernel,
    clause: &[Literal],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    for literal in clause {
        poll(control)?;
        if kernel
            .assignment_index(literal.variable)
            .and_then(|index| kernel.trail_event_at(index))
            .is_none_or(|event| event.literal.negated == literal.negated)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn count_at_level(
    kernel: &SatKernel,
    clause: &[Literal],
    level: usize,
) -> Result<usize, ConflictError> {
    unbounded(count_at_level_inner(kernel, clause, level, None))
}

fn count_at_level_inner(
    kernel: &SatKernel,
    clause: &[Literal],
    level: usize,
    control: Option<&CheckControl>,
) -> Result<usize, ProducerFailure<ConflictError>> {
    clause.iter().try_fold(0, |count, literal| {
        poll(control)?;
        let index = kernel
            .assignment_index(literal.variable)
            .ok_or(ConflictError::InvalidCertificate)?;
        let event = kernel
            .trail_event_at(index)
            .ok_or(ConflictError::InvalidCertificate)?;
        Ok(count + usize::from(event.level == level))
    })
}

fn latest_falsifier(
    kernel: &SatKernel,
    clause: &[Literal],
    required_level: Option<usize>,
    cursor: &mut usize,
) -> Result<crate::sat::AssignmentEvent, ConflictError> {
    unbounded(latest_falsifier_inner(
        kernel,
        clause,
        required_level,
        cursor,
        None,
    ))
}

fn latest_falsifier_inner(
    kernel: &SatKernel,
    clause: &[Literal],
    required_level: Option<usize>,
    cursor: &mut usize,
    control: Option<&CheckControl>,
) -> Result<crate::sat::AssignmentEvent, ProducerFailure<ConflictError>> {
    for index in (0..*cursor).rev() {
        poll(control)?;
        let event = kernel
            .trail_event_at(index)
            .ok_or(ConflictError::InvalidCertificate)?;
        if required_level.is_some_and(|level| event.level != level) {
            continue;
        }
        let mut contains = false;
        for literal in clause {
            poll(control)?;
            if literal.variable == event.literal.variable {
                contains = true;
                break;
            }
        }
        if contains {
            *cursor = index;
            return Ok(event);
        }
    }
    Err(ConflictError::InvalidCertificate.into())
}

fn validated_reason(
    kernel: &SatKernel,
    occurrence: OccurrenceId,
) -> Result<RetainedClause, ConflictError> {
    unbounded(validated_reason_inner(kernel, occurrence, None))
}

fn validated_reason_inner(
    kernel: &SatKernel,
    occurrence: OccurrenceId,
    control: Option<&CheckControl>,
) -> Result<RetainedClause, ProducerFailure<ConflictError>> {
    let reason = match control {
        Some(control) => kernel.validated_reason_controlled(occurrence, control),
        None => kernel
            .validated_reason(occurrence)
            .map_err(ProducerFailure::Invalid),
    };
    let retained = reason
        .map_err(|failure| match failure {
            ProducerFailure::Invalid(ReasonError::StaleOccurrence) => {
                ProducerFailure::Invalid(ConflictError::StaleOccurrence)
            }
            ProducerFailure::Invalid(ReasonError::InvalidPrefix) => {
                ProducerFailure::Invalid(ConflictError::InvalidReason)
            }
            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
        })?
        .ok_or(ConflictError::InvalidReason)?;
    if matches!(retained.id(), SatClauseId::DelayedTheory(_)) && retained.checked_theory().is_none()
    {
        return Err(ConflictError::InvalidProof.into());
    }
    Ok(retained)
}

pub(crate) fn normalize(literals: &[Literal]) -> Result<Vec<Literal>, ConflictError> {
    unbounded(normalize_inner(literals, None))
}

pub(crate) fn normalize_inner(
    literals: &[Literal],
    control: Option<&CheckControl>,
) -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
    let mut seen = HashSet::with_capacity(literals.len());
    let mut result = Vec::with_capacity(literals.len());
    for &literal in literals {
        poll(control)?;
        if seen.contains(&opposite(literal)) {
            return Err(ConflictError::InvalidProof.into());
        }
        if seen.insert(literal) {
            result.push(literal);
        }
    }
    Ok(result)
}

#[cfg(feature = "proofs")]
fn contract_duplicates_inner(
    literals: &[Literal],
    control: Option<&CheckControl>,
) -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
    let mut seen = HashSet::with_capacity(literals.len());
    let mut result = Vec::with_capacity(literals.len());
    for &literal in literals {
        poll(control)?;
        if seen.insert(literal) {
            result.push(literal);
        }
    }
    Ok(result)
}

pub(crate) fn opposite(literal: Literal) -> Literal {
    Literal {
        negated: !literal.negated,
        ..literal
    }
}

pub(crate) fn resolve(
    left: &[Literal],
    right: &[Literal],
    pivot: Variable,
) -> Result<Vec<Literal>, ConflictError> {
    unbounded(resolve_inner(left, right, pivot, None))
}

pub(crate) fn resolve_inner(
    left: &[Literal],
    right: &[Literal],
    pivot: Variable,
    control: Option<&CheckControl>,
) -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
    poll(control)?;
    let mut left_lit = None;
    for literal in left {
        poll(control)?;
        if literal.variable == pivot {
            left_lit = Some(literal);
            break;
        }
    }
    let left_lit = left_lit.ok_or(ConflictError::InvalidProof)?;
    let mut right_lit = None;
    for literal in right {
        poll(control)?;
        if literal.variable == pivot {
            right_lit = Some(literal);
            break;
        }
    }
    let right_lit = right_lit.ok_or(ConflictError::InvalidProof)?;
    if left_lit.negated == right_lit.negated {
        return Err(ConflictError::InvalidProof.into());
    }
    let mut result = Vec::with_capacity(left.len() + right.len());
    let mut seen = HashSet::new();
    for &literal in left.iter().chain(right).filter(|lit| lit.variable != pivot) {
        poll(control)?;
        if seen.contains(&opposite(literal)) {
            return Err(ConflictError::InvalidProof.into());
        }
        if seen.insert(literal) {
            result.push(literal);
        }
    }
    Ok(result)
}

pub(crate) fn same_set(left: &[Literal], right: &[Literal]) -> bool {
    unbounded(same_set_inner(left, right, None))
        .expect("set comparison cannot produce invalid evidence")
}

pub(crate) fn same_set_inner(
    left: &[Literal],
    right: &[Literal],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    if left.len() != right.len() {
        return Ok(false);
    }
    let mut left_set = HashSet::with_capacity(left.len());
    let mut right_set = HashSet::with_capacity(right.len());
    for &literal in left {
        poll(control)?;
        left_set.insert(literal);
    }
    for &literal in right {
        poll(control)?;
        right_set.insert(literal);
    }
    Ok(left_set == right_set)
}

fn metadata(
    kernel: &SatKernel,
    clause: &[Literal],
) -> Result<(Option<Literal>, usize), ConflictError> {
    unbounded(metadata_inner(kernel, clause, None))
}

fn metadata_inner(
    kernel: &SatKernel,
    clause: &[Literal],
    control: Option<&CheckControl>,
) -> Result<(Option<Literal>, usize), ProducerFailure<ConflictError>> {
    if kernel.level() == 0 {
        return if clause.is_empty() {
            Ok((None, 0))
        } else {
            Err(ConflictError::InvalidCertificate.into())
        };
    }
    let mut uip = None;
    let mut backjump = 0;
    for &literal in clause {
        poll(control)?;
        let index = kernel
            .assignment_index(literal.variable)
            .ok_or(ConflictError::InvalidCertificate)?;
        let event = kernel
            .trail_event_at(index)
            .ok_or(ConflictError::InvalidCertificate)?;
        if event.literal != opposite(literal) {
            return Err(ConflictError::InvalidCertificate.into());
        }
        if event.level == kernel.level() {
            if uip.replace(literal).is_some() {
                return Err(ConflictError::InvalidCertificate.into());
            }
        } else {
            backjump = backjump.max(event.level);
        }
    }
    Ok((
        Some(uip.ok_or(ConflictError::InvalidCertificate)?),
        backjump,
    ))
}

pub(crate) fn check_certificate(
    kernel: &SatKernel,
    analyzed: &AnalyzedConflict,
    marked_empty_levels: &[usize],
) -> Result<(), ConflictError> {
    unbounded(check_certificate_inner(
        kernel,
        analyzed,
        marked_empty_levels,
        None,
    ))
}

pub(crate) fn check_certificate_controlled(
    kernel: &SatKernel,
    analyzed: &AnalyzedConflict,
    marked_empty_levels: &[usize],
    control: &CheckControl,
) -> Result<(), ProducerFailure<ConflictError>> {
    check_certificate_inner(kernel, analyzed, marked_empty_levels, Some(control))
}

fn check_certificate_inner(
    kernel: &SatKernel,
    analyzed: &AnalyzedConflict,
    marked_empty_levels: &[usize],
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    validate_levels_inner(kernel, marked_empty_levels, control)?;
    let current = kernel
        .retain_clause(analyzed.conflict.id())
        .ok_or(ConflictError::MissingConflict)?;
    if !current.same_origin(&analyzed.conflict) {
        return Err(ConflictError::InvalidCertificate.into());
    }
    if matches!(current.id(), SatClauseId::DelayedTheory(_)) && current.checked_theory().is_none() {
        return Err(ConflictError::InvalidProof.into());
    }
    let mut clause = normalize_inner(
        current
            .operational()
            .ok_or(ConflictError::InvalidConflict)?,
        control,
    )?;
    if !all_false_inner(kernel, &clause, control)? {
        return Err(ConflictError::InvalidConflict.into());
    }
    let mut cursor = kernel.trail_len();
    for use_ in &analyzed.reasons {
        poll(control)?;
        if kernel.level() != 0
            && count_at_level_inner(kernel, &clause, kernel.level(), control)? <= 1
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let expected_level = (kernel.level() != 0).then_some(kernel.level());
        let event = latest_falsifier_inner(kernel, &clause, expected_level, &mut cursor, control)?;
        if event.occurrence != use_.occurrence {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let reason = validated_reason_inner(kernel, use_.occurrence, control)?;
        if !reason.same_origin(&use_.clause) {
            return Err(ConflictError::InvalidCertificate.into());
        }
        clause = resolve_inner(
            &clause,
            reason.operational().ok_or(ConflictError::InvalidReason)?,
            event.literal.variable,
            control,
        )?;
        if !all_false_inner(kernel, &clause, control)? {
            return Err(ConflictError::InvalidCertificate.into());
        }
    }
    if !same_set_inner(&clause, &analyzed.learned, control)?
        || normalize_inner(&analyzed.learned, control)?.len() != analyzed.learned.len()
    {
        return Err(ConflictError::InvalidCertificate.into());
    }
    let (uip, backjump) = metadata_inner(kernel, &clause, control)?;
    if uip != analyzed.uip || backjump != analyzed.backjump_level {
        return Err(ConflictError::InvalidCertificate.into());
    }
    if kernel.level() > 0 && count_at_level_inner(kernel, &clause, kernel.level(), control)? != 1 {
        return Err(ConflictError::InvalidCertificate.into());
    }
    if kernel.level() == 0 && !clause.is_empty() {
        return Err(ConflictError::InvalidCertificate.into());
    }
    Ok(())
}

fn poll(control: Option<&CheckControl>) -> Result<(), ProducerFailure<ConflictError>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

#[cfg(feature = "proofs")]
fn same_literals_inner(
    left: &[Literal],
    right: &[Literal],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (&left, &right) in left.iter().zip(right) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(feature = "proofs")]
fn same_optional_literals_inner(
    left: Option<&[Literal]>,
    right: &[Literal],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    match left {
        Some(left) => same_literals_inner(left, right, control),
        None => Ok(false),
    }
}

fn unbounded<T>(result: Result<T, ProducerFailure<ConflictError>>) -> Result<T, ConflictError> {
    match result {
        Ok(value) => Ok(value),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded certificate check cannot stop"),
    }
}

#[derive(Clone)]
pub(crate) enum FinalDerivation {
    OpposingPair { earlier_ordinal: usize },
    ReasonChain(Box<FinalReasonChain>),
}

#[derive(Clone)]
pub(crate) struct FinalReasonChain {
    pub(crate) start: RetainedClause,
    pub(crate) reasons: Vec<ReasonUse>,
    pub(crate) pivots: Vec<Variable>,
    pub(crate) final_clause: Vec<Literal>,
    #[cfg(feature = "proofs")]
    pub(crate) proof: Option<ResolutionTrace>,
}

#[derive(Clone)]
pub(crate) struct FinalAssumptionConflict {
    pub(crate) blocked: BlockedAssumption,
    pub(crate) derivation: FinalDerivation,
    pub(crate) owned: Option<OwnedTerminal>,
}

impl FinalAssumptionConflict {
    pub fn blocked(&self) -> &BlockedAssumption {
        &self.blocked
    }

    pub(crate) fn owned(&self) -> Option<&OwnedTerminal> {
        self.owned.as_ref()
    }

    pub fn final_clause(&self) -> Option<&[Literal]> {
        match &self.derivation {
            FinalDerivation::OpposingPair { .. } => None,
            FinalDerivation::ReasonChain(chain) => Some(&chain.final_clause),
        }
    }
}

pub(crate) fn expected_position(
    checked: &CheckedEncoding,
    ordinal: usize,
) -> Option<AssumptionPosition> {
    let encoding = checked.encoding();
    if let Some(assertion) = encoding.assertions().get(ordinal) {
        return Some(AssumptionPosition {
            origin: AssumptionOrigin::Assertion(assertion.id),
            literal: assertion.selector,
        });
    }
    let temporary_ordinal = ordinal.checked_sub(encoding.assertions().len())?;
    encoding
        .assumptions()
        .get(temporary_ordinal)
        .map(|assumption| AssumptionPosition {
            origin: AssumptionOrigin::Temporary {
                ordinal: temporary_ordinal,
                original: assumption.original,
            },
            literal: assumption.literal,
        })
}

fn live_event(
    kernel: &SatKernel,
    occurrence: OccurrenceId,
) -> Result<(usize, crate::sat::AssignmentEvent), ConflictError> {
    let index = kernel
        .occurrence_index(occurrence)
        .ok_or(ConflictError::StaleOccurrence)?;
    let event = kernel
        .trail_event_at(index)
        .ok_or(ConflictError::StaleOccurrence)?;
    Ok((index, event))
}

fn check_blocked_prefix_inner(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    blocked: &BlockedAssumption,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    poll(control)?;
    if !kernel.identity().same_capture(checked)
        || blocked.ordinal != blocked.applied.len()
        || kernel.level() != blocked.ordinal
        || expected_position(checked, blocked.ordinal) != Some(blocked.position)
    {
        return Err(ConflictError::InvalidCertificate.into());
    }
    let mut marked = Vec::new();
    let mut found_decisions = vec![false; blocked.ordinal];
    for (ordinal, applied) in blocked.applied.iter().enumerate() {
        poll(control)?;
        let level = ordinal + 1;
        let start = *kernel
            .level_starts()
            .get(ordinal)
            .ok_or(ConflictError::InvalidLevel)?;
        let (event_index, event) = live_event(kernel, applied.occurrence)?;
        if expected_position(checked, ordinal) != Some(applied.position)
            || applied.decision_level != level
            || event.literal != applied.position.literal
            || event_index >= kernel.trail_len()
            || start > kernel.trail_len()
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        if applied.was_decision {
            if event.level != level || event.reason.is_some() || event_index != start {
                return Err(ConflictError::InvalidCertificate.into());
            }
        } else {
            if event_index >= start || event.level >= level {
                return Err(ConflictError::InvalidCertificate.into());
            }
            marked.push(level);
        }
    }
    for index in 0..kernel.trail_len() {
        poll(control)?;
        let event = kernel
            .trail_event_at(index)
            .ok_or(ConflictError::InvalidLevel)?;
        if event.reason.is_none() {
            let ordinal = event
                .level
                .checked_sub(1)
                .ok_or(ConflictError::InvalidLevel)?;
            let applied = blocked
                .applied
                .get(ordinal)
                .ok_or(ConflictError::InvalidLevel)?;
            if !applied.was_decision
                || applied.occurrence != event.occurrence
                || found_decisions[ordinal]
            {
                return Err(ConflictError::InvalidLevel.into());
            }
            found_decisions[ordinal] = true;
        }
    }
    for (ordinal, applied) in blocked.applied.iter().enumerate() {
        poll(control)?;
        if applied.was_decision != found_decisions[ordinal] {
            return Err(ConflictError::InvalidLevel.into());
        }
    }
    validate_levels_inner(kernel, &marked, control)?;
    let (_, current) = live_event(kernel, blocked.opposite.occurrence)?;
    if current != blocked.opposite || current.literal != opposite(blocked.position.literal) {
        return Err(ConflictError::InvalidCertificate.into());
    }
    Ok(())
}

fn checked_premise_inner(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    premise: &RetainedClause,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    poll(control)?;
    let current = kernel
        .retain_clause(premise.id())
        .ok_or(ConflictError::InvalidReason)?;
    if !current.same_origin(premise) || premise.operational().is_none() {
        return Err(ConflictError::InvalidReason.into());
    }
    authenticate_premise_inner(checked, premise, control)
}

pub(crate) fn authenticate_premise(
    checked: &CheckedEncoding,
    premise: &RetainedClause,
) -> Result<(), ConflictError> {
    unbounded(authenticate_premise_inner(checked, premise, None))
}

pub(crate) fn authenticate_premise_controlled(
    checked: &CheckedEncoding,
    premise: &RetainedClause,
    control: &CheckControl,
) -> Result<(), ProducerFailure<ConflictError>> {
    authenticate_premise_inner(checked, premise, Some(control))
}

fn authenticate_premise_inner(
    checked: &CheckedEncoding,
    premise: &RetainedClause,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    poll(control)?;
    if premise.operational().is_none() {
        return Err(ConflictError::InvalidReason.into());
    }
    match premise.id() {
        SatClauseId::Source(id) => {
            let raw = premise.source().ok_or(ConflictError::InvalidProof)?;
            let found = checked
                .source_position(id)
                .and_then(|position| checked.encoding().clauses().get(position));
            if !same_source(found, raw, control).map_err(ProducerFailure::Stopped)? {
                return Err(ConflictError::InvalidProof.into());
            }
        }
        SatClauseId::Learned(_) if premise.is_checked_learned() => {}
        SatClauseId::DelayedTheory(_) => {
            let theory = premise
                .checked_theory()
                .ok_or(ConflictError::InvalidProof)?;
            if !std::ptr::eq(theory.evidence().checked(), checked) {
                if !premise.transported_to(checked) {
                    return Err(ConflictError::InvalidProof.into());
                }
                validate_transported_theory(theory, checked, control)?;
            }
            match control {
                Some(control) => theory.check_certificate_controlled(control).map_err(
                    |failure| match failure {
                        ProducerFailure::Invalid(_) => {
                            ProducerFailure::Invalid(ConflictError::InvalidProof)
                        }
                        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                    },
                )?,
                None => theory
                    .check_certificate()
                    .map_err(|_| ConflictError::InvalidProof)?,
            }
        }
        _ => return Err(ConflictError::InvalidProof.into()),
    }
    Ok(())
}

fn check_final_clause_inner(
    kernel: &SatKernel,
    blocked: &BlockedAssumption,
    clause: &[Literal],
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    let target = opposite(blocked.position.literal);
    if !contains_literal_inner(clause, target, control)?
        || normalize_inner(clause, control)?.len() != clause.len()
    {
        return Err(ConflictError::InvalidCertificate.into());
    }
    for &literal in clause {
        poll(control)?;
        if literal == target {
            continue;
        }
        let mut assumption = false;
        for applied in &blocked.applied {
            poll(control)?;
            if applied.was_decision && applied.position.literal == opposite(literal) {
                assumption = true;
                break;
            }
        }
        if !assumption
            || !kernel
                .assignment_index(literal.variable)
                .is_some_and(|index| {
                    kernel
                        .trail_event_at(index)
                        .is_some_and(|event| event.literal == opposite(literal))
                })
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
    }
    Ok(())
}

pub(crate) fn contains_literal_inner(
    clause: &[Literal],
    expected: Literal,
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    for &literal in clause {
        poll(control)?;
        if literal == expected {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn certify_final_assumption(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    blocked: BlockedAssumption,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
) -> Result<FinalAssumptionConflict, ConflictError> {
    unbounded(certify_final_assumption_inner(
        kernel,
        checked,
        blocked,
        #[cfg(feature = "proofs")]
        proof_store,
        None,
    ))
}

pub(crate) fn certify_final_assumption_controlled(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    blocked: BlockedAssumption,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: &CheckControl,
) -> Result<FinalAssumptionConflict, ProducerFailure<ConflictError>> {
    certify_final_assumption_inner(
        kernel,
        checked,
        blocked,
        #[cfg(feature = "proofs")]
        proof_store,
        Some(control),
    )
}

fn certify_final_assumption_inner(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    blocked: BlockedAssumption,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<FinalAssumptionConflict, ProducerFailure<ConflictError>> {
    check_blocked_prefix_inner(kernel, checked, &blocked, control)?;
    let derivation = if blocked.opposite.reason.is_none() {
        let mut earlier_ordinal = None;
        for (ordinal, applied) in blocked.applied.iter().enumerate() {
            poll(control)?;
            if applied.was_decision && applied.occurrence == blocked.opposite.occurrence {
                earlier_ordinal = Some(ordinal);
                break;
            }
        }
        let earlier_ordinal = earlier_ordinal.ok_or(ConflictError::InvalidCertificate)?;
        FinalDerivation::OpposingPair { earlier_ordinal }
    } else {
        let start = validated_reason_inner(kernel, blocked.opposite.occurrence, control)?;
        checked_premise_inner(kernel, checked, &start, control)?;
        let target = blocked.opposite.literal;
        let mut clause = normalize_inner(
            start.operational().ok_or(ConflictError::InvalidReason)?,
            control,
        )?;
        if !contains_literal_inner(&clause, target, control)? {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut reasons = Vec::new();
        let mut pivots = Vec::new();
        #[cfg(feature = "proofs")]
        let mut proof = proof_store.map(|_| ResolutionTrace {
            start: ProofRef::Clause(start.id()),
            steps: Vec::new(),
            conclusion: ProofRef::Clause(start.id()),
        });
        loop {
            poll(control)?;
            let mut next = None;
            for &literal in &clause {
                poll(control)?;
                if literal == target {
                    continue;
                }
                if let Some((index, event)) = kernel
                    .assignment_index(literal.variable)
                    .and_then(|index| kernel.trail_event_at(index).map(|event| (index, event)))
                {
                    if event.reason.is_some()
                        && event.literal == opposite(literal)
                        && next.is_none_or(|(prior, _)| index >= prior)
                    {
                        next = Some((index, event));
                    }
                }
            }
            let Some((_, event)) = next else { break };
            let reason = validated_reason_inner(kernel, event.occurrence, control)?;
            checked_premise_inner(kernel, checked, &reason, control)?;
            let pivot = event.literal.variable;
            let resolved = resolve_inner(
                &clause,
                reason.operational().ok_or(ConflictError::InvalidReason)?,
                pivot,
                control,
            )?;
            if !contains_literal_inner(&resolved, target, control)? {
                return Err(ConflictError::InvalidCertificate.into());
            }
            #[cfg(feature = "proofs")]
            record_step(&mut proof, reason.id(), pivot, &resolved);
            reasons.push(ReasonUse {
                occurrence: event.occurrence,
                clause: reason,
            });
            pivots.push(pivot);
            clause = resolved;
        }
        FinalDerivation::ReasonChain(Box::new(FinalReasonChain {
            start,
            reasons,
            pivots,
            final_clause: clause,
            #[cfg(feature = "proofs")]
            proof,
        }))
    };
    let certificate = FinalAssumptionConflict {
        blocked,
        derivation,
        owned: None,
    };
    check_final_assumption_inner(
        kernel,
        checked,
        &certificate,
        #[cfg(feature = "proofs")]
        proof_store,
        control,
    )?;
    Ok(certificate)
}

pub(crate) fn check_final_assumption(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    certificate: &FinalAssumptionConflict,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
) -> Result<(), ConflictError> {
    unbounded(check_final_assumption_inner(
        kernel,
        checked,
        certificate,
        #[cfg(feature = "proofs")]
        proof_store,
        None,
    ))
}

pub(crate) fn check_final_assumption_controlled(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    certificate: &FinalAssumptionConflict,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: &CheckControl,
) -> Result<(), ProducerFailure<ConflictError>> {
    check_final_assumption_inner(
        kernel,
        checked,
        certificate,
        #[cfg(feature = "proofs")]
        proof_store,
        Some(control),
    )
}

fn check_final_assumption_inner(
    kernel: &SatKernel,
    checked: &CheckedEncoding,
    certificate: &FinalAssumptionConflict,
    #[cfg(feature = "proofs")] proof_store: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    let blocked = &certificate.blocked;
    check_blocked_prefix_inner(kernel, checked, blocked, control)?;
    #[cfg(feature = "proofs")]
    if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled
        && proof_store.is_none()
    {
        return Err(ConflictError::InvalidProof.into());
    }
    match &certificate.derivation {
        FinalDerivation::OpposingPair { earlier_ordinal } => {
            let earlier = blocked
                .applied
                .get(*earlier_ordinal)
                .ok_or(ConflictError::InvalidCertificate)?;
            if !earlier.was_decision
                || earlier.occurrence != blocked.opposite.occurrence
                || earlier.position.literal != blocked.opposite.literal
            {
                return Err(ConflictError::InvalidCertificate.into());
            }
        }
        FinalDerivation::ReasonChain(chain) => {
            let FinalReasonChain {
                start,
                reasons,
                pivots,
                final_clause,
                #[cfg(feature = "proofs")]
                proof,
            } = chain.as_ref();
            if blocked.opposite.reason.is_none() || reasons.len() != pivots.len() {
                return Err(ConflictError::InvalidCertificate.into());
            }
            let current_start =
                validated_reason_inner(kernel, blocked.opposite.occurrence, control)?;
            if !current_start.same_origin(start) {
                return Err(ConflictError::InvalidReason.into());
            }
            checked_premise_inner(kernel, checked, start, control)?;
            let target = blocked.opposite.literal;
            let mut clause = normalize_inner(
                start.operational().ok_or(ConflictError::InvalidReason)?,
                control,
            )?;
            if !contains_literal_inner(&clause, target, control)? {
                return Err(ConflictError::InvalidCertificate.into());
            }
            for (reason_use, &pivot) in reasons.iter().zip(pivots) {
                poll(control)?;
                let (index, event) = live_event(kernel, reason_use.occurrence)?;
                let target_index = kernel
                    .occurrence_index(blocked.opposite.occurrence)
                    .ok_or(ConflictError::StaleOccurrence)?;
                if index >= target_index
                    || event.literal.variable != pivot
                    || !contains_literal_inner(&clause, opposite(event.literal), control)?
                {
                    return Err(ConflictError::InvalidCertificate.into());
                }
                let current_reason =
                    validated_reason_inner(kernel, reason_use.occurrence, control)?;
                if !current_reason.same_origin(&reason_use.clause) {
                    return Err(ConflictError::InvalidReason.into());
                }
                checked_premise_inner(kernel, checked, &reason_use.clause, control)?;
                clause = resolve_inner(
                    &clause,
                    reason_use
                        .clause
                        .operational()
                        .ok_or(ConflictError::InvalidReason)?,
                    pivot,
                    control,
                )?;
                if !contains_literal_inner(&clause, target, control)? {
                    return Err(ConflictError::InvalidCertificate.into());
                }
            }
            if !same_set_inner(&clause, final_clause, control)?
                || clause.len() != final_clause.len()
            {
                return Err(ConflictError::InvalidCertificate.into());
            }
            check_final_clause_inner(kernel, blocked, final_clause, control)?;
            #[cfg(feature = "proofs")]
            if let Some(store) = proof_store {
                let analyzed = AnalyzedConflict {
                    conflict: start.clone(),
                    reasons: reasons.clone(),
                    learned: final_clause.clone(),
                    uip: None,
                    backjump_level: 0,
                    proof: proof.clone(),
                };
                match control {
                    Some(control) => check_resolution_controlled(&analyzed, store, control)?,
                    None => check_resolution(&analyzed, store)?,
                }
            }
        }
    }
    Ok(())
}

#[cfg(feature = "proofs")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ProofRef {
    Clause(SatClauseId),
    Step(usize),
}

#[cfg(feature = "proofs")]
#[derive(Clone, Debug)]
pub(crate) struct ResolutionStep {
    pub(crate) left: ProofRef,
    pub(crate) right: ProofRef,
    pub(crate) pivot: Variable,
    pub(crate) result: Vec<Literal>,
}

#[cfg(feature = "proofs")]
#[derive(Clone, Debug)]
pub(crate) struct ResolutionTrace {
    pub(crate) start: ProofRef,
    pub(crate) steps: Vec<ResolutionStep>,
    pub(crate) conclusion: ProofRef,
}

#[cfg(feature = "proofs")]
fn record_step(
    trace: &mut Option<ResolutionTrace>,
    reason: SatClauseId,
    pivot: Variable,
    result: &[Literal],
) {
    if let Some(trace) = trace {
        let next = ProofRef::Step(trace.steps.len());
        trace.steps.push(ResolutionStep {
            left: trace.conclusion,
            right: ProofRef::Clause(reason),
            pivot,
            result: result.to_vec(),
        });
        trace.conclusion = next;
    }
}

#[cfg(feature = "proofs")]
pub(crate) struct ProofNode {
    pub(crate) id: SatClauseId,
    pub(crate) clause: Vec<Literal>,
    pub(crate) raw: Option<Vec<Literal>>,
    pub(crate) trace: Option<ResolutionTrace>,
    pub(crate) theory: Option<Arc<CheckedTheoryClause>>,
    pub(crate) parents: Vec<Arc<ProofNode>>,
}

#[cfg(feature = "proofs")]
impl Drop for ProofNode {
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.parents);
        // Evidence also owns parent proofs; pending keeps them alive during its drop.
        drop(self.theory.take());
        while let Some(parent) = pending.pop() {
            if let Some(mut node) = Arc::into_inner(parent) {
                pending.append(&mut node.parents);
            }
        }
    }
}

#[cfg(feature = "proofs")]
#[derive(Clone)]
pub(crate) struct RetainedProof(Arc<ProofNode>, Option<Arc<ProofAdmission>>);

#[cfg(feature = "proofs")]
pub(crate) struct ProofAdmission {
    receiving: Arc<CheckedEncoding>,
    transports: Vec<Arc<RetainedTheoryTransport>>,
}

#[cfg(feature = "proofs")]
impl ProofAdmission {
    pub(crate) fn new(
        receiving: Arc<CheckedEncoding>,
        transports: Vec<Arc<RetainedTheoryTransport>>,
    ) -> Self {
        Self {
            receiving,
            transports,
        }
    }

    fn matches(&self, checked: &CheckedEncoding) -> bool {
        std::ptr::eq(self.receiving.as_ref(), checked)
    }

    fn authorizes(
        &self,
        node: &Arc<ProofNode>,
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<bool, ProducerFailure<ConflictError>> {
        if !self.matches(checked) {
            return Ok(false);
        }
        for token in &self.transports {
            poll(control)?;
            if token.same_receiving_capture(checked)
                && token.id == node.id
                && node
                    .theory
                    .as_ref()
                    .zip(token.theory.as_ref())
                    .is_some_and(|(current, expected)| Arc::ptr_eq(current, expected))
                && token
                    .proof_node
                    .as_ref()
                    .is_some_and(|proof| Arc::ptr_eq(proof, node))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

#[cfg(feature = "proofs")]
impl RetainedProof {
    pub(crate) fn node(&self) -> &Arc<ProofNode> {
        &self.0
    }

    #[cfg(test)]
    fn bare(node: Arc<ProofNode>) -> Self {
        Self(node, None)
    }

    pub(crate) fn id(&self) -> SatClauseId {
        self.0.id
    }

    pub(crate) fn check(&self, checked: &CheckedEncoding) -> Result<(), ConflictError> {
        unbounded(self.check_inner(checked, None))
    }

    pub(crate) fn check_controlled(
        &self,
        checked: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        self.check_inner(checked, Some(control))
    }

    fn check_inner(
        &self,
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        poll(control)?;
        if checked.encoding().snapshot().config().proof_mode != ProofMode::Enabled {
            return Err(ConflictError::InvalidProof.into());
        }
        let mut seen = HashMap::new();
        let mut active = HashSet::new();
        let admission = self
            .1
            .as_deref()
            .filter(|admission| admission.matches(checked));
        check_retained_node(
            &self.0,
            checked,
            admission,
            false,
            &mut seen,
            &mut active,
            control,
        )
    }

    pub(crate) fn matches_clause(&self, clause: &RetainedClause) -> bool {
        proof_matches_retained(&self.0, clause)
    }

    pub(crate) fn matches_clause_controlled(
        &self,
        clause: &RetainedClause,
        control: &CheckControl,
    ) -> Result<bool, ProducerFailure<ConflictError>> {
        proof_matches_retained_inner(&self.0, clause, Some(control))
    }

    pub(crate) fn clause(&self) -> &[Literal] {
        &self.0.clause
    }

    pub(crate) fn theory_ancestors(&self) -> Vec<Arc<CheckedTheoryClause>> {
        unbounded(self.theory_ancestors_inner(None))
            .expect("ancestor traversal has no invalid result")
    }

    pub(crate) fn theory_ancestors_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<Vec<Arc<CheckedTheoryClause>>, ProducerFailure<ConflictError>> {
        self.theory_ancestors_inner(Some(control))
    }

    fn theory_ancestors_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<Vec<Arc<CheckedTheoryClause>>, ProducerFailure<ConflictError>> {
        let mut pending = vec![&self.0];
        let mut seen = HashSet::new();
        let mut theories = Vec::new();
        while let Some(node) = pending.pop() {
            poll(control)?;
            if !seen.insert(Arc::as_ptr(node) as usize) {
                continue;
            }
            if let Some(theory) = &node.theory {
                theories.push(Arc::clone(theory));
            }
            for parent in &node.parents {
                poll(control)?;
                pending.push(parent);
            }
        }
        Ok(theories)
    }

    pub(crate) fn source_ancestors(&self) -> HashSet<ClauseId> {
        unbounded(self.source_ancestors_inner(None))
            .expect("ancestor traversal has no invalid result")
    }

    pub(crate) fn source_ancestors_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<HashSet<ClauseId>, ProducerFailure<ConflictError>> {
        self.source_ancestors_inner(Some(control))
    }

    fn source_ancestors_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<HashSet<ClauseId>, ProducerFailure<ConflictError>> {
        let mut pending = vec![&self.0];
        let mut seen = HashSet::new();
        let mut sources = HashSet::new();
        while let Some(node) = pending.pop() {
            poll(control)?;
            if !seen.insert(Arc::as_ptr(node) as usize) {
                continue;
            }
            if let SatClauseId::Source(id) = node.id {
                sources.insert(id);
            }
            for parent in &node.parents {
                poll(control)?;
                pending.push(parent);
            }
        }
        Ok(sources)
    }
}

#[cfg(feature = "proofs")]
fn check_retained_node(
    node: &Arc<ProofNode>,
    checked: &CheckedEncoding,
    admission: Option<&ProofAdmission>,
    transported_subtree: bool,
    seen: &mut HashMap<SatClauseId, Arc<ProofNode>>,
    active: &mut HashSet<SatClauseId>,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    enum Frame<'a> {
        Enter(&'a Arc<ProofNode>, bool),
        Learned {
            node: &'a Arc<ProofNode>,
            next: usize,
            parents: HashMap<SatClauseId, &'a [Literal]>,
            transported_subtree: bool,
        },
        Theory {
            node: &'a Arc<ProofNode>,
            next: usize,
            expected: HashSet<SatClauseId>,
            transported_subtree: bool,
        },
    }

    let mut pending = vec![Frame::Enter(node, transported_subtree)];
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Enter(node, transported_subtree) => {
                poll(control)?;
                if active.contains(&node.id) {
                    return Err(ConflictError::InvalidProof.into());
                }
                if let Some(previous) = seen.get(&node.id) {
                    if !Arc::ptr_eq(previous, node) {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    continue;
                }
                active.insert(node.id);
                seen.insert(node.id, Arc::clone(node));
                match node.id {
                    SatClauseId::Source(id) => {
                        let position = checked
                            .source_position(id)
                            .ok_or(ConflictError::InvalidProof)?;
                        let expected = checked
                            .encoding()
                            .clauses()
                            .get(position)
                            .filter(|clause| clause.id == id)
                            .ok_or(ConflictError::InvalidProof)?;
                        if checked
                            .checked_origins()
                            .and_then(|origins| origins.get(position))
                            != Some(&id)
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        if !same_optional_literals_inner(
                            node.raw.as_deref(),
                            &expected.literals,
                            control,
                        )? || !same_literals_inner(
                            &node.clause,
                            &contract_duplicates_inner(&expected.literals, control)?,
                            control,
                        )? || node.trace.is_some()
                            || node.theory.is_some()
                            || !node.parents.is_empty()
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        active.remove(&node.id);
                    }
                    SatClauseId::Learned(_) => {
                        if node.raw.is_some() || node.theory.is_some() {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        node.trace.as_ref().ok_or(ConflictError::InvalidProof)?;

                        pending.push(Frame::Learned {
                            node,
                            next: 0,
                            parents: HashMap::new(),
                            transported_subtree,
                        });
                    }
                    SatClauseId::DelayedTheory(_) => {
                        let theory = node.theory.as_ref().ok_or(ConflictError::InvalidProof)?;
                        if node.raw.is_some()
                            || node.trace.is_some()
                            || !same_literals_inner(&node.clause, theory.body(), control)?
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        let transported_here = !std::ptr::eq(theory.evidence().checked(), checked);
                        let authorized_here = match admission {
                            Some(admission) => admission.authorizes(node, checked, control)?,
                            None => false,
                        };
                        if transported_here && !transported_subtree && !authorized_here {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        if transported_here {
                            validate_transported_theory(theory, checked, control)?;
                        }
                        let certificate = match control {
                            Some(control) => theory.check_certificate_controlled(control),
                            None => theory.check_certificate().map_err(ProducerFailure::Invalid),
                        };
                        certificate.map_err(|failure| match failure {
                            ProducerFailure::Invalid(_) => {
                                ProducerFailure::Invalid(ConflictError::InvalidProof)
                            }
                            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                        })?;
                        let mut expected = HashSet::new();
                        for premise in theory.evidence().premises() {
                            poll(control)?;
                            if let Some(reason) = premise.reason() {
                                expected.insert(reason.id());
                            }
                        }
                        if expected.len() != node.parents.len() {
                            return Err(ConflictError::InvalidProof.into());
                        }

                        pending.push(Frame::Theory {
                            node,
                            next: 0,
                            expected,
                            transported_subtree: transported_subtree || authorized_here,
                        });
                    }
                }
            }
            Frame::Learned {
                node,
                next,
                mut parents,
                transported_subtree,
            } => {
                if next > 0 {
                    let parent = &node.parents[next - 1];
                    if parents
                        .insert(parent.id, parent.clause.as_slice())
                        .is_some()
                    {
                        return Err(ConflictError::InvalidProof.into());
                    }
                }
                if let Some(parent) = node.parents.get(next) {
                    poll(control)?;
                    pending.push(Frame::Learned {
                        node,
                        next: next + 1,
                        parents,
                        transported_subtree,
                    });
                    pending.push(Frame::Enter(parent, transported_subtree));
                    continue;
                }
                let trace = node.trace.as_ref().ok_or(ConflictError::InvalidProof)?;
                let mut referenced = HashSet::new();
                for reference in std::iter::once(trace.start)
                    .chain(trace.steps.iter().flat_map(|step| [step.left, step.right]))
                    .chain(std::iter::once(trace.conclusion))
                {
                    poll(control)?;
                    if let ProofRef::Clause(id) = reference {
                        referenced.insert(id);
                    }
                }
                if referenced.len() != parents.len() {
                    return Err(ConflictError::InvalidProof.into());
                }
                for id in &referenced {
                    poll(control)?;
                    if !parents.contains_key(id) {
                        return Err(ConflictError::InvalidProof.into());
                    }
                }
                let mut results = Vec::with_capacity(trace.steps.len());
                let mut prior = trace.start;
                for (index, step) in trace.steps.iter().enumerate() {
                    poll(control)?;
                    if step.left != prior {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    let left = retained_ref(step.left, &parents, &results, control)?;
                    let right = retained_ref(step.right, &parents, &results, control)?;
                    let derived = resolve_inner(&left, &right, step.pivot, control)?;
                    if !same_set_inner(&derived, &step.result, control)?
                        || normalize_inner(&step.result, control)?.len() != step.result.len()
                    {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    results.push(derived);
                    prior = ProofRef::Step(index);
                }
                if trace.conclusion != prior {
                    return Err(ConflictError::InvalidProof.into());
                }
                let conclusion = retained_ref(trace.conclusion, &parents, &results, control)?;
                if !same_set_inner(&conclusion, &node.clause, control)?
                    || normalize_inner(&node.clause, control)?.len() != node.clause.len()
                {
                    return Err(ConflictError::InvalidProof.into());
                }
                active.remove(&node.id);
            }
            Frame::Theory {
                node,
                next,
                expected,
                transported_subtree,
            } => {
                if let Some(parent) = node.parents.get(next) {
                    poll(control)?;
                    if !expected.contains(&parent.id) {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    pending.push(Frame::Theory {
                        node,
                        next: next + 1,
                        expected,
                        transported_subtree,
                    });
                    pending.push(Frame::Enter(parent, transported_subtree));
                    continue;
                }
                let theory = node.theory.as_ref().ok_or(ConflictError::InvalidProof)?;
                for premise in theory.evidence().premises() {
                    poll(control)?;
                    if let Some(reason) = premise.reason() {
                        let mut parent = None;
                        for candidate in &node.parents {
                            poll(control)?;
                            if candidate.id == reason.id() {
                                parent = Some(candidate);
                                break;
                            }
                        }
                        let parent = parent.ok_or(ConflictError::InvalidProof)?;
                        let attached_valid = match premise.proof() {
                            Some(proof) => {
                                Arc::ptr_eq(&proof.0, parent)
                                    && proof_matches_retained_inner(&proof.0, reason, control)?
                            }
                            None => true,
                        };
                        if !proof_matches_retained_inner(parent, reason, control)?
                            || !attached_valid
                            || (matches!(
                                reason.id(),
                                SatClauseId::Learned(_) | SatClauseId::DelayedTheory(_)
                            ) && premise.proof().is_none())
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                    }
                }
                active.remove(&node.id);
            }
        }
    }
    Ok(())
}

#[cfg(feature = "proofs")]
fn retained_ref(
    reference: ProofRef,
    parents: &HashMap<SatClauseId, &[Literal]>,
    steps: &[Vec<Literal>],
    control: Option<&CheckControl>,
) -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
    let literals: &[Literal] = match reference {
        ProofRef::Clause(id) => parents
            .get(&id)
            .copied()
            .ok_or(ConflictError::InvalidProof)?,
        ProofRef::Step(index) => steps
            .get(index)
            .map(Vec::as_slice)
            .ok_or(ConflictError::InvalidProof)?,
    };
    let mut copied = Vec::with_capacity(literals.len());
    for &literal in literals {
        poll(control)?;
        copied.push(literal);
    }
    Ok(copied)
}

#[cfg(feature = "proofs")]
pub(crate) struct ProofStore {
    capture: ProofCapture,
    source: HashMap<ClauseId, Arc<ProofNode>>,
    learned: HashMap<SatClauseId, Arc<ProofNode>>,
    theory: HashMap<SatClauseId, Arc<ProofNode>>,
    admission: Option<Arc<ProofAdmission>>,
}

#[cfg(feature = "proofs")]
enum ProofCapture {
    Owned(QuerySnapshot),
    Shared(Arc<CheckedEncoding>),
}

#[cfg(feature = "proofs")]
impl ProofCapture {
    fn snapshot(&self) -> &QuerySnapshot {
        match self {
            Self::Owned(snapshot) => snapshot,
            Self::Shared(checked) => checked.encoding().snapshot(),
        }
    }
}

#[cfg(feature = "proofs")]
impl ProofStore {
    #[cfg(test)]
    pub(crate) fn admission_probe(&self) -> Option<Weak<ProofAdmission>> {
        self.admission.as_ref().map(Arc::downgrade)
    }

    pub(crate) fn retained_counts(&self) -> (usize, usize, usize) {
        (self.source.len(), self.learned.len(), self.theory.len())
    }

    pub fn new(checked: &CheckedEncoding) -> Option<Self> {
        unbounded(Self::new_inner(checked, None, None))
            .expect("proof store construction has no invalid result")
    }

    pub(crate) fn new_controlled(
        checked: &Arc<CheckedEncoding>,
        control: &CheckControl,
    ) -> Result<Option<Self>, ProducerFailure<ConflictError>> {
        Self::new_inner(checked, Some(control), Some(checked))
    }

    fn new_inner(
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
        shared: Option<&Arc<CheckedEncoding>>,
    ) -> Result<Option<Self>, ProducerFailure<ConflictError>> {
        poll(control)?;
        let Some(origins) = checked.checked_origins() else {
            return Ok(None);
        };
        if origins.len() != checked.encoding().clauses().len() {
            return Ok(None);
        }
        let mut source = HashMap::new();
        for (clause, &origin) in checked.encoding().clauses().iter().zip(origins) {
            poll(control)?;
            if clause.id != origin {
                return Ok(None);
            }
            let normalized = contract_duplicates_inner(&clause.literals, control)?;
            let mut raw = Vec::with_capacity(clause.literals.len());
            for &literal in &clause.literals {
                poll(control)?;
                raw.push(literal);
            }
            if source
                .insert(
                    origin,
                    Arc::new(ProofNode {
                        id: SatClauseId::Source(origin),
                        clause: normalized,
                        raw: Some(raw),
                        trace: None,
                        theory: None,
                        parents: Vec::new(),
                    }),
                )
                .is_some()
            {
                return Ok(None);
            }
        }
        Ok(Some(Self {
            capture: match shared {
                Some(checked) => ProofCapture::Shared(Arc::clone(checked)),
                None => ProofCapture::Owned(checked.encoding().snapshot().clone()),
            },
            source,
            learned: HashMap::new(),
            theory: HashMap::new(),
            admission: None,
        }))
    }

    pub(crate) fn admit_rebind(&mut self, admission: Arc<ProofAdmission>) {
        self.admission = Some(admission);
    }

    fn existing(&self, id: SatClauseId) -> Option<&Arc<ProofNode>> {
        match id {
            SatClauseId::Source(id) => self.source.get(&id),
            SatClauseId::Learned(_) => self.learned.get(&id),
            SatClauseId::DelayedTheory(_) => self.theory.get(&id),
        }
    }

    fn compatible_capture_inner(
        &self,
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<bool, ProducerFailure<ConflictError>> {
        poll(control)?;
        let next = checked.encoding().snapshot();
        let capture = self.capture.snapshot();
        if capture.same_capture(next) {
            return Ok(true);
        }
        let compatible = match control {
            Some(control) => capture
                .compatible_retained_environment(next, control)
                .map_err(ProducerFailure::Stopped)?,
            None => {
                capture.owner() == next.owner()
                    && capture.mutation_epoch() == next.mutation_epoch()
                    && capture.config() == next.config()
                    && capture.same_live_signature(next)
                    && capture.assertions() == next.assertions()
            }
        };
        if !compatible {
            return Ok(false);
        }
        let Some(origins) = checked.checked_origins() else {
            return Ok(false);
        };
        if origins.len() != self.source.len() {
            return Ok(false);
        }
        for (clause, &id) in checked.encoding().clauses().iter().zip(origins) {
            poll(control)?;
            let raw = self.source.get(&id).and_then(|node| node.raw.as_deref());
            if id != clause.id || !same_optional_literals_inner(raw, &clause.literals, control)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn retain_checked(
        &self,
        clause: &RetainedClause,
        checked: &CheckedEncoding,
    ) -> Result<RetainedProof, ConflictError> {
        unbounded(self.retain_checked_inner(clause, checked, None, None))
    }

    pub(crate) fn retain_checked_controlled(
        &self,
        clause: &RetainedClause,
        checked: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<RetainedProof, ProducerFailure<ConflictError>> {
        self.retain_checked_inner(clause, checked, None, Some(control))
    }

    pub(crate) fn retain_checked_for_rebind(
        &self,
        clause: &RetainedClause,
        checked: &CheckedEncoding,
        admission: &Arc<ProofAdmission>,
    ) -> Result<RetainedProof, ConflictError> {
        unbounded(self.retain_checked_inner(clause, checked, Some(admission), None))
    }

    pub(crate) fn retain_checked_for_rebind_controlled(
        &self,
        clause: &RetainedClause,
        checked: &CheckedEncoding,
        admission: &Arc<ProofAdmission>,
        control: &CheckControl,
    ) -> Result<RetainedProof, ProducerFailure<ConflictError>> {
        self.retain_checked_inner(clause, checked, Some(admission), Some(control))
    }

    fn retain_checked_inner(
        &self,
        clause: &RetainedClause,
        checked: &CheckedEncoding,
        provisional: Option<&Arc<ProofAdmission>>,
        control: Option<&CheckControl>,
    ) -> Result<RetainedProof, ProducerFailure<ConflictError>> {
        if !self.compatible_capture_inner(checked, control)? {
            return Err(ConflictError::InvalidProof.into());
        }
        let node = self
            .existing(clause.id())
            .ok_or(ConflictError::InvalidProof)?;
        let admission = provisional.or(self.admission.as_ref()).cloned();
        let retained = RetainedProof(Arc::clone(node), admission);
        if !proof_matches_retained_inner(&retained.0, clause, control)? {
            return Err(ConflictError::InvalidProof.into());
        }
        retained.check_inner(checked, control)?;
        Ok(retained)
    }

    pub fn register_learned(
        &mut self,
        id: SatClauseId,
        analyzed: &AnalyzedConflict,
    ) -> Result<(), ConflictError> {
        unbounded(self.register_learned_inner(id, analyzed, None))
    }

    pub(crate) fn register_learned_controlled(
        &mut self,
        id: SatClauseId,
        analyzed: &AnalyzedConflict,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        self.register_learned_inner(id, analyzed, Some(control))
    }

    fn register_learned_inner(
        &mut self,
        id: SatClauseId,
        analyzed: &AnalyzedConflict,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        poll(control)?;
        if !matches!(id, SatClauseId::Learned(_)) || self.learned.contains_key(&id) {
            return Err(ConflictError::InvalidProof.into());
        }
        check_resolution_inner(analyzed, self, control)?;
        let trace = analyzed.proof.clone().ok_or(ConflictError::InvalidProof)?;
        let mut seen = HashSet::new();
        let mut parents = Vec::new();
        for clause in analyzed.retained_premises() {
            poll(control)?;
            if seen.insert(clause) {
                parents.push(Arc::clone(
                    self.existing(clause).ok_or(ConflictError::InvalidProof)?,
                ));
            }
        }
        poll(control)?;
        self.learned.insert(
            id,
            Arc::new(ProofNode {
                id,
                clause: analyzed.learned.clone(),
                raw: None,
                trace: Some(trace),
                theory: None,
                parents,
            }),
        );
        Ok(())
    }

    pub fn learned_clause(&self, id: SatClauseId) -> Option<&[Literal]> {
        self.learned.get(&id).map(|node| node.clause.as_slice())
    }

    pub(crate) fn prepare_theory(
        &self,
        id: SatClauseId,
        theory: Arc<CheckedTheoryClause>,
        checked: &CheckedEncoding,
    ) -> Result<RetainedProof, ConflictError> {
        unbounded(self.prepare_theory_inner(id, theory, checked, None))
    }

    pub(crate) fn prepare_theory_controlled(
        &self,
        id: SatClauseId,
        theory: Arc<CheckedTheoryClause>,
        checked: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<RetainedProof, ProducerFailure<ConflictError>> {
        self.prepare_theory_inner(id, theory, checked, Some(control))
    }

    fn prepare_theory_inner(
        &self,
        id: SatClauseId,
        theory: Arc<CheckedTheoryClause>,
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<RetainedProof, ProducerFailure<ConflictError>> {
        poll(control)?;
        if !matches!(id, SatClauseId::DelayedTheory(_))
            || self.existing(id).is_some()
            || !self.compatible_capture_inner(checked, control)?
            || !std::ptr::eq(theory.evidence().checked(), checked)
        {
            return Err(ConflictError::InvalidProof.into());
        }
        let certificate = match control {
            Some(control) => theory.check_certificate_controlled(control),
            None => theory.check_certificate().map_err(ProducerFailure::Invalid),
        };
        certificate.map_err(|failure| match failure {
            ProducerFailure::Invalid(_) => ProducerFailure::Invalid(ConflictError::InvalidProof),
            ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
        })?;
        let mut seen = HashSet::new();
        let mut parents = Vec::new();
        for premise in theory.evidence().premises() {
            poll(control)?;
            let Some(reason) = premise.reason() else {
                continue;
            };
            let parent = self
                .existing(reason.id())
                .ok_or(ConflictError::InvalidProof)?;
            let attached_valid = match premise.proof() {
                Some(proof) => {
                    Arc::ptr_eq(&proof.0, parent)
                        && proof_matches_retained_inner(&proof.0, reason, control)?
                }
                None => true,
            };
            if !proof_matches_retained_inner(parent, reason, control)?
                || !attached_valid
                || (matches!(
                    reason.id(),
                    SatClauseId::Learned(_) | SatClauseId::DelayedTheory(_)
                ) && premise.proof().is_none())
            {
                return Err(ConflictError::InvalidProof.into());
            }
            if seen.insert(reason.id()) {
                parents.push(Arc::clone(parent));
            }
        }
        let prepared = RetainedProof(
            Arc::new(ProofNode {
                id,
                clause: theory.body().to_vec(),
                raw: None,
                trace: None,
                theory: Some(theory),
                parents,
            }),
            self.admission.clone(),
        );
        prepared.check_inner(checked, control)?;
        Ok(prepared)
    }

    pub(crate) fn commit_theory(&mut self, proof: RetainedProof) {
        assert!(matches!(proof.id(), SatClauseId::DelayedTheory(_)));
        assert!(self.theory.insert(proof.id(), proof.0).is_none());
    }
}

#[cfg(feature = "proofs")]
fn proof_matches_retained(node: &ProofNode, reason: &RetainedClause) -> bool {
    unbounded(proof_matches_retained_inner(node, reason, None))
        .expect("proof match has no invalid result")
}

#[cfg(feature = "proofs")]
fn proof_matches_retained_inner(
    node: &ProofNode,
    reason: &RetainedClause,
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ConflictError>> {
    poll(control)?;
    if node.id != reason.id() {
        return Ok(false);
    }
    let body = match normalize_inner(reason.literals(), control) {
        Ok(body) => body,
        Err(ProducerFailure::Invalid(_)) => return Ok(false),
        Err(ProducerFailure::Stopped(reason)) => return Err(ProducerFailure::Stopped(reason)),
    };
    if !same_set_inner(&body, &node.clause, control)? {
        return Ok(false);
    }
    Ok(match node.id {
        SatClauseId::Source(id) => match reason.source() {
            Some(raw) if raw.id == id && reason.proof_source() == Some(id) => {
                same_optional_literals_inner(node.raw.as_deref(), &raw.literals, control)?
            }
            _ => false,
        },
        SatClauseId::Learned(_) => reason.is_checked_learned() && node.theory.is_none(),
        SatClauseId::DelayedTheory(_) => reason
            .checked_theory()
            .zip(node.theory.as_ref())
            .is_some_and(|(left, right)| Arc::ptr_eq(left, right)),
    })
}

#[cfg(feature = "proofs")]
fn proof_clause_inner(
    reference: ProofRef,
    identities: &HashMap<SatClauseId, &RetainedClause>,
    store: &ProofStore,
    earlier_steps: &[Vec<Literal>],
    control: Option<&CheckControl>,
) -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
    poll(control)?;
    match reference {
        ProofRef::Step(index) => earlier_steps
            .get(index)
            .cloned()
            .ok_or(ConflictError::InvalidProof.into()),
        ProofRef::Clause(id) => {
            let premise = identities.get(&id).ok_or(ConflictError::InvalidProof)?;
            let certified = store.existing(id).ok_or(ConflictError::InvalidProof)?;
            if !proof_matches_retained_inner(certified, premise, control)? {
                return Err(ConflictError::InvalidProof.into());
            }
            Ok(certified.clause.clone())
        }
    }
}

#[cfg(feature = "proofs")]
pub(crate) fn check_resolution(
    analyzed: &AnalyzedConflict,
    store: &ProofStore,
) -> Result<(), ConflictError> {
    unbounded(check_resolution_inner(analyzed, store, None))
}

#[cfg(feature = "proofs")]
pub(crate) fn check_resolution_controlled(
    analyzed: &AnalyzedConflict,
    store: &ProofStore,
    control: &CheckControl,
) -> Result<(), ProducerFailure<ConflictError>> {
    check_resolution_inner(analyzed, store, Some(control))
}

#[cfg(feature = "proofs")]
fn check_resolution_inner(
    analyzed: &AnalyzedConflict,
    store: &ProofStore,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<ConflictError>> {
    poll(control)?;
    let mut identities = HashMap::new();
    for premise in std::iter::once(&analyzed.conflict)
        .chain(analyzed.reasons.iter().map(|reason| &reason.clause))
    {
        poll(control)?;
        if let Some(previous) = identities.insert(premise.id(), premise) {
            if !previous.same_origin(premise) {
                return Err(ConflictError::InvalidProof.into());
            }
        }
    }
    let trace = analyzed.proof.as_ref().ok_or(ConflictError::InvalidProof)?;
    if trace.start != ProofRef::Clause(analyzed.conflict.id()) {
        return Err(ConflictError::InvalidProof.into());
    }
    let mut results = Vec::with_capacity(trace.steps.len());
    let mut prior = trace.start;
    for (index, step) in trace.steps.iter().enumerate() {
        poll(control)?;
        if step.left != prior {
            return Err(ConflictError::InvalidProof.into());
        }
        let left = proof_clause_inner(step.left, &identities, store, &results, control)?;
        let right = proof_clause_inner(step.right, &identities, store, &results, control)?;
        let derived = resolve_inner(&left, &right, step.pivot, control)?;
        if !same_set_inner(&derived, &step.result, control)?
            || normalize_inner(&step.result, control)?.len() != step.result.len()
        {
            return Err(ConflictError::InvalidProof.into());
        }
        results.push(derived);
        prior = ProofRef::Step(index);
    }
    if trace.conclusion != prior {
        return Err(ConflictError::InvalidProof.into());
    }
    let conclusion = proof_clause_inner(trace.conclusion, &identities, store, &results, control)?;
    if !same_set_inner(&conclusion, &analyzed.learned, control)? {
        return Err(ConflictError::InvalidProof.into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::encoding::Encoding;
    use crate::encoding_check::{check, CheckedEncoding};
    use crate::query::{CheckLimits, ProofMode, SessionConfig};
    use crate::sat::Propagation;
    use crate::search::{Search, SearchLimits, SearchOutcome};
    use crate::session::Session;
    use crate::term::{Operator, Term};
    use std::sync::Arc;

    fn atom(session: &mut Session, name: &str) -> Term {
        let bool_sort = session.bool_sort();
        let declaration = session.declare(name, &[], bool_sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn not(session: &mut Session, term: Term) -> Term {
        session.construct(Operator::Not, &[term]).unwrap()
    }

    fn or(session: &mut Session, left: Term, right: Term) -> Term {
        session.construct(Operator::Or, &[left, right]).unwrap()
    }

    fn checked_fixture(proofs: bool) -> (CheckedEncoding, Term, Term) {
        let mut session = if proofs {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let d = atom(&mut session, "d");
        let na = not(&mut session, a);
        let nb = not(&mut session, b);
        let nd = not(&mut session, d);
        let clauses = [
            or(&mut session, a, b),
            or(&mut session, na, b),
            or(&mut session, a, nb),
            or(&mut session, na, nb),
            or(&mut session, d, nd),
        ];
        let root = session.construct(Operator::And, &clauses).unwrap();
        session.assert(root, None).unwrap();
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(source.clone()).unwrap();
        (check(encoding, &source).unwrap(), a, d)
    }

    fn conditional_search_fixture(proofs: bool) -> (Arc<CheckedEncoding>, Session, Term, Term) {
        let mut session = if proofs {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let a = atom(&mut session, "a");
        let b = atom(&mut session, "b");
        let not_a = not(&mut session, a);
        let not_b = not(&mut session, b);
        let implication = or(&mut session, not_a, b);
        session.assert(implication, None).unwrap();
        let source = session
            .prepare_query(&[a, not_b], CheckLimits::default())
            .unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap());
        (checked, session, a, not_b)
    }

    fn generous_search() -> SearchLimits {
        SearchLimits {
            steps: 1000,
            conflicts: 1000,
        }
    }

    fn proof_clock(stop_at: usize, calls: Rc<Cell<usize>>) -> CheckControl {
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            move || {
                let next = calls.get() + 1;
                calls.set(next);
                if next >= stop_at {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            },
        )
    }

    #[test]
    fn controlled_source_reason_stops_inside_literal_comparison() {
        let mut session = Session::new();
        let atoms: Vec<_> = (0..96)
            .map(|index| atom(&mut session, &format!("reason{index}")))
            .collect();
        let root = session.construct(Operator::Or, &atoms).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = check(
            Encoding::from_snapshot(snapshot.clone()).unwrap(),
            &snapshot,
        )
        .unwrap();
        let clause = checked
            .encoding()
            .clauses()
            .iter()
            .find(|clause| clause.literals.len() >= 64)
            .expect("wide source clause");
        let kernel = SatKernel::new(&checked);
        let reason = kernel
            .retain_clause(SatClauseId::Source(clause.id))
            .unwrap();
        let stop_at = 1 + clause.literals.len() / 2;
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(stop_at, Rc::clone(&calls));
        assert_eq!(
            authenticate_premise_controlled(&checked, &reason, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert_eq!(calls.get(), stop_at);
        assert_eq!(authenticate_premise(&checked, &reason), Ok(()));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_retained_operand_copy_stops_inside_parent_and_step() {
        let (checked, _, _) = checked_fixture(true);
        let clause = &checked.encoding().clauses()[0];
        let id = SatClauseId::Source(clause.id);
        let literals = vec![clause.literals[0]; 128];
        let parents = HashMap::from([(id, literals.as_slice())]);
        let steps = vec![literals.clone()];
        for reference in [ProofRef::Clause(id), ProofRef::Step(0)] {
            let calls = Rc::new(Cell::new(0));
            let control = proof_clock(48, Rc::clone(&calls));
            assert_eq!(
                retained_ref(reference, &parents, &steps, Some(&control)),
                Err(ProducerFailure::Stopped(
                    crate::check_control::StopReason::TimedOut
                ))
            );
            assert_eq!(calls.get(), 48);
            assert_eq!(
                retained_ref(reference, &parents, &steps, None),
                Ok(literals.clone())
            );
        }
    }

    fn conditional_fixture(proofs: bool) -> Arc<CheckedEncoding> {
        let mut session = if proofs {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let a = atom(&mut session, "a");
        let na = not(&mut session, a);
        let root = session.construct(Operator::And, &[a, na]).unwrap();
        session.assert(root, None).unwrap();
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::new(check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap())
    }

    fn conflicted(
        checked: &CheckedEncoding,
        a: Term,
        d: Term,
        empty_assumption_level: bool,
    ) -> (SatKernel, SatClauseId, Vec<usize>) {
        let mut kernel = SatKernel::new(checked);
        let selector = checked.encoding().assertions()[0].selector;
        let a = checked.encoding().term_literal(a).unwrap();
        let d = checked.encoding().term_literal(d).unwrap();
        kernel.new_level();
        kernel.assign_decision(selector).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let mut marked = Vec::new();
        if empty_assumption_level {
            marked.push(kernel.new_level());
        }
        kernel.new_level();
        kernel.assign_decision(d).unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        kernel.new_level();
        kernel.assign_decision(a).unwrap();
        let conflict = match kernel.propagate() {
            Propagation::Conflict(id) => id,
            other => panic!("expected checked-CNF conflict, got {other:?}"),
        };
        (kernel, conflict, marked)
    }

    fn exhaustive_entailment(checked: &CheckedEncoding, learned: &[Literal]) {
        let mut variables = HashSet::new();
        for clause in checked.encoding().clauses() {
            variables.extend(clause.literals.iter().map(|literal| literal.variable));
        }
        let variables: Vec<_> = variables.into_iter().collect();
        assert!(variables.len() <= 20);
        for bits in 0..(1usize << variables.len()) {
            let value = |literal: &Literal| {
                let index = variables
                    .iter()
                    .position(|&variable| variable == literal.variable)
                    .unwrap();
                ((bits >> index) & 1 == 1) != literal.negated
            };
            if checked
                .encoding()
                .clauses()
                .iter()
                .all(|clause| clause.literals.iter().any(&value))
            {
                assert!(learned.iter().any(&value));
            }
        }
    }

    #[test]
    fn checked_conflict_backjumps_over_irrelevant_and_marked_empty_levels() {
        for empty in [false, true] {
            let (checked, a, d) = checked_fixture(false);
            let (mut kernel, conflict, marked) = conflicted(&checked, a, d, empty);
            let analysis = analyze(
                &kernel,
                conflict,
                &marked,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
            assert_eq!(analysis.backjump_level(), 1);
            let uip = analysis.uip().unwrap();
            let event = kernel
                .trail_event_at(kernel.assignment_index(uip.variable).unwrap())
                .unwrap();
            assert_eq!(uip, opposite(event.literal));
            assert_eq!(event.level, kernel.level());
            assert!(checked.encoding().clauses().iter().any(|clause| {
                clause
                    .literals
                    .contains(&opposite(checked.encoding().assertions()[0].selector))
            }));
            assert_eq!(analysis.retained_premises().next(), Some(conflict));
            assert_eq!(check_certificate(&kernel, &analysis, &marked), Ok(()));
            exhaustive_entailment(&checked, analysis.learned());
            if empty {
                assert!(matches!(
                    analyze(
                        &kernel,
                        conflict,
                        &[],
                        #[cfg(feature = "proofs")]
                        None
                    ),
                    Err(ConflictError::InvalidLevel)
                ));
            }

            let old_reason = analysis.reasons.first().map(|reason| reason.occurrence);
            kernel.backtrack_to(1).unwrap();
            if let Some(occurrence) = old_reason {
                assert_eq!(
                    kernel.reason_for(occurrence),
                    Err(ReasonError::StaleOccurrence)
                );
            }
            let (_, replacement_conflict, _) = conflicted(&checked, a, d, empty);
            assert_eq!(replacement_conflict, conflict);
            assert!(check_certificate(&kernel, &analysis, &marked).is_err());
        }
    }

    #[test]
    fn controlled_analysis_stops_mid_walk_and_fresh_control_replays() {
        let (checked, a, d) = checked_fixture(false);
        let (mut kernel, conflict, marked) = conflicted(&checked, a, d, true);
        let expected = analyze(
            &kernel,
            conflict,
            &marked,
            #[cfg(feature = "proofs")]
            None,
        )
        .unwrap();
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= 32 {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            analyze_controlled(
                &kernel,
                conflict,
                &marked,
                #[cfg(feature = "proofs")]
                None,
                &control,
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert!(calls.get() >= 32);
        let resumed = analyze_controlled(
            &kernel,
            conflict,
            &marked,
            #[cfg(feature = "proofs")]
            None,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(resumed.learned, expected.learned);
        assert_eq!(resumed.backjump_level, expected.backjump_level);
        assert_eq!(
            resumed.retained_premises().collect::<Vec<_>>(),
            expected.retained_premises().collect::<Vec<_>>()
        );
        assert_eq!(
            check_certificate_controlled(
                &kernel,
                &resumed,
                &marked,
                &CheckControl::new(&CheckLimits::default()),
            ),
            Ok(())
        );
        let reason = expected.reasons.first().expect("fixture resolves a reason");
        kernel.set_reason_for_test(reason.occurrence, conflict);
        assert!(matches!(
            analyze_controlled(
                &kernel,
                conflict,
                &marked,
                #[cfg(feature = "proofs")]
                None,
                &CheckControl::new(&CheckLimits::default()),
            ),
            Err(ProducerFailure::Invalid(ConflictError::InvalidReason))
        ));
    }

    #[test]
    fn marked_rootless_level_allows_only_reasoned_events() {
        let (checked, a, d) = checked_fixture(false);
        let mut kernel = SatKernel::new(&checked);
        kernel.new_level();
        kernel
            .assign_decision(checked.encoding().assertions()[0].selector)
            .unwrap();
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let marker = kernel.new_level();
        let d = checked.encoding().term_literal(d).unwrap();
        kernel.insert_test_clause(SatClauseId::Learned(999), vec![d]);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let event = kernel
            .trail_event_at(kernel.assignment_index(d.variable).unwrap())
            .unwrap();
        assert_eq!(event.level, marker);
        assert!(event.reason.is_some());
        assert_eq!(validate_levels(&kernel, &[marker]), Ok(()));

        kernel
            .assign_decision(checked.encoding().term_literal(a).unwrap())
            .unwrap();
        assert_eq!(
            validate_levels(&kernel, &[marker]),
            Err(ConflictError::InvalidLevel)
        );
    }

    #[test]
    fn conflict_certificate_rejects_false_metadata_and_multi_root_trail() {
        let (checked, a, d) = checked_fixture(false);
        let (kernel, conflict, marked) = conflicted(&checked, a, d, false);
        let mut analysis = analyze(
            &kernel,
            conflict,
            &marked,
            #[cfg(feature = "proofs")]
            None,
        )
        .unwrap();
        let good_uip = analysis.uip;
        analysis.uip = Some(opposite(good_uip.unwrap()));
        assert_eq!(
            check_certificate(&kernel, &analysis, &marked),
            Err(ConflictError::InvalidCertificate)
        );
        analysis.uip = good_uip;
        analysis.backjump_level = 0;
        assert_eq!(
            check_certificate(&kernel, &analysis, &marked),
            Err(ConflictError::InvalidCertificate)
        );
        analysis.backjump_level = 1;
        analysis.learned.pop();
        assert_eq!(
            check_certificate(&kernel, &analysis, &marked),
            Err(ConflictError::InvalidCertificate)
        );

        let mut multi = SatKernel::new(&checked);
        multi.new_level();
        multi
            .assign_decision(checked.encoding().assertions()[0].selector)
            .unwrap();
        assert_eq!(multi.propagate(), Propagation::FixedPoint);
        multi.new_level();
        multi
            .assign_decision(checked.encoding().term_literal(d).unwrap())
            .unwrap();
        multi
            .assign_decision(checked.encoding().term_literal(a).unwrap())
            .unwrap();
        let conflict = match multi.propagate() {
            Propagation::Conflict(id) => id,
            other => panic!("expected conflict, got {other:?}"),
        };
        assert!(matches!(
            analyze(
                &multi,
                conflict,
                &[],
                #[cfg(feature = "proofs")]
                None
            ),
            Err(ConflictError::InvalidLevel)
        ));
    }

    #[test]
    fn test_only_opposing_unit_clauses_resolve_to_empty() {
        let (checked, a, _) = checked_fixture(false);
        let literal = checked.encoding().term_literal(a).unwrap();
        assert_eq!(
            resolve(&[literal], &[opposite(literal)], literal.variable),
            Ok(vec![])
        );
    }

    #[test]
    fn direct_opposing_assumptions_are_conditional_and_stale_occurrences_fail() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let not_a = not(&mut session, a);
        let source = session
            .prepare_query(&[a, not_a], CheckLimits::default())
            .unwrap();
        let checked =
            Arc::new(check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap());
        let mut search = Search::new(&checked, &[], generous_search()).unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("opposing assumptions must yield a checked conditional conflict");
        };
        assert!(matches!(
            certificate.derivation,
            FinalDerivation::OpposingPair { earlier_ordinal: 0 }
        ));
        assert_eq!(certificate.final_clause(), None);
        assert_eq!(
            check_final_assumption(
                search.kernel(),
                &checked,
                &certificate,
                #[cfg(feature = "proofs")]
                search.proof_store(),
            ),
            Ok(())
        );
        let mut forged = (*certificate).clone();
        forged.blocked.ordinal = 0;
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());

        search.backtrack_to(0).unwrap();
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &certificate,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
    }

    #[test]
    fn checked_root_reason_blocks_selector_conditionally() {
        let checked = conditional_fixture(cfg!(feature = "proofs"));
        let mut search = Search::new(&checked, &[], generous_search()).unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("contradictory guarded assertion must block its selector");
        };
        assert_eq!(certificate.blocked.ordinal, 0);
        assert_eq!(certificate.blocked.opposite.level, 0);
        assert!(certificate.blocked.opposite.reason.is_some());
        let premise = search
            .kernel()
            .retain_clause(certificate.blocked.opposite.reason.unwrap())
            .unwrap();
        assert!(matches!(
            premise.id(),
            SatClauseId::Source(_) | SatClauseId::Learned(_)
        ));
        assert_eq!(
            certificate.final_clause(),
            Some(&[opposite(checked.encoding().assertions()[0].selector)][..])
        );
        assert_eq!(
            check_final_assumption(
                search.kernel(),
                &checked,
                &certificate,
                #[cfg(feature = "proofs")]
                search.proof_store(),
            ),
            Ok(())
        );
    }

    #[test]
    fn reason_chain_checks_guards_steps_and_exact_prefix() {
        let (checked, mut session, a, _) = conditional_search_fixture(cfg!(feature = "proofs"));
        let mut search = Search::new(&checked, &[], generous_search()).unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("implication and opposing assumption must conflict conditionally");
        };
        assert_eq!(certificate.blocked.ordinal, 2);
        assert!(!certificate.final_clause().unwrap().is_empty());
        let selector_guard = opposite(checked.encoding().assertions()[0].selector);
        assert!(certificate
            .final_clause()
            .unwrap()
            .contains(&selector_guard));
        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            unreachable!();
        };
        chain
            .final_clause
            .retain(|literal| *literal != selector_guard);
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
        assert_eq!(
            check_final_assumption(
                search.kernel(),
                &checked,
                &certificate,
                #[cfg(feature = "proofs")]
                search.proof_store(),
            ),
            Ok(())
        );
        let mut forged = (*certificate).clone();
        forged.blocked.applied[0].position.literal.negated ^= true;
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
        let mut forged = (*certificate).clone();
        forged.blocked.applied[1].decision_level = 1;
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
        let mut forged = (*certificate).clone();
        forged.blocked.applied[1].was_decision = !forged.blocked.applied[1].was_decision;
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
        let mut forged = (*certificate).clone();
        forged.blocked.applied[1].position.origin = AssumptionOrigin::Temporary {
            ordinal: 99,
            original: checked.encoding().assumptions()[0].original,
        };
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            panic!("expected reason chain");
        };
        chain.final_clause.pop();
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());

        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            unreachable!();
        };
        let wrong = checked
            .encoding()
            .clauses()
            .iter()
            .find(|clause| SatClauseId::Source(clause.id) != chain.reasons[0].clause.id())
            .unwrap();
        chain.reasons[0].clause = search
            .kernel()
            .retain_clause(SatClauseId::Source(wrong.id))
            .unwrap();
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());

        #[cfg(feature = "proofs")]
        {
            let mut forged = (*certificate).clone();
            let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
                unreachable!();
            };
            let trace = chain.proof.as_mut().unwrap();
            assert!(!trace.steps.is_empty());
            trace.steps[0].result.pop();
            assert!(check_final_assumption(
                search.kernel(),
                &checked,
                &forged,
                search.proof_store(),
            )
            .is_err());
        }

        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            panic!("expected reason chain");
        };
        assert!(!chain.reasons.is_empty());
        let selector = Variable::Selector(checked.encoding().assertions()[0].id);
        chain.pivots[0] = if chain.pivots[0] == selector {
            Variable::Definition(a)
        } else {
            selector
        };
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());

        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            unreachable!();
        };
        let alien = SatKernel::new(&checked);
        chain.start = alien.retain_clause(chain.start.id()).unwrap();
        assert!(check_final_assumption(
            search.kernel(),
            &checked,
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());

        let weaker = session.prepare_query(&[a], CheckLimits::default()).unwrap();
        let weaker =
            Arc::new(check(Encoding::from_snapshot(weaker.clone()).unwrap(), &weaker).unwrap());
        let mut weak_search = Search::new(&weaker, &[], generous_search()).unwrap();
        assert!(matches!(
            weak_search.run().unwrap(),
            SearchOutcome::Candidate(_)
        ));
        assert!(check_final_assumption(
            weak_search.kernel(),
            &weaker,
            &certificate,
            #[cfg(feature = "proofs")]
            weak_search.proof_store(),
        )
        .is_err());
    }

    #[test]
    fn controlled_conditional_chain_stops_after_prefix_and_replays() {
        let (checked, _, _, _) = conditional_search_fixture(false);
        let mut search = Search::new(&checked, &[], generous_search()).unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("fixture must block a conditional assumption");
        };
        let FinalDerivation::ReasonChain(chain) = &certificate.derivation else {
            panic!("fixture must use a reason chain");
        };
        assert!(!chain.reasons.is_empty());
        let prefix_calls = Rc::new(Cell::new(0));
        let prefix_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let prefix_calls = Rc::clone(&prefix_calls);
                move || {
                    prefix_calls.set(prefix_calls.get() + 1);
                    Duration::ZERO
                }
            },
        );
        check_blocked_prefix_inner(
            search.kernel(),
            &checked,
            &certificate.blocked,
            Some(&prefix_control),
        )
        .unwrap();
        let stop_at = prefix_calls.get() + 20;
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= stop_at {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            certify_final_assumption_controlled(
                search.kernel(),
                &checked,
                certificate.blocked.clone(),
                #[cfg(feature = "proofs")]
                search.proof_store(),
                &control,
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert!(calls.get() > prefix_calls.get());
        let replayed = certify_final_assumption_controlled(
            search.kernel(),
            &checked,
            certificate.blocked.clone(),
            #[cfg(feature = "proofs")]
            search.proof_store(),
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(replayed.final_clause(), certificate.final_clause());
        let check_calls = Rc::new(Cell::new(0));
        let check_control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                ..CheckLimits::default()
            },
            {
                let check_calls = Rc::clone(&check_calls);
                move || {
                    check_calls.set(check_calls.get() + 1);
                    if check_calls.get() >= stop_at {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            check_final_assumption_controlled(
                search.kernel(),
                &checked,
                &replayed,
                #[cfg(feature = "proofs")]
                search.proof_store(),
                &check_control,
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert!(check_calls.get() > prefix_calls.get());
        assert_eq!(
            check_final_assumption_controlled(
                search.kernel(),
                &checked,
                &replayed,
                #[cfg(feature = "proofs")]
                search.proof_store(),
                &CheckControl::new(&CheckLimits::default()),
            ),
            Ok(())
        );
        let mut invalid = replayed;
        invalid.blocked.ordinal = 0;
        assert!(matches!(
            check_final_assumption_controlled(
                search.kernel(),
                &checked,
                &invalid,
                #[cfg(feature = "proofs")]
                search.proof_store(),
                &CheckControl::new(&CheckLimits::default()),
            ),
            Err(ProducerFailure::Invalid(_))
        ));
    }

    #[test]
    fn untrusted_learned_and_theory_reasons_cannot_certify_a_cube() {
        let mut session = Session::new();
        let a = atom(&mut session, "a");
        let source = session.prepare_query(&[a], CheckLimits::default()).unwrap();
        let checked = check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap();
        let position = expected_position(&checked, 0).unwrap();
        for id in [SatClauseId::Learned(77), SatClauseId::DelayedTheory(78)] {
            let mut kernel = SatKernel::new(&checked);
            kernel.insert_test_clause(id, vec![opposite(position.literal)]);
            assert_eq!(kernel.propagate(), Propagation::FixedPoint);
            let opposite_event = kernel
                .trail_event_at(kernel.assignment_index(position.literal.variable).unwrap())
                .unwrap();
            let blocked = BlockedAssumption {
                position,
                ordinal: 0,
                opposite: opposite_event,
                applied: Vec::new(),
            };
            assert!(certify_final_assumption(
                &kernel,
                &checked,
                blocked,
                #[cfg(feature = "proofs")]
                None,
            )
            .is_err());
        }
    }

    #[test]
    fn checked_conditional_conflict_learns_unit_before_selector_consequence() {
        let checked = conditional_fixture(false);
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let selector = checked.encoding().assertions()[0].selector;
        kernel.new_level();
        kernel.assign_decision(selector).unwrap();
        let conflict = match kernel.propagate() {
            Propagation::Conflict(id) => id,
            other => panic!("expected conditional conflict, got {other:?}"),
        };
        let analysis = analyze(
            &kernel,
            conflict,
            &[],
            #[cfg(feature = "proofs")]
            None,
        )
        .unwrap();
        let root_literal = checked
            .encoding()
            .term_literal(checked.encoding().assertions()[0].root)
            .unwrap();
        assert_eq!(analysis.learned(), &[opposite(root_literal)]);
        assert_eq!(analysis.uip(), Some(opposite(root_literal)));
        assert_eq!(analysis.backjump_level(), 0);
        assert_eq!(check_certificate(&kernel, &analysis, &[]), Ok(()));
        assert!(checked
            .encoding()
            .clauses()
            .iter()
            .any(|clause| { clause.literals == [opposite(selector), root_literal] }));
        exhaustive_entailment(&checked, analysis.learned());

        let mut variables = HashSet::new();
        for clause in checked.encoding().clauses() {
            variables.extend(clause.literals.iter().map(|literal| literal.variable));
        }
        let variables: Vec<_> = variables.into_iter().collect();
        assert!(variables.len() <= 20);
        let weaker_sat = (0..(1usize << variables.len())).any(|bits| {
            let value = |literal: &Literal| {
                let index = variables
                    .iter()
                    .position(|&variable| variable == literal.variable)
                    .unwrap();
                ((bits >> index) & 1 == 1) != literal.negated
            };
            value(&opposite(selector))
                && checked
                    .encoding()
                    .clauses()
                    .iter()
                    .all(|clause| clause.literals.iter().any(&value))
                && analysis.learned().iter().any(&value)
        });
        assert!(weaker_sat);
    }

    #[test]
    fn checked_duplicate_and_complementary_raw_clauses_keep_exact_origins() {
        let mut session = if cfg!(feature = "proofs") {
            Session::try_with_config(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            })
            .unwrap()
        } else {
            Session::new()
        };
        let a = atom(&mut session, "a");
        let repeated_and = session.construct(Operator::And, &[a, a]).unwrap();
        let repeated_xor = session.construct(Operator::Xor, &[a, a]).unwrap();
        session.assert(repeated_and, None).unwrap();
        session.assert(repeated_xor, None).unwrap();
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = check(Encoding::from_snapshot(source.clone()).unwrap(), &source).unwrap();
        assert!(checked.encoding().clauses().iter().any(|clause| {
            clause
                .literals
                .iter()
                .copied()
                .collect::<HashSet<_>>()
                .len()
                < clause.literals.len()
        }));
        assert!(checked.encoding().clauses().iter().any(|clause| {
            clause
                .literals
                .iter()
                .any(|&literal| clause.literals.contains(&opposite(literal)))
        }));
        let mut kernel = SatKernel::new(&checked);
        assert_eq!(kernel.propagate(), Propagation::FixedPoint);
        let selector = checked.encoding().assertions()[1].selector;
        kernel.new_level();
        kernel.assign_decision(selector).unwrap();
        let conflict = match kernel.propagate() {
            Propagation::Conflict(id) => id,
            other => panic!("expected checked repeated-child conflict, got {other:?}"),
        };
        #[cfg(feature = "proofs")]
        let proof_store = ProofStore::new(&checked).unwrap();
        let analysis = analyze(
            &kernel,
            conflict,
            &[],
            #[cfg(feature = "proofs")]
            Some(&proof_store),
        )
        .unwrap();
        assert_eq!(check_certificate(&kernel, &analysis, &[]), Ok(()));
        assert!(checked
            .encoding()
            .clauses()
            .iter()
            .any(|clause| { clause.literals.contains(&opposite(selector)) }));
        exhaustive_entailment(&checked, analysis.learned());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_proof_store_stops_inside_source_and_resolution_walks() {
        let (checked, a, d) = checked_fixture(true);
        let checked = Arc::new(checked);
        let source_count = checked.encoding().clauses().len();
        assert!(source_count > 4);
        let stop_at = 2 + source_count / 2;
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(stop_at, Rc::clone(&calls));
        assert!(matches!(
            ProofStore::new_controlled(&checked, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert_eq!(calls.get(), stop_at);
        let token = crate::query::CancellationToken::new();
        let calls = Rc::new(Cell::new(0));
        let cancelled = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(1)),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let next = calls.get() + 1;
                    calls.set(next);
                    if next == stop_at - 1 {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        assert!(matches!(
            ProofStore::new_controlled(&checked, &cancelled),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        ));
        assert_eq!(calls.get(), stop_at - 1);
        let mut store =
            ProofStore::new_controlled(&checked, &CheckControl::new(&CheckLimits::default()))
                .unwrap()
                .unwrap();
        assert_eq!(store.retained_counts().0, source_count);
        let (kernel, conflict, marked) = conflicted(&checked, a, d, true);
        let analyzed = analyze(&kernel, conflict, &marked, Some(&store)).unwrap();
        assert!(!analyzed.proof.as_ref().unwrap().steps.is_empty());
        let stop_at = 5 + analyzed.reasons.len();
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(stop_at, Rc::clone(&calls));
        assert_eq!(
            check_resolution_controlled(&analyzed, &store, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert_eq!(calls.get(), stop_at);
        let id = SatClauseId::Learned(1);
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(1 + stop_at, Rc::clone(&calls));
        assert_eq!(
            store.register_learned_controlled(id, &analyzed, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert!(store.learned_clause(id).is_none());
        store
            .register_learned_controlled(id, &analyzed, &CheckControl::new(&CheckLimits::default()))
            .unwrap();
        let retained = RetainedProof::bare(Arc::clone(store.existing(id).unwrap()));
        assert_eq!(retained.check(&checked), Ok(()));
        let (disabled, _, _) = checked_fixture(false);
        let disabled = Arc::new(disabled);
        assert!(
            ProofStore::new_controlled(&disabled, &CheckControl::new(&CheckLimits::default()))
                .unwrap()
                .is_none()
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn deep_retained_learned_chain_checks_and_drops_on_eight_mib_stack() {
        const DEPTH: u64 = 100_000;
        const STACK_BYTES: usize = 8 * 1024 * 1024;

        std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn(|| {
                let (checked, a, d) = checked_fixture(true);
                let mut store = ProofStore::new(&checked).unwrap();
                let (kernel, conflict, marked) = conflicted(&checked, a, d, true);
                let analyzed = analyze(&kernel, conflict, &marked, Some(&store)).unwrap();
                let first_id = SatClauseId::Learned(1);
                store.register_learned(first_id, &analyzed).unwrap();
                let mut node = Arc::clone(store.existing(first_id).unwrap());
                let first = Arc::downgrade(&node);
                for id in 2..=DEPTH {
                    let reference = ProofRef::Clause(node.id);
                    node = Arc::new(ProofNode {
                        id: SatClauseId::Learned(id),
                        clause: node.clause.clone(),
                        raw: None,
                        trace: Some(ResolutionTrace {
                            start: reference,
                            steps: Vec::new(),
                            conclusion: reference,
                        }),
                        theory: None,
                        parents: vec![node],
                    });
                }
                drop(store);
                drop(kernel);
                let last = Arc::downgrade(&node);
                let retained = RetainedProof::bare(node);
                assert_eq!(retained.clause(), analyzed.learned());
                assert_eq!(retained.check(&checked), Ok(()));
                let calls = Rc::new(Cell::new(0));
                let control = proof_clock(DEPTH as usize, Rc::clone(&calls));
                assert_eq!(
                    retained.check_controlled(&checked, &control),
                    Err(ProducerFailure::Stopped(
                        crate::check_control::StopReason::TimedOut
                    ))
                );
                assert_eq!(calls.get(), DEPTH as usize);
                assert_eq!(
                    retained
                        .check_controlled(&checked, &CheckControl::new(&CheckLimits::default())),
                    Ok(())
                );
                crate::check_control::defer_drop(retained);
                let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
                    crate::__runtime::AccountingScope::ProcessOnly,
                    || Ok(true),
                )
                .unwrap();
                let mut session =
                    Session::try_with_runtime(SessionConfig::default(), governor.resources())
                        .unwrap();
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    crate::session::CheckStatus::Unknown(crate::session::UnknownReason::Stopped(
                        crate::check_control::StopReason::ResourceExhausted(
                            crate::check_control::ResourceKind::Memory,
                        ),
                    ))
                );
                assert!(last.upgrade().is_none());
                assert!(first.upgrade().is_none());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_node_drop_preserves_shared_ancestry_with_weak_references() {
        let (checked, a, d) = checked_fixture(true);
        let mut store = ProofStore::new(&checked).unwrap();
        let (kernel, conflict, marked) = conflicted(&checked, a, d, true);
        let analyzed = analyze(&kernel, conflict, &marked, Some(&store)).unwrap();
        let id = SatClauseId::Learned(1);
        store.register_learned(id, &analyzed).unwrap();
        let shared = RetainedProof::bare(Arc::clone(store.existing(id).unwrap()));
        let ancestor = Arc::downgrade(&shared.0.parents[0]);
        let weak = Arc::downgrade(&shared.0);
        let branch = |id| {
            Arc::new(ProofNode {
                id: SatClauseId::Learned(id),
                clause: shared.0.clause.clone(),
                raw: None,
                trace: Some(ResolutionTrace {
                    start: ProofRef::Clause(shared.id()),
                    steps: Vec::new(),
                    conclusion: ProofRef::Clause(shared.id()),
                }),
                theory: None,
                parents: vec![Arc::clone(&shared.0)],
            })
        };
        let left = branch(2);
        let right = branch(3);
        drop(store);
        drop(kernel);
        drop(left);
        assert_eq!(shared.check(&checked), Ok(()));
        drop(right);
        assert_eq!(shared.check(&checked), Ok(()));
        assert!(ancestor.upgrade().is_some());
        drop(shared);
        assert!(weak.upgrade().is_none());
        assert!(ancestor.upgrade().is_none());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_proof_admission_stops_inside_token_scan() {
        let (checked, _, _) = checked_fixture(true);
        let checked = Arc::new(checked);
        let store = ProofStore::new(&checked).unwrap();
        let id = SatClauseId::Source(checked.encoding().clauses()[0].id);
        let node = Arc::clone(store.existing(id).unwrap());
        let retained = Arc::new(RetainedTheoryTransport {
            id,
            theory: None,
            operational: None,
            receiving: Arc::clone(&checked),
            receiving_origin: None,
            proof_node: None,
        });
        let admission = ProofAdmission::new(Arc::clone(&checked), vec![retained; 64]);
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(24, Rc::clone(&calls));
        assert_eq!(
            admission.authorizes(&node, &checked, Some(&control)),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert_eq!(calls.get(), 24);
        assert_eq!(admission.authorizes(&node, &checked, None), Ok(false));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn indexed_retained_sources_validate_reordered_origins_with_bounded_work() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let a = atom(&mut session, "a");
        let mut term = a;
        for _ in 0..256 {
            term = not(&mut session, term);
        }
        session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        encoding.clauses.reverse();
        let mut checked = check(encoding, &snapshot).unwrap();
        let store = ProofStore::new(&checked).unwrap();
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(usize::MAX, Rc::clone(&calls));
        for clause in checked.encoding().clauses() {
            let retained = RetainedProof::bare(Arc::clone(
                store.existing(SatClauseId::Source(clause.id)).unwrap(),
            ));
            assert_eq!(retained.check_controlled(&checked, &control), Ok(()));
        }
        let size = checked
            .encoding()
            .clauses()
            .iter()
            .fold(0, |size, clause| size + 1 + clause.literals.len());
        assert!(
            calls.get() < 16 * size,
            "{} polls for size {size}",
            calls.get()
        );

        let id = checked.encoding().clauses()[0].id;
        let node = store.existing(SatClauseId::Source(id)).unwrap();
        let retained = RetainedProof::bare(Arc::clone(node));
        let calls = Rc::new(Cell::new(0));
        assert_eq!(
            retained.check_controlled(&checked, &proof_clock(3, Rc::clone(&calls))),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(calls.get(), 3);
        assert_eq!(retained.check(&checked), Ok(()));

        checked.set_origin_for_test(0, checked.encoding().clauses()[1].id);
        assert_eq!(retained.check(&checked), Err(ConflictError::InvalidProof));
        checked.set_origin_for_test(0, id);
        let forged = RetainedProof::bare(Arc::new(ProofNode {
            id: SatClauseId::Source(ClauseId::Definition {
                term: a,
                rule: crate::encoding::DefinitionRule::Not,
                index: usize::MAX,
            }),
            clause: node.clause.clone(),
            raw: node.raw.clone(),
            trace: None,
            theory: None,
            parents: Vec::new(),
        }));
        assert_eq!(forged.check(&checked), Err(ConflictError::InvalidProof));
        assert_eq!(retained.check(&checked), Ok(()));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_retained_authentication_stops_inside_dag_and_retries() {
        let (checked, a, d) = checked_fixture(true);
        let mut store = ProofStore::new(&checked).unwrap();
        let (mut kernel, conflict, marked) = conflicted(&checked, a, d, true);
        let analyzed = analyze(&kernel, conflict, &marked, Some(&store)).unwrap();
        let learned = kernel
            .learn_and_backjump(&analyzed, &marked, Some(&mut store))
            .unwrap();
        let clause = kernel.retain_clause(learned.id).unwrap();
        let node = store.existing(learned.id).unwrap();
        let prefix_calls = Rc::new(Cell::new(0));
        let prefix_control = proof_clock(usize::MAX, Rc::clone(&prefix_calls));
        assert!(store
            .compatible_capture_inner(&checked, Some(&prefix_control))
            .unwrap());
        assert!(proof_matches_retained_inner(node, &clause, Some(&prefix_control)).unwrap());
        let stop_at = prefix_calls.get() + 3;
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(stop_at, Rc::clone(&calls));
        assert!(matches!(
            store.retain_checked_controlled(&clause, &checked, &control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert_eq!(calls.get(), stop_at);
        let retained = store
            .retain_checked_controlled(
                &clause,
                &checked,
                &CheckControl::new(&CheckLimits::default()),
            )
            .unwrap();
        let calls = Rc::new(Cell::new(0));
        let control = proof_clock(3, Rc::clone(&calls));
        assert!(matches!(
            retained.source_ancestors_controlled(&control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert!(!retained.source_ancestors().is_empty());
        assert!(retained
            .theory_ancestors_controlled(&CheckControl::new(&CheckLimits::default()))
            .unwrap()
            .is_empty());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn checked_resolution_rejects_mutated_steps_and_unproved_origins() {
        let (checked, a, d) = checked_fixture(true);
        let (kernel, conflict, marked) = conflicted(&checked, a, d, true);
        let mut store = ProofStore::new(&checked).unwrap();
        let mut analysis = analyze(&kernel, conflict, &marked, Some(&store)).unwrap();
        assert!(!analysis.proof.as_ref().unwrap().steps.is_empty());
        assert_eq!(check_resolution(&analysis, &store), Ok(()));
        exhaustive_entailment(&checked, analysis.learned());

        let saved = analysis.proof.clone().unwrap();
        analysis.proof.as_mut().unwrap().start = ProofRef::Clause(SatClauseId::DelayedTheory(9));
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved.clone());
        analysis.proof.as_mut().unwrap().steps[0].pivot =
            checked.encoding().term_literal(d).unwrap().variable;
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved.clone());
        analysis.proof.as_mut().unwrap().steps[0].right = ProofRef::Step(usize::MAX);
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved.clone());
        analysis.proof.as_mut().unwrap().steps[0].left = ProofRef::Step(0);
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved.clone());
        analysis.proof.as_mut().unwrap().steps[0].result.pop();
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved.clone());
        analysis.proof.as_mut().unwrap().conclusion =
            ProofRef::Clause(SatClauseId::DelayedTheory(1));
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.proof = Some(saved);
        analysis.learned.pop();
        assert!(check_resolution(&analysis, &store).is_err());
        analysis.learned = analyze(&kernel, conflict, &marked, Some(&store))
            .unwrap()
            .learned;

        let duplicate_origin = SatKernel::new(&checked).retain_clause(conflict).unwrap();
        analysis.reasons.push(ReasonUse {
            occurrence: analysis.reasons[0].occurrence,
            clause: duplicate_origin,
        });
        assert_eq!(
            check_resolution(&analysis, &store),
            Err(ConflictError::InvalidProof)
        );
        analysis.reasons.pop();

        let (alien, _, _) = checked_fixture(true);
        let alien_store = ProofStore::new(&alien).unwrap();
        assert!(check_resolution(&analysis, &alien_store).is_err());
        assert_eq!(
            store.register_learned(SatClauseId::Learned(1), &analysis),
            Ok(())
        );
        assert_eq!(
            store.learned_clause(SatClauseId::Learned(1)),
            Some(analysis.learned())
        );
        let node = store.existing(SatClauseId::Learned(1)).unwrap();
        let retained = RetainedProof::bare(Arc::clone(node));
        assert_eq!(retained.check(&checked), Ok(()));
        let extra_id = checked
            .encoding()
            .clauses()
            .iter()
            .map(|clause| SatClauseId::Source(clause.id))
            .find(|id| !node.parents.iter().any(|parent| parent.id == *id))
            .unwrap();
        let mut extra_parents = node.parents.clone();
        extra_parents.push(Arc::clone(store.existing(extra_id).unwrap()));
        let extra_parent = RetainedProof::bare(Arc::new(ProofNode {
            id: node.id,
            clause: node.clause.clone(),
            raw: None,
            trace: node.trace.clone(),
            theory: None,
            parents: extra_parents,
        }));
        assert_eq!(
            extra_parent.check(&checked),
            Err(ConflictError::InvalidProof)
        );
        assert_eq!(
            extra_parent.check_controlled(&checked, &CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
        let mut altered = node.trace.clone().unwrap();
        altered.steps[0].pivot = checked.encoding().term_literal(d).unwrap().variable;
        let forged = RetainedProof::bare(Arc::new(ProofNode {
            id: node.id,
            clause: node.clause.clone(),
            raw: None,
            trace: Some(altered),
            theory: None,
            parents: node.parents.clone(),
        }));
        assert_eq!(forged.check(&checked), Err(ConflictError::InvalidProof));
        assert_eq!(
            store.register_learned(SatClauseId::Learned(1), &analysis),
            Err(ConflictError::InvalidProof)
        );
        assert_eq!(
            store.register_learned(SatClauseId::DelayedTheory(1), &analysis),
            Err(ConflictError::InvalidProof)
        );

        let assertion = SatClauseId::Source(ClauseId::AssertionRoot(
            checked.encoding().assertions()[0].id,
        ));
        let source = kernel.retain_clause(assertion).unwrap();
        let learned = source
            .operational()
            .unwrap()
            .iter()
            .copied()
            .filter(|literal| !matches!(literal.variable, Variable::Selector(_)))
            .collect();
        let missing_guard = AnalyzedConflict {
            conflict: source,
            reasons: Vec::new(),
            learned,
            uip: None,
            backjump_level: 0,
            proof: Some(ResolutionTrace {
                start: ProofRef::Clause(assertion),
                steps: Vec::new(),
                conclusion: ProofRef::Clause(assertion),
            }),
        };
        assert_eq!(
            check_resolution(&missing_guard, &store),
            Err(ConflictError::InvalidProof)
        );

        let source_node = store.existing(assertion).unwrap();
        let mut wrong_raw = source_node.raw.clone().unwrap();
        wrong_raw.pop();
        let wrong_body = RetainedProof::bare(Arc::new(ProofNode {
            id: assertion,
            clause: source_node.clause.clone(),
            raw: Some(wrong_raw),
            trace: None,
            theory: None,
            parents: Vec::new(),
        }));
        assert_eq!(wrong_body.check(&checked), Err(ConflictError::InvalidProof));
        assert_eq!(
            wrong_body.check_controlled(&checked, &CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );

        let other_id = SatClauseId::Source(
            checked
                .encoding()
                .clauses()
                .iter()
                .find(|clause| SatClauseId::Source(clause.id) != assertion)
                .unwrap()
                .id,
        );
        let wrong_id = RetainedProof::bare(Arc::new(ProofNode {
            id: other_id,
            clause: source_node.clause.clone(),
            raw: source_node.raw.clone(),
            trace: None,
            theory: None,
            parents: Vec::new(),
        }));
        assert_eq!(wrong_id.check(&checked), Err(ConflictError::InvalidProof));

        let learned_node = store.existing(SatClauseId::Learned(1)).unwrap();
        let missing_parent = RetainedProof::bare(Arc::new(ProofNode {
            id: learned_node.id,
            clause: learned_node.clause.clone(),
            raw: None,
            trace: learned_node.trace.clone(),
            theory: None,
            parents: Vec::new(),
        }));
        assert_eq!(
            missing_parent.check(&checked),
            Err(ConflictError::InvalidProof)
        );

        let repeated_identity = Arc::new(ProofNode {
            id: learned_node.id,
            clause: learned_node.clause.clone(),
            raw: None,
            trace: learned_node.trace.clone(),
            theory: None,
            parents: Vec::new(),
        });
        let cyclic_identity = RetainedProof::bare(Arc::new(ProofNode {
            id: learned_node.id,
            clause: learned_node.clause.clone(),
            raw: None,
            trace: learned_node.trace.clone(),
            theory: None,
            parents: vec![repeated_identity],
        }));
        assert_eq!(
            cyclic_identity.check(&checked),
            Err(ConflictError::InvalidProof)
        );
    }
}
