use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::check_control::{CheckControl, ProducerFailure};
use crate::conflict::{
    authenticate_premise, authenticate_premise_controlled,
    contains_literal_inner as contains_literal, expected_position, normalize_inner, opposite,
    resolve_inner, same_set_inner, validate_transported_theory, AnalyzedConflict, ConflictError,
    FinalAssumptionConflict, FinalDerivation,
};
#[cfg(feature = "proofs")]
use crate::conflict::{ProofRef, ProofStore, ResolutionTrace, RetainedProof};
#[cfg(feature = "proofs")]
use crate::elaboration::equal_text_controlled;
#[cfg(feature = "proofs")]
use crate::encoding::ClauseId;
use crate::encoding::{Literal, Variable};
use crate::encoding_check::CheckedEncoding;
#[cfg(feature = "proofs")]
use crate::original_proof_check::{
    check_assertion, check_assertion_controlled, check_assumption, check_assumption_controlled,
    SourceError,
};
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::query::QuerySnapshot;
use crate::sat::SatClauseId;
use crate::sat::{AssignmentEvent, KernelId, OccurrenceId, RetainedClause, SatKernel};
#[cfg(feature = "proofs")]
use crate::search::AssumptionOrigin;
use crate::search::BlockedAssumption;
#[cfg(feature = "proofs")]
use crate::session::AssertionId;
use crate::theory_clause::CheckedTheoryClause;

#[cfg(feature = "proofs")]
mod proof_export;

#[derive(Clone)]
enum Terminal {
    Root(Box<AnalyzedConflict>),
    Conditional {
        blocked: Box<BlockedAssumption>,
        derivation: FinalDerivation,
    },
}

#[derive(Clone)]
struct ReasonWitness {
    index: usize,
    clause: RetainedClause,
}

#[derive(Clone)]
pub(crate) struct OwnedTerminal {
    checked: Arc<CheckedEncoding>,
    capture: QuerySnapshot,
    kernel: KernelId,
    trail: Vec<AssignmentEvent>,
    occurrence_index: HashMap<OccurrenceId, usize>,
    variable_index: HashMap<Variable, usize>,
    support: Vec<ReasonWitness>,
    origins: HashMap<SatClauseId, RetainedClause>,
    terminal: Terminal,
    #[cfg(feature = "proofs")]
    proofs: Option<Vec<RetainedProof>>,
}

#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Terminal-certificate tests inspect the discharged source support."
)]
pub(crate) struct OriginalUnsat {
    snapshot: QuerySnapshot,
    used_assertions: Vec<AssertionId>,
    used_assumptions: Vec<usize>,
}

#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Terminal-certificate tests inspect the discharged source support."
)]
impl OriginalUnsat {
    pub(crate) fn snapshot(&self) -> &QuerySnapshot {
        &self.snapshot
    }

    pub(crate) fn used_assertions(&self) -> &[AssertionId] {
        &self.used_assertions
    }

    pub(crate) fn used_assumptions(&self) -> &[usize] {
        &self.used_assumptions
    }
}

impl OwnedTerminal {
    #[cfg(feature = "proofs")]
    pub(crate) fn write_alethe(&self, output: &mut impl std::io::Write) -> std::io::Result<()> {
        proof_export::write_alethe(self, output)
    }

    pub(crate) fn same_capture(&self, snapshot: &QuerySnapshot) -> bool {
        self.checked.encoding().snapshot().same_capture(snapshot)
            && self.capture.same_capture(snapshot)
    }

    #[cfg(test)]
    pub(crate) fn replace_capture_assertion_term_for_test(&mut self, term: crate::term::Term) {
        self.capture.replace_assertion_term_for_test(term);
    }

    pub(crate) fn root(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        analyzed: &AnalyzedConflict,
        #[cfg(feature = "proofs")] store: Option<&ProofStore>,
    ) -> Result<Self, ConflictError> {
        unbounded(Self::build(
            checked,
            kernel,
            Terminal::Root(Box::new(analyzed.clone())),
            #[cfg(feature = "proofs")]
            store,
            None,
        ))
    }

    pub(crate) fn root_controlled(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        analyzed: &AnalyzedConflict,
        #[cfg(feature = "proofs")] store: Option<&ProofStore>,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<ConflictError>> {
        Self::build(
            checked,
            kernel,
            Terminal::Root(Box::new(analyzed.clone())),
            #[cfg(feature = "proofs")]
            store,
            Some(control),
        )
    }

    pub(crate) fn conditional(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        conflict: &FinalAssumptionConflict,
        #[cfg(feature = "proofs")] store: Option<&ProofStore>,
    ) -> Result<Self, ConflictError> {
        unbounded(Self::build(
            checked,
            kernel,
            Terminal::Conditional {
                blocked: Box::new(conflict.blocked.clone()),
                derivation: conflict.derivation.clone(),
            },
            #[cfg(feature = "proofs")]
            store,
            None,
        ))
    }

    pub(crate) fn conditional_controlled(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        conflict: &FinalAssumptionConflict,
        #[cfg(feature = "proofs")] store: Option<&ProofStore>,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<ConflictError>> {
        Self::build(
            checked,
            kernel,
            Terminal::Conditional {
                blocked: Box::new(conflict.blocked.clone()),
                derivation: conflict.derivation.clone(),
            },
            #[cfg(feature = "proofs")]
            store,
            Some(control),
        )
    }

    fn build(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        terminal: Terminal,
        #[cfg(feature = "proofs")] store: Option<&ProofStore>,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<ConflictError>> {
        poll(control)?;
        if !kernel.identity().same_capture(checked) {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut trail = Vec::with_capacity(kernel.trail_len());
        let mut occurrence_index = HashMap::new();
        let mut variable_index = HashMap::new();
        for index in 0..kernel.trail_len() {
            poll(control)?;
            let event = kernel
                .trail_event_at(index)
                .ok_or(ConflictError::InvalidCertificate)?;
            trail.push(event);
            occurrence_index.insert(event.occurrence, index);
            variable_index.insert(event.literal.variable, index);
        }
        let mut owned = Self {
            checked: Arc::clone(checked),
            capture: checked.encoding().snapshot().clone(),
            kernel: kernel.identity().id(),
            trail,
            occurrence_index,
            variable_index,
            support: Vec::new(),
            origins: HashMap::new(),
            terminal,
            #[cfg(feature = "proofs")]
            proofs: None,
        };
        let mut pending = owned.terminal_seeds(control)?;
        let mut visited = HashSet::new();
        while let Some(index) = pending.pop() {
            poll(control)?;
            if !visited.insert(index) {
                continue;
            }
            let event = *owned
                .trail
                .get(index)
                .ok_or(ConflictError::InvalidCertificate)?;
            if event.reason.is_none() {
                continue;
            }
            let clause = match control {
                Some(control) => kernel
                    .validated_reason_controlled(event.occurrence, control)
                    .map_err(|failure| match failure {
                        ProducerFailure::Invalid(_) => {
                            ProducerFailure::Invalid(ConflictError::InvalidReason)
                        }
                        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                    })?,
                None => kernel
                    .validated_reason(event.occurrence)
                    .map_err(|_| ConflictError::InvalidReason)?,
            }
            .ok_or(ConflictError::InvalidReason)?;
            if event.reason != Some(clause.id()) {
                return Err(ConflictError::InvalidReason.into());
            }
            match control {
                Some(control) => authenticate_premise_controlled(checked, &clause, control)?,
                None => authenticate_premise(checked, &clause)?,
            }
            for literal in clause
                .operational()
                .ok_or(ConflictError::InvalidReason)?
                .iter()
                .copied()
                .filter(|literal| *literal != event.literal)
            {
                poll(control)?;
                pending.push(owned.falsifier(literal, index)?);
            }
            owned.support.push(ReasonWitness { index, clause });
        }
        owned.support.sort_by_key(|witness| witness.index);
        poll(control)?;
        for clause in owned.terminal_clauses(control)? {
            poll(control)?;
            if !kernel
                .retain_clause(clause.id())
                .is_some_and(|current| current.same_origin(clause))
            {
                return Err(ConflictError::InvalidProof.into());
            }
        }
        let mut origins: HashMap<SatClauseId, RetainedClause> = HashMap::new();
        for clause in owned
            .terminal_clauses(control)?
            .into_iter()
            .chain(owned.support.iter().map(|witness| &witness.clause))
        {
            poll(control)?;
            if origins
                .get(&clause.id())
                .is_some_and(|prior| !prior.same_origin(clause))
            {
                return Err(ConflictError::InvalidProof.into());
            }
            origins.insert(clause.id(), clause.clone());
        }
        owned.origins = origins;
        #[cfg(feature = "proofs")]
        if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
            let store = store.ok_or(ConflictError::InvalidProof)?;
            let mut seen = HashSet::new();
            let mut proofs = Vec::new();
            for clause in owned
                .terminal_clauses(control)?
                .into_iter()
                .chain(owned.support.iter().map(|witness| &witness.clause))
            {
                poll(control)?;
                if seen.insert(clause.id()) {
                    proofs.push(match control {
                        Some(control) => {
                            store.retain_checked_controlled(clause, checked, control)?
                        }
                        None => store.retain_checked(clause, checked)?,
                    });
                }
            }
            owned.proofs = Some(proofs);
        }
        owned.check_inner(control)?;
        Ok(owned)
    }

    pub(crate) fn check(&self) -> Result<(), ConflictError> {
        unbounded(self.check_inner(None))
    }

    pub(crate) fn check_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        self.check_inner(Some(control))
    }

    #[cfg(feature = "proofs")]
    #[allow(
        dead_code,
        reason = "Terminal-certificate tests also exercise checking without stop control."
    )]
    pub(crate) fn check_original_unsat(&self) -> Result<OriginalUnsat, ConflictError> {
        unbounded(self.check_original_unsat_inner(None))
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn check_original_unsat_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<OriginalUnsat, ProducerFailure<ConflictError>> {
        self.check_original_unsat_inner(Some(control))
    }

    #[cfg(feature = "proofs")]
    fn check_original_unsat_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<OriginalUnsat, ProducerFailure<ConflictError>> {
        self.check_inner(control)?;
        let snapshot = self.checked.encoding().snapshot();
        if snapshot.config().proof_mode != ProofMode::Enabled
            || self.capture.config() != snapshot.config()
            || self.capture.bool_sort() != snapshot.bool_sort()
            || self.capture.assertions().len() != snapshot.assertions().len()
            || self.capture.assumptions().len() != snapshot.assumptions().len()
        {
            return Err(ConflictError::InvalidProof.into());
        }
        for (actual, expected) in self.capture.assertions().iter().zip(snapshot.assertions()) {
            poll(control)?;
            if actual.id != expected.id || actual.term != expected.term {
                return Err(ConflictError::InvalidProof.into());
            }
            match (&actual.original_name, &expected.original_name) {
                (Some(actual), Some(expected)) => {
                    if !match control {
                        Some(control) => equal_text_controlled(actual, expected, control)
                            .map_err(ProducerFailure::Stopped)?,
                        None => actual == expected,
                    } {
                        return Err(ConflictError::InvalidProof.into());
                    }
                }
                (None, None) => {}
                _ => return Err(ConflictError::InvalidProof.into()),
            }
            match (actual.source(), expected.source()) {
                (Some(actual), Some(expected)) => {
                    if !match control {
                        Some(control) => actual
                            .same_record_controlled(expected, control)
                            .map_err(ProducerFailure::Stopped)?,
                        None => actual == expected,
                    } {
                        return Err(ConflictError::InvalidProof.into());
                    }
                }
                (None, None) => {}
                _ => return Err(ConflictError::InvalidProof.into()),
            }
        }
        for ordinal in 0..snapshot.assumptions().len() {
            poll(control)?;
            if self.capture.assumptions()[ordinal] != snapshot.assumptions()[ordinal] {
                return Err(ConflictError::InvalidProof.into());
            }
            match (
                self.capture.assumption_source(ordinal),
                snapshot.assumption_source(ordinal),
            ) {
                (Some(actual), Some(expected)) => {
                    if !match control {
                        Some(control) => actual
                            .same_record_controlled(expected, control)
                            .map_err(ProducerFailure::Stopped)?,
                        None => actual == expected,
                    } {
                        return Err(ConflictError::InvalidProof.into());
                    }
                }
                (None, None) => {}
                _ => return Err(ConflictError::InvalidProof.into()),
            }
        }
        let proofs = self.proofs.as_ref().ok_or(ConflictError::InvalidProof)?;
        let mut used_sources = HashSet::new();
        for proof in proofs {
            poll(control)?;
            for source in match control {
                Some(control) => proof.source_ancestors_controlled(control)?,
                None => proof.source_ancestors(),
            } {
                poll(control)?;
                used_sources.insert(source);
            }
        }
        let mut used_assertion_ids = HashSet::new();
        for source in used_sources {
            poll(control)?;
            if let ClauseId::AssertionRoot(id) = source {
                used_assertion_ids.insert(id);
            }
        }
        let mut used_assumption_ordinals = HashSet::new();
        for ordinal in self.discharged_ordinals_inner(control)? {
            poll(control)?;
            let position = expected_position(&self.checked, ordinal)
                .ok_or(ConflictError::InvalidCertificate)?;
            match position.origin {
                AssumptionOrigin::Assertion(id) => {
                    used_assertion_ids.insert(id);
                }
                AssumptionOrigin::Temporary { ordinal, .. } => {
                    used_assumption_ordinals.insert(ordinal);
                }
            }
        }
        let mut used_assertions = Vec::new();
        for assertion in snapshot.assertions() {
            poll(control)?;
            if used_assertion_ids.remove(&assertion.id) {
                match control {
                    Some(control) => check_assertion_controlled(snapshot, assertion.id, control)
                        .map_err(original_source_failure)?,
                    None => check_assertion(snapshot, assertion.id)
                        .map_err(|_| ConflictError::InvalidProof)?,
                }
                used_assertions.push(assertion.id);
            }
        }
        if !used_assertion_ids.is_empty() {
            return Err(ConflictError::InvalidProof.into());
        }
        let mut used_assumptions = Vec::new();
        for ordinal in 0..snapshot.assumptions().len() {
            poll(control)?;
            if used_assumption_ordinals.remove(&ordinal) {
                match control {
                    Some(control) => check_assumption_controlled(snapshot, ordinal, control)
                        .map_err(original_source_failure)?,
                    None => check_assumption(snapshot, ordinal)
                        .map_err(|_| ConflictError::InvalidProof)?,
                }
                used_assumptions.push(ordinal);
            }
        }
        if !used_assumption_ordinals.is_empty() {
            return Err(ConflictError::InvalidProof.into());
        }
        poll(control)?;
        Ok(OriginalUnsat {
            snapshot: snapshot.clone(),
            used_assertions,
            used_assumptions,
        })
    }

    #[cfg(feature = "proofs")]
    fn discharged_ordinals_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<HashSet<usize>, ProducerFailure<ConflictError>> {
        let mut ordinals = HashSet::new();
        let Terminal::Conditional {
            blocked,
            derivation,
        } = &self.terminal
        else {
            return Ok(ordinals);
        };
        ordinals.insert(blocked.ordinal);
        match derivation {
            FinalDerivation::OpposingPair { earlier_ordinal } => {
                poll(control)?;
                ordinals.insert(*earlier_ordinal);
            }
            FinalDerivation::ReasonChain(chain) => {
                let target = opposite(blocked.position.literal);
                for &literal in &chain.final_clause {
                    poll(control)?;
                    if literal == target {
                        continue;
                    }
                    let mut matching = Vec::new();
                    for (ordinal, applied) in blocked.applied.iter().enumerate() {
                        poll(control)?;
                        if applied.was_decision && applied.position.literal == opposite(literal) {
                            matching.push(ordinal);
                        }
                    }
                    if matching.len() != 1 {
                        return Err(ConflictError::InvalidCertificate.into());
                    }
                    ordinals.insert(matching[0]);
                }
            }
        }
        Ok(ordinals)
    }

    fn check_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        poll(control)?;
        let checked = &self.checked;
        if !self.capture.same_capture(checked.encoding().snapshot()) {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut occurrences = HashMap::new();
        let mut variables = HashMap::new();
        for (index, event) in self.trail.iter().enumerate() {
            poll(control)?;
            if event.kernel != self.kernel
                || occurrences.insert(event.occurrence, index).is_some()
                || variables.insert(event.literal.variable, index).is_some()
                || self.occurrence_index.get(&event.occurrence) != Some(&index)
                || self.variable_index.get(&event.literal.variable) != Some(&index)
                || (event.level == 0 && event.reason.is_none())
            {
                return Err(ConflictError::InvalidCertificate.into());
            }
        }
        if occurrences.len() != self.occurrence_index.len()
            || variables.len() != self.variable_index.len()
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut completed_theories = HashSet::new();
        let mut support = HashMap::new();
        for witness in &self.support {
            poll(control)?;
            if support.insert(witness.index, &witness.clause).is_some() {
                return Err(ConflictError::InvalidProof.into());
            }
            self.check_reason(
                witness.index,
                &witness.clause,
                &mut completed_theories,
                control,
            )?;
        }
        let mut pending = self.terminal_seeds(control)?;
        let mut reached = HashSet::new();
        while let Some(index) = pending.pop() {
            poll(control)?;
            if !reached.insert(index) {
                continue;
            }
            let event = self
                .trail
                .get(index)
                .ok_or(ConflictError::InvalidCertificate)?;
            if event.reason.is_none() {
                continue;
            }
            let clause = support.get(&index).ok_or(ConflictError::InvalidReason)?;
            for literal in clause
                .operational()
                .ok_or(ConflictError::InvalidReason)?
                .iter()
                .copied()
                .filter(|literal| *literal != event.literal)
            {
                poll(control)?;
                pending.push(self.falsifier(literal, index)?);
            }
        }
        for witness in &self.support {
            poll(control)?;
            if !reached.contains(&witness.index) {
                return Err(ConflictError::InvalidProof.into());
            }
        }
        let clauses = self.terminal_clauses(control)?;
        let mut expected = HashSet::new();
        for clause in clauses
            .iter()
            .copied()
            .chain(self.support.iter().map(|witness| &witness.clause))
        {
            poll(control)?;
            expected.insert(clause.id());
        }
        if expected.len() != self.origins.len() {
            return Err(ConflictError::InvalidProof.into());
        }
        for clause in clauses
            .iter()
            .copied()
            .chain(self.support.iter().map(|witness| &witness.clause))
        {
            poll(control)?;
            if !self
                .origins
                .get(&clause.id())
                .is_some_and(|origin| origin.same_origin(clause))
            {
                return Err(ConflictError::InvalidProof.into());
            }
            self.check_premise(clause, &mut completed_theories, control)?;
        }
        #[cfg(feature = "proofs")]
        let proofs = self.check_proofs(&expected, &mut completed_theories, control)?;
        match &self.terminal {
            Terminal::Root(analyzed) => self.check_root(
                analyzed,
                #[cfg(feature = "proofs")]
                &proofs,
                control,
            ),
            Terminal::Conditional {
                blocked,
                derivation,
            } => self.check_conditional(
                blocked,
                derivation,
                #[cfg(feature = "proofs")]
                &proofs,
                control,
            ),
        }?;
        Ok(())
    }

    fn event_index(&self, occurrence: OccurrenceId) -> Result<usize, ConflictError> {
        self.occurrence_index
            .get(&occurrence)
            .copied()
            .ok_or(ConflictError::InvalidCertificate)
    }

    fn falsifier(&self, literal: Literal, before: usize) -> Result<usize, ConflictError> {
        self.variable_index
            .get(&literal.variable)
            .copied()
            .filter(|&index| index < before && self.trail[index].literal == opposite(literal))
            .ok_or(ConflictError::InvalidReason)
    }

    fn terminal_clauses(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<Vec<&RetainedClause>, ProducerFailure<ConflictError>> {
        let mut clauses = Vec::new();
        match &self.terminal {
            Terminal::Root(analyzed) => {
                clauses.push(&analyzed.conflict);
                for reason in &analyzed.reasons {
                    poll(control)?;
                    clauses.push(&reason.clause);
                }
            }
            Terminal::Conditional { derivation, .. } => {
                if let FinalDerivation::ReasonChain(chain) = derivation {
                    clauses.push(&chain.start);
                    for reason in &chain.reasons {
                        poll(control)?;
                        clauses.push(&reason.clause);
                    }
                }
            }
        }
        Ok(clauses)
    }

    fn terminal_seeds(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<Vec<usize>, ProducerFailure<ConflictError>> {
        match &self.terminal {
            Terminal::Root(analyzed) => {
                let mut seeds = Vec::new();
                for &literal in analyzed
                    .conflict
                    .operational()
                    .ok_or(ConflictError::InvalidConflict)?
                    .iter()
                {
                    poll(control)?;
                    seeds.push(self.falsifier(literal, self.trail.len())?);
                }
                for reason in &analyzed.reasons {
                    poll(control)?;
                    seeds.push(self.event_index(reason.occurrence)?);
                }
                Ok(seeds)
            }
            Terminal::Conditional {
                blocked,
                derivation,
            } => {
                let mut seeds = vec![self.event_index(blocked.opposite.occurrence)?];
                if let FinalDerivation::ReasonChain(chain) = derivation {
                    for reason in &chain.reasons {
                        poll(control)?;
                        seeds.push(self.event_index(reason.occurrence)?);
                    }
                }
                Ok(seeds)
            }
        }
    }

    fn check_reason(
        &self,
        index: usize,
        clause: &RetainedClause,
        completed_theories: &mut HashSet<usize>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        let event = self.trail.get(index).ok_or(ConflictError::InvalidReason)?;
        if event.reason != Some(clause.id()) {
            return Err(ConflictError::InvalidReason.into());
        }
        self.check_premise(clause, completed_theories, control)?;
        let body = clause.operational().ok_or(ConflictError::InvalidReason)?;
        if !contains_literal(body, event.literal, control)? {
            return Err(ConflictError::InvalidReason.into());
        }
        for &literal in body.iter().filter(|&&literal| literal != event.literal) {
            poll(control)?;
            self.falsifier(literal, index)?;
        }
        Ok(())
    }

    fn check_premise(
        &self,
        clause: &RetainedClause,
        completed: &mut HashSet<usize>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        match control {
            Some(control) => authenticate_premise_controlled(&self.checked, clause, control)?,
            None => authenticate_premise(&self.checked, clause)?,
        }
        if let Some(theory) = clause.checked_theory() {
            self.check_theory(theory, completed, control)?;
        }
        Ok(())
    }

    fn check_theory(
        &self,
        theory: &Arc<CheckedTheoryClause>,
        completed: &mut HashSet<usize>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        enum Frame<'a> {
            Enter(&'a Arc<CheckedTheoryClause>),
            Premises {
                theory: &'a Arc<CheckedTheoryClause>,
                variables: HashMap<Variable, usize>,
                next: usize,
                after_parent: bool,
                historical: bool,
            },
        }

        let mut active = HashSet::new();
        let mut pending = vec![Frame::Enter(theory)];
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Enter(theory) => {
                    poll(control)?;
                    let address = Arc::as_ptr(theory) as usize;
                    if active.contains(&address) {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    if completed.contains(&address) {
                        continue;
                    }
                    let old = theory.evidence().checked();
                    let historical = !theory.prefix().same_capture(&self.checked);
                    if historical {
                        validate_transported_theory(theory, &self.checked, control)?;
                    }
                    let expected_kernel = if historical {
                        theory.prefix().kernel_id()
                    } else {
                        self.kernel
                    };
                    active.insert(address);
                    if !theory.prefix().same_capture(old)
                        || theory.prefix().kernel_id() != expected_kernel
                    {
                        return Err(ConflictError::InvalidProof.into());
                    }
                    let prefix = theory.prefix().events();
                    let mut variables = HashMap::new();
                    let mut occurrences = HashSet::new();
                    for (index, event) in prefix.iter().enumerate() {
                        poll(control)?;
                        if event.kernel != expected_kernel
                            || !occurrences.insert(event.occurrence)
                            || variables.insert(event.literal.variable, index).is_some()
                            || (event.level == 0 && event.reason.is_none())
                            || (index > 0 && prefix[index - 1].level > event.level)
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                    }
                    pending.push(Frame::Premises {
                        theory,
                        variables,
                        next: 0,
                        after_parent: false,
                        historical,
                    });
                }
                Frame::Premises {
                    theory,
                    variables,
                    next,
                    after_parent,
                    historical,
                } => {
                    let Some(premise) = theory.evidence().premises().get(next) else {
                        let address = Arc::as_ptr(theory) as usize;
                        active.remove(&address);
                        completed.insert(address);
                        continue;
                    };
                    let origin = premise.origin();
                    let prefix = theory.prefix().events();
                    if !after_parent {
                        poll(control)?;
                        if prefix.get(origin.index) != Some(&origin.event)
                            || origin.event.reason != premise.reason().map(RetainedClause::id)
                        {
                            return Err(ConflictError::InvalidProof.into());
                        }
                        if let Some(reason) = premise.reason() {
                            let checked = if historical {
                                theory.evidence().checked()
                            } else {
                                &self.checked
                            };
                            match control {
                                Some(control) => {
                                    authenticate_premise_controlled(checked, reason, control)?
                                }
                                None => authenticate_premise(checked, reason)?,
                            }
                            if let Some(parent) = reason.checked_theory() {
                                pending.push(Frame::Premises {
                                    theory,
                                    variables,
                                    next,
                                    after_parent: true,
                                    historical,
                                });
                                pending.push(Frame::Enter(parent));
                                continue;
                            }
                        }
                    }
                    if let Some(reason) = premise.reason() {
                        let body = reason.operational().ok_or(ConflictError::InvalidReason)?;
                        if !contains_literal(body, origin.event.literal, control)? {
                            return Err(ConflictError::InvalidReason.into());
                        }
                        for &literal in body.iter().filter(|&&lit| lit != origin.event.literal) {
                            poll(control)?;
                            if !variables.get(&literal.variable).is_some_and(|&index| {
                                index < origin.index && prefix[index].literal == opposite(literal)
                            }) {
                                return Err(ConflictError::InvalidReason.into());
                            }
                        }
                    }
                    pending.push(Frame::Premises {
                        theory,
                        variables,
                        next: next + 1,
                        after_parent: false,
                        historical,
                    });
                }
            }
        }
        Ok(())
    }

    fn check_root(
        &self,
        analyzed: &AnalyzedConflict,
        #[cfg(feature = "proofs")] proofs: &HashMap<SatClauseId, &RetainedProof>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        let mut has_nonroot = false;
        for event in &self.trail {
            poll(control)?;
            has_nonroot |= event.level != 0;
        }
        if !analyzed.learned.is_empty()
            || analyzed.uip.is_some()
            || analyzed.backjump_level != 0
            || has_nonroot
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut clause = normalize_inner(
            analyzed
                .conflict
                .operational()
                .ok_or(ConflictError::InvalidConflict)?,
            control,
        )?;
        let mut cursor = self.trail.len();
        for reason in &analyzed.reasons {
            poll(control)?;
            let mut index = None;
            for literal in &clause {
                poll(control)?;
                if let Some(position) = self.variable_index.get(&literal.variable).copied() {
                    if position < cursor {
                        index = Some(index.map_or(position, |prior: usize| prior.max(position)));
                    }
                }
            }
            let index = index.ok_or(ConflictError::InvalidCertificate)?;
            let event = self.trail[index];
            if event.occurrence != reason.occurrence || event.reason != Some(reason.clause.id()) {
                return Err(ConflictError::InvalidCertificate.into());
            }
            clause = resolve_inner(
                &clause,
                reason
                    .clause
                    .operational()
                    .ok_or(ConflictError::InvalidReason)?,
                event.literal.variable,
                control,
            )?;
            cursor = index;
        }
        if !clause.is_empty() {
            return Err(ConflictError::InvalidCertificate.into());
        }
        #[cfg(feature = "proofs")]
        if self.proofs.is_some() {
            self.check_trace(
                analyzed.proof.as_ref().ok_or(ConflictError::InvalidProof)?,
                proofs,
                analyzed.conflict.id(),
                &analyzed
                    .reasons
                    .iter()
                    .map(|reason| {
                        Ok((
                            reason.clause.id(),
                            self.trail[self.event_index(reason.occurrence)?]
                                .literal
                                .variable,
                        ))
                    })
                    .collect::<Result<Vec<_>, ConflictError>>()?,
                &[],
                control,
            )?;
        }
        Ok(())
    }

    fn check_conditional(
        &self,
        blocked: &BlockedAssumption,
        derivation: &FinalDerivation,
        #[cfg(feature = "proofs")] proofs: &HashMap<SatClauseId, &RetainedProof>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        poll(control)?;
        let mut past_ordinal = false;
        for event in &self.trail {
            poll(control)?;
            past_ordinal |= event.level > blocked.ordinal;
        }
        if blocked.ordinal != blocked.applied.len()
            || expected_position(&self.checked, blocked.ordinal) != Some(blocked.position)
            || past_ordinal
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let mut decisions = HashSet::new();
        for (ordinal, applied) in blocked.applied.iter().enumerate() {
            poll(control)?;
            let index = self.event_index(applied.occurrence)?;
            let event = self.trail[index];
            if expected_position(&self.checked, ordinal) != Some(applied.position)
                || applied.decision_level != ordinal + 1
                || event.literal != applied.position.literal
            {
                return Err(ConflictError::InvalidCertificate.into());
            }
            if applied.was_decision {
                if event.reason.is_some() || event.level != ordinal + 1 {
                    return Err(ConflictError::InvalidCertificate.into());
                }
                decisions.insert(applied.occurrence);
            } else if event.level > ordinal {
                return Err(ConflictError::InvalidCertificate.into());
            }
        }
        let mut seen_decisions = 0;
        for event in &self.trail {
            poll(control)?;
            if event.reason.is_none() {
                seen_decisions += 1;
                if !decisions.contains(&event.occurrence) {
                    return Err(ConflictError::InvalidCertificate.into());
                }
            }
        }
        if decisions.len() != seen_decisions {
            return Err(ConflictError::InvalidCertificate.into());
        }
        let target_index = self.event_index(blocked.opposite.occurrence)?;
        let target_event = self.trail[target_index];
        if target_event != blocked.opposite
            || target_event.literal != opposite(blocked.position.literal)
        {
            return Err(ConflictError::InvalidCertificate.into());
        }
        match derivation {
            FinalDerivation::OpposingPair { earlier_ordinal } => {
                let earlier = blocked
                    .applied
                    .get(*earlier_ordinal)
                    .ok_or(ConflictError::InvalidCertificate)?;
                if target_event.reason.is_some()
                    || !earlier.was_decision
                    || earlier.occurrence != target_event.occurrence
                    || earlier.position.literal != target_event.literal
                {
                    return Err(ConflictError::InvalidCertificate.into());
                }
            }
            FinalDerivation::ReasonChain(chain) => {
                if target_event.reason != Some(chain.start.id())
                    || chain.reasons.len() != chain.pivots.len()
                {
                    return Err(ConflictError::InvalidCertificate.into());
                }
                let target = target_event.literal;
                let mut clause = normalize_inner(
                    chain
                        .start
                        .operational()
                        .ok_or(ConflictError::InvalidReason)?,
                    control,
                )?;
                if !contains_literal(&clause, target, control)? {
                    return Err(ConflictError::InvalidCertificate.into());
                }
                for (reason, &pivot) in chain.reasons.iter().zip(&chain.pivots) {
                    poll(control)?;
                    let index = self.event_index(reason.occurrence)?;
                    let event = self.trail[index];
                    if index >= target_index
                        || event.reason != Some(reason.clause.id())
                        || event.literal.variable != pivot
                        || !contains_literal(&clause, opposite(event.literal), control)?
                    {
                        return Err(ConflictError::InvalidCertificate.into());
                    }
                    clause = resolve_inner(
                        &clause,
                        reason
                            .clause
                            .operational()
                            .ok_or(ConflictError::InvalidReason)?,
                        pivot,
                        control,
                    )?;
                    if !contains_literal(&clause, target, control)? {
                        return Err(ConflictError::InvalidCertificate.into());
                    }
                }
                if !same_set_inner(&clause, &chain.final_clause, control)?
                    || normalize_inner(&chain.final_clause, control)?.len()
                        != chain.final_clause.len()
                {
                    return Err(ConflictError::InvalidCertificate.into());
                }
                for &literal in &chain.final_clause {
                    poll(control)?;
                    if literal == target {
                        continue;
                    }
                    let mut found = false;
                    for applied in &blocked.applied {
                        poll(control)?;
                        if applied.was_decision
                            && applied.position.literal == opposite(literal)
                            && self.event_index(applied.occurrence).is_ok_and(|index| {
                                index < target_index
                                    && self.trail[index].literal == opposite(literal)
                            })
                        {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Err(ConflictError::InvalidCertificate.into());
                    }
                }
                #[cfg(feature = "proofs")]
                if self.proofs.is_some() {
                    self.check_trace(
                        chain.proof.as_ref().ok_or(ConflictError::InvalidProof)?,
                        proofs,
                        chain.start.id(),
                        &chain
                            .reasons
                            .iter()
                            .zip(&chain.pivots)
                            .map(|(reason, &pivot)| (reason.clause.id(), pivot))
                            .collect::<Vec<_>>(),
                        &chain.final_clause,
                        control,
                    )?;
                }
            }
        }
        Ok(())
    }

    #[cfg(feature = "proofs")]
    fn check_proofs(
        &self,
        expected: &HashSet<SatClauseId>,
        completed_theories: &mut HashSet<usize>,
        control: Option<&CheckControl>,
    ) -> Result<HashMap<SatClauseId, &RetainedProof>, ProducerFailure<ConflictError>> {
        poll(control)?;
        let enabled = self.checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled;
        if enabled != self.proofs.is_some() {
            return Err(ConflictError::InvalidProof.into());
        }
        let Some(proofs) = &self.proofs else {
            return Ok(HashMap::new());
        };
        let mut seen = HashMap::new();
        let mut theory_seen = HashSet::new();
        for proof in proofs {
            poll(control)?;
            let clause = self
                .origins
                .get(&proof.id())
                .ok_or(ConflictError::InvalidProof)?;
            let matches = match control {
                Some(control) => proof.matches_clause_controlled(clause, control)?,
                None => proof.matches_clause(clause),
            };
            if !matches
                || !expected.contains(&proof.id())
                || seen.insert(proof.id(), proof).is_some()
            {
                return Err(ConflictError::InvalidProof.into());
            }
            match control {
                Some(control) => proof.check_controlled(&self.checked, control)?,
                None => proof.check(&self.checked)?,
            }
            let theories = match control {
                Some(control) => proof.theory_ancestors_controlled(control)?,
                None => proof.theory_ancestors(),
            };
            for theory in theories {
                poll(control)?;
                if theory_seen.insert(Arc::as_ptr(&theory) as usize) {
                    self.check_theory(&theory, completed_theories, control)?;
                }
            }
        }
        if seen.len() != expected.len() {
            return Err(ConflictError::InvalidProof.into());
        }
        Ok(seen)
    }

    #[cfg(feature = "proofs")]
    fn check_trace(
        &self,
        trace: &ResolutionTrace,
        proofs: &HashMap<SatClauseId, &RetainedProof>,
        start: crate::sat::SatClauseId,
        reasons: &[(crate::sat::SatClauseId, crate::encoding::Variable)],
        conclusion: &[Literal],
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ConflictError>> {
        poll(control)?;
        if trace.start != ProofRef::Clause(start) || trace.steps.len() != reasons.len() {
            return Err(ConflictError::InvalidProof.into());
        }
        let mut results = Vec::new();
        let mut prior = trace.start;
        let reference = |reference: ProofRef,
                         steps: &[Vec<Literal>]|
         -> Result<Vec<Literal>, ProducerFailure<ConflictError>> {
            poll(control)?;
            match reference {
                ProofRef::Clause(id) => {
                    let proof = proofs.get(&id).ok_or(ConflictError::InvalidProof)?;
                    Ok(proof.clause().to_vec())
                }
                ProofRef::Step(index) => steps
                    .get(index)
                    .cloned()
                    .ok_or(ConflictError::InvalidProof.into()),
            }
        };
        for (index, (step, &(reason, pivot))) in trace.steps.iter().zip(reasons).enumerate() {
            poll(control)?;
            if step.left != prior || step.right != ProofRef::Clause(reason) || step.pivot != pivot {
                return Err(ConflictError::InvalidProof.into());
            }
            let result = resolve_inner(
                &reference(step.left, &results)?,
                &reference(step.right, &results)?,
                pivot,
                control,
            )?;
            if !same_set_inner(&result, &step.result, control)?
                || normalize_inner(&step.result, control)?.len() != step.result.len()
            {
                return Err(ConflictError::InvalidProof.into());
            }
            results.push(result);
            prior = ProofRef::Step(index);
        }
        if trace.conclusion != prior
            || !same_set_inner(&reference(trace.conclusion, &results)?, conclusion, control)?
        {
            return Err(ConflictError::InvalidProof.into());
        }
        Ok(())
    }
}

fn poll(control: Option<&CheckControl>) -> Result<(), ProducerFailure<ConflictError>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

#[cfg(feature = "proofs")]
fn original_source_failure(
    failure: ProducerFailure<SourceError>,
) -> ProducerFailure<ConflictError> {
    match failure {
        ProducerFailure::Invalid(_) => ProducerFailure::Invalid(ConflictError::InvalidProof),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

fn unbounded<T>(result: Result<T, ProducerFailure<ConflictError>>) -> Result<T, ConflictError> {
    match result {
        Ok(value) => Ok(value),
        Err(ProducerFailure::Invalid(error)) => Err(error),
        Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded terminal check cannot stop"),
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    #[cfg(feature = "proofs")]
    use crate::check_control::{ResourceKind, StopReason};
    #[cfg(feature = "proofs")]
    use crate::definition::define_fun;
    #[cfg(feature = "proofs")]
    use crate::elaboration::{elaborate, elaborate_assertion};
    use crate::encoding::Encoding;
    use crate::encoding_check::check;
    use crate::query::{CheckLimits, ProofMode, SessionConfig};
    #[cfg(feature = "proofs")]
    use crate::reader::{ReadOutcome, SExpr, SExprReader};
    use crate::sat::Propagation;
    use crate::search::{Search, SearchLimits, SearchOutcome};
    #[cfg(feature = "proofs")]
    use crate::session::CheckStatus;
    #[cfg(feature = "proofs")]
    use crate::session::QueryAssumption;
    use crate::session::Session;
    use crate::term::{Operator, Term};

    fn atom(session: &mut Session, name: &str) -> Term {
        let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn checked(session: &mut Session, assumptions: &[Term]) -> Arc<CheckedEncoding> {
        let snapshot = session
            .prepare_query(assumptions, CheckLimits::default())
            .unwrap();
        Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        )
    }

    fn modes() -> Vec<ProofMode> {
        #[cfg(not(feature = "proofs"))]
        let modes = vec![ProofMode::Disabled];
        #[cfg(feature = "proofs")]
        let modes = vec![ProofMode::Disabled, ProofMode::Enabled];
        modes
    }

    fn run(checked: &Arc<CheckedEncoding>) -> OwnedTerminal {
        let mut search = Search::new(
            checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
        )
        .unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("checked query must block an assumption");
        };
        let owned = certificate.owned().unwrap().clone();
        drop(certificate);
        drop(search);
        owned
    }

    fn run_controlled(checked: &Arc<CheckedEncoding>) -> OwnedTerminal {
        let control = CheckControl::new(&CheckLimits::default());
        let mut worker = Search::new_controlled(
            checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
            &control,
        )
        .unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = worker.run_owned_candidate().unwrap()
        else {
            panic!("checked query must block an assumption");
        };
        let owned = certificate.owned().unwrap().clone();
        drop(certificate);
        drop(worker);
        owned
    }

    #[cfg(feature = "proofs")]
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

    #[cfg(feature = "proofs")]
    fn form(text: &str) -> SExpr {
        let mut reader = SExprReader::new("root-proof.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected source form: {other:?}"),
        }
    }

    #[cfg(feature = "proofs")]
    fn proof_session() -> Session {
        Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap()
    }

    fn theory_chain_fixture() -> (
        OwnedTerminal,
        Arc<crate::theory_trail::FrozenPrefix>,
        [Literal; 3],
    ) {
        let mut session = proof_session();
        let sort = session.declare_sort("U").unwrap();
        let mut literals = Vec::new();
        for name in ["a", "b", "c"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            let term = session.apply(declaration, &[]).unwrap();
            let equality = session.construct(Operator::Equal, &[term, term]).unwrap();
            session.assert(equality, None).unwrap();
            literals.push(equality);
        }
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let checked = checked(&mut session, &[]);
        let mut owned = run(&checked);
        let literals: Vec<_> = literals
            .into_iter()
            .map(|term| checked.encoding().term_literal(term).unwrap())
            .collect();
        let mut kernel = SatKernel::new(&checked);
        kernel.new_level();
        kernel.assign_decision(opposite(literals[0])).unwrap();
        kernel.assign_decision(literals[1]).unwrap();
        kernel.assign_decision(literals[2]).unwrap();
        let prefix = Arc::new(crate::theory_trail::FrozenPrefix::from_live(
            &checked, &kernel,
        ));
        owned.kernel = kernel.identity().id();
        (owned, prefix, [literals[0], literals[1], literals[2]])
    }

    fn theory_node(
        checked: &Arc<CheckedEncoding>,
        template: &crate::theory_trail::FrozenPrefix,
        conclusion: Literal,
        parents: Vec<(Literal, RetainedClause)>,
    ) -> Arc<CheckedTheoryClause> {
        let mut events = Vec::new();
        let mut premises = Vec::new();
        for (literal, reason) in &parents {
            for &other in reason
                .operational()
                .unwrap()
                .iter()
                .filter(|&&other| other != *literal)
            {
                let falsifier = opposite(other);
                if !events
                    .iter()
                    .any(|event: &AssignmentEvent| event.literal == falsifier)
                {
                    events.push(AssignmentEvent {
                        literal: falsifier,
                        reason: None,
                        ..template.events()[events.len()]
                    });
                }
            }
        }
        for (literal, reason) in parents {
            let index = events.len();
            let event = AssignmentEvent {
                literal,
                reason: Some(reason.id()),
                ..template.events()[index]
            };
            events.push(event);
            let origin = crate::theory_trail::EventOrigin { event, index };
            premises.push((origin, Some(reason)));
        }
        let prefix = Arc::new(template.with_events(events));
        let evidence = crate::theory_check::CheckedTheoryEvidence::reflexive_for_test(
            Arc::clone(checked),
            prefix,
            premises,
        );
        Arc::new(CheckedTheoryClause::reflexive_for_test(
            evidence, conclusion,
        ))
    }

    #[test]
    fn deep_theory_chain_checks_and_standalone_evidence_drops_on_eight_mib_stack() {
        const DEPTH: u64 = 100_000;
        const STACK_BYTES: usize = 8 * 1024 * 1024;
        std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn(|| {
                let (owned, prefix, literals) = theory_chain_fixture();
                let mut theory = theory_node(&owned.checked, &prefix, literals[0], Vec::new());
                let mut owners = vec![Arc::downgrade(&theory)];
                for id in 1..=DEPTH {
                    let parent_literal = theory.conclusion().unwrap();
                    let parent = RetainedClause::theory_for_test(id, theory);
                    theory = theory_node(
                        &owned.checked,
                        &prefix,
                        literals[id as usize % 2],
                        vec![(parent_literal, parent)],
                    );
                    owners.push(Arc::downgrade(&theory));
                }
                let clause = RetainedClause::theory_for_test(DEPTH + 1, Arc::clone(&theory));
                assert_eq!(
                    owned.check_premise(&clause, &mut HashSet::new(), None),
                    Ok(())
                );
                let calls = Rc::new(Cell::new(0));
                assert_eq!(
                    owned.check_premise(
                        &clause,
                        &mut HashSet::new(),
                        Some(&proof_clock(DEPTH as usize, Rc::clone(&calls)))
                    ),
                    Err(ProducerFailure::Stopped(StopReason::TimedOut))
                );
                assert_eq!(calls.get(), DEPTH as usize);
                assert_eq!(
                    owned.check_premise(
                        &clause,
                        &mut HashSet::new(),
                        Some(&CheckControl::new(&CheckLimits::default()))
                    ),
                    Ok(())
                );
                drop(clause);
                drop(theory);
                assert!(owners.iter().all(|owner| owner.strong_count() == 0));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn completed_theory_nodes_are_memoized_and_shared_owners_survive_drop() {
        const ROUNDS: u64 = 1_000;
        let (owned, prefix, literals) = theory_chain_fixture();
        let first = theory_node(&owned.checked, &prefix, literals[0], Vec::new());
        let mut owners = vec![Arc::downgrade(&first)];
        let first_clause = RetainedClause::theory_for_test(1, Arc::clone(&first));
        let mut theory = Arc::clone(&first);
        for round in 1..=ROUNDS {
            let shared = RetainedClause::theory_for_test(3 * round, theory);
            let left = theory_node(
                &owned.checked,
                &prefix,
                literals[1],
                vec![(literals[0], shared.clone())],
            );
            let right = theory_node(
                &owned.checked,
                &prefix,
                literals[2],
                vec![(literals[0], shared)],
            );
            owners.extend([Arc::downgrade(&left), Arc::downgrade(&right)]);
            theory = theory_node(
                &owned.checked,
                &prefix,
                literals[0],
                vec![
                    (
                        literals[1],
                        RetainedClause::theory_for_test(3 * round + 1, left),
                    ),
                    (
                        literals[2],
                        RetainedClause::theory_for_test(3 * round + 2, right),
                    ),
                ],
            );
            owners.push(Arc::downgrade(&theory));
        }
        let calls = Rc::new(Cell::new(0));
        let mut completed = HashSet::new();
        owned
            .check_theory(
                &theory,
                &mut completed,
                Some(&proof_clock(usize::MAX, Rc::clone(&calls))),
            )
            .unwrap();
        assert_eq!(completed.len(), owners.len());
        assert!(calls.get() < 100 * owners.len());
        let prior = calls.get();
        owned
            .check_theory(
                &theory,
                &mut completed,
                Some(&proof_clock(usize::MAX, Rc::clone(&calls))),
            )
            .unwrap();
        assert_eq!(calls.get(), prior + 1);
        drop(theory);
        assert!(owners[0].upgrade().is_some());
        assert!(owners[1..].iter().all(|owner| owner.strong_count() == 0));
        drop(first);
        assert!(owners[0].upgrade().is_some());
        drop(first_clause);
        assert!(owners.iter().all(|owner| owner.strong_count() == 0));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_theorem_keeps_first_selector_guard_and_used_subset_after_teardown() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        let used = session.assert(contradiction, None).unwrap();
        let unused = session.assert(q, None).unwrap();
        let checked = checked(&mut session, &[]);
        let owned = run(&checked);
        let Terminal::Conditional {
            blocked,
            derivation: FinalDerivation::ReasonChain(chain),
        } = &owned.terminal
        else {
            panic!("guarded contradiction must block the first selector");
        };
        assert_eq!(blocked.ordinal, 0);
        assert_eq!(chain.final_clause, vec![opposite(blocked.position.literal)]);
        drop(checked);
        drop(session);
        let theorem = owned.check_original_unsat().unwrap();
        assert_eq!(theorem.snapshot().assertions().len(), 2);
        assert_eq!(theorem.used_assertions(), &[used]);
        assert!(!theorem.used_assertions().contains(&unused));
        assert!(theorem.used_assumptions().is_empty());

        let mut altered = owned.clone();
        let Terminal::Conditional {
            derivation: FinalDerivation::ReasonChain(chain),
            ..
        } = &mut altered.terminal
        else {
            unreachable!();
        };
        chain.final_clause.clear();
        assert_eq!(
            altered.check_original_unsat().err(),
            Some(ConflictError::InvalidCertificate)
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_theorem_replays_used_textual_definition_and_let_after_reset() {
        let mut session = proof_session();
        let p_decl = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        define_fun(
            &mut session,
            form("(define-fun f ((x Bool)) Bool (and x (not x)))"),
        )
        .unwrap();
        let (source, name) = elaborate_assertion(
            &mut session,
            form("(! (let ((x p) (y p)) (and (f x) y)) :named contradiction)"),
        )
        .unwrap();
        let id = session.assert_elaborated(source, name).unwrap();
        let checked = checked(&mut session, &[]);
        let owned = run(&checked);
        session.reset_assertions().unwrap();
        drop(checked);
        drop(session);
        let theorem = owned.check_original_unsat().unwrap();
        assert_eq!(theorem.used_assertions(), &[id]);
        assert_eq!(
            theorem.snapshot().assertions()[0].original_name.as_deref(),
            Some("contradiction")
        );
        let source_calls = Rc::new(Cell::new(0));
        let source_control = proof_clock(usize::MAX, Rc::clone(&source_calls));
        check_assertion_controlled(theorem.snapshot(), id, &source_control).unwrap();
        assert!(source_calls.get() > 6);
        let full_calls = Rc::new(Cell::new(0));
        let full_control = proof_clock(usize::MAX, Rc::clone(&full_calls));
        owned
            .check_original_unsat_controlled(&full_control)
            .unwrap();
        assert!(full_calls.get() > source_calls.get() + 2);
        let stop_at = full_calls.get() - source_calls.get() / 2;
        let stop_calls = Rc::new(Cell::new(0));
        let stop_control = proof_clock(stop_at, Rc::clone(&stop_calls));
        assert!(matches!(
            owned.check_original_unsat_controlled(&stop_control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert_eq!(stop_calls.get(), stop_at);
        assert!(owned.check_original_unsat().is_ok());

        let mut altered = owned.clone();
        altered.capture.replace_assertion_term_for_test(p);
        assert!(matches!(
            altered.check_original_unsat_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_theorem_discharge_preserves_opposing_repeated_defined_positions() {
        let mut session = proof_session();
        session.declare("p", &[], session.bool_sort()).unwrap();
        session.declare("q", &[], session.bool_sort()).unwrap();
        define_fun(
            &mut session,
            form("(define-fun compound () Bool (and p q))"),
        )
        .unwrap();
        define_fun(&mut session, form("(define-fun constant () Bool true)")).unwrap();
        let source = [
            elaborate(&mut session, form("compound")).unwrap(),
            elaborate(&mut session, form("compound")).unwrap(),
            elaborate(&mut session, form("(not compound)")).unwrap(),
            elaborate(&mut session, form("(not constant)")).unwrap(),
        ];
        let inputs = source
            .iter()
            .map(QueryAssumption::Textual)
            .collect::<Vec<_>>();
        let snapshot = session
            .prepare_query_inputs(&inputs, CheckLimits::default())
            .unwrap();
        let checked = Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        );
        let owned = run(&checked);
        drop(checked);
        drop(session);
        let theorem = owned.check_original_unsat().unwrap();
        assert_eq!(theorem.snapshot().assumptions().len(), 4);
        assert_eq!(theorem.used_assumptions(), &[0, 2]);
        assert!(theorem.used_assertions().is_empty());

        let mut altered = owned.clone();
        let Terminal::Conditional { blocked, .. } = &mut altered.terminal else {
            unreachable!();
        };
        blocked.ordinal = 3;
        assert!(altered.check_original_unsat().is_err());
        assert!(matches!(
            altered.check_original_unsat_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(_))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn deep_original_root_discharge_and_budget_faults_leave_fresh_proof_valid() {
        std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let mut session = proof_session();
                atom(&mut session, "p");
                let depth = 5_000;
                let body = format!(
                    "(let ((x p)) {}x{})",
                    "(let ((x x)) ".repeat(depth - 1),
                    ")".repeat(depth - 1)
                );
                let definition = format!("(define-fun f () Bool {body})");
                let prepared =
                    crate::definition::prepare_definition(&mut session, form(&definition)).unwrap();
                session.register_definition(prepared).unwrap();
                let positive = elaborate(&mut session, form("f")).unwrap();
                let assertion = session.assert_elaborated(positive, None).unwrap();
                let negative = elaborate(&mut session, form("(not f)")).unwrap();
                let inputs = [QueryAssumption::Textual(&negative)];
                let snapshot = session
                    .prepare_query_inputs(&inputs, CheckLimits::default())
                    .unwrap();
                assert_eq!(session.check_status(), None);
                let checked = Arc::new(
                    check(
                        Encoding::from_snapshot(snapshot.clone()).unwrap(),
                        &snapshot,
                    )
                    .unwrap(),
                );
                let control = CheckControl::new(&CheckLimits::default());
                let mut exhausted = Search::new_controlled(
                    &checked,
                    &[],
                    SearchLimits {
                        steps: 0,
                        conflicts: 1,
                    },
                    &control,
                )
                .unwrap();
                assert!(matches!(
                    exhausted.run_owned_candidate(),
                    Err(ProducerFailure::Stopped(StopReason::ResourceExhausted(
                        ResourceKind::Steps
                    )))
                ));
                assert_eq!(session.check_status(), None);
                drop(exhausted);
                drop(checked);

                let fresh_negative = elaborate(&mut session, form("(not f)")).unwrap();
                let fresh_inputs = [QueryAssumption::Textual(&fresh_negative)];
                let prepared = session
                    .prepare_controlled_query_inputs(&fresh_inputs, CheckLimits::default())
                    .unwrap();
                assert_eq!(session.check_prepared(prepared), Ok(CheckStatus::Unsat));
                let terminal = session.current_terminal().unwrap().clone();
                std::thread::Builder::new()
                    .stack_size(64 * 1024)
                    .spawn(move || {
                        let theorem = terminal.check_original_unsat().unwrap();
                        assert_eq!(theorem.used_assertions(), &[assertion]);
                        assert_eq!(theorem.used_assumptions(), &[0]);
                        let original = theorem.snapshot().assertion_source(assertion).unwrap();
                        assert!(original.authentic_for_snapshot(
                            theorem.snapshot().owner(),
                            theorem.snapshot().generation()
                        ));
                        assert_eq!(
                            original.expansions[0].definition.template.bindings.len(),
                            depth
                        );

                        let mut missing_root = terminal.clone();
                        let root = SatClauseId::Source(ClauseId::AssertionRoot(assertion));
                        let proofs = missing_root.proofs.as_mut().unwrap();
                        let before = proofs.len();
                        proofs.retain(|proof| proof.id() != root);
                        assert!(proofs.len() < before);
                        assert_eq!(
                            missing_root.check_original_unsat().err(),
                            Some(ConflictError::InvalidProof)
                        );

                        let mut shortened = terminal.clone();
                        shortened.proofs.as_mut().unwrap().pop();
                        assert_eq!(
                            shortened.check_original_unsat().err(),
                            Some(ConflictError::InvalidProof)
                        );

                        let mut missing_discharge = terminal.clone();
                        let Terminal::Conditional { blocked, .. } = &mut missing_discharge.terminal
                        else {
                            panic!("assumption conflict requires discharge");
                        };
                        blocked.ordinal = usize::MAX;
                        assert!(missing_discharge.check_original_unsat().is_err());
                        assert_eq!(
                            terminal.check_original_unsat().unwrap().used_assumptions(),
                            &[0]
                        );
                    })
                    .unwrap()
                    .join()
                    .unwrap();
                assert_eq!(session.check_status(), Some(CheckStatus::Unsat));
                assert!(session
                    .current_terminal()
                    .unwrap()
                    .check_original_unsat()
                    .is_ok());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_theorem_uses_chained_assertion_and_temporary_cube() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let q = atom(&mut session, "q");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let implication = session.construct(Operator::Or, &[not_p, q]).unwrap();
        let assertion = session.assert(implication, None).unwrap();
        let checked = checked(&mut session, &[p, p, not_q]);
        let owned = run(&checked);
        drop(checked);
        drop(session);
        let theorem = owned.check_original_unsat().unwrap();
        assert_eq!(theorem.used_assertions(), &[assertion]);
        assert_eq!(theorem.used_assumptions(), &[0, 2]);
        assert_eq!(theorem.snapshot().assumptions().len(), 3);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_theorem_checks_registered_euf_reason_after_teardown() {
        let mut session = proof_session();
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let predicate = session.declare("p", &[sort], session.bool_sort()).unwrap();
        let pa = session.apply(predicate, &[a]).unwrap();
        let pb = session.apply(predicate, &[b]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
        let ids = [ab, pa, not_pb].map(|term| session.assert(term, None).unwrap());
        let checked = checked(&mut session, &[]);
        let mut search = Search::new(
            &checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
        )
        .unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run_theory().unwrap() else {
            panic!("registered congruence contradiction must block a selector");
        };
        let owned = certificate.owned().unwrap().clone();
        assert!(owned
            .proofs
            .as_ref()
            .unwrap()
            .iter()
            .any(|proof| !proof.theory_ancestors().is_empty()));
        drop(certificate);
        drop(search);
        drop(checked);
        drop(session);
        let theorem = owned.check_original_unsat().unwrap();
        assert_eq!(theorem.used_assertions(), &ids);
        assert!(theorem.used_assumptions().is_empty());
        let mut export = Vec::new();
        owned.write_alethe(&mut export).unwrap();
        let export = String::from_utf8(export).unwrap();
        assert!(export.contains(":rule eq_congruent_pred"));
        assert!(export.contains(":rule not_not"));
        assert!(export
            .lines()
            .last()
            .unwrap()
            .contains("(cl) :rule resolution"));

        let mut altered = owned.clone();
        let proofs = altered.proofs.as_mut().unwrap();
        let theory_index = proofs
            .iter()
            .position(|proof| matches!(proof.id(), SatClauseId::DelayedTheory(_)))
            .unwrap();
        proofs.remove(theory_index);
        assert!(altered.check_original_unsat().is_err());
        assert!(matches!(
            altered.check_original_unsat_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(_))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn original_boolean_export_survives_producer_teardown() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        session.assert(p, None).unwrap();
        session.assert(not_p, None).unwrap();
        let checked = checked(&mut session, &[]);
        let owned = run(&checked);
        assert!(matches!(
            owned.terminal,
            Terminal::Conditional {
                derivation: FinalDerivation::ReasonChain(_),
                ..
            }
        ));
        drop(checked);
        drop(session);
        let mut export = Vec::new();
        owned.write_alethe(&mut export).unwrap();
        let export = String::from_utf8(export).unwrap();
        let lines = export.lines().collect::<Vec<_>>();
        assert_eq!(lines[0], "(assume a0 p)");
        assert_eq!(lines[1], "(assume a1 (not p))");
        assert!(lines.iter().any(|line| line.contains(":rule not_not")));
        assert!(lines.last().unwrap().contains("(cl) :rule resolution"));
    }

    #[test]
    fn raw_test_root_rejects_in_every_build_and_runtime_mode() {
        for mode in modes() {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let p = atom(&mut session, "p");
            session.assert(p, None).unwrap();
            let checked = checked(&mut session, &[]);
            let literal = checked.encoding().term_literal(p).unwrap();
            let mut kernel = SatKernel::new(&checked);
            kernel.insert_test_clause(SatClauseId::Learned(100), vec![literal]);
            kernel.insert_test_clause(SatClauseId::Learned(101), vec![opposite(literal)]);
            let Propagation::Conflict(id) = kernel.propagate() else {
                panic!("injected opposing units must conflict");
            };
            match crate::conflict::analyze(
                &kernel,
                id,
                &[],
                #[cfg(feature = "proofs")]
                None,
            ) {
                Ok(analyzed) => assert!(matches!(
                    OwnedTerminal::root(
                        &checked,
                        &kernel,
                        &analyzed,
                        #[cfg(feature = "proofs")]
                        None,
                    ),
                    Err(ConflictError::InvalidProof)
                )),
                Err(error) => assert_eq!(error, ConflictError::InvalidProof),
            }
        }
    }

    #[test]
    fn controlled_terminal_check_stops_inside_traversal_and_preserves_evidence() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let owned = run(&checked(&mut session, &[]));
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
                    if calls.get() >= 20 {
                        Duration::from_nanos(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert_eq!(
            owned.check_controlled(&control),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert_eq!(
            owned.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Ok(())
        );
        let mut invalid = owned.clone();
        invalid.capture = Session::new()
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        assert_eq!(
            invalid.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidCertificate))
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_owned_trace_stops_inside_steps_and_rejects_mutation() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let owned = run_controlled(&checked(&mut session, &[]));
        let Terminal::Conditional {
            derivation: FinalDerivation::ReasonChain(chain),
            ..
        } = &owned.terminal
        else {
            panic!("guarded contradiction needs a checked reason chain");
        };
        let trace = chain.proof.as_ref().unwrap();
        assert!(!trace.steps.is_empty());
        let proofs = owned
            .check_proofs(
                &owned.origins.keys().copied().collect(),
                &mut HashSet::new(),
                None,
            )
            .unwrap();
        let reasons = chain
            .reasons
            .iter()
            .zip(&chain.pivots)
            .map(|(reason, &pivot)| (reason.clause.id(), pivot))
            .collect::<Vec<_>>();
        let trace_calls = Rc::new(Cell::new(0));
        owned
            .check_trace(
                trace,
                &proofs,
                chain.start.id(),
                &reasons,
                &chain.final_clause,
                Some(&proof_clock(usize::MAX, Rc::clone(&trace_calls))),
            )
            .unwrap();
        assert!(trace_calls.get() > 4);
        let full_calls = Rc::new(Cell::new(0));
        owned
            .check_controlled(&proof_clock(usize::MAX, Rc::clone(&full_calls)))
            .unwrap();
        assert!(full_calls.get() > trace_calls.get());
        let stop_at = full_calls.get() - trace_calls.get() / 2;
        let stopped_calls = Rc::new(Cell::new(0));
        assert_eq!(
            owned.check_controlled(&proof_clock(stop_at, Rc::clone(&stopped_calls))),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        );
        assert_eq!(stopped_calls.get(), stop_at);
        owned
            .check_controlled(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
        let mut forged = owned.clone();
        let Terminal::Conditional {
            derivation: FinalDerivation::ReasonChain(chain),
            ..
        } = &mut forged.terminal
        else {
            unreachable!();
        };
        chain.proof.as_mut().unwrap().steps[0].left = ProofRef::Step(usize::MAX);
        assert_eq!(
            forged.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
        let mut forged = owned.clone();
        forged.proofs.as_mut().unwrap().pop();
        assert_eq!(
            forged.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
        let mut forged = owned.clone();
        let Terminal::Conditional { blocked, .. } = &mut forged.terminal else {
            unreachable!();
        };
        blocked.position.literal = opposite(blocked.position.literal);
        assert!(matches!(
            forged.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(_))
        ));
        let mut forged = owned.clone();
        forged.origins.clear();
        assert_eq!(
            forged.check_controlled(&CheckControl::new(&CheckLimits::default())),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn indexed_owned_proofs_reject_duplicate_missing_and_foreign_identity() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let owned = run_controlled(&checked(&mut session, &[]));
        let control = CheckControl::new(&CheckLimits::default());
        let mut reordered = owned.clone();
        reordered.proofs.as_mut().unwrap().reverse();
        assert_eq!(reordered.check_controlled(&control), Ok(()));

        let mut duplicate = owned.clone();
        let proofs = duplicate.proofs.as_mut().unwrap();
        proofs.push(proofs[0].clone());
        assert_eq!(duplicate.check(), Err(ConflictError::InvalidProof));
        assert_eq!(
            duplicate.check_controlled(&control),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
        let mut missing = owned.clone();
        missing.proofs.as_mut().unwrap().pop();
        assert_eq!(missing.check(), Err(ConflictError::InvalidProof));

        let mut alien_session = proof_session();
        let q = atom(&mut alien_session, "q");
        alien_session.assert(q, None).unwrap();
        let alien = checked(&mut alien_session, &[]);
        let alien_kernel = SatKernel::new(&alien);
        let id = SatClauseId::Source(alien.encoding().clauses()[0].id);
        let proof = ProofStore::new(&alien)
            .unwrap()
            .retain_checked(&alien_kernel.retain_clause(id).unwrap(), &alien)
            .unwrap();
        let mut unexpected = owned.clone();
        unexpected.proofs.as_mut().unwrap().push(proof);
        assert_eq!(unexpected.check(), Err(ConflictError::InvalidProof));

        let mut foreign = owned.clone();
        let kernel = SatKernel::new(&owned.checked);
        let (id, clause) = foreign
            .origins
            .iter_mut()
            .find(|(id, _)| matches!(id, SatClauseId::Source(_)))
            .unwrap();
        *clause = kernel.retain_clause(*id).unwrap();
        assert_eq!(foreign.check(), Err(ConflictError::InvalidProof));

        let Terminal::Conditional {
            derivation: FinalDerivation::ReasonChain(chain),
            ..
        } = &owned.terminal
        else {
            unreachable!();
        };
        let mut proofs = owned
            .check_proofs(
                &owned.origins.keys().copied().collect(),
                &mut HashSet::new(),
                None,
            )
            .unwrap();
        proofs.remove(&chain.start.id());
        assert_eq!(
            owned.check_trace(
                chain.proof.as_ref().unwrap(),
                &proofs,
                chain.start.id(),
                &chain
                    .reasons
                    .iter()
                    .zip(&chain.pivots)
                    .map(|(reason, &pivot)| (reason.clause.id(), pivot))
                    .collect::<Vec<_>>(),
                &chain.final_clause,
                Some(&control),
            ),
            Err(ProducerFailure::Invalid(ConflictError::InvalidProof))
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn indexed_owned_proof_admission_stops_and_retries() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let mut term = p;
        for _ in 0..256 {
            term = session.construct(Operator::Not, &[term]).unwrap();
        }
        session.assert(term, None).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        session.assert(not_p, None).unwrap();
        let owned = run_controlled(&checked(&mut session, &[]));
        let expected = owned.origins.keys().copied().collect();
        let calls = Rc::new(Cell::new(0));
        owned
            .check_proofs(
                &expected,
                &mut HashSet::new(),
                Some(&proof_clock(usize::MAX, Rc::clone(&calls))),
            )
            .unwrap();
        let size = owned
            .proofs
            .as_ref()
            .unwrap()
            .iter()
            .fold(0, |size, proof| size + 1 + proof.clause().len());
        assert!(
            calls.get() < 32 * size,
            "{} polls for size {size}",
            calls.get()
        );
        let stop_at = calls.get() / 2;
        let calls = Rc::new(Cell::new(0));
        assert!(matches!(
            owned.check_proofs(
                &expected,
                &mut HashSet::new(),
                Some(&proof_clock(stop_at, Rc::clone(&calls))),
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), stop_at);
        owned
            .check_proofs(&expected, &mut HashSet::new(), None)
            .unwrap();
        assert_eq!(owned.check(), Ok(()));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn interrupted_controlled_terminal_discards_worker_and_fresh_worker_succeeds() {
        let mut session = proof_session();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let checked = checked(&mut session, &[]);
        let baseline_calls = Rc::new(Cell::new(0));
        let baseline_control = proof_clock(usize::MAX, Rc::clone(&baseline_calls));
        let mut baseline = Search::new_controlled(
            &checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
            &baseline_control,
        )
        .unwrap();
        let construction_calls = baseline_calls.get();
        let SearchOutcome::ConditionalConflict(certificate) =
            baseline.run_owned_candidate().unwrap()
        else {
            panic!("guarded contradiction must produce a terminal");
        };
        let owned = certificate.owned().unwrap();
        let check_calls = Rc::new(Cell::new(0));
        owned
            .check_controlled(&proof_clock(usize::MAX, Rc::clone(&check_calls)))
            .unwrap();
        let stop_at = baseline_calls.get() - check_calls.get() / 2;
        assert!(stop_at > construction_calls);
        let stopped_calls = Rc::new(Cell::new(0));
        let stopped_control = proof_clock(stop_at, Rc::clone(&stopped_calls));
        let mut stopped = Search::new_controlled(
            &checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
            &stopped_control,
        )
        .unwrap();
        assert!(matches!(
            stopped.run_owned_candidate(),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert_eq!(stopped_calls.get(), stop_at);
        assert!(stopped.into_search().is_none());
        let fresh = run_controlled(&checked);
        fresh
            .check_controlled(&CheckControl::new(&CheckLimits::default()))
            .unwrap();
    }

    #[test]
    fn root_propagation_blocks_first_guard_and_owned_evidence_survives_teardown() {
        for mode in modes() {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let p = atom(&mut session, "p");
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
            session.assert(contradiction, None).unwrap();
            let checked = checked(&mut session, &[]);
            let owned = run(&checked);
            let Terminal::Conditional {
                blocked,
                derivation: FinalDerivation::ReasonChain(chain),
            } = &owned.terminal
            else {
                panic!("root propagation must yield a conditional reason chain");
            };
            assert_eq!(blocked.ordinal, 0);
            assert_eq!(blocked.opposite.level, 0);
            assert_eq!(chain.final_clause, vec![opposite(blocked.position.literal)]);
            #[cfg(feature = "proofs")]
            assert_eq!(owned.proofs.is_some(), mode == ProofMode::Enabled);
            drop(checked);
            drop(session);
            assert_eq!(owned.check(), Ok(()));

            let mut altered = owned.clone();
            altered.capture = Session::new()
                .prepare_query(&[], CheckLimits::default())
                .unwrap();
            assert!(altered.check().is_err());

            let mut altered = owned.clone();
            let Terminal::Conditional {
                derivation: FinalDerivation::ReasonChain(chain),
                ..
            } = &mut altered.terminal
            else {
                unreachable!();
            };
            chain.final_clause.clear();
            assert!(altered.check().is_err());

            let mut altered = owned.clone();
            let id = *altered.origins.keys().next().unwrap();
            altered.origins.remove(&id);
            assert!(altered.check().is_err());

            let mut altered = owned.clone();
            altered.support.remove(0);
            assert!(altered.check().is_err());

            let mut altered = owned.clone();
            altered.support[0].index = usize::MAX;
            assert!(altered.check().is_err());

            let (earlier, later) = owned
                .support
                .iter()
                .find_map(|witness| {
                    let event = owned.trail[witness.index];
                    witness
                        .clause
                        .operational()
                        .unwrap()
                        .iter()
                        .filter(|&&literal| literal != event.literal)
                        .filter_map(|literal| {
                            let &earlier = owned.variable_index.get(&literal.variable)?;
                            (owned.trail[earlier].level == event.level)
                                .then_some((earlier, witness.index))
                        })
                        .next()
                })
                .expect("root propagation has an earlier same-level reason antecedent");
            let mut altered = owned.clone();
            altered.trail.swap(earlier, later);
            altered.occurrence_index = altered
                .trail
                .iter()
                .enumerate()
                .map(|(index, event)| (event.occurrence, index))
                .collect();
            altered.variable_index = altered
                .trail
                .iter()
                .enumerate()
                .map(|(index, event)| (event.literal.variable, index))
                .collect();
            for witness in &mut altered.support {
                if witness.index == earlier {
                    witness.index = later;
                } else if witness.index == later {
                    witness.index = earlier;
                }
            }
            assert_eq!(altered.check(), Err(ConflictError::InvalidReason));

            let mut altered = owned.clone();
            let source_id = *altered
                .origins
                .keys()
                .find(|id| matches!(id, SatClauseId::Source(_)))
                .unwrap();
            let alien_kernel = SatKernel::new(&altered.checked);
            altered
                .origins
                .insert(source_id, alien_kernel.retain_clause(source_id).unwrap());
            assert!(altered.check().is_err());

            #[cfg(feature = "proofs")]
            if mode == ProofMode::Enabled {
                let mut altered = owned.clone();
                altered.proofs.as_mut().unwrap().pop();
                assert!(altered.check().is_err());

                let mut altered = owned.clone();
                let proofs = altered.proofs.as_mut().unwrap();
                assert!(proofs.len() >= 2);
                proofs[1] = proofs[0].clone();
                assert_eq!(altered.check(), Err(ConflictError::InvalidProof));
            }
        }
    }

    #[test]
    fn controlled_boolean_and_euf_terminals_survive_worker_disposal() {
        for mode in modes() {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let p = atom(&mut session, "p");
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
            session.assert(contradiction, None).unwrap();
            let checked_boolean = checked(&mut session, &[]);
            let owned = run_controlled(&checked_boolean);
            let Terminal::Conditional { blocked, .. } = &owned.terminal else {
                panic!("guarded contradiction must block the first selector");
            };
            assert_eq!(blocked.ordinal, 0);
            assert_eq!(blocked.opposite.level, 0);
            #[cfg(feature = "proofs")]
            assert_eq!(owned.proofs.is_some(), mode == ProofMode::Enabled);
            drop(checked_boolean);
            drop(session);
            owned
                .check_controlled(&CheckControl::new(&CheckLimits::default()))
                .unwrap();

            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let sort = session.declare_sort("U").unwrap();
            let a_decl = session.declare("a", &[], sort).unwrap();
            let b_decl = session.declare("b", &[], sort).unwrap();
            let a = session.apply(a_decl, &[]).unwrap();
            let b = session.apply(b_decl, &[]).unwrap();
            let predicate = session.declare("p", &[sort], session.bool_sort()).unwrap();
            let pa = session.apply(predicate, &[a]).unwrap();
            let pb = session.apply(predicate, &[b]).unwrap();
            let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
            let not_pb = session.construct(Operator::Not, &[pb]).unwrap();
            for root in [ab, pa, not_pb] {
                session.assert(root, None).unwrap();
            }
            let checked_euf = checked(&mut session, &[]);
            let owned = run_controlled(&checked_euf);
            #[cfg(feature = "proofs")]
            {
                assert_eq!(owned.proofs.is_some(), mode == ProofMode::Enabled);
                if mode == ProofMode::Enabled {
                    assert!(owned.proofs.as_ref().unwrap().iter().any(|proof| {
                        !proof
                            .theory_ancestors_controlled(
                                &CheckControl::new(&CheckLimits::default()),
                            )
                            .unwrap()
                            .is_empty()
                    }));
                }
            }
            drop(checked_euf);
            drop(session);
            owned
                .check_controlled(&CheckControl::new(&CheckLimits::default()))
                .unwrap();
        }
    }

    #[test]
    fn repeated_and_opposite_assumptions_keep_distinct_positions_without_clause_support() {
        for mode in modes() {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let p = atom(&mut session, "p");
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            let checked = checked(&mut session, &[p, p, not_p]);
            let owned = run(&checked);
            let Terminal::Conditional {
                blocked,
                derivation: FinalDerivation::OpposingPair { earlier_ordinal },
            } = &owned.terminal
            else {
                panic!("opposite temporary assumptions must form a direct pair");
            };
            assert_eq!(blocked.ordinal, 2);
            assert_eq!(blocked.applied.len(), 2);
            assert_eq!(blocked.applied[0].occurrence, blocked.applied[1].occurrence);
            assert!(!blocked.applied[1].was_decision);
            assert_eq!(*earlier_ordinal, 0);
            assert!(owned.support.is_empty());
            #[cfg(feature = "proofs")]
            assert!(owned.proofs.as_ref().is_none_or(Vec::is_empty));
            drop(checked);
            drop(session);
            assert_eq!(owned.check(), Ok(()));

            let mut altered = owned.clone();
            let Terminal::Conditional { blocked, .. } = &mut altered.terminal else {
                unreachable!();
            };
            blocked.applied[1].decision_level = 1;
            assert!(altered.check().is_err());
        }
    }

    #[test]
    fn conditional_reason_chain_replays_after_search_disposal() {
        for mode in modes() {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let p = atom(&mut session, "p");
            let q = atom(&mut session, "q");
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            let not_q = session.construct(Operator::Not, &[q]).unwrap();
            let implication = session.construct(Operator::Or, &[not_p, q]).unwrap();
            session.assert(implication, None).unwrap();
            let checked = checked(&mut session, &[p, not_q]);
            let owned = run(&checked);
            let Terminal::Conditional {
                blocked,
                derivation: FinalDerivation::ReasonChain(chain),
            } = &owned.terminal
            else {
                panic!("implication conflict must retain a reason chain");
            };
            assert_eq!(blocked.ordinal, 2);
            assert!(chain
                .final_clause
                .contains(&opposite(checked.encoding().assertions()[0].selector)));
            assert!(!chain.reasons.is_empty());
            drop(checked);
            drop(session);
            assert_eq!(owned.check(), Ok(()));

            let mut altered = owned.clone();
            let Terminal::Conditional {
                derivation: FinalDerivation::ReasonChain(chain),
                ..
            } = &mut altered.terminal
            else {
                unreachable!();
            };
            chain
                .final_clause
                .retain(|literal| !matches!(literal.variable, Variable::Selector(_)));
            assert!(altered.check().is_err());

            #[cfg(feature = "proofs")]
            if mode == ProofMode::Enabled {
                let mut altered = owned.clone();
                let Terminal::Conditional {
                    derivation: FinalDerivation::ReasonChain(chain),
                    ..
                } = &mut altered.terminal
                else {
                    unreachable!();
                };
                chain.proof.as_mut().unwrap().steps[0].result.clear();
                assert!(altered.check().is_err());
            }
        }
    }

    #[test]
    fn terminal_construction_rejects_a_foreign_live_premise_origin() {
        let mut session = Session::new();
        let p = atom(&mut session, "p");
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let contradiction = session.construct(Operator::And, &[p, not_p]).unwrap();
        session.assert(contradiction, None).unwrap();
        let checked = checked(&mut session, &[]);
        let mut search = Search::new(
            &checked,
            &[],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
        )
        .unwrap();
        let SearchOutcome::ConditionalConflict(certificate) = search.run().unwrap() else {
            panic!("checked contradiction must block its guard");
        };
        let mut forged = (*certificate).clone();
        let FinalDerivation::ReasonChain(chain) = &mut forged.derivation else {
            unreachable!();
        };
        let alien_kernel = SatKernel::new(&checked);
        let source = std::iter::once(&mut chain.start)
            .chain(chain.reasons.iter_mut().map(|reason| &mut reason.clause))
            .find(|clause| matches!(clause.id(), SatClauseId::Source(_)))
            .unwrap();
        *source = alien_kernel.retain_clause(source.id()).unwrap();
        assert!(OwnedTerminal::conditional(
            &checked,
            search.kernel(),
            &forged,
            #[cfg(feature = "proofs")]
            search.proof_store(),
        )
        .is_err());
    }
}
