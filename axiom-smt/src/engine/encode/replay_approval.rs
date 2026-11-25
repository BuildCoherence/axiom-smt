use super::*;
use crate::engine::retained::{ReplayIncompatibility, RetainedPreparationError, ReuseRejection};
use crate::engine::sat::retained::CheckedSelectorView;
use crate::engine::sat::transport::RetainedTransportError;
use std::sync::Arc;

type ReplayResult<T> =
    Result<T, RetainedTransportError<crate::certify::TransientCertificateFailure>>;

// Rebuilt from the immutable native census for each expansion pass.
#[cfg(any(test, feature = "certify"))]
#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
struct NormalizationIndex {
    bodies: FxHashMap<(ArtifactId, Vec<Lit>), usize>,
    reasons: crate::engine::hash::FxHashSet<(Lit, ArtifactId)>,
}

#[cfg(any(test, feature = "certify"))]
impl NormalizationIndex {
    fn new<'a>(
        rows: impl Iterator<Item = (usize, CheckedOccurrenceSource, ArtifactId, &'a [Lit])>,
    ) -> Self {
        let mut index = Self {
            bodies: FxHashMap::default(),
            reasons: crate::engine::hash::FxHashSet::default(),
        };
        for (position, source, artifact, raw) in rows {
            index
                .bodies
                .entry((artifact, canonical_clause(raw)))
                .or_insert(position);
            if let CheckedOccurrenceSource::Reason { literal, .. } = source {
                index.reasons.insert((literal, artifact));
            }
        }
        index
    }

    fn output(&self, artifact: ArtifactId, raw: &[Lit], local_bridge: bool) -> Option<usize> {
        let body = canonical_clause(raw);
        let exact = self.bodies.get(&(artifact, body.clone())).copied();
        let local = local_bridge
            .then(|| self.bodies.get(&(ArtifactId::LOCAL, body)).copied())
            .flatten();
        match (exact, local) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }
}

/// Whether a canonical clause holds a literal and its complement. The order of literals puts the
/// two literals of a variable next to each other, and a canonical clause holds no literal twice.
#[cfg(any(test, feature = "certify"))]
fn holds_complements(canonical: &[Lit]) -> bool {
    canonical
        .windows(2)
        .any(|pair| pair[0].var() == pair[1].var())
}

// Native stores elide empty local contexts; replay retains their owning metadata.
#[cfg(any(test, feature = "certify"))]
fn normalization_output_matches(
    output: ArtifactId,
    old_local_context: Option<ArtifactId>,
    combined: &ArtifactMeta,
    registry: &ArtifactRegistry,
) -> ReplayResult<bool> {
    let authority = if output.is_local() {
        let Some(context) = old_local_context.filter(|id| !id.is_local()) else {
            return Ok(false);
        };
        if !registry
            .inspected_local_context(context)
            .map_err(artifact_error)?
        {
            return Ok(false);
        }
        context
    } else {
        output
    };
    Ok(registry.metadata(authority).map_err(artifact_error)? == *combined)
}

#[cfg(test)]
mod normalization_metadata_tests {
    include!("normalization_metadata_tests.rs");
}

pub(crate) struct ReplayReceipt {
    stream: Arc<()>,
    slot: usize,
}

#[cfg(test)]
impl ReplayReceipt {
    pub(super) fn damage_slot_for_test(&mut self) {
        self.slot = usize::MAX;
    }

    pub(super) fn duplicate_for_test(&self) -> Self {
        Self {
            stream: self.stream.clone(),
            slot: self.slot,
        }
    }
}

#[allow(
    dead_code,
    reason = "Record and ordinal are retained discharge diagnostics."
)]
struct AcceptedReplayClause {
    record: usize,
    handle: AcceptedClauseId,
    body: Vec<Lit>,
}

struct ReceiptUse {
    clause: AcceptedReplayClause,
    approvals: usize,
    finished: bool,
    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    normalized: bool,
    #[allow(dead_code, reason = "The checked retained append is fenced.")]
    direction_delta: Option<ArtifactId>,
}

#[derive(Default)]
pub(super) struct ReplayApproval {
    entries: Vec<ReceiptUse>,
    bindings: FxHashMap<TermRef, Lit>,
    encoding: FxHashMap<TermRef, Vec<EncodingSupport>>,
    clauses: FxHashMap<AcceptedClauseId, ClauseCoverage>,
    native_pending: Option<AcceptedClauseId>,
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
enum EncodingEffect {
    Atom(Lit),
    Alias(Lit),
    Formula(Lit, DefinitionDirection),
    Proxy { literal: Lit, source: Lit },
    TermIte,
}

#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
struct EncodingSupport {
    effect: EncodingEffect,
    clauses: Vec<AcceptedClauseId>,
}

#[derive(Default)]
struct ClauseCoverage {
    replay: Option<usize>,
    admitted: bool,
}

impl ReplayApproval {
    pub(super) fn record_encoding(&mut self, rule: &CertificateRule, handle: AcceptedStepId) {
        let literal = |value: &SatLiteral| Var(value.variable).lit(!value.positive);
        let (term, effect, clauses) = match rule {
            CertificateRule::SatAtom { variable, term } => {
                (*term, EncodingEffect::Atom(Var(*variable).pos()), 0)
            }
            CertificateRule::SatLiteralAlias {
                term,
                literal: bound,
            } => (*term, EncodingEffect::Alias(literal(bound)), 0),
            CertificateRule::SatDefaultEncoding {
                term,
                literal: bound,
                direction,
                clauses,
                ..
            } => (
                *term,
                EncodingEffect::Formula(literal(bound), *direction),
                clauses.len(),
            ),
            CertificateRule::SatDefinition {
                variable,
                term,
                direction,
                clauses,
                ..
            } => (
                *term,
                EncodingEffect::Formula(Var(*variable).pos(), *direction),
                clauses.len(),
            ),
            CertificateRule::SatProxy {
                variable,
                term,
                source,
                clauses,
                ..
            } => (
                *term,
                EncodingEffect::Proxy {
                    literal: Var(*variable).pos(),
                    source: literal(source),
                },
                clauses.len(),
            ),
            CertificateRule::SatTermIte { term, clauses, .. } => {
                (*term, EncodingEffect::TermIte, clauses.len())
            }
            _ => return,
        };
        self.encoding
            .entry(term)
            .or_default()
            .push(EncodingSupport {
                effect,
                clauses: (0..clauses)
                    .map(|ordinal| {
                        AcceptedClauseId::new(
                            handle,
                            ordinal.try_into().expect("clause index fits u32"),
                        )
                    })
                    .collect(),
            });
    }

    pub(super) fn pending_native_clause(&mut self, handle: AcceptedClauseId) {
        self.native_pending = Some(handle);
    }

    pub(super) fn finish_native_clause(&mut self, admitted: bool) {
        if let Some(handle) = self.native_pending.take() {
            if admitted {
                self.clauses.entry(handle).or_default().admitted = true;
            }
        }
    }
    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    fn covered(&self, support: &EncodingSupport) -> bool {
        support.clauses.iter().all(|handle| {
            self.clauses.get(handle).is_some_and(|coverage| {
                coverage.admitted
                    || coverage.replay.is_some_and(|slot| {
                        let entry = &self.entries[slot];
                        entry.finished && (entry.approvals != 0 || entry.normalized)
                    })
            })
        })
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    fn formula_directions(&self, effects: &[EncodingSupport], literal: Lit, atom: bool) -> u8 {
        let mut directions = 0;
        for support in effects {
            if !self.covered(support) {
                continue;
            }
            directions |= match support.effect {
                // retire_unobserved_atoms preserves current-stream accepted variables, so atoms and aliases need no clauses.
                EncodingEffect::Atom(bound) if atom && bound == literal => BOTH,
                EncodingEffect::Alias(bound) if bound == literal => BOTH,
                EncodingEffect::Formula(bound, direction) if bound == literal => match direction {
                    DefinitionDirection::Forward => POS,
                    DefinitionDirection::Reverse => NEG,
                    DefinitionDirection::Both => BOTH,
                },
                _ => 0,
            };
        }
        directions
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn formula_supported(
        &self,
        term: TermRef,
        literal: Lit,
        required: u8,
        atom: bool,
    ) -> bool {
        let Some(effects) = self.encoding.get(&term) else {
            return false;
        };
        let mut directions = self.formula_directions(effects, literal, atom);
        for support in effects {
            if let EncodingEffect::Proxy {
                literal: bound,
                source,
            } = support.effect
            {
                if bound == literal && self.covered(support) {
                    directions |= self.formula_directions(effects, source, atom);
                }
            }
        }
        directions & required == required
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn proxy_supported(&self, term: TermRef, literal: Lit, source: Lit) -> bool {
        literal == source
            || self.encoding.get(&term).is_some_and(|effects| {
                effects.iter().any(|support| {
                    matches!(support.effect, EncodingEffect::Proxy { literal: bound, source: input }
                        if bound == literal && input == source)
                        && self.covered(support)
                })
            })
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn term_ite_supported(&self, term: TermRef) -> bool {
        self.encoding.get(&term).is_some_and(|effects| {
            effects.iter().any(|support| {
                matches!(support.effect, EncodingEffect::TermIte) && self.covered(support)
            })
        })
    }
    #[cfg(any(test, feature = "certify", feature = "proofs"))]
    pub(super) fn has_replayed_clauses(&self) -> bool {
        !self.entries.is_empty()
    }
    #[cfg(test)]
    pub(super) fn omit_search_bindings_for_test(&mut self) {
        self.bindings.clear();
    }

    #[cfg(test)]
    pub(super) fn omit_formula_support_for_test(&mut self, term: TermRef) {
        self.encoding.remove(&term);
    }

    #[cfg(test)]
    pub(super) fn set_current_literal_for_test(&mut self, term: TermRef, literal: Lit) {
        self.bindings.insert(term, literal);
    }

    #[cfg(test)]
    pub(super) fn defer_formula_clause_for_test(&mut self, term: TermRef, artifact: ArtifactId) {
        let handle = self.encoding[&term]
            .iter()
            .find_map(|support| match support.effect {
                EncodingEffect::Formula(..) => support.clauses.first().copied(),
                _ => None,
            })
            .expect("fixture has a formula clause");
        let slot = self.clauses[&handle]
            .replay
            .expect("fixture has a replay receipt");
        let entry = &mut self.entries[slot];
        assert!(entry.finished);
        entry.approvals = 0;
        entry.normalized = false;
        entry.direction_delta = Some(artifact);
        self.clauses.get_mut(&handle).unwrap().admitted = false;
    }

    #[cfg(test)]
    pub(super) fn omit_proxy_support_for_test(&mut self, term: TermRef) {
        self.use_proxy_source_for_test(term);
        if let Some(effects) = self.encoding.get_mut(&term) {
            effects.retain(|support| !matches!(support.effect, EncodingEffect::Proxy { .. }));
        }
    }

    #[cfg(test)]
    pub(super) fn use_proxy_source_for_test(&mut self, term: TermRef) {
        let effects = &self.encoding[&term];
        let source = effects
            .iter()
            .find_map(|support| match support.effect {
                EncodingEffect::Proxy { source, .. } => Some(source),
                _ => None,
            })
            .expect("fixture has an accepted proxy");
        assert!(self.formula_supported(term, source, BOTH, false));
        self.bindings.insert(term, source);
    }

    #[cfg(test)]
    pub(super) fn withhold_native_admissions_for_test(&mut self) {
        for coverage in self.clauses.values_mut() {
            coverage.admitted = false;
        }
    }

    #[cfg(test)]
    pub(super) fn approval_count_for_test(&self) -> usize {
        self.entries.iter().map(|entry| entry.approvals).sum()
    }

    pub(super) fn settled(&self) -> bool {
        self.entries.iter().all(|entry| entry.finished)
    }
}

fn invalid() -> crate::certify::TransientCertificateFailure {
    crate::certify::TransientCertificateFailure::rejected(
        crate::certify::CertificateError::InvalidDefinition,
    )
}

checking_certificate_methods! {
    fn replay_guard(&self) -> ReplayResult<()> {
        if self.evidence_level != UnsatEvidenceLevel::Lemma {
            return Err(
                RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(
                    ReplayIncompatibility::UnsupportedPolicy,
                ))
                .into(),
            );
        }
        if self.failed.get() {
            return Err(RetainedTransportError::Certificate(
                self.symmetry_failure()
                    .unwrap_or(crate::certify::TransientCertificateFailure::MISSING_PAYLOAD),
            ));
        }
        if let Some(control) = self.control {
            control.poll().map_err(|reason| {
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    super::super::retained::RetainedAbort::Stopped(reason),
                ))
            })?;
        }
        if self.current_map.is_none() || self.replay_stream.is_none() || self.raw_pending.is_some()
        {
            return Err(RetainedTransportError::Certificate(invalid()));
        }
        Ok(())
    }

    fn replay_result<T>(&mut self, result: ReplayResult<T>) -> ReplayResult<T> {
        if let Err(error) = &result {
            self.failed.set(true);
            match error {
                RetainedTransportError::Certificate(error)
                    if error.is_rejected() && self.failure.is_none() =>
                {
                    self.failure = Some(CertificateOutcome::Rejected(
                        crate::certify::CertificateError::InvalidDefinition,
                    ));
                }
                RetainedTransportError::Preparation(RetainedPreparationError::Rejected(
                    ReuseRejection::CheckedReplay(reason),
                )) => self.structural_capture.reject(*reason),
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    super::super::retained::RetainedAbort::Stopped(reason),
                )) => self.stopped = Some(*reason),
                _ => {}
            }
        }
        result
    }

    fn replay_literal(
        &self,
        literal: crate::certify::Literal,
    ) -> Result<Lit, crate::certify::TransientCertificateFailure> {
        let positive = match literal.atom {
            crate::certify::AtomRef::SatVariable(variable) => Var(variable).pos(),
            crate::certify::AtomRef::Term(term) => *self
                .replay_approval
                .bindings
                .get(&term)
                .ok_or_else(invalid)?,
            crate::certify::AtomRef::Fresh(_) => return Err(invalid()),
        };
        Ok(if literal.positive {
            positive
        } else {
            !positive
        })
    }

    #[allow(dead_code, reason = "The checked retained append is fenced.")]
    pub(super) fn current_literal(&self, term: TermRef) -> Option<Lit> {
        let literal = *self.replay_approval.bindings.get(&term)?;
        let stream = self.replay_stream.as_ref()?;
        self.current_map.as_ref()?.accepted_variable(literal.var(), stream).ok()?;
        Some(literal)
    }

    #[allow(dead_code, reason = "The checked retained scope transition is fenced.")]
    pub(super) fn introduce_current_atom(&mut self, term: TermRef, variable: Var) -> bool {
        if !self.atom(term, variable.pos()) || self.schedule_current_variable(variable).is_err() {
            return false;
        }
        self.replay_approval.bindings.insert(term, variable.pos());
        true
    }

    #[allow(dead_code, reason = "The checked retained append is fenced.")]
    pub(super) fn take_direction_delta(&mut self) -> Vec<(Vec<Lit>, ArtifactId)> {
        let mut clauses = Vec::new();
        for entry in &mut self.replay_approval.entries {
            if let Some(artifact) = entry.direction_delta.take() {
                self.pending.push_back((entry.clause.handle, ClauseSource::BooleanDefinition,
                    PendingClause::Encoded(sat_clause(&entry.clause.body))));
                clauses.push((entry.clause.body.clone(), artifact));
            }
        }
        clauses
    }

    fn issue_replay_receipt(
        &mut self,
        record: usize,
        handle: AcceptedClauseId,
        body: Vec<Lit>,
    ) -> ReplayReceipt {
        let slot = self.replay_approval.entries.len();
        self.replay_approval.clauses.entry(handle).or_default().replay = Some(slot);
        self.replay_approval.entries.push(ReceiptUse {
            clause: AcceptedReplayClause {
                record,
                handle,
                body,
            },
            approvals: 0,
            finished: false,
            normalized: false,
            direction_delta: None,
        });
        ReplayReceipt {
            stream: self
                .replay_stream
                .as_ref()
                .expect("replay guard authenticated stream")
                .clone(),
            slot,
        }
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn drain_replay_clause(
        &mut self,
        record: usize,
        expected: AcceptedClauseId,
        source: ClauseSource,
    ) -> ReplayResult<ReplayReceipt> {
        let result = (|| {
            self.replay_guard()?;
            let (handle, actual_source, _) =
                self.pending
                    .front()
                    .ok_or(RetainedTransportError::Certificate(
                        crate::certify::TransientCertificateFailure::MISSING_PAYLOAD,
                    ))?;
            if *handle != expected || *actual_source != source || !source.checked() {
                return Err(RetainedTransportError::Certificate(invalid()));
            }
            let (handle, _, pending) = self
                .pending
                .pop_front()
                .expect("authenticated pending entry");
            let body = match pending {
                PendingClause::Original(body) => body,
                PendingClause::Encoded(body) => body
                    .iter()
                    .map(|lit| Var(lit.variable).lit(!lit.positive))
                    .collect(),
            };
            Ok(self.issue_replay_receipt(record, handle, body))
        })();
        self.replay_result(result)
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn submit_replay(
        &mut self,
        record: usize,
        step: crate::certify::CertificateStep,
        source: Option<ClauseSource>,
    ) -> ReplayResult<(AcceptedStepId, Vec<ReplayReceipt>)> {
        let result = (|| {
            self.replay_guard()?;
            if !self.pending.is_empty() {
                return Err(RetainedTransportError::Certificate(invalid()));
            }
            let emitting = matches!(
                step.rule,
                CertificateRule::SatRoot { .. }
                    | CertificateRule::SatRootLowering { .. }
                    | CertificateRule::SatDefinition { .. }
                    | CertificateRule::SatDefaultEncoding { .. }
                    | CertificateRule::SatImpliedEquality { .. }
                    | CertificateRule::SatProxy { .. }
                    | CertificateRule::SatTermIte { .. }
            );
            let logical = match &step.rule {
                CertificateRule::TrustedLearnedClause { clause, .. }
                | CertificateRule::TheoryLemma { clause, .. } => Some(clause),
                CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } => {
                    Some(&restriction.clause)
                }
                _ => None,
            };
            let orbit = matches!(step.rule, CertificateRule::QfUfOrbitRestrictionV1 { .. });
            if emitting && source.is_none_or(|source| !source.checked())
                || orbit && source != Some(ClauseSource::Symmetry)
                || !emitting && !orbit && source.is_some()
            {
                return Err(RetainedTransportError::Certificate(invalid()));
            }
            let body = logical
                .map(|clause| {
                    clause
                        .iter()
                        .copied()
                        .map(|literal| self.replay_literal(literal))
                        .collect::<Result<Vec<_>, _>>()
                })
                .transpose()
                .map_err(RetainedTransportError::Certificate)?;
            let binding = match &step.rule {
                CertificateRule::SatAtom { variable, term } => Some((*term, Var(*variable).pos())),
                CertificateRule::SatLiteralAlias { term, literal }
                | CertificateRule::SatDefaultEncoding { term, literal, .. } => {
                    Some((*term, Var(literal.variable).lit(!literal.positive)))
                }
                _ => None,
            };
            let handle = if emitting {
                self.submit_clauses(step, source.expect("checked source"))
            } else {
                self.submit(step)
            }
            .ok_or_else(|| {
                self.symmetry_failure().map(RetainedTransportError::Certificate)
                    .or_else(|| self.stopped.map(|reason| RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Stopped(reason)).into()))
                    .unwrap_or(RetainedTransportError::Certificate(
                        crate::certify::TransientCertificateFailure::MISSING_PAYLOAD))
            })?;
            if let Some((term, literal)) = binding {
                self.replay_approval.bindings.insert(term, literal);
            }
            let mut receipts = Vec::new();
            if orbit {
                receipts.push(self.issue_replay_receipt(
                    record,
                    AcceptedClauseId::new(handle, 0),
                    body.expect("orbit clause"),
                ));
            } else if let Some(body) = body {
                receipts.push(self.issue_replay_receipt(
                    record,
                    AcceptedClauseId::new(handle, 0),
                    body,
                ));
            }
            while let Some((expected, _, _)) = self.pending.front() {
                let expected = *expected;
                let source = source.expect("queued source");
                #[cfg(test)]
                let source = if super::retained_continuation::hit_fault(super::retained_continuation::Fault::ApprovalSource) {
                    ClauseSource::Symmetry
                } else { source };
                receipts.push(self.drain_replay_clause(record, expected, source)?);
            }
            Ok((handle, receipts))
        })();
        self.replay_result(result)
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn restore_search_terms(&mut self) -> ReplayResult<()> {
        self.replay_guard()?;
        let mut bindings: Vec<_> = self.replay_approval.bindings.iter()
            .map(|(&term, &literal)| (literal.var(), term, literal)).collect();
        bindings.sort_unstable_by_key(|(var, term, literal)| (*var, match term {
            TermRef::Original(term) => (0, term.identity_key(), None),
            TermRef::Fresh(term) => (1, (0, 0, 0, 0), Some(*term)),
        }, *literal));
        for (_, term, literal) in bindings {
            let slot = self.sat_term_slot(literal.var().0)
                .ok_or(RetainedTransportError::Certificate(invalid()))?;
            slot.get_or_insert((term, !literal.is_negated()));
        }
        Ok(())
    }

    fn replay_receipt_slot(
        &self,
        receipt: &ReplayReceipt,
    ) -> Result<usize, crate::certify::TransientCertificateFailure> {
        if !self
            .replay_stream
            .as_ref()
            .is_some_and(|stream| Arc::ptr_eq(stream, &receipt.stream))
            || receipt.slot >= self.replay_approval.entries.len()
        {
            return Err(invalid());
        }
        Ok(receipt.slot)
    }

    #[allow(dead_code, reason = "The checked retained continuation is fenced.")]
    pub(super) fn finish_replay_receipt(&mut self, receipt: &ReplayReceipt) -> ReplayResult<()> {
        let result = (|| {
            self.replay_guard()?;
            let slot = self
                .replay_receipt_slot(receipt)
                .map_err(RetainedTransportError::Certificate)?;
            let entry = &mut self.replay_approval.entries[slot];
            if entry.finished {
                return Err(RetainedTransportError::Certificate(invalid()));
            }
            entry.finished = true;
            Ok(())
        })();
        self.replay_result(result)
    }

    pub(super) fn check_replay_receipt(
        &mut self,
        receipt: &ReplayReceipt,
        view: &CheckedSelectorView,
        raw: &[SatLiteral],
        semantic: &[SatLiteral],
    ) -> Result<(), crate::certify::TransientCertificateFailure> {
        let result = (|| {
            let guard = self.replay_guard();
            self.replay_result(guard).map_err(|error| match error {
                RetainedTransportError::Certificate(error) => error,
                RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                    super::super::retained::RetainedAbort::Stopped(_),
                )) => crate::certify::TransientCertificateFailure::MISSING_PAYLOAD,
                _ => invalid(),
            })?;
            if !self
                .current_map
                .as_ref()
                .is_some_and(|map| map.matches_issuer(view))
            {
                return Err(invalid());
            }
            let slot = self.replay_receipt_slot(receipt)?;
            let entry = &self.replay_approval.entries[slot];
            if entry.finished {
                return Err(invalid());
            }
            let project = |body: &[SatLiteral]| {
                body.iter()
                    .filter_map(|literal| match self.project_literal(*literal) {
                        Ok(Some(_)) => Some(Ok(Var(literal.variable).lit(!literal.positive))),
                        Ok(None) => None,
                        Err(error) => Some(Err(error)),
                    })
                    .collect::<Result<Vec<_>, _>>()
            };
            let projected = project(raw)?;
            let semantic: Vec<_> = semantic
                .iter()
                .map(|lit| Var(lit.variable).lit(!lit.positive))
                .collect();
            if projected != semantic
                || canonical_clause(&projected)
                    != canonical_clause(&project(&sat_clause(&entry.clause.body))?)
            {
                return Err(invalid());
            }
            self.replay_approval.entries[slot].approvals += 1;
            Ok(())
        })();
        if let Err(error) = &result {
            self.failed.set(true);
            if error.is_rejected() && self.failure.is_none() {
                self.failure = Some(CertificateOutcome::Rejected(
                    crate::certify::CertificateError::InvalidDefinition,
                ));
            }
        }
        result
    }

    #[allow(dead_code, reason = "Read by the fenced replay driver's disposition report.")]
    pub(super) fn replay_discharges(&self) -> Vec<(usize, u32)> {
        self.replay_approval
            .entries
            .iter()
            .filter(|entry| entry.finished && entry.approvals == 0)
            .map(|entry| (entry.clause.record, entry.clause.handle.index))
            .collect()
    }

    #[cfg(test)]
    pub(super) fn recapture_handles_for_test(&self) -> Vec<(usize, AcceptedStepId)> {
        self.replay_approval.entries.iter().map(|entry| (entry.clause.record, entry.clause.handle.premise)).collect()
    }

    #[cfg(test)]
    pub(super) fn replay_receipt_approvals_for_test(&self) -> Vec<(usize, u32, usize)> {
        self.replay_approval
            .entries
            .iter()
            .map(|entry| {
                (
                    entry.clause.record,
                    entry.clause.handle.index,
                    entry.approvals,
                )
            })
            .collect()
    }
}

#[cfg(any(test, feature = "certify"))]
use super::structural_capture::{
    CapturedTransientLink, IntroductionRecipe, StructuralCapture, TransientLinkTarget,
};
#[cfg(any(test, feature = "certify"))]
use crate::engine::artifact::ArtifactRegistry;
#[cfg(any(test, feature = "certify"))]
use crate::engine::sat::retained::{
    CheckedOccurrenceSnapshot, CheckedOccurrenceSource, CheckedRawEmission,
};

#[cfg(any(test, feature = "certify"))]
fn artifact_error(
    error: super::super::artifact::ArtifactError,
) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    RetainedPreparationError::Aborted(super::super::retained::RetainedAbort::Artifact(error)).into()
}

#[cfg(any(test, feature = "certify"))]
fn capture_error(
    reason: ReplayIncompatibility,
) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
    RetainedPreparationError::Rejected(ReuseRejection::CheckedReplay(reason)).into()
}

#[cfg(any(test, feature = "certify"))]
#[cfg(test)]
thread_local! {
    pub(super) static DEFAULT_MAP_PASSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(any(test, feature = "certify"))]
fn default_literal_map(
    capture: &StructuralCapture,
) -> FxHashMap<super::structural_capture::CapturedTerm, Lit> {
    #[cfg(test)]
    DEFAULT_MAP_PASSES.with(|passes| passes.set(passes.get() + 1));
    let mut literals = FxHashMap::default();
    for recipe in capture.introductions() {
        match recipe {
            IntroductionRecipe::Atom { variable, term } => {
                literals.insert(*term, variable.pos());
            }
            IntroductionRecipe::Alias { term, literal }
            | IntroductionRecipe::DefaultEncoding { term, literal, .. } => {
                literals.insert(*term, *literal);
            }
            _ => {}
        }
    }
    literals
}

#[cfg(any(test, feature = "certify"))]
fn expanded_default(
    recipe: &IntroductionRecipe,
    capture: &StructuralCapture,
    literals: &FxHashMap<super::structural_capture::CapturedTerm, Lit>,
) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
    use super::structural_capture::CapturedTerm;
    let IntroductionRecipe::DefaultEncoding {
        term,
        literal,
        direction,
        auxiliaries,
        clauses: old,
        scope,
    } = recipe
    else {
        return Ok(None);
    };
    if *direction == DefinitionDirection::Both {
        return Ok(None);
    }
    let mut clauses: Vec<Box<[Lit]>> = Vec::new();
    for &(variable, term) in auxiliaries {
        let CapturedTerm::Derived(index) = term else {
            return Err(ReplayIncompatibility::InvalidRecipe);
        };
        let Some(IntroductionRecipe::Term {
            operator,
            arguments,
            ..
        }) = capture.introductions().get(index)
        else {
            return Err(ReplayIncompatibility::InvalidRecipe);
        };
        let args = arguments
            .iter()
            .map(|term| {
                literals
                    .get(term)
                    .copied()
                    .ok_or(ReplayIncompatibility::MissingRecipe)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let output = variable.pos();
        match (*operator, args.as_slice()) {
            (Operator::And, args) if args.len() >= 2 => {
                for &arg in args {
                    clauses.push(vec![!output, arg].into_boxed_slice());
                }
                let mut reverse = vec![output];
                reverse.extend(args.iter().map(|arg| !*arg));
                clauses.push(reverse.into_boxed_slice());
            }
            (Operator::Xor, &[a, b]) => {
                clauses.extend(
                    [
                        vec![!output, a, b],
                        vec![!output, !a, !b],
                        vec![output, !a, b],
                        vec![output, a, !b],
                    ]
                    .map(Vec::into_boxed_slice),
                );
            }
            (Operator::Ite, &[condition, then, otherwise]) => {
                clauses.extend(
                    [
                        vec![!output, !condition, then],
                        vec![!output, condition, otherwise],
                        vec![output, !condition, !then],
                        vec![output, condition, !otherwise],
                    ]
                    .map(Vec::into_boxed_slice),
                );
            }
            _ => return Err(ReplayIncompatibility::InvalidRecipe),
        }
    }
    if !old.iter().all(|body| {
        clauses
            .iter()
            .any(|current| canonical_clause(body) == canonical_clause(current))
    }) {
        return Err(ReplayIncompatibility::InvalidRecipe);
    }
    Ok(Some(IntroductionRecipe::DefaultEncoding {
        term: *term,
        literal: *literal,
        direction: DefinitionDirection::Both,
        auxiliaries: auxiliaries.clone(),
        clauses: clauses.into_boxed_slice(),
        scope: *scope,
    }))
}

#[cfg(test)]
pub(super) fn expanded_default_for_test(
    capture: &StructuralCapture,
    index: usize,
) -> Result<Option<IntroductionRecipe>, ReplayIncompatibility> {
    let literals = default_literal_map(capture);
    expanded_default(&capture.introductions()[index], capture, &literals)
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
impl<P: sat::certificate::ProofPolicy>
    CheckingCertificate<'_, P, crate::engine::retained::RetainedTables>
{
    fn recapture_artifact_error(
        &self,
        error: super::super::artifact::ArtifactError,
    ) -> RetainedTransportError<crate::certify::TransientCertificateFailure> {
        self.symmetry_failure()
            .map(RetainedTransportError::Certificate)
            .or_else(|| {
                self.stopped.map(|reason| {
                    RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Stopped(reason),
                    )
                    .into()
                })
            })
            .unwrap_or_else(|| artifact_error(error))
    }

    pub(super) fn begin_recapture(&mut self) -> ReplayResult<()> {
        let result = (|| {
            self.replay_guard()?;
            self.structural_capture
                .bind_recapture(self.builder.binding())
                .map_err(capture_error)
        })();
        self.replay_result(result)
    }

    pub(super) fn recapture_local_context(
        &mut self,
        proposed: ArtifactId,
        actual: ArtifactId,
        registry: &ArtifactRegistry,
    ) -> ReplayResult<bool> {
        if proposed != actual {
            self.structural_capture.omit_local_context();
            return Ok(false);
        }
        <Self as sat::certificate::ProofPolicy>::capture_clause_artifact(self, actual, registry)
            .map_err(|error| self.recapture_artifact_error(error))?;
        self.structural_capture.record_local_context(actual);
        Ok(true)
    }

    fn recapture_clause(
        &mut self,
        receipt: &ReplayReceipt,
        source: ClauseSource,
        artifact: ArtifactId,
        registry: &ArtifactRegistry,
    ) -> ReplayResult<()> {
        let slot = self
            .replay_receipt_slot(receipt)
            .map_err(RetainedTransportError::Certificate)?;
        let handle = self.replay_approval.entries[slot].clause.handle;
        <Self as sat::certificate::ProofPolicy>::capture_clause_artifact(self, artifact, registry)
            .map_err(|error| self.recapture_artifact_error(error))?;
        self.structural_capture
            .record_clause(handle, source, artifact)
            .map_err(capture_error)
    }

    pub(super) fn recapture_link(
        &mut self,
        receipt: &ReplayReceipt,
        source: CheckedOccurrenceSource,
        emission: &CheckedRawEmission,
        inherited: &CapturedTransientLink,
        stored: bool,
        registry: &ArtifactRegistry,
    ) -> ReplayResult<bool> {
        let slot = self
            .replay_receipt_slot(receipt)
            .map_err(RetainedTransportError::Certificate)?;
        let entry = &self.replay_approval.entries[slot];
        if entry.finished
            || entry.approvals == 0
            || inherited.record != entry.clause.record
            || inherited.artifact != emission.artifact()
        {
            return Ok(false);
        }
        let target = match &inherited.target {
            TransientLinkTarget::Clause(body)
                if canonical_clause(body) == canonical_clause(emission.raw()) =>
            {
                TransientLinkTarget::Clause(emission.raw().into())
            }
            TransientLinkTarget::RootUnit(literal)
                if matches!(
                    source,
                    CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Reason { .. }
                ) && emission.raw() == [*literal] =>
            {
                TransientLinkTarget::RootUnit(emission.raw()[0])
            }
            _ => return Ok(false),
        };
        let handle = entry.clause.handle.premise;
        if !self
            .structural_capture
            .record_approved_link(handle, emission.artifact(), target, stored)
            .map_err(capture_error)?
        {
            return Ok(false);
        }
        if let Some(literal) = source.root_justification_literal() {
            self.structural_capture.pin_replayed_root(literal, handle);
        }
        <Self as sat::certificate::ProofPolicy>::capture_clause_artifact(
            self,
            emission.artifact(),
            registry,
        )
        .map_err(|error| self.recapture_artifact_error(error))?;
        Ok(true)
    }

    #[cfg(test)]
    pub(super) fn recapture_normalization(
        &mut self,
        receipt: &ReplayReceipt,
        event: &sat::certificate::RootNormalization,
        frozen: &[(CheckedOccurrenceSource, ArtifactId, Vec<Lit>)],
        old_local_context: Option<ArtifactId>,
        registry: &ArtifactRegistry,
    ) -> ReplayResult<bool> {
        let index = NormalizationIndex::new(
            frozen
                .iter()
                .enumerate()
                .map(|(i, (source, artifact, raw))| (i, *source, *artifact, raw.as_slice())),
        );
        self.recapture_normalization_indexed(
            receipt,
            event,
            frozen,
            old_local_context,
            registry,
            &index,
        )
    }

    fn recapture_normalization_indexed<R: AsRef<[Lit]>>(
        &mut self,
        receipt: &ReplayReceipt,
        event: &sat::certificate::RootNormalization,
        frozen: &[(CheckedOccurrenceSource, ArtifactId, R)],
        old_local_context: Option<ArtifactId>,
        registry: &ArtifactRegistry,
        index: &NormalizationIndex,
    ) -> ReplayResult<bool> {
        use sat::certificate::{RootNormalization, RootNormalizationOutcome};
        let slot = self
            .replay_receipt_slot(receipt)
            .map_err(RetainedTransportError::Certificate)?;
        let entry = &self.replay_approval.entries[slot];
        let mut input = entry.clause.body.clone();
        input.extend_from_slice(
            registry
                .guards(event.source_artifact)
                .map_err(artifact_error)?,
        );
        let canonical = canonical_clause(&input);
        if entry.finished || canonical != canonical_clause(&event.source) {
            return Ok(false);
        }
        let RootNormalizationOutcome::Simplified(output_artifact) = event.outcome else {
            let covered = event.output.is_empty()
                && match event.outcome {
                    RootNormalizationOutcome::Tautology => holds_complements(&canonical),
                    RootNormalizationOutcome::Satisfied(literal) => {
                        input.contains(&literal)
                            && event
                                .reasons
                                .iter()
                                .any(|&(removed, _)| removed == !literal)
                            && event.reasons.iter().all(|&(removed, artifact)| {
                                index.reasons.contains(&(!removed, artifact))
                            })
                    }
                    RootNormalizationOutcome::Simplified(_) => unreachable!(),
                };
            if covered {
                if !self.structural_capture.contains_normalization(event) {
                    <Self as sat::certificate::ProofPolicy>::capture_normalization(
                        self,
                        RootNormalization {
                            source_artifact: event.source_artifact,
                            source: event.source.clone(),
                            output: event.output.clone(),
                            outcome: match event.outcome {
                                RootNormalizationOutcome::Tautology => {
                                    RootNormalizationOutcome::Tautology
                                }
                                RootNormalizationOutcome::Satisfied(literal) => {
                                    RootNormalizationOutcome::Satisfied(literal)
                                }
                                RootNormalizationOutcome::Simplified(artifact) => {
                                    RootNormalizationOutcome::Simplified(artifact)
                                }
                            },
                            reasons: event.reasons.clone(),
                        },
                        registry,
                    )
                    .map_err(|error| self.recapture_artifact_error(error))?;
                }
                self.replay_approval.entries[slot].normalized = true;
            }
            return Ok(covered);
        };
        let local_bridge = old_local_context == Some(output_artifact)
            && registry
                .inspected_local_context(output_artifact)
                .map_err(artifact_error)?;
        let Some(output) = index.output(output_artifact, &event.output, local_bridge) else {
            return Ok(false);
        };
        let (_, actual_output, frozen_output) = &frozen[output];
        if entry.finished
            || canonical_clause(&input) != canonical_clause(&event.source)
            || event.reasons.is_empty() && output_artifact != event.source_artifact
            || !event
                .reasons
                .iter()
                .all(|&(removed, artifact)| index.reasons.contains(&(!removed, artifact)))
        {
            return Ok(false);
        }
        let source_metadata = (!event.source_artifact.is_local())
            .then(|| registry.metadata(event.source_artifact))
            .transpose()
            .map_err(artifact_error)?;
        let reason_metadata = event
            .reasons
            .iter()
            .filter(|(_, artifact)| !artifact.is_local())
            .map(|(_, artifact)| registry.metadata(*artifact))
            .collect::<Result<Vec<_>, _>>()
            .map_err(artifact_error)?;
        let combined = ArtifactMeta::compose_all(source_metadata.iter().chain(&reason_metadata))
            .map_err(artifact_error)?;
        if let Some(combined) = combined {
            if !normalization_output_matches(
                output_artifact,
                old_local_context,
                &combined,
                registry,
            )? {
                return Ok(false);
            }
        } else if !output_artifact.is_local() {
            return Ok(false);
        }
        let mut output = input;
        for &(removed, _) in &event.reasons {
            if !output.contains(&removed) {
                return Ok(false);
            }
            output.retain(|lit| *lit != removed);
        }
        output.extend_from_slice(registry.guards(output_artifact).map_err(artifact_error)?);
        if canonical_clause(&output) != canonical_clause(&event.output) {
            return Ok(false);
        }
        let recaptured = RootNormalization {
            source_artifact: event.source_artifact,
            source: event.source.clone(),
            output: frozen_output.as_ref().to_vec().into_boxed_slice(),
            outcome: RootNormalizationOutcome::Simplified(*actual_output),
            reasons: event.reasons.clone(),
        };
        if !self.structural_capture.contains_normalization(&recaptured) {
            <Self as sat::certificate::ProofPolicy>::capture_normalization(
                self, recaptured, registry,
            )
            .map_err(|error| self.recapture_artifact_error(error))?;
        }
        self.replay_approval.entries[slot].normalized = true;
        Ok(true)
    }
}

#[cfg(any(test, feature = "certify"))]
#[allow(
    dead_code,
    reason = "The checked retained normalization bridge is fenced."
)]
pub(super) fn is_physical_store(source: CheckedOccurrenceSource) -> bool {
    matches!(
        source,
        CheckedOccurrenceSource::Unit { .. }
            | CheckedOccurrenceSource::Binary { .. }
            | CheckedOccurrenceSource::Long { .. }
    )
}

// Native binary clauses have two edge emissions; their lower endpoint owns the store.
#[cfg(any(test, feature = "certify"))]
pub(super) fn owns_physical_store(source: CheckedOccurrenceSource, raw: &[Lit]) -> bool {
    match source {
        CheckedOccurrenceSource::Unit { .. } | CheckedOccurrenceSource::Long { .. } => true,
        CheckedOccurrenceSource::Binary { bucket, .. } => {
            matches!(raw, [first, second] if bucket == *first && first < second)
        }
        CheckedOccurrenceSource::Reason { .. } => false,
    }
}

#[cfg(any(test, feature = "certify"))]
#[allow(
    dead_code,
    reason = "The checked retained normalization bridge is fenced."
)]
pub(super) fn capture_current_normalizations<P: sat::certificate::ProofPolicy>(
    solver: &mut sat::Solver<
        TheoryHub<UfOnly>,
        CheckingCertificate<'_, P, crate::engine::retained::RetainedTables>,
    >,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> ReplayResult<()> {
    use super::replay_plan::{ClauseOrigin, NeededRecords};
    use crate::certify::{AtomRef, Literal};
    use sat::certificate::RootNormalizationOutcome;
    let (view, records, _) = solver
        .current_occurrence_records(snapshot, control)
        .map_err(RetainedTransportError::Preparation)?;
    solver.with_artifacts_and_certificate(|registry, sink| {
        let result = (|| {
            sink.replay_guard()?;
            let graph = &sink.structural_capture;
            graph
                .audit_structure(snapshot, control)
                .map_err(RetainedTransportError::Preparation)?;
            let bodies = NeededRecords::new(graph, snapshot, control)
                .map_err(RetainedTransportError::Preparation)?;
            let physical = NormalizationIndex::new(
                records
                    .iter()
                    .enumerate()
                    .filter(|(_, (source, _, administrative))| {
                        is_physical_store(*source) && !administrative
                    })
                    .map(|(i, (source, emission, _))| {
                        (i, *source, emission.artifact(), emission.raw())
                    }),
            );
            let handles = graph.accepted_steps_by_record();
            let mut accepted_stores = crate::engine::hash::FxHashSet::default();
            for link in graph.links() {
                if !handles.contains_key(&link.record) {
                    continue;
                }
                let target = match &link.target {
                    TransientLinkTarget::Clause(raw) => raw.as_ref(),
                    TransientLinkTarget::RootUnit(literal) => std::slice::from_ref(literal),
                };
                let body = bodies
                    .body(ClauseOrigin {
                        record: link.record,
                        ordinal: 0,
                    })
                    .map_err(RetainedTransportError::Preparation)?;
                accepted_stores.insert((
                    link.artifact,
                    canonical_clause(target),
                    canonical_clause(&body),
                ));
            }
            let mut work = Vec::new();
            for event in graph.normalizations() {
                control.poll().map_err(|reason| {
                    RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                        crate::engine::retained::RetainedAbort::Stopped(reason),
                    ))
                })?;
                let RootNormalizationOutcome::Simplified(output_artifact) = event.outcome else {
                    continue;
                };
                if event.reasons.is_empty()
                    || canonical_clause(&event.source) == canonical_clause(&event.output)
                {
                    continue;
                }
                let local_bridge = graph.local_context() == Some(output_artifact)
                    && registry
                        .inspected_local_context(output_artifact)
                        .map_err(artifact_error)?;
                let Some(position) = physical.output(output_artifact, &event.output, local_bridge)
                else {
                    continue;
                };
                let (_, emission, _) = &records[position];
                let accepted = accepted_stores.contains(&(
                    emission.artifact(),
                    canonical_clause(emission.raw()),
                    canonical_clause(emission.semantic()),
                ));
                if !accepted {
                    work.push(emission);
                }
            }
            let mut emitted = crate::engine::hash::FxHashSet::default();
            for emission in work {
                if !emitted.insert((emission.artifact(), canonical_clause(emission.raw()))) {
                    continue;
                }
                // NoLrat trusts native Boolean normalization, like native CDCL learning.
                // The independent census supplies the actual stored body and authority;
                // replay still recomputes the captured normalization from its reasons.
                let scope = if emission.artifact().is_local() {
                    ScopeId::FULL
                } else {
                    let metadata = registry
                        .metadata(emission.artifact())
                        .map_err(artifact_error)?;
                    #[cfg(test)]
                    let metadata = {
                        let mut metadata = metadata;
                        if super::retained_continuation::hit_fault(
                            super::retained_continuation::Fault::NormalizationAdmission(0),
                        ) {
                            let mut foreign = crate::session::Session::new();
                            let query = foreign
                                .prepare_query(&[], crate::query::CheckLimits::default())
                                .unwrap();
                            metadata = ArtifactMeta::new(
                                crate::engine::artifact::PassDiscipline::Scoped,
                                metadata.provenance().clone(),
                                crate::engine::artifact::ValidityContext::Scoped(
                                    crate::engine::artifact::ScopeToken::for_snapshot(&query),
                                ),
                            )
                            .unwrap();
                        }
                        metadata
                    };
                    sink.scope(snapshot, &metadata)
                        .ok_or_else(|| capture_error(ReplayIncompatibility::InvalidRecipe))?
                };
                let clause = emission
                    .semantic()
                    .iter()
                    .map(|literal| Literal {
                        atom: AtomRef::SatVariable(literal.var().0),
                        positive: !literal.is_negated(),
                    })
                    .collect::<Box<[_]>>();
                let step = sink.builder.trusted_learned_clause(clause, scope);
                let record = sink.structural_capture.introductions().len();
                let (accepted, receipts) = sink.submit_replay(record, step, None)?;
                #[cfg(test)]
                let receipts = {
                    let mut receipts = receipts;
                    if super::retained_continuation::hit_fault(
                        super::retained_continuation::Fault::NormalizationAdmission(1),
                    ) {
                        assert_eq!(receipts.len(), 1);
                        receipts.clear();
                    }
                    receipts
                };
                let [receipt] = receipts.as_slice() else {
                    return Err(capture_error(ReplayIncompatibility::InvalidRecipe));
                };
                #[cfg(test)]
                let damaged_raw = {
                    let mut raw = emission.raw().to_vec();
                    if super::retained_continuation::hit_fault(
                        super::retained_continuation::Fault::NormalizationAdmission(3),
                    ) {
                        raw[0] = !raw[0];
                    }
                    raw
                };
                #[cfg(test)]
                let raw = damaged_raw.as_slice();
                #[cfg(not(test))]
                let raw = emission.raw();
                sink.check_replay_receipt(
                    receipt,
                    &view,
                    &sat_clause(raw),
                    &sat_clause(emission.semantic()),
                )
                .map_err(RetainedTransportError::Certificate)?;
                #[cfg(test)]
                let accepted = if super::retained_continuation::hit_fault(
                    super::retained_continuation::Fault::NormalizationAdmission(2),
                ) {
                    let row = sink
                        .structural_capture
                        .clauses()
                        .iter()
                        .find(|row| {
                            matches!(
                                sink.structural_capture.introductions()[row.record],
                                IntroductionRecipe::Root { .. }
                            )
                        })
                        .unwrap();
                    sink.structural_capture.accepted_step(row.record).unwrap()
                } else {
                    accepted
                };
                // One admitted producer can discharge several actual native stores.
                for (source, stored, administrative) in &records {
                    if *administrative
                        || !owns_physical_store(*source, stored.raw())
                        || stored.artifact() != emission.artifact()
                        || canonical_clause(stored.raw()) != canonical_clause(emission.raw())
                    {
                        continue;
                    }
                    if !sink
                        .structural_capture
                        .record_approved_link(
                            accepted,
                            stored.artifact(),
                            TransientLinkTarget::Clause(stored.raw().into()),
                            true,
                        )
                        .map_err(capture_error)?
                    {
                        return Err(capture_error(ReplayIncompatibility::InvalidRecipe));
                    }
                }
                <CheckingCertificate<
                    '_,
                    P,
                    crate::engine::retained::RetainedTables,
                > as sat::certificate::ProofPolicy>::capture_clause_artifact(
                    sink,
                    emission.artifact(),
                    registry,
                )
                .map_err(artifact_error)?;
                sink.finish_replay_receipt(receipt)?;
            }
            Ok(())
        })();
        sink.replay_result(result)
    })
}

#[cfg(any(test, feature = "certify"))]
fn authentic_artifact(
    graph: &StructuralCapture,
    artifact: ArtifactId,
    registry: &ArtifactRegistry,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> ReplayResult<bool> {
    if artifact.is_local() {
        return Ok(true);
    }
    let Some(owned) = graph.owned_artifact(artifact) else {
        return Ok(false);
    };
    registry
        .inspect_roots(snapshot, [artifact], &mut || control.poll())
        .map_err(|error| match error {
            super::super::artifact::ArtifactInspectionError::Artifact(error) => {
                artifact_error(error)
            }
            super::super::artifact::ArtifactInspectionError::Stopped(reason) => {
                RetainedPreparationError::Aborted(super::super::retained::RetainedAbort::Stopped(
                    reason,
                ))
                .into()
            }
        })?;
    let matches = registry
        .matches_ancestry(&owned.ancestry, &mut || control.poll())
        .map_err(|error| match error {
            super::super::artifact::ArtifactInspectionError::Artifact(error) => {
                artifact_error(error)
            }
            super::super::artifact::ArtifactInspectionError::Stopped(reason) => {
                RetainedPreparationError::Aborted(super::super::retained::RetainedAbort::Stopped(
                    reason,
                ))
                .into()
            }
        })?;
    Ok(matches && registry.metadata(artifact).map_err(artifact_error)? == owned.metadata)
}

#[cfg(any(test, feature = "certify"))]
fn direction_artifact(
    capture: &StructuralCapture,
    record: usize,
    registry: &ArtifactRegistry,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> ReplayResult<ArtifactId> {
    let row = capture
        .clauses()
        .iter()
        .find(|row| row.record == record && row.source == ClauseSource::BooleanDefinition)
        .ok_or_else(|| capture_error(ReplayIncompatibility::MissingRecipe))?;
    if !authentic_artifact(capture, row.artifact, registry, snapshot, control)? {
        return Err(capture_error(ReplayIncompatibility::InvalidRecipe));
    }
    Ok(row.artifact)
}

#[cfg(all(test, any(feature = "proofs", feature = "certify")))]
pub(super) fn direction_artifact_for_test(
    capture: &StructuralCapture,
    record: usize,
    registry: &ArtifactRegistry,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> ReplayResult<ArtifactId> {
    direction_artifact(capture, record, registry, snapshot, control)
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) fn recapture_records<P: sat::certificate::ProofPolicy>(
    census: &mut CheckedOccurrenceSnapshot<
        '_,
        CheckingCertificate<'_, P, crate::engine::retained::RetainedTables>,
    >,
    capture: &StructuralCapture,
    plan: &super::replay_plan::ReplayPlan,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> ReplayResult<Vec<(super::replay_plan::ClauseOrigin, ReplayReceipt)>> {
    use super::replay::ReplayBindings;
    use super::replay_plan::ClauseOrigin;
    #[cfg(test)]
    let record_measurements = crate::engine::recompute_switch::reference_walk_enabled();
    #[cfg(test)]
    let _pass_timer = record_measurements.then(PassTimer::start);
    #[cfg(test)]
    if record_measurements {
        records_meter::note_records(plan.records.len());
    }
    #[cfg(test)]
    let reference_rows = crate::engine::recompute_switch::gate_replay_records().then(|| {
        census
            .planning_records()
            .filter(|(_, _, admin)| !admin)
            .map(|(source, emission, _)| (source, emission.artifact(), emission.raw().to_vec()))
            .collect::<Vec<_>>()
    });
    let (rows, mut replay) = census.split_replay_records();
    let frozen: Vec<_> = rows
        .filter(|(_, _, admin)| !admin)
        .map(|(source, emission, _)| (source, emission.artifact(), emission.raw()))
        .collect();
    let normalization_index = NormalizationIndex::new(
        frozen
            .iter()
            .enumerate()
            .map(|(i, (source, artifact, raw))| (i, *source, *artifact, *raw)),
    );
    #[cfg(test)]
    if let Some(reference) = reference_rows {
        compare_normalization_rows_reference(&frozen, &normalization_index, &reference);
    }
    let index = build_records_indexes(capture, || {
        control.poll().map_err(|reason| {
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::Stopped(reason),
            ))
        })
    })?;
    replay.replay_operation(|sink| sink.begin_recapture())?;
    #[cfg(test)]
    if super::retained_continuation::hit_fault(
        super::retained_continuation::Fault::SparseIntroduction,
    ) {
        let variable = Var(4);
        let sink = replay.certificate();
        let before = sink
            .current_map
            .as_ref()
            .unwrap()
            .entries_for_test(variable);
        let steps = sink.checker.emitted_step_count();
        let result = replay.replay_operation(|sink| {
            sink.schedule_current_variable(variable)
                .map_err(RetainedTransportError::Certificate)
        });
        let sink = replay.certificate();
        let after = sink
            .current_map
            .as_ref()
            .unwrap()
            .entries_for_test(variable);
        super::retained_continuation::OBSERVATION.with(|state| {
            state.borrow_mut().introduction_damage = Some((
                variable,
                before,
                after,
                steps,
                sink.checker.emitted_step_count(),
            ))
        });
        result?;
    }
    let expand_directions = capture.capture_binding().is_some_and(|binding| {
        let old: Vec<_> = binding.assertion_ids().collect();
        let current: Vec<_> = snapshot.assertions().iter().map(|a| a.id).collect();
        let same_assumptions = binding.assumptions().len() == snapshot.assumptions().len()
            && binding
                .assumptions()
                .iter()
                .zip(snapshot.assumptions())
                .enumerate()
                .all(|(ordinal, (old, current))| {
                    old.ordinal as usize == ordinal
                        && old.term == current.term
                        && old.atom == current.atom
                        && old.negated == current.negated
                });
        current.starts_with(&old) && (current != old || !same_assumptions)
    });
    let expansion_literals = (expand_directions
        && plan.records.iter().any(|&record| {
            matches!(
                capture.introductions()[record],
                IntroductionRecipe::DefaultEncoding {
                    direction: DefinitionDirection::Forward | DefinitionDirection::Reverse,
                    ..
                }
            )
        }))
    .then(|| default_literal_map(capture));
    let mut bindings = ReplayBindings::default();
    let mut receipts = Vec::new();
    #[cfg(test)]
    let mut damaged = false;
    for &record in &plan.records {
        let recipe = &capture.introductions()[record];
        #[cfg(test)]
        {
            use super::retained_continuation::{Fault, FAULT, OBSERVATION};
            if !damaged
                && matches!(recipe, IntroductionRecipe::Atom { .. })
                && FAULT.with(|fault| *fault.borrow() == Some(Fault::OmitProvider))
            {
                damaged = true;
                OBSERVATION.with(|state| state.borrow_mut().fault_hit = true);
                continue;
            }
        }
        #[cfg(test)]
        let damaged_recipe = if matches!(recipe, IntroductionRecipe::Atom { .. })
            && super::retained_continuation::hit_fault(
                super::retained_continuation::Fault::AtomPrepare,
            ) {
            let IntroductionRecipe::Atom { variable, .. } = recipe else {
                unreachable!()
            };
            Some(IntroductionRecipe::Atom {
                variable: *variable,
                term: super::structural_capture::CapturedTerm::Derived(usize::MAX),
            })
        } else {
            None
        };
        #[cfg(test)]
        let recipe = damaged_recipe.as_ref().unwrap_or(recipe);
        let original_recipe = recipe;
        let expanded = if let Some(literals) = &expansion_literals {
            expanded_default(recipe, capture, literals).map_err(capture_error)?
        } else {
            None
        };
        let recipe = expanded.as_ref().unwrap_or(recipe);
        let prepared = bindings
            .prepare(recipe, snapshot, &mut replay.certificate().builder)
            .map_err(capture_error)?;
        let first_row = index.first_row.get(&record).copied();
        #[cfg(test)]
        if record_measurements {
            records_meter::note_source(record, first_row, capture);
        }
        let source = first_row
            .map(|position| capture.clauses()[position].source)
            .or(match recipe {
                IntroductionRecipe::Root { .. } => Some(ClauseSource::OriginalAssertion),
                IntroductionRecipe::Definition { .. }
                | IntroductionRecipe::DefaultEncoding { .. } => {
                    Some(ClauseSource::BooleanDefinition)
                }
                IntroductionRecipe::ImpliedEquality { .. } => Some(ClauseSource::EqualityLearning),
                IntroductionRecipe::Proxy { .. } => Some(ClauseSource::ProxyDefinition),
                IntroductionRecipe::TermIte { .. } => Some(ClauseSource::TermIteDefinition),
                IntroductionRecipe::Orbit(_) => Some(ClauseSource::Symmetry),
                _ => None,
            });
        #[cfg(test)]
        if source.is_some()
            && super::retained_continuation::hit_fault(
                super::retained_continuation::Fault::TranslationInverse,
            )
        {
            replay
                .certificate()
                .current_map
                .as_mut()
                .unwrap()
                .damage_first_inverse_for_test();
        }
        let (step, commit) = prepared.into_parts();
        #[cfg(test)]
        let step = {
            let mut step = step;
            if let CertificateRule::SatAtom { term, .. } = &mut step.rule {
                if super::retained_continuation::hit_fault(
                    super::retained_continuation::Fault::SubmissionVeto,
                ) {
                    *term = TermRef::Original(
                        snapshot
                            .term(snapshot.assertions()[0].term)
                            .unwrap()
                            .arguments[0],
                    );
                }
            }
            if let CertificateRule::SatLiteralAlias { literal, .. } = &mut step.rule {
                if super::retained_continuation::hit_fault(
                    super::retained_continuation::Fault::WrongIntroductionSign,
                ) {
                    let variable = Var(literal.variable);
                    let sink = replay.certificate();
                    let before = sink
                        .current_map
                        .as_ref()
                        .unwrap()
                        .entries_for_test(variable);
                    let steps = sink.checker.emitted_step_count();
                    super::retained_continuation::OBSERVATION.with(|state| {
                        state.borrow_mut().introduction_damage =
                            Some((variable, before, before, steps, steps))
                    });
                    literal.positive = !literal.positive;
                }
            }
            step
        };
        #[cfg(test)]
        if matches!(recipe, IntroductionRecipe::Atom { .. })
            && super::retained_continuation::FAULT.with(|fault| {
                *fault.borrow() == Some(super::retained_continuation::Fault::CaptureFailure)
            })
            && !super::retained_continuation::OBSERVATION.with(|state| state.borrow().fault_hit)
        {
            let before = replay.certificate().checker.emitted_step_count();
            super::retained_continuation::OBSERVATION
                .with(|state| state.borrow_mut().accepted_before_damage = before.into());
        }
        #[cfg(not(test))]
        let (handle, emitted) =
            replay.replay_operation(|sink| sink.submit_replay(record, step, source))?;
        #[cfg(test)]
        let (handle, emitted) = {
            let submitted =
                replay.replay_operation(|sink| sink.submit_replay(record, step, source));
            if super::retained_continuation::FAULT.with(|fault| {
                *fault.borrow() == Some(super::retained_continuation::Fault::WrongIntroductionSign)
            }) {
                let sink = replay.certificate();
                super::retained_continuation::OBSERVATION.with(|state| {
                    if let Some((variable, _, after, before_steps, steps)) =
                        &mut state.borrow_mut().introduction_damage
                    {
                        if *before_steps == *steps {
                            *after = sink
                                .current_map
                                .as_ref()
                                .unwrap()
                                .entries_for_test(*variable);
                            *steps = sink.checker.emitted_step_count();
                        }
                    }
                });
            }
            submitted?
        };
        replay.replay_capture_operation(|sink, registry| {
            if let Some(metadata) = capture.metadata().get(&record) {
                #[cfg(test)]
                let damaged_metadata = if super::retained_continuation::hit_fault(
                    super::retained_continuation::Fault::MetadataForeign,
                ) {
                    let mut metadata = metadata.clone();
                    metadata.damage_provenance_owner_for_test(snapshot.owner() + 1);
                    Some(metadata)
                } else {
                    None
                };
                #[cfg(test)]
                let metadata = damaged_metadata.as_ref().unwrap_or(metadata);
                metadata.validate_for(snapshot).map_err(artifact_error)?;
                sink.capture_metadata(handle, metadata)
                    .ok_or_else(|| capture_error(ReplayIncompatibility::InvalidRecipe))?;
                #[cfg(test)]
                if super::retained_continuation::hit_fault(
                    super::retained_continuation::Fault::MetadataDuplicate,
                ) {
                    sink.capture_metadata(handle, metadata)
                        .ok_or_else(|| capture_error(ReplayIncompatibility::InvalidRecipe))?;
                }
            }
            for (ordinal, receipt) in emitted.iter().enumerate() {
                let original_ordinal = if expanded.is_some() {
                    let IntroductionRecipe::DefaultEncoding { clauses, .. } = original_recipe
                    else {
                        unreachable!();
                    };
                    let slot = sink
                        .replay_receipt_slot(receipt)
                        .map_err(RetainedTransportError::Certificate)?;
                    let body = &sink.replay_approval.entries[slot].clause.body;
                    clauses
                        .iter()
                        .position(|old| canonical_clause(old) == canonical_clause(body))
                } else {
                    Some(ordinal)
                };
                if let Some(old_ordinal) = original_ordinal {
                    let clause_rows = index.clauses.get(&(record, old_ordinal as u32));
                    let rows: &[usize] = clause_rows.map_or(&[], Vec::as_slice);
                    #[cfg(test)]
                    if record_measurements {
                        records_meter::note_clause_rows(
                            record,
                            old_ordinal,
                            rows,
                            rows.len(),
                            capture,
                        );
                    }
                    if source.is_some() && rows.is_empty() {
                        return Err(capture_error(ReplayIncompatibility::MissingRecipe));
                    }
                    for &position in rows {
                        let row = &capture.clauses()[position];
                        #[cfg(test)]
                        if record_measurements {
                            records_meter::record_clause_call(record, old_ordinal, position);
                        }
                        if !authentic_artifact(capture, row.artifact, registry, snapshot, control)?
                        {
                            return Err(capture_error(ReplayIncompatibility::InvalidRecipe));
                        }
                        sink.recapture_clause(receipt, row.source, row.artifact, registry)?;
                        let row_clause = {
                            let slot = sink
                                .replay_receipt_slot(receipt)
                                .map_err(RetainedTransportError::Certificate)?;
                            let mut input = sink.replay_approval.entries[slot].clause.body.clone();
                            input.extend_from_slice(
                                registry.guards(row.artifact).map_err(artifact_error)?,
                            );
                            canonical_clause(&input)
                        };
                        let events: &[usize] = index
                            .normalizations
                            .get(&(row.artifact, row_clause))
                            .map_or(&[], Vec::as_slice);
                        let local_context_error = index
                            .local_context_events
                            .get(&row.artifact)
                            .and_then(|&position| {
                                registry
                                    .inspected_local_context(capture.local_context()?)
                                    .err()
                                    .map(|error| (position, error))
                            });
                        #[cfg(test)]
                        if record_measurements {
                            records_meter::note_normalizations(
                                row.artifact,
                                events,
                                capture,
                                &sink.replay_approval.entries
                                    [sink.replay_receipt_slot(receipt).unwrap()]
                                .clause
                                .body,
                                registry,
                            );
                        }
                        for &event_position in events {
                            // Preserve the scan's refusal order across skipped events.
                            if let Some((position, error)) = local_context_error {
                                if position <= event_position {
                                    return Err(artifact_error(error));
                                }
                            }
                            #[cfg(test)]
                            if record_measurements {
                                records_meter::record_normalization_call(
                                    row.artifact,
                                    event_position,
                                );
                            }
                            let event = &capture.normalizations()[event_position];
                            let slot = sink
                                .replay_receipt_slot(receipt)
                                .map_err(RetainedTransportError::Certificate)?;
                            let mut input = sink.replay_approval.entries[slot].clause.body.clone();
                            input.extend_from_slice(
                                registry.guards(row.artifact).map_err(artifact_error)?,
                            );
                            let applicable = canonical_clause(&event.source)
                                != canonical_clause(&event.output)
                                && canonical_clause(&input) == canonical_clause(&event.source)
                                && if let sat::certificate::RootNormalizationOutcome::Simplified(
                                    output,
                                ) = event.outcome
                                {
                                    let local_bridge = capture.local_context() == Some(output)
                                        && registry
                                            .inspected_local_context(output)
                                            .map_err(artifact_error)?;
                                    normalization_index
                                        .output(output, &event.output, local_bridge)
                                        .is_some()
                                } else {
                                    false
                                };
                            let accepted = sink.recapture_normalization_indexed(
                                receipt,
                                event,
                                &frozen,
                                capture.local_context(),
                                registry,
                                &normalization_index,
                            )?;
                            if applicable && !accepted {
                                return Err(capture_error(ReplayIncompatibility::InvalidRecipe));
                            }
                        }
                        if let Some((_, error)) = local_context_error {
                            return Err(artifact_error(error));
                        }
                    }
                } else {
                    let artifact =
                        direction_artifact(capture, record, registry, snapshot, control)?;
                    let slot = sink
                        .replay_receipt_slot(receipt)
                        .map_err(RetainedTransportError::Certificate)?;
                    sink.replay_approval.entries[slot].direction_delta = Some(artifact);
                    sink.finish_replay_receipt(receipt)?;
                }
            }
            Ok(())
        })?;
        for (ordinal, receipt) in emitted.into_iter().enumerate() {
            let old_ordinal = if expanded.is_some() {
                let IntroductionRecipe::DefaultEncoding { clauses, .. } = original_recipe else {
                    unreachable!();
                };
                let sink = replay.certificate();
                let slot = sink
                    .replay_receipt_slot(&receipt)
                    .map_err(RetainedTransportError::Certificate)?;
                let body = &sink.replay_approval.entries[slot].clause.body;
                clauses
                    .iter()
                    .position(|old| canonical_clause(old) == canonical_clause(body))
            } else {
                Some(ordinal)
            };
            if let Some(ordinal) = old_ordinal {
                receipts.push((
                    ClauseOrigin {
                        record,
                        ordinal: ordinal as u32,
                    },
                    receipt,
                ));
            }
        }
        commit.commit(record, handle, &mut bindings);
        #[cfg(test)]
        {
            use super::retained_continuation::{Fault, FAULT, OBSERVATION};
            if !damaged
                && matches!(recipe, IntroductionRecipe::Scope { .. })
                && FAULT.with(|fault| *fault.borrow() == Some(Fault::LoseParentAfterAcceptance))
            {
                damaged = true;
                bindings.forget_record_for_test(record);
                let accepted = replay.certificate().checker.emitted_step_count();
                OBSERVATION.with(|state| {
                    let mut state = state.borrow_mut();
                    state.fault_hit = true;
                    state.accepted_before_damage = u64::from(accepted);
                });
            }
        }
    }
    Ok(receipts)
}

#[cfg(any(test, feature = "certify"))]
#[derive(Default)]
pub(super) struct RecordsIndex {
    pub(super) first_row: FxHashMap<usize, usize>,
    pub(super) clauses: FxHashMap<(usize, u32), Vec<usize>>,
    pub(super) normalizations: FxHashMap<(ArtifactId, Vec<Lit>), Vec<usize>>,
    local_context_events: FxHashMap<ArtifactId, usize>,
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) fn build_records_indexes<F>(
    capture: &StructuralCapture,
    mut poll: F,
) -> ReplayResult<RecordsIndex>
where
    F: FnMut() -> ReplayResult<()>,
{
    #[cfg(test)]
    build_meter::record_build();
    let mut index = RecordsIndex::default();
    index.first_row.reserve(capture.clauses().len());
    index.clauses.reserve(capture.clauses().len());
    for (position, clause) in capture.clauses().iter().enumerate() {
        poll()?;
        #[cfg(test)]
        build_meter::record_element();
        index.first_row.entry(clause.record).or_insert(position);
        index
            .clauses
            .entry((clause.record, clause.ordinal))
            .or_default()
            .push(position);
    }
    #[cfg(test)]
    build_meter::record_build();
    index.normalizations.reserve(capture.normalizations().len());
    for (position, event) in capture.normalizations().iter().enumerate() {
        poll()?;
        #[cfg(test)]
        build_meter::record_element();
        if matches!(event.outcome, sat::certificate::RootNormalizationOutcome::Simplified(output) if capture.local_context() == Some(output))
        {
            index
                .local_context_events
                .entry(event.source_artifact)
                .or_insert(position);
        }
        index
            .normalizations
            .entry((event.source_artifact, canonical_clause(&event.source)))
            .or_default()
            .push(position);
    }
    Ok(index)
}

#[cfg(any(test, feature = "certify"))]
#[derive(Default)]
pub(super) struct ApprovalIndex {
    pub(super) receipts: FxHashMap<super::replay_plan::ClauseOrigin, usize>,
    pub(super) links: FxHashMap<usize, Vec<usize>>,
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) fn build_approval_indexes<F>(
    capture: &StructuralCapture,
    receipts: &[(super::replay_plan::ClauseOrigin, ReplayReceipt)],
    mut poll: F,
) -> ReplayResult<ApprovalIndex>
where
    F: FnMut() -> ReplayResult<()>,
{
    #[cfg(test)]
    build_meter::record_build();
    let mut index = ApprovalIndex::default();
    index.receipts.reserve(receipts.len());
    index.links.reserve(capture.links().len());
    for (position, (origin, _)) in receipts.iter().enumerate() {
        poll()?;
        #[cfg(test)]
        build_meter::record_element();
        // The first receipt of an origin wins, as the scan's first match did; two emitted clauses with equal canonical bodies share an origin.
        index.receipts.entry(*origin).or_insert(position);
    }
    #[cfg(test)]
    build_meter::record_build();
    for (position, link) in capture.links().iter().enumerate() {
        poll()?;
        #[cfg(test)]
        build_meter::record_element();
        index.links.entry(link.record).or_default().push(position);
    }
    Ok(index)
}

#[cfg(any(test, feature = "certify"))]
#[allow(dead_code, reason = "The checked retained continuation is fenced.")]
pub(super) fn recapture_approvals<P: sat::certificate::ProofPolicy>(
    census: &mut CheckedOccurrenceSnapshot<
        '_,
        CheckingCertificate<'_, P, crate::engine::retained::RetainedTables>,
    >,
    capture: &StructuralCapture,
    plan: &super::replay_plan::ReplayPlan,
    receipts: &[(super::replay_plan::ClauseOrigin, ReplayReceipt)],
) -> ReplayResult<()> {
    #[cfg(test)]
    let omitted_role = {
        use super::retained_continuation::{Fault, FAULT};
        if let Some(Fault::OmitRole(role)) = FAULT.with(|fault| *fault.borrow()) {
            let rows: Vec<_> = census.planning_records().collect();
            let selected = rows
                .iter()
                .position(|(source, emission, administrative)| match (role, source) {
                    (0, CheckedOccurrenceSource::Unit { .. }) => !administrative,
                    (1 | 2, CheckedOccurrenceSource::Binary { .. }) => true,
                    (3, CheckedOccurrenceSource::Long { role: 0, .. }) => true,
                    (4, CheckedOccurrenceSource::Long { role: 1, .. }) => true,
                    (5, CheckedOccurrenceSource::Reason { .. }) => !administrative,
                    (7, CheckedOccurrenceSource::Reason { .. }) => *administrative,
                    (8, CheckedOccurrenceSource::Unit { .. }) => *administrative,
                    (9, CheckedOccurrenceSource::Reason { .. }) => {
                        !administrative && emission.raw().len() == 2
                    }
                    (10, CheckedOccurrenceSource::Reason { .. }) => {
                        !administrative && emission.raw().len() >= 3
                    }
                    _ => false,
                })
                .expect("requested role absent from real census");
            let selected = if role == 2 {
                let (_, emission, _) = rows[selected];
                super::retained_continuation::OBSERVATION.with(|state| {
                    state.borrow_mut().omitted_mirror_peer = Some(selected);
                });
                let mirror = rows
                    .iter()
                    .enumerate()
                    .find(|(other, (source, candidate, _))| {
                        *other != selected
                            && matches!(source, CheckedOccurrenceSource::Binary { .. })
                            && candidate.artifact() == emission.artifact()
                            && candidate.raw() == [emission.raw()[1], emission.raw()[0]]
                    })
                    .expect("binary mirror absent")
                    .0;
                assert!(mirror > selected);
                mirror
            } else {
                selected
            };
            let (source, emission, administrative) = rows[selected];
            Some((
                selected,
                format!("{source:?}"),
                emission.raw().to_vec(),
                administrative,
            ))
        } else {
            None
        }
    };
    #[cfg(test)]
    {
        use super::retained_continuation::{hit_fault, Fault};
        let requested = super::retained_continuation::FAULT.with(|fault| {
            matches!(
                *fault.borrow(),
                Some(Fault::ApprovalDamage(_) | Fault::ApprovalSign)
            )
        });
        let selected = if requested {
            census
                .planning_records()
                .position(|(_, emission, _)| {
                    emission.raw().len() > emission.semantic().len()
                        && emission.semantic().len() > 1
                })
                .unwrap()
        } else {
            0
        };
        for field in 0..4 {
            if hit_fault(Fault::ApprovalDamage(field)) {
                census.damage_replay_emission_for_test(selected, field);
            }
        }
        if hit_fault(Fault::ApprovalSign) {
            census.damage_approval_sign_for_test(selected);
        }
    }
    let index = build_approval_indexes(capture, receipts, || {
        census.planning_context().1.poll().map_err(|reason| {
            RetainedTransportError::Preparation(RetainedPreparationError::Aborted(
                crate::engine::retained::RetainedAbort::Stopped(reason),
            ))
        })
    })?;
    #[cfg(test)]
    let record_measurements = crate::engine::recompute_switch::reference_walk_enabled();
    #[cfg(test)]
    if record_measurements {
        recapture_meter::begin_pass();
    }
    for (ordinal, origin) in plan.occurrences.iter().enumerate() {
        #[cfg(test)]
        {
            use super::retained_continuation::{Fault, FAULT, OBSERVATION};
            if omitted_role.as_ref().is_some_and(|row| row.0 == ordinal) {
                OBSERVATION.with(|state| {
                    let mut state = state.borrow_mut();
                    state.fault_hit = true;
                    state.omitted_role = omitted_role.clone();
                });
                continue;
            }
            if FAULT.with(|fault| *fault.borrow() == Some(Fault::OmitApproval(ordinal))) {
                OBSERVATION.with(|state| state.borrow_mut().fault_hit = true);
                continue;
            }
        }
        let token = census
            .occurrence(ordinal)
            .ok_or_else(|| capture_error(ReplayIncompatibility::MissingRecipe))?;
        #[cfg(test)]
        let token = {
            let mut token = token;
            if super::retained_continuation::hit_fault(
                super::retained_continuation::Fault::ApprovalRevision,
            ) {
                token.damage_revision_for_test();
            }
            token
        };
        if let Some(origin) = origin {
            #[cfg(test)]
            if record_measurements {
                recapture_meter::note_record_links(
                    origin.record,
                    index.links.get(&origin.record).cloned().unwrap_or_default(),
                );
            }
            let position = *index
                .receipts
                .get(origin)
                .ok_or_else(|| capture_error(ReplayIncompatibility::MissingRecipe))?;
            let receipt = &receipts[position].1;
            let approved = census.approve_replay_and_capture(
                token,
                receipt,
                |sink, source, emission, registry| {
                    #[cfg(test)]
                    if super::retained_continuation::hit_fault(
                        super::retained_continuation::Fault::ApprovalCaptureFailure,
                    ) {
                        super::retained_continuation::OBSERVATION.with(|state| {
                            state.borrow_mut().accepted_approval_before_failure = sink
                                .replay_approval
                                .entries
                                .iter()
                                .map(|entry| entry.approvals)
                                .sum();
                        });
                        return Err(artifact_error(
                            super::super::artifact::ArtifactError::InvalidRetainedContext,
                        ));
                    }
                    let mut stored = owns_physical_store(source, emission.raw());
                    if let Some(positions) = index.links.get(&origin.record) {
                        for &position in positions {
                            #[cfg(test)]
                            if record_measurements {
                                recapture_meter::record_call(origin.record, position);
                            }
                            if sink.recapture_link(
                                receipt,
                                source,
                                emission,
                                &capture.links()[position],
                                stored,
                                registry,
                            )? {
                                stored = false;
                            }
                        }
                    }
                    // Successful root approval owns an evidence consumer independently
                    // of whether a physical-store link matches the composed artifact.
                    if let Some(literal) = source.root_justification_literal() {
                        let slot = sink
                            .replay_receipt_slot(receipt)
                            .map_err(RetainedTransportError::Certificate)?;
                        let accepted = sink.replay_approval.entries[slot].clause.handle.premise;
                        sink.structural_capture.pin_replayed_root(literal, accepted);
                    }
                    Ok(())
                },
            );
            #[cfg(test)]
            if super::retained_continuation::FAULT.with(|fault| {
                *fault.borrow() == Some(super::retained_continuation::Fault::ApprovalCaptureFailure)
            }) && approved.is_err()
            {
                super::retained_continuation::OBSERVATION.with(|state| {
                    state.borrow_mut().immediate_revocation =
                        Some(census.certificate().failed.get());
                });
            }
            approved?;
        } else {
            census.approve(token).map_err(|error| match error {
                sat::retained::CheckedOccurrenceError::Preparation(error) => error.into(),
                _ => RetainedTransportError::Certificate(invalid()),
            })?;
        }
        #[cfg(test)]
        {
            use super::retained_continuation::{Fault, FAULT, OBSERVATION};
            OBSERVATION.with(|state| state.borrow_mut().approved_ordinals.push(ordinal));
            if FAULT.with(|fault| *fault.borrow() == Some(Fault::DuplicateApproval(ordinal))) {
                OBSERVATION.with(|state| state.borrow_mut().fault_hit = true);
                let duplicate = census.occurrence(ordinal).unwrap();
                census.approve(duplicate).map_err(|error| match error {
                    sat::retained::CheckedOccurrenceError::Preparation(error) => error.into(),
                    _ => RetainedTransportError::Certificate(invalid()),
                })?;
            }
        }
    }
    #[cfg(test)]
    let mut skipped = false;
    for (_, receipt) in receipts {
        #[cfg(test)]
        {
            use super::retained_continuation::{Fault, FAULT, OBSERVATION};
            if !skipped
                && census.certificate().replay_approval.entries[receipt.slot].approvals == 0
                && FAULT.with(|fault| *fault.borrow() == Some(Fault::OmitZeroApprovalFinish))
            {
                skipped = true;
                OBSERVATION.with(|state| {
                    let mut state = state.borrow_mut();
                    state.fault_hit = true;
                    state.omitted_receipt_approvals = Some(0);
                });
                continue;
            }
        }
        census.replay_operation(|sink| sink.finish_replay_receipt(receipt))?;
    }
    Ok(())
}

#[cfg(test)]
pub(in crate::engine::encode) mod build_meter {
    use std::cell::Cell;

    thread_local! {
        static BUILDS: Cell<usize> = const { Cell::new(0) };
        static ELEMENTS: Cell<u64> = const { Cell::new(0) };
    }

    pub(in crate::engine::encode) fn record_build() {
        BUILDS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn record_element() {
        ELEMENTS.with(|count| count.set(count.get() + 1));
    }

    pub(in crate::engine::encode) fn builds() -> usize {
        BUILDS.with(|count| count.get())
    }

    pub(in crate::engine::encode) fn elements() -> u64 {
        ELEMENTS.with(|count| count.get())
    }

    pub(in crate::engine::encode) fn reset() {
        BUILDS.with(|count| count.set(0));
        ELEMENTS.with(|count| count.set(0));
    }
}

#[cfg(test)]
pub(in crate::engine::encode) mod recapture_meter {
    use std::cell::RefCell;

    /// One approval pass: the (record, capture position) of every recapture_link
    /// call, and the (record, capture positions) noted per approved origin.
    #[derive(Default, Debug, Clone)]
    pub(in crate::engine::encode) struct Pass {
        pub(in crate::engine::encode) calls: Vec<(usize, usize)>,
        pub(in crate::engine::encode) record_links: Vec<(usize, Vec<usize>)>,
    }

    thread_local! {
        static PASSES: RefCell<Vec<Pass>> = const { RefCell::new(Vec::new()) };
    }

    pub(in crate::engine::encode) fn begin_pass() {
        PASSES.with(|passes| passes.borrow_mut().push(Pass::default()));
    }
    pub(in crate::engine::encode) fn record_call(record: usize, position: usize) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .calls
                .push((record, position));
        });
    }

    pub(in crate::engine::encode) fn note_record_links(record: usize, positions: Vec<usize>) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .record_links
                .push((record, positions));
        });
    }

    pub(in crate::engine::encode) fn passes() -> Vec<Pass> {
        PASSES.with(|passes| passes.borrow().clone())
    }

    pub(in crate::engine::encode) fn reset() {
        PASSES.with(|passes| passes.borrow_mut().clear());
    }
}

#[cfg(test)]
struct PassTimer {
    start: std::time::Instant,
}

#[cfg(test)]
impl PassTimer {
    fn start() -> Self {
        records_meter::begin_pass();
        Self {
            start: std::time::Instant::now(),
        }
    }
}

#[cfg(test)]
impl Drop for PassTimer {
    fn drop(&mut self) {
        records_meter::finish_pass(self.start.elapsed());
    }
}

#[cfg(test)]
pub(in crate::engine::encode) mod records_meter {
    use super::{ArtifactRegistry, Lit, StructuralCapture};
    use crate::engine::artifact::ArtifactId;
    use std::cell::{Cell, RefCell};
    use std::time::Duration;

    /// One records pass: the positions each indexed lookup notes at the use
    /// site, the row or event each call consumes, the clause positions and
    /// normalization events examined, and the pass duration.
    #[derive(Default, Debug, Clone)]
    pub(in crate::engine::encode) struct Pass {
        pub(in crate::engine::encode) records: usize,
        pub(in crate::engine::encode) duration: Duration,
        pub(in crate::engine::encode) source_notes: Vec<(usize, Option<usize>)>,
        pub(in crate::engine::encode) clause_notes: Vec<(usize, usize, Vec<usize>)>,
        pub(in crate::engine::encode) clause_calls: Vec<(usize, usize, usize)>,
        pub(in crate::engine::encode) norm_notes: Vec<(ArtifactId, Vec<usize>)>,
        pub(in crate::engine::encode) norm_calls: Vec<(ArtifactId, usize)>,
        pub(in crate::engine::encode) clause_visits: u64,
        pub(in crate::engine::encode) norm_visits: u64,
        pub(in crate::engine::encode) scan_checks: (usize, usize, usize),
    }

    thread_local! {
        static PASSES: RefCell<Vec<Pass>> = const { RefCell::new(Vec::new()) };
        static SCAN_CHECKS: Cell<bool> = const { Cell::new(false) };
    }

    pub(in crate::engine::encode) fn with_scan_checks(operation: impl FnOnce()) {
        struct Reset(bool);
        impl Drop for Reset {
            fn drop(&mut self) {
                SCAN_CHECKS.set(self.0);
            }
        }
        let _reset = Reset(SCAN_CHECKS.replace(true));
        operation();
    }

    pub(in crate::engine::encode) fn begin_pass() {
        PASSES.with(|passes| passes.borrow_mut().push(Pass::default()));
    }

    pub(in crate::engine::encode) fn finish_pass(duration: Duration) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .duration = duration;
        });
    }

    pub(in crate::engine::encode) fn note_records(records: usize) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .records = records;
        });
    }

    pub(in crate::engine::encode) fn note_source(
        record: usize,
        first_row: Option<usize>,
        capture: &StructuralCapture,
    ) {
        PASSES.with(|passes| {
            let mut binding = passes.borrow_mut();
            let pass = binding.last_mut().expect("a pass is active");
            if SCAN_CHECKS.get() {
                assert_eq!(
                    first_row,
                    capture
                        .clauses()
                        .iter()
                        .position(|row| row.record == record)
                );
                pass.scan_checks.0 += 1;
            }
            pass.source_notes.push((record, first_row));
        });
    }

    pub(in crate::engine::encode) fn note_clause_rows(
        record: usize,
        ordinal: usize,
        positions: &[usize],
        examined: usize,
        capture: &StructuralCapture,
    ) {
        PASSES.with(|passes| {
            let mut binding = passes.borrow_mut();
            let pass = binding.last_mut().expect("a pass is active");
            if SCAN_CHECKS.get() {
                let reference: Vec<_> = capture
                    .clauses()
                    .iter()
                    .enumerate()
                    .filter_map(|(position, row)| {
                        (row.record == record && row.ordinal as usize == ordinal)
                            .then_some(position)
                    })
                    .collect();
                assert_eq!(positions, reference);
                pass.scan_checks.1 += 1;
            }
            pass.clause_notes
                .push((record, ordinal, positions.to_vec()));
            pass.clause_visits += examined as u64;
        });
    }

    pub(in crate::engine::encode) fn record_clause_call(
        record: usize,
        ordinal: usize,
        position: usize,
    ) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .clause_calls
                .push((record, ordinal, position));
        });
    }

    pub(in crate::engine::encode) fn note_normalizations(
        artifact: ArtifactId,
        positions: &[usize],
        capture: &StructuralCapture,
        body: &[Lit],
        registry: &ArtifactRegistry,
    ) {
        PASSES.with(|passes| {
            let mut binding = passes.borrow_mut();
            let pass = binding.last_mut().expect("a pass is active");
            if SCAN_CHECKS.get() {
                let mut input = body.to_vec();
                input.extend_from_slice(registry.guards(artifact).unwrap());
                input.sort_unstable();
                input.dedup();
                let reference: Vec<_> = capture
                    .normalizations()
                    .iter()
                    .enumerate()
                    .filter_map(|(position, event)| {
                        let mut source = event.source.to_vec();
                        source.sort_unstable();
                        source.dedup();
                        (event.source_artifact == artifact && source == input).then_some(position)
                    })
                    .collect();
                assert_eq!(positions, reference);
                pass.scan_checks.2 += 1;
            }
            pass.norm_notes.push((artifact, positions.to_vec()));
            pass.norm_visits += positions.len() as u64;
        });
    }

    pub(in crate::engine::encode) fn record_normalization_call(
        artifact: ArtifactId,
        position: usize,
    ) {
        PASSES.with(|passes| {
            passes
                .borrow_mut()
                .last_mut()
                .expect("a pass is active")
                .norm_calls
                .push((artifact, position));
        });
    }

    pub(in crate::engine::encode) fn passes() -> Vec<Pass> {
        PASSES.with(|passes| passes.borrow().clone())
    }

    pub(in crate::engine::encode) fn reset() {
        PASSES.with(|passes| passes.borrow_mut().clear());
    }
}

#[cfg(test)]
fn compare_normalization_rows_reference(
    rows: &[(CheckedOccurrenceSource, ArtifactId, &[Lit])],
    index: &NormalizationIndex,
    reference: &[(CheckedOccurrenceSource, ArtifactId, Vec<Lit>)],
) {
    assert_eq!(
        rows,
        reference
            .iter()
            .map(|(source, artifact, raw)| (*source, *artifact, raw.as_slice()))
            .collect::<Vec<_>>(),
        "borrowed normalization rows differ from owned reference"
    );
    let complete =
        NormalizationIndex::new(reference.iter().enumerate().map(
            |(position, (source, artifact, raw))| (position, *source, *artifact, raw.as_slice()),
        ));
    assert_eq!(
        index, &complete,
        "borrowed normalization index differs from owned reference"
    );
}

#[cfg(test)]
mod encoding_support_tests {
    include!("replay_encoding_support_tests.rs");
}
