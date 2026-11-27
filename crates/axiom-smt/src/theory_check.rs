use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

use crate::check_control::{CheckControl, ProducerFailure, StopReason};
#[cfg(feature = "proofs")]
use crate::conflict::{ProofStore, RetainedProof};
use crate::congruence::{WitnessId, WitnessKind};
use crate::encoding::{Literal, TheoryAtom, Variable};
use crate::encoding_check::CheckedEncoding;
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::query::QuerySnapshot;
use crate::sat::{RetainedClause, SatClauseId, SatKernel};
use crate::term::{Operator, Term};
use crate::theory_trail::{EventOrigin, FrozenEvidence, FrozenPrefix, OwnedWitness, TruthOrigin};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EvidenceError {
    WrongCapture,
    WrongKernel,
    WrongPrefix,
    InvalidReason,
    InvalidOrigin,
    InvalidWitness,
    InvalidPath,
    UnusedWitness,
    UnencodedPremise,
    AbsentTerm,
    SortMismatch,
    InvalidDeclaration,
}

pub(crate) struct CheckedPremise {
    origin: EventOrigin,
    reason: Option<RetainedClause>,
    #[cfg(feature = "proofs")]
    proof: Option<RetainedProof>,
}

impl CheckedPremise {
    pub(crate) fn origin(&self) -> EventOrigin {
        self.origin
    }

    pub(crate) fn literal(&self) -> Literal {
        self.origin.event.literal
    }

    pub(crate) fn reason(&self) -> Option<&RetainedClause> {
        self.reason.as_ref()
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn proof(&self) -> Option<&RetainedProof> {
        self.proof.as_ref()
    }
}

pub(crate) struct CheckedTheoryEvidence {
    checked: Arc<CheckedEncoding>,
    prefix: Arc<FrozenPrefix>,
    paths: Vec<Vec<WitnessId>>,
    witnesses: HashMap<WitnessId, OwnedWitness>,
    disequality: Option<(Term, Term, EventOrigin)>,
    truths: Vec<TruthOrigin>,
    premises: Vec<CheckedPremise>,
}

impl Drop for CheckedTheoryEvidence {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        self.detach_reasons(&mut pending);
        while let Some(reason) = pending.pop() {
            if let Some(theory) = reason.into_theory() {
                if let Some(mut theory) = Arc::into_inner(theory) {
                    theory.detach_reasons(&mut pending);
                }
            }
        }
    }
}

impl CheckedTheoryEvidence {
    #[cfg(test)]
    pub(crate) fn reflexive_for_test(
        checked: Arc<CheckedEncoding>,
        prefix: Arc<FrozenPrefix>,
        premises: Vec<(EventOrigin, Option<RetainedClause>)>,
    ) -> Self {
        Self {
            checked,
            prefix,
            paths: vec![Vec::new()],
            witnesses: HashMap::new(),
            disequality: None,
            truths: Vec::new(),
            premises: premises
                .into_iter()
                .map(|(origin, reason)| CheckedPremise {
                    origin,
                    reason,
                    proof: None,
                })
                .collect(),
        }
    }

    pub(crate) fn detach_reasons(&mut self, pending: &mut Vec<RetainedClause>) {
        for premise in &mut self.premises {
            if let Some(reason) = premise.reason.take() {
                pending.push(reason);
            }
        }
        // Detached reasons keep matching theory owners alive while proofs drop.
        self.premises.clear();
    }

    pub(crate) fn matches_source(&self, source: &FrozenEvidence) -> bool {
        self.matches_source_inner(source, None)
            .expect("unbounded evidence comparison cannot stop")
    }

    pub(crate) fn matches_source_controlled(
        &self,
        source: &FrozenEvidence,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        self.matches_source_inner(source, Some(control))
    }

    fn matches_source_inner(
        &self,
        source: &FrozenEvidence,
        control: Option<&CheckControl>,
    ) -> Result<bool, StopReason> {
        poll_stop(control)?;
        if !Arc::ptr_eq(&self.prefix, &source.prefix)
            || self.paths.len() != source.paths.len()
            || self.disequality.map(|(_, _, origin)| origin) != source.disequality_origin
            || self.truths.len() != source.truth_origins.len()
            || self.witnesses.len() != source.witnesses.len()
        {
            return Ok(false);
        }
        for (left, right) in self.truths.iter().zip(&source.truth_origins) {
            poll_stop(control)?;
            if left != right {
                return Ok(false);
            }
        }
        for (left, right) in self.paths.iter().zip(&source.paths) {
            poll_stop(control)?;
            if left.len() != right.len() {
                return Ok(false);
            }
            for (left, right) in left.iter().zip(right) {
                poll_stop(control)?;
                if left != right {
                    return Ok(false);
                }
            }
        }
        for pair in source.witnesses.windows(2) {
            poll_stop(control)?;
            if !pair[0].witness.id.same_closure(pair[1].witness.id)
                || pair[0].witness.id.index() >= pair[1].witness.id.index()
            {
                return Ok(false);
            }
        }
        for owned in &source.witnesses {
            poll_stop(control)?;
            let Some(checked) = self.witnesses.get(&owned.witness.id) else {
                return Ok(false);
            };
            if !same_owned_witness(checked, owned, control)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn path_connects(&self, index: usize, start: Term, end: Term) -> bool {
        self.path_connects_inner(index, start, end, None)
            .expect("unbounded path check cannot stop")
    }

    pub(crate) fn path_connects_controlled(
        &self,
        index: usize,
        start: Term,
        end: Term,
        control: &CheckControl,
    ) -> Result<bool, StopReason> {
        self.path_connects_inner(index, start, end, Some(control))
    }

    fn path_connects_inner(
        &self,
        index: usize,
        start: Term,
        end: Term,
        control: Option<&CheckControl>,
    ) -> Result<bool, StopReason> {
        let Some(path) = self.paths.get(index) else {
            return Ok(false);
        };
        match path_end(start, path, &self.witnesses, control) {
            Ok(actual) => Ok(actual == end),
            Err(ProducerFailure::Invalid(_)) => Ok(false),
            Err(ProducerFailure::Stopped(reason)) => Err(reason),
        }
    }

    pub(crate) fn checked(&self) -> &CheckedEncoding {
        &self.checked
    }

    pub(crate) fn prefix(&self) -> &FrozenPrefix {
        &self.prefix
    }

    pub(crate) fn paths(&self) -> &[Vec<WitnessId>] {
        &self.paths
    }

    pub(crate) fn witness(&self, id: WitnessId) -> Option<&OwnedWitness> {
        self.witnesses.get(&id)
    }

    pub(crate) fn disequality(&self) -> Option<(Term, Term, EventOrigin)> {
        self.disequality
    }

    pub(crate) fn truths(&self) -> &[TruthOrigin] {
        &self.truths
    }

    pub(crate) fn premises(&self) -> &[CheckedPremise] {
        &self.premises
    }
}

pub(crate) fn check_evidence(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
) -> Result<CheckedTheoryEvidence, EvidenceError> {
    check_evidence_inner(
        checked,
        kernel,
        evidence,
        #[cfg(feature = "proofs")]
        None,
        None,
    )
    .map_err(unbounded_error)
}

pub(crate) fn check_evidence_controlled(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
    control: &CheckControl,
) -> Result<CheckedTheoryEvidence, ProducerFailure<EvidenceError>> {
    check_evidence_inner(
        checked,
        kernel,
        evidence,
        #[cfg(feature = "proofs")]
        None,
        Some(control),
    )
}

#[cfg(feature = "proofs")]
pub(crate) fn check_evidence_with_proofs(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
    proofs: &ProofStore,
) -> Result<CheckedTheoryEvidence, EvidenceError> {
    check_evidence_inner(checked, kernel, evidence, Some(proofs), None).map_err(unbounded_error)
}

#[cfg(feature = "proofs")]
pub(crate) fn check_evidence_with_proofs_controlled(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
    proofs: &ProofStore,
    control: &CheckControl,
) -> Result<CheckedTheoryEvidence, ProducerFailure<EvidenceError>> {
    check_evidence_inner(checked, kernel, evidence, Some(proofs), Some(control))
}

fn check_evidence_inner(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
    #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<CheckedTheoryEvidence, ProducerFailure<EvidenceError>> {
    poll(control)?;
    let prefix = &evidence.prefix;
    if !prefix.same_capture(&checked) || !kernel.identity().same_capture(&checked) {
        return Err(EvidenceError::WrongCapture.into());
    }
    if !prefix.same_kernel(kernel) {
        return Err(EvidenceError::WrongKernel.into());
    }
    if prefix.events().len() > kernel.trail_len() {
        return Err(EvidenceError::WrongPrefix.into());
    }
    for (index, frozen) in prefix.events().iter().enumerate() {
        poll(control)?;
        if kernel.trail_event_at(index) != Some(*frozen) {
            return Err(EvidenceError::WrongPrefix.into());
        }
    }
    let snapshot = checked.encoding().snapshot();
    let mut retained = Vec::with_capacity(prefix.events().len());
    for event in prefix.events() {
        poll(control)?;
        let reason = match control {
            Some(control) => kernel
                .validated_reason_controlled(event.occurrence, control)
                .map_err(|failure| match failure {
                    ProducerFailure::Invalid(_) => EvidenceError::InvalidReason.into(),
                    ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
                })?,
            None => kernel
                .validated_reason(event.occurrence)
                .map_err(|_| EvidenceError::InvalidReason)?,
        };
        if reason.as_ref().map(RetainedClause::id) != event.reason {
            return Err(EvidenceError::InvalidReason.into());
        }
        if let Some(clause) = &reason {
            validate_reason_source(&checked, clause, control)?;
        }
        #[cfg(feature = "proofs")]
        let proof = if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
            match &reason {
                Some(clause)
                    if matches!(
                        clause.id(),
                        SatClauseId::Learned(_) | SatClauseId::DelayedTheory(_)
                    ) =>
                {
                    let store = proofs.ok_or(EvidenceError::InvalidReason)?;
                    let retained = match control {
                        Some(control) => store
                            .retain_checked_controlled(clause, &checked, control)
                            .map_err(|failure| match failure {
                                ProducerFailure::Invalid(_) => {
                                    ProducerFailure::Invalid(EvidenceError::InvalidReason)
                                }
                                ProducerFailure::Stopped(reason) => {
                                    ProducerFailure::Stopped(reason)
                                }
                            })?,
                        None => store
                            .retain_checked(clause, &checked)
                            .map_err(|_| EvidenceError::InvalidReason)?,
                    };
                    Some(retained)
                }
                _ => None,
            }
        } else {
            None
        };
        retained.push((
            reason,
            #[cfg(feature = "proofs")]
            proof,
        ));
    }

    let mut witnesses = HashMap::new();
    let mut causes = BTreeMap::new();
    let mut previous_id = None;
    for owned in &evidence.witnesses {
        poll(control)?;
        let id = owned.witness.id;
        if previous_id.is_some_and(|previous: WitnessId| {
            !id.same_closure(previous) || id.index() <= previous.index()
        }) || witnesses.contains_key(&id)
        {
            return Err(EvidenceError::InvalidWitness.into());
        }
        validate_witness(
            snapshot,
            &checked,
            prefix,
            owned,
            &witnesses,
            &mut causes,
            control,
        )?;
        witnesses.insert(id, owned.clone());
        previous_id = Some(id);
    }
    let mut required = HashSet::new();
    for path in &evidence.paths {
        poll(control)?;
        check_root_path(path, &witnesses, control)?;
        collect_required(path, &witnesses, &mut required, control)?;
    }
    if required.len() != witnesses.len() {
        return Err(EvidenceError::UnusedWitness.into());
    }
    let disequality = evidence
        .disequality_origin
        .map(|origin| {
            let pair = validate_equality_origin(&checked, prefix, origin, true)?;
            record_cause(&mut causes, origin)?;
            Ok::<_, EvidenceError>((pair.0, pair.1, origin))
        })
        .transpose()?;
    for &truth in &evidence.truth_origins {
        poll(control)?;
        validate_truth_origin(snapshot, &checked, prefix, truth)?;
        record_cause(&mut causes, truth.origin)?;
    }
    let mut premises = Vec::with_capacity(causes.len());
    for (index, origin) in causes {
        poll(control)?;
        premises.push(CheckedPremise {
            origin,
            reason: retained[index].0.clone(),
            #[cfg(feature = "proofs")]
            proof: retained[index].1.clone(),
        });
    }
    let mut paths = Vec::with_capacity(evidence.paths.len());
    for path in &evidence.paths {
        poll(control)?;
        let mut checked_path = Vec::with_capacity(path.len());
        for id in path {
            poll(control)?;
            checked_path.push(*id);
        }
        paths.push(checked_path);
    }
    poll(control)?;
    Ok(CheckedTheoryEvidence {
        checked,
        prefix: Arc::clone(prefix),
        paths,
        witnesses,
        disequality,
        truths: evidence.truth_origins.clone(),
        premises,
    })
}

fn poll_stop(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

fn same_owned_witness(
    left: &OwnedWitness,
    right: &OwnedWitness,
    control: Option<&CheckControl>,
) -> Result<bool, StopReason> {
    if left.equality_origin != right.equality_origin
        || left.boolean_origins != right.boolean_origins
        || left.witness.id != right.witness.id
        || left.witness.left != right.witness.left
        || left.witness.right != right.witness.right
    {
        return Ok(false);
    }
    match (&left.witness.kind, &right.witness.kind) {
        (WitnessKind::Explicit, WitnessKind::Explicit) => Ok(true),
        (WitnessKind::BooleanValue { value: left }, WitnessKind::BooleanValue { value: right }) => {
            Ok(left == right)
        }
        (
            WitnessKind::Congruence {
                declaration: left_decl,
                arguments: left_args,
            },
            WitnessKind::Congruence {
                declaration: right_decl,
                arguments: right_args,
            },
        ) => {
            if left_decl != right_decl || left_args.len() != right_args.len() {
                return Ok(false);
            }
            for (left, right) in left_args.iter().zip(right_args) {
                poll_stop(control)?;
                if left.left != right.left
                    || left.right != right.right
                    || left.prior_path.len() != right.prior_path.len()
                {
                    return Ok(false);
                }
                for (left, right) in left.prior_path.iter().zip(&right.prior_path) {
                    poll_stop(control)?;
                    if left != right {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    poll_stop(control).map_err(ProducerFailure::Stopped)
}

fn unbounded_error<E>(failure: ProducerFailure<E>) -> E {
    match failure {
        ProducerFailure::Invalid(error) => error,
        ProducerFailure::Stopped(_) => unreachable!("unbounded operation cannot stop"),
    }
}

fn validate_reason_source(
    checked: &CheckedEncoding,
    reason: &RetainedClause,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<EvidenceError>> {
    poll(control)?;
    match reason.id() {
        SatClauseId::Source(id) => {
            let source = reason.source().ok_or(EvidenceError::InvalidReason)?;
            let position = checked
                .source_position(id)
                .ok_or(EvidenceError::InvalidReason)?;
            let expected = checked
                .encoding()
                .clauses()
                .get(position)
                .ok_or(EvidenceError::InvalidReason)?;
            if source.id != expected.id || source.literals.len() != expected.literals.len() {
                return Err(EvidenceError::InvalidReason.into());
            }
            for (actual, expected) in source.literals.iter().zip(&expected.literals) {
                poll(control)?;
                if actual != expected {
                    return Err(EvidenceError::InvalidReason.into());
                }
            }
            #[cfg(feature = "proofs")]
            if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
                let origins = checked
                    .checked_origins()
                    .ok_or(EvidenceError::InvalidReason)?;
                let origin = origins.get(position).copied();
                if origin != Some(id) || reason.proof_source() != Some(id) {
                    return Err(EvidenceError::InvalidReason.into());
                }
            }
        }
        SatClauseId::Learned(_) => {
            if !reason.is_checked_learned() {
                return Err(EvidenceError::InvalidReason.into());
            }
        }
        SatClauseId::DelayedTheory(_) => match control {
            Some(control) => crate::conflict::authenticate_premise_controlled(
                checked, reason, control,
            )
            .map_err(|failure| match failure {
                ProducerFailure::Invalid(_) => EvidenceError::InvalidReason.into(),
                ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            })?,
            None => crate::conflict::authenticate_premise(checked, reason)
                .map_err(|_| EvidenceError::InvalidReason)?,
        },
    }
    Ok(())
}

fn validate_witness(
    snapshot: &QuerySnapshot,
    checked: &CheckedEncoding,
    prefix: &FrozenPrefix,
    owned: &OwnedWitness,
    earlier: &HashMap<WitnessId, OwnedWitness>,
    causes: &mut BTreeMap<usize, EventOrigin>,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<EvidenceError>> {
    poll(control)?;
    let witness = &owned.witness;
    same_sort(snapshot, witness.left, witness.right)?;
    match &witness.kind {
        WitnessKind::Explicit => {
            if owned.boolean_origins.is_some() {
                return Err(EvidenceError::InvalidWitness.into());
            }
            let origin = owned.equality_origin.ok_or(EvidenceError::InvalidWitness)?;
            let pair = validate_equality_origin(checked, prefix, origin, false)?;
            if canonical(witness.left, witness.right) != pair {
                return Err(EvidenceError::InvalidWitness.into());
            }
            record_cause(causes, origin)?;
        }
        WitnessKind::BooleanValue { value } => {
            if owned.equality_origin.is_some() {
                return Err(EvidenceError::InvalidWitness.into());
            }
            let (left, right) = owned.boolean_origins.ok_or(EvidenceError::InvalidWitness)?;
            if left.term != witness.left
                || right.term != witness.right
                || left.value != *value
                || right.value != *value
            {
                return Err(EvidenceError::InvalidWitness.into());
            }
            validate_truth_origin(snapshot, checked, prefix, left)?;
            validate_truth_origin(snapshot, checked, prefix, right)?;
            record_cause(causes, left.origin)?;
            record_cause(causes, right.origin)?;
        }
        WitnessKind::Congruence {
            declaration,
            arguments,
        } => {
            if owned.equality_origin.is_some() || owned.boolean_origins.is_some() {
                return Err(EvidenceError::InvalidWitness.into());
            }
            let left = snapshot
                .term(witness.left)
                .ok_or(EvidenceError::AbsentTerm)?;
            let right = snapshot
                .term(witness.right)
                .ok_or(EvidenceError::AbsentTerm)?;
            if left.operator != Operator::Apply(*declaration)
                || right.operator != Operator::Apply(*declaration)
            {
                return Err(EvidenceError::InvalidDeclaration.into());
            }
            let signature = snapshot
                .declaration(*declaration)
                .ok_or(EvidenceError::InvalidDeclaration)?;
            if signature.result != left.sort
                || signature.result != right.sort
                || signature.arguments.len() != arguments.len()
                || left.arguments.len() != arguments.len()
                || right.arguments.len() != arguments.len()
            {
                return Err(EvidenceError::InvalidDeclaration.into());
            }
            for (index, argument) in arguments.iter().enumerate() {
                poll(control)?;
                if argument.left != left.arguments[index]
                    || argument.right != right.arguments[index]
                    || snapshot
                        .term(argument.left)
                        .ok_or(EvidenceError::AbsentTerm)?
                        .sort
                        != signature.arguments[index]
                    || snapshot
                        .term(argument.right)
                        .ok_or(EvidenceError::AbsentTerm)?
                        .sort
                        != signature.arguments[index]
                {
                    return Err(EvidenceError::InvalidDeclaration.into());
                }
                for prior in &argument.prior_path {
                    poll(control)?;
                    if !prior.same_closure(witness.id) || prior.index() >= witness.id.index() {
                        return Err(EvidenceError::InvalidWitness.into());
                    }
                }
                let end = path_end(argument.left, &argument.prior_path, earlier, control)?;
                if end != argument.right {
                    return Err(EvidenceError::InvalidPath.into());
                }
            }
        }
    }
    Ok(())
}

fn same_sort(snapshot: &QuerySnapshot, left: Term, right: Term) -> Result<(), EvidenceError> {
    let first = snapshot.term(left).ok_or(EvidenceError::AbsentTerm)?.sort;
    let second = snapshot.term(right).ok_or(EvidenceError::AbsentTerm)?.sort;
    if first != second || snapshot.sort(first).is_none() {
        return Err(EvidenceError::SortMismatch);
    }
    Ok(())
}

fn validate_truth_origin(
    snapshot: &QuerySnapshot,
    checked: &CheckedEncoding,
    prefix: &FrozenPrefix,
    truth: TruthOrigin,
) -> Result<(), EvidenceError> {
    validate_origin(prefix, truth.origin)?;
    let sort = snapshot
        .term(truth.term)
        .ok_or(EvidenceError::AbsentTerm)?
        .sort;
    if snapshot
        .sort(sort)
        .ok_or(EvidenceError::AbsentTerm)?
        .name
        .is_some()
    {
        return Err(EvidenceError::SortMismatch);
    }
    let mapped = checked
        .encoding()
        .term_literal(truth.term)
        .ok_or(EvidenceError::UnencodedPremise)?;
    if mapped.variable != truth.origin.event.literal.variable
        || truth.value != (mapped.negated == truth.origin.event.literal.negated)
    {
        return Err(EvidenceError::InvalidOrigin);
    }
    Ok(())
}

fn validate_equality_origin(
    checked: &CheckedEncoding,
    prefix: &FrozenPrefix,
    origin: EventOrigin,
    negative: bool,
) -> Result<(Term, Term), EvidenceError> {
    validate_origin(prefix, origin)?;
    if origin.event.literal.negated != negative {
        return Err(EvidenceError::InvalidOrigin);
    }
    let Variable::Theory(TheoryAtom::Equality(left, right)) = origin.event.literal.variable else {
        return Err(EvidenceError::UnencodedPremise);
    };
    if canonical(left, right) != (left, right)
        || !checked
            .encoding()
            .theory_atoms()
            .contains(&TheoryAtom::Equality(left, right))
    {
        return Err(EvidenceError::UnencodedPremise);
    }
    same_sort(checked.encoding().snapshot(), left, right)?;
    Ok((left, right))
}

fn validate_origin(prefix: &FrozenPrefix, origin: EventOrigin) -> Result<(), EvidenceError> {
    if !prefix.contains_origin(origin) {
        return Err(EvidenceError::InvalidOrigin);
    }
    Ok(())
}

fn record_cause(
    causes: &mut BTreeMap<usize, EventOrigin>,
    origin: EventOrigin,
) -> Result<(), EvidenceError> {
    if causes
        .insert(origin.index, origin)
        .is_some_and(|old| old != origin)
    {
        return Err(EvidenceError::InvalidOrigin);
    }
    Ok(())
}

fn canonical(left: Term, right: Term) -> (Term, Term) {
    if left.identity_key() <= right.identity_key() {
        (left, right)
    } else {
        (right, left)
    }
}

fn path_end(
    start: Term,
    path: &[WitnessId],
    witnesses: &HashMap<WitnessId, OwnedWitness>,
    control: Option<&CheckControl>,
) -> Result<Term, ProducerFailure<EvidenceError>> {
    let mut cursor = start;
    let mut seen = HashSet::new();
    for id in path {
        poll(control)?;
        if !seen.insert(*id) {
            return Err(EvidenceError::InvalidPath.into());
        }
        let witness = &witnesses.get(id).ok_or(EvidenceError::InvalidPath)?.witness;
        cursor = if cursor == witness.left {
            witness.right
        } else if cursor == witness.right {
            witness.left
        } else {
            return Err(EvidenceError::InvalidPath.into());
        };
    }
    Ok(cursor)
}

fn check_root_path(
    path: &[WitnessId],
    witnesses: &HashMap<WitnessId, OwnedWitness>,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<EvidenceError>> {
    poll(control)?;
    let Some(first) = path.first() else {
        return Ok(());
    };
    let witness = &witnesses
        .get(first)
        .ok_or(EvidenceError::InvalidPath)?
        .witness;
    match path_end(witness.left, path, witnesses, control) {
        Ok(_) => Ok(()),
        Err(ProducerFailure::Stopped(reason)) => Err(ProducerFailure::Stopped(reason)),
        Err(ProducerFailure::Invalid(_)) => {
            path_end(witness.right, path, witnesses, control).map(|_| ())
        }
    }
}

fn collect_required(
    path: &[WitnessId],
    witnesses: &HashMap<WitnessId, OwnedWitness>,
    required: &mut HashSet<WitnessId>,
    control: Option<&CheckControl>,
) -> Result<(), ProducerFailure<EvidenceError>> {
    let mut pending: Vec<_> = path.iter().rev().copied().collect();
    while let Some(id) = pending.pop() {
        poll(control)?;
        if !required.insert(id) {
            continue;
        }
        let witness = witnesses.get(&id).ok_or(EvidenceError::InvalidPath)?;
        if let WitnessKind::Congruence { arguments, .. } = &witness.witness.kind {
            for argument in arguments.iter().rev() {
                poll(control)?;
                for prior in argument.prior_path.iter().rev() {
                    poll(control)?;
                    pending.push(*prior);
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::encoding::{Clause, ClauseId, Encoding};
    use crate::encoding_check::check;
    use crate::query::{CheckLimits, ProofMode, SessionConfig};
    use crate::session::Session;
    use crate::term::{Sort, Term};
    use crate::theory_trail::{EqualityUpdate, TheoryTrail};

    fn constant(session: &mut Session, name: &str, sort: Sort) -> Term {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn equality(session: &mut Session, left: Term, right: Term) -> Term {
        session.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn checked(session: &mut Session) -> Arc<CheckedEncoding> {
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        )
    }

    fn assign(trail: &mut TheoryTrail, kernel: &mut SatKernel, literal: Literal) -> EqualityUpdate {
        kernel.new_level();
        trail.sync_levels(kernel).unwrap();
        kernel.assign_decision(literal).unwrap();
        let event = *kernel.trail().last().unwrap();
        trail.on_assignment(kernel, event).unwrap()
    }

    fn literal(checked: &CheckedEncoding, term: Term, negated: bool) -> Literal {
        let mut literal = checked.encoding().term_literal(term).unwrap();
        literal.negated = negated;
        literal
    }

    fn ticking_control(stop_at: u64, ticks: Rc<Cell<u64>>) -> CheckControl {
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(stop_at)),
                ..CheckLimits::default()
            },
            move || {
                let tick = ticks.get() + 1;
                ticks.set(tick);
                Duration::from_nanos(tick)
            },
        )
    }

    #[cfg(feature = "proofs")]
    fn forged_source(id: ClauseId, source: Clause) -> RetainedClause {
        RetainedClause::forged_source_for_test(id, source, Some(id))
    }

    #[cfg(not(feature = "proofs"))]
    fn forged_source(id: ClauseId, source: Clause) -> RetainedClause {
        RetainedClause::forged_source_for_test(id, source)
    }

    #[test]
    fn controlled_evidence_stops_inside_prefix_witness_and_path_walks() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let terms: Vec<_> = (0..5)
            .map(|index| constant(&mut session, &format!("c{index}"), u))
            .collect();
        let adjacent: Vec<_> = terms
            .windows(2)
            .map(|pair| equality(&mut session, pair[0], pair[1]))
            .collect();
        let target = equality(&mut session, terms[0], terms[4]);
        for term in adjacent.iter().copied().chain([target]) {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut update = None;
        for term in adjacent {
            update = Some(assign(
                &mut trail,
                &mut kernel,
                literal(&checked, term, false),
            ));
        }
        let update = update.unwrap();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == literal(&checked, target, false))
            .unwrap();
        assert_eq!(claim.evidence.prefix.events().len(), 4);
        assert!(claim.evidence.witnesses.len() >= 4);
        assert!(claim.evidence.paths[0].len() >= 4);

        let complete_ticks = Rc::new(Cell::new(0));
        let complete = ticking_control(u64::MAX, Rc::clone(&complete_ticks));
        let authenticated =
            check_evidence_controlled(Arc::clone(&checked), &kernel, &claim.evidence, &complete)
                .unwrap();
        assert!(complete_ticks.get() > 2 * claim.evidence.prefix.events().len() as u64 + 4);
        let prefix_ticks = Rc::new(Cell::new(0));
        let prefix_stop = ticking_control(3, Rc::clone(&prefix_ticks));
        assert!(matches!(
            check_evidence_controlled(Arc::clone(&checked), &kernel, &claim.evidence, &prefix_stop),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(prefix_ticks.get(), 3);
        let mut prefix_only = claim.evidence.clone();
        prefix_only.witnesses.clear();
        prefix_only.paths.clear();
        let prefix_only_ticks = Rc::new(Cell::new(0));
        let prefix_only_control = ticking_control(u64::MAX, Rc::clone(&prefix_only_ticks));
        check_evidence_controlled(
            Arc::clone(&checked),
            &kernel,
            &prefix_only,
            &prefix_only_control,
        )
        .unwrap();
        let witness_ticks = Rc::new(Cell::new(0));
        let witness_stop = ticking_control(prefix_only_ticks.get() + 1, Rc::clone(&witness_ticks));
        assert!(matches!(
            check_evidence_controlled(
                Arc::clone(&checked),
                &kernel,
                &claim.evidence,
                &witness_stop
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert!(witness_ticks.get() > prefix_only_ticks.get());

        let path_ticks = Rc::new(Cell::new(0));
        let path_stop = ticking_control(3, Rc::clone(&path_ticks));
        assert_eq!(
            authenticated.path_connects_controlled(0, terms[0], terms[4], &path_stop),
            Err(StopReason::TimedOut)
        );
        assert_eq!(path_ticks.get(), 3);

        let mut forged = claim.evidence.clone();
        let mut events = forged.prefix.events().to_vec();
        events[0].level += 1;
        forged.prefix = Arc::new(forged.prefix.with_events(events));
        assert!(matches!(
            check_evidence_controlled(Arc::clone(&checked), &kernel, &forged, &complete),
            Err(ProducerFailure::Invalid(EvidenceError::WrongPrefix))
        ));
    }

    #[test]
    fn checked_boolean_uf_evidence_survives_rollback_but_stale_prefix_is_rejected() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let fpa = session.apply(f, &[pa]).unwrap();
        let ftrue = session.apply(f, &[truth]).unwrap();
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fpa, ftrue);
        for term in [ab, pb, target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        let update = assign(&mut trail, &mut kernel, literal(&checked, truth, false));
        let consequence = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, target, false))
            .unwrap();
        let evidence = consequence.evidence.clone();
        let token = check_evidence(Arc::clone(&checked), &kernel, &evidence).unwrap();
        assert_eq!(token.prefix().events().len(), 3);
        assert!(!token.paths().is_empty());
        assert!(token
            .checked()
            .encoding()
            .snapshot()
            .same_capture(checked.encoding().snapshot()));
        assert!(token
            .premises()
            .iter()
            .any(|premise| premise.origin().index == 2));
        assert!(token
            .premises()
            .iter()
            .all(|premise| premise.reason().is_none()));
        let mut altered = evidence.prefix.events().to_vec();
        altered[0].level += 1;
        let mut forged = evidence.clone();
        forged.prefix = Arc::new(evidence.prefix.with_events(altered));
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::WrongPrefix)
        ));
        let mut altered = evidence.prefix.events().to_vec();
        altered[0].literal.negated = !altered[0].literal.negated;
        let mut forged = evidence.clone();
        forged.prefix = Arc::new(evidence.prefix.with_events(altered));
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::WrongPrefix)
        ));
        let mut altered = evidence.prefix.events().to_vec();
        altered[0].reason = Some(SatClauseId::Learned(999));
        let mut forged = evidence.clone();
        forged.prefix = Arc::new(evidence.prefix.with_events(altered));
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::WrongPrefix)
        ));
        let mut altered = evidence.prefix.events().to_vec();
        altered[0].occurrence = altered[1].occurrence;
        let mut forged = evidence.clone();
        forged.prefix = Arc::new(evidence.prefix.with_events(altered));
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::WrongPrefix)
        ));
        let other = SatKernel::new(&checked);
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &other, &evidence),
            Err(EvidenceError::WrongKernel)
        ));
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_eq!(token.prefix().events().len(), 3);
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        assign(&mut trail, &mut kernel, literal(&checked, truth, false));
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &evidence),
            Err(EvidenceError::WrongPrefix)
        ));
    }

    #[test]
    fn altered_witness_origins_and_dag_are_rejected() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fa, fb);
        session.assert(ab, None).unwrap();
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let evidence = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, target, false))
            .unwrap()
            .evidence
            .clone();
        check_evidence(Arc::clone(&checked), &kernel, &evidence).unwrap();

        let mut changed = evidence.clone();
        let explicit = changed
            .witnesses
            .iter_mut()
            .find(|owned| matches!(owned.witness.kind, WitnessKind::Explicit))
            .unwrap();
        explicit.equality_origin.as_mut().unwrap().index += 1;
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &changed),
            Err(EvidenceError::InvalidOrigin)
        ));

        let mut changed = evidence.clone();
        let congruence = changed
            .witnesses
            .iter_mut()
            .find(|owned| matches!(owned.witness.kind, WitnessKind::Congruence { .. }))
            .unwrap();
        if let WitnessKind::Congruence { arguments, .. } = &mut congruence.witness.kind {
            arguments[0].prior_path.clear();
        }
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &changed),
            Err(EvidenceError::InvalidPath)
        ));

        let mut changed = evidence.clone();
        let congruence = changed
            .witnesses
            .iter_mut()
            .find(|owned| matches!(owned.witness.kind, WitnessKind::Congruence { .. }))
            .unwrap();
        if let WitnessKind::Congruence { arguments, .. } = &mut congruence.witness.kind {
            arguments[0].prior_path.push(congruence.witness.id);
        }
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &changed),
            Err(EvidenceError::InvalidWitness)
        ));

        let mut changed = evidence.clone();
        let congruence = changed
            .witnesses
            .iter_mut()
            .find(|owned| matches!(owned.witness.kind, WitnessKind::Congruence { .. }))
            .unwrap();
        if let WitnessKind::Congruence { declaration, .. } = &mut congruence.witness.kind {
            *declaration = session.declare("alien", &[u], u).unwrap();
        }
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &changed),
            Err(EvidenceError::InvalidDeclaration)
        ));

        let mut changed = evidence.clone();
        changed.witnesses.pop();
        assert!(check_evidence(Arc::clone(&checked), &kernel, &changed).is_err());

        let fresh = self::checked(&mut session);
        assert!(matches!(
            check_evidence(fresh, &kernel, &evidence),
            Err(EvidenceError::WrongCapture)
        ));
    }

    #[test]
    fn same_occurrence_aliases_and_checked_definitions_are_valid() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let ab = equality(&mut session, a, b);
        let ba = equality(&mut session, b, a);
        let boolean = session.bool_sort();
        let f = session.declare("f", &[boolean], u).unwrap();
        let fab = session.apply(f, &[ab]).unwrap();
        let fba = session.apply(f, &[ba]).unwrap();
        let target = equality(&mut session, fab, fba);
        let truth = session.bool_const(true).unwrap();
        let conjunction = session.construct(Operator::And, &[ab, truth]).unwrap();
        let fconjunction = session.apply(f, &[conjunction]).unwrap();
        let target2 = equality(&mut session, fab, fconjunction);
        session.assert(target, None).unwrap();
        session.assert(target2, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let candidate = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, target, false))
            .unwrap();
        let token = check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
        assert_eq!(token.premises().len(), 1);
        assert!(token.witness(candidate.evidence.paths[0][0]).is_some());
        let truth_update = assign(&mut trail, &mut kernel, literal(&checked, truth, false));
        let definition_update = assign(
            &mut trail,
            &mut kernel,
            literal(&checked, conjunction, false),
        );
        let candidate = definition_update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, target2, false))
            .unwrap();
        let token = check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
        assert!(token
            .premises()
            .iter()
            .any(|premise| premise.literal().variable == Variable::Definition(conjunction)));
        assert!(truth_update.conflict.is_none());

        let mut changed = candidate.evidence.clone();
        let source = changed
            .witnesses
            .iter_mut()
            .find_map(|owned| owned.boolean_origins.as_mut())
            .unwrap();
        source.0.value = false;
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &changed),
            Err(EvidenceError::InvalidWitness)
        ));

        let mut changed = candidate.evidence.clone();
        let source = changed
            .witnesses
            .iter_mut()
            .find_map(|owned| owned.boolean_origins.as_mut())
            .unwrap();
        source.0.term = session.bool_const(false).unwrap();
        assert!(check_evidence(Arc::clone(&checked), &kernel, &changed).is_err());
    }

    #[test]
    fn root_source_reason_is_retained_and_validated() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: if cfg!(feature = "proofs") {
                ProofMode::Enabled
            } else {
                ProofMode::Disabled
            },
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let reflexive = equality(&mut session, a, a);
        let truth = session.bool_const(true).unwrap();
        session.assert(reflexive, None).unwrap();
        session.assert(truth, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        for event in kernel.trail() {
            trail.on_assignment(&kernel, event).unwrap();
        }
        let candidate = trail
            .discover()
            .consequences
            .into_iter()
            .find(|item| item.literal == literal(&checked, reflexive, false))
            .unwrap();
        let token = check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
        assert!(token
            .prefix()
            .events()
            .iter()
            .any(|event| event.reason.is_some()));
        assert!(token.premises().is_empty());
    }

    #[test]
    fn reordered_source_reasons_authenticate_in_each_available_proof_mode() {
        let modes = if cfg!(feature = "proofs") {
            vec![ProofMode::Disabled, ProofMode::Enabled]
        } else {
            vec![ProofMode::Disabled]
        };
        for mode in modes {
            let mut session = Session::try_with_config(SessionConfig {
                proof_mode: mode,
                ..SessionConfig::default()
            })
            .unwrap();
            let truth = session.bool_const(true).unwrap();
            session.assert(truth, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let mut encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
            encoding.clauses.reverse();
            let checked = check(encoding, &snapshot).unwrap();
            let kernel = SatKernel::new(&checked);
            for clause in checked.encoding().clauses() {
                let reason = kernel
                    .retain_clause(SatClauseId::Source(clause.id))
                    .unwrap();
                validate_reason_source(&checked, &reason, None).unwrap();
            }
        }
    }

    #[test]
    fn source_reason_checks_missing_id_and_recovers_after_literal_stop() {
        let mut session = Session::new();
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        let first_snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let first = check(
            Encoding::from_snapshot(first_snapshot.clone()).unwrap(),
            &first_snapshot,
        )
        .unwrap();

        session.assert(truth, None).unwrap();
        let second_snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let second = check(
            Encoding::from_snapshot(second_snapshot.clone()).unwrap(),
            &second_snapshot,
        )
        .unwrap();
        let kernel = SatKernel::new(&second);
        let new_clause = second
            .encoding()
            .clauses()
            .iter()
            .find(|clause| first.source_position(clause.id).is_none())
            .unwrap();
        let missing = kernel
            .retain_clause(SatClauseId::Source(new_clause.id))
            .unwrap();
        assert!(matches!(
            validate_reason_source(&first, &missing, None),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));

        let two_literals = second
            .encoding()
            .clauses()
            .iter()
            .find(|clause| clause.literals.len() >= 2)
            .unwrap();
        let reason = kernel
            .retain_clause(SatClauseId::Source(two_literals.id))
            .unwrap();
        let ticks = Rc::new(Cell::new(0));
        let stop = ticking_control(2, Rc::clone(&ticks));
        assert!(matches!(
            validate_reason_source(&second, &reason, Some(&stop)),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(ticks.get(), 2);
        validate_reason_source(
            &second,
            &reason,
            Some(&CheckControl::new(&CheckLimits::default())),
        )
        .unwrap();
    }

    #[test]
    fn source_reason_rejects_forged_id_and_literals() {
        let mut session = Session::new();
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        session.assert(truth, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let checked = check(
            Encoding::from_snapshot(snapshot.clone()).unwrap(),
            &snapshot,
        )
        .unwrap();
        let source = checked
            .encoding()
            .clauses()
            .iter()
            .find(|clause| clause.literals.len() >= 2)
            .unwrap();
        let other = checked
            .encoding()
            .clauses()
            .iter()
            .find(|clause| clause.id != source.id)
            .unwrap();

        let wrong_id = forged_source(source.id, other.clone());
        assert!(matches!(
            validate_reason_source(&checked, &wrong_id, None),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));

        let mut wrong_literals = source.clone();
        wrong_literals.literals[0].negated ^= true;
        assert!(matches!(
            validate_reason_source(&checked, &forged_source(source.id, wrong_literals), None,),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));

        let mut missing_literal = source.clone();
        missing_literal.literals.pop();
        assert!(matches!(
            validate_reason_source(&checked, &forged_source(source.id, missing_literal), None,),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_enabled_source_reason_checks_proof_source_and_origin() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let truth = session.bool_const(true).unwrap();
        session.assert(truth, None).unwrap();
        session.assert(truth, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        encoding.clauses.reverse();
        let mut checked = check(encoding, &snapshot).unwrap();
        let source = checked.encoding().clauses()[0].clone();
        let other = checked.encoding().clauses()[1].id;

        let wrong_proof = RetainedClause::forged_source_for_test(source.id, source.clone(), None);
        assert!(matches!(
            validate_reason_source(&checked, &wrong_proof, None),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));
        let valid = forged_source(source.id, source.clone());
        validate_reason_source(&checked, &valid, None).unwrap();
        checked.set_origin_for_test(0, other);
        assert!(matches!(
            validate_reason_source(&checked, &valid, None),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));
    }

    #[test]
    fn source_reason_ancestry_is_owned_for_boolean_premise() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: if cfg!(feature = "proofs") {
                ProofMode::Enabled
            } else {
                ProofMode::Disabled
            },
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let truth = session.bool_const(true).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let ftrue = session.apply(f, &[truth]).unwrap();
        let fpa = session.apply(f, &[pa]).unwrap();
        let target = equality(&mut session, ftrue, fpa);
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        for event in kernel.trail() {
            trail.on_assignment(&kernel, event).unwrap();
        }
        let update = assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        let candidate = update
            .consequences
            .iter()
            .find(|item| item.literal == literal(&checked, target, false))
            .unwrap();
        let token = check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
        let source = token
            .premises()
            .iter()
            .find(|premise| premise.literal() == literal(&checked, truth, false))
            .unwrap();
        let retained = source.reason().unwrap();
        assert!(matches!(retained.id(), SatClauseId::Source(_)));
        #[cfg(feature = "proofs")]
        assert!(retained.proof_source().is_some());
    }

    #[test]
    fn untrusted_delayed_theory_reason_is_rejected() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fa, fb);
        session.assert(ab, None).unwrap();
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        kernel.insert_test_clause(
            SatClauseId::DelayedTheory(0),
            vec![literal(&checked, ab, false)],
        );
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        for event in kernel.trail() {
            trail.on_assignment(&kernel, event).unwrap();
        }
        let candidate = trail
            .discover()
            .consequences
            .into_iter()
            .find(|item| item.literal == literal(&checked, target, false))
            .unwrap();
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence),
            Err(EvidenceError::InvalidReason)
        ));
    }

    #[test]
    fn generated_boolean_uf_evidence_authenticates_each_prefix() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsehood = session.bool_const(false).unwrap();
        let ab = equality(&mut session, a, b);
        let aa = equality(&mut session, a, a);
        let fpa = session.apply(f, &[pa]).unwrap();
        let fpb = session.apply(f, &[pb]).unwrap();
        let ftrue = session.apply(f, &[truth]).unwrap();
        let ffalse = session.apply(f, &[falsehood]).unwrap();
        let first = equality(&mut session, fpa, ftrue);
        let second = equality(&mut session, fpb, ffalse);
        for term in [aa, ab, first, second] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let assigned = [ab, pa, pb, truth, falsehood];
        for seed in 1u64..=24 {
            let mut bits = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let values = [bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, true, false];
            let mut order = [0usize, 1, 2, 3, 4];
            for index in (1..order.len()).rev() {
                bits = bits.wrapping_mul(6364136223846793005).wrapping_add(1);
                order.swap(index, (bits as usize) % (index + 1));
            }
            let mut kernel = SatKernel::new(&checked);
            let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
            for candidate in trail.discover().consequences {
                check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
            }
            for choice in order {
                let update = assign(
                    &mut trail,
                    &mut kernel,
                    literal(&checked, assigned[choice], !values[choice]),
                );
                for candidate in &update.consequences {
                    check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
                }
                if let Some(conflict) = update.conflict {
                    check_evidence(Arc::clone(&checked), &kernel, &conflict.evidence).unwrap();
                    break;
                }
            }
            let removed = kernel.backtrack_to(0).unwrap();
            let update = trail.on_backtrack(&kernel, &removed).unwrap();
            for candidate in update.consequences {
                check_evidence(Arc::clone(&checked), &kernel, &candidate.evidence).unwrap();
            }
        }
    }

    #[test]
    fn disequality_and_opposite_truth_origins_reject_forgery() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let aa = equality(&mut session, a, a);
        let ab = equality(&mut session, a, b);
        for term in [aa, ab, pa, pb] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let conflict = assign(&mut trail, &mut kernel, literal(&checked, aa, true))
            .conflict
            .unwrap();
        check_evidence(Arc::clone(&checked), &kernel, &conflict.evidence).unwrap();
        let mut forged = conflict.evidence.clone();
        forged
            .disequality_origin
            .as_mut()
            .unwrap()
            .event
            .literal
            .negated = false;
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::InvalidOrigin)
        ));
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();

        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        assign(&mut trail, &mut kernel, literal(&checked, pb, true));
        let conflict = assign(&mut trail, &mut kernel, literal(&checked, ab, false))
            .conflict
            .unwrap();
        let token = check_evidence(Arc::clone(&checked), &kernel, &conflict.evidence).unwrap();
        assert_eq!(token.truths().len(), 2);
        let mut forged = conflict.evidence.clone();
        forged.truth_origins[0].value = forged.truth_origins[1].value;
        assert!(matches!(
            check_evidence(Arc::clone(&checked), &kernel, &forged),
            Err(EvidenceError::InvalidOrigin)
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn earliest_opposite_truth_conflict_authenticates_with_proofs() {
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let pc = session.apply(p, &[c]).unwrap();
        let bc = equality(&mut session, b, c);
        for term in [pa, pb, pc, bc] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let proofs = ProofStore::new(&checked).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        for (term, negated) in [(pa, false), (pb, true), (pc, false)] {
            assert!(
                assign(&mut trail, &mut kernel, literal(&checked, term, negated))
                    .conflict
                    .is_none()
            );
        }
        let conflict = assign(&mut trail, &mut kernel, literal(&checked, bc, false))
            .conflict
            .unwrap();
        assert_eq!(
            conflict.subject,
            crate::theory_trail::ConflictSubject::Boolean(pa, pb)
        );
        let token =
            check_evidence_with_proofs(Arc::clone(&checked), &kernel, &conflict.evidence, &proofs)
                .unwrap();
        assert_eq!(token.truths(), &conflict.evidence.truth_origins);
        let clause = crate::theory_clause::derive_conflict(token, &conflict).unwrap();
        assert_eq!(
            clause.inference(),
            crate::theory_clause::TheoryInference::BooleanConflict(pa, pb)
        );
        clause.check_certificate().unwrap();
    }

    #[test]
    fn non_boolean_ite_branch_reason_authenticates() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let condition = session.apply(p, &[a]).unwrap();
        let ite = session
            .construct(Operator::Ite, &[condition, a, b])
            .unwrap();
        let branch_equality = equality(&mut session, ite, a);
        let f = session.declare("f", &[u], u).unwrap();
        let f_ite = session.apply(f, &[ite]).unwrap();
        let f_a = session.apply(f, &[a]).unwrap();
        let target = equality(&mut session, f_ite, f_a);
        session.assert(branch_equality, None).unwrap();
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assign(&mut trail, &mut kernel, literal(&checked, condition, false));
        assert_eq!(kernel.propagate(), crate::sat::Propagation::FixedPoint);
        let mut consequence = None;
        for event in kernel.trail().into_iter().skip(1) {
            let update = trail.on_assignment(&kernel, event).unwrap();
            if event.literal == literal(&checked, branch_equality, false) {
                consequence = update
                    .consequences
                    .into_iter()
                    .find(|candidate| candidate.literal == literal(&checked, target, false));
            }
        }
        let evidence = consequence.unwrap().evidence;
        let token = check_evidence(Arc::clone(&checked), &kernel, &evidence).unwrap();
        assert!(token.premises().iter().any(|premise| {
            matches!(
                premise.reason().map(RetainedClause::id),
                Some(SatClauseId::Source(
                    crate::encoding::ClauseId::IteWitness { .. }
                ))
            )
        }));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn learned_premise_proof_survives_search_teardown() {
        use crate::search::{Search, SearchLimits, SearchOutcome};

        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let q = session.declare("q", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let qa = session.apply(q, &[a]).unwrap();
        let not_q = session.construct(Operator::Not, &[qa]).unwrap();
        let first = session.construct(Operator::Or, &[pa, qa]).unwrap();
        let second = session.construct(Operator::Or, &[pa, not_q]).unwrap();
        let root = session.construct(Operator::And, &[first, second]).unwrap();
        session.assert(root, None).unwrap();
        let checked = checked(&mut session);
        let mut search = Search::new(
            &checked,
            &[literal(&checked, pa, true)],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
        )
        .unwrap();
        assert!(matches!(search.run(), Ok(SearchOutcome::Candidate(_))));
        let trail = search.kernel().trail();
        let (index, event) = trail
            .iter()
            .copied()
            .enumerate()
            .find(|(_, event)| matches!(event.reason, Some(SatClauseId::Learned(_))))
            .expect("search learns a retained reason");
        let (&term, &mapped) = checked
            .encoding()
            .term_literals
            .iter()
            .find(|(_, mapped)| mapped.variable == event.literal.variable)
            .unwrap();
        let truth = TruthOrigin {
            term,
            value: event.literal.negated == mapped.negated,
            origin: EventOrigin { event, index },
        };
        let evidence = FrozenEvidence {
            prefix: Arc::new(FrozenPrefix::from_live(&checked, search.kernel())),
            paths: vec![Vec::new()],
            witnesses: Vec::new(),
            disequality_origin: None,
            truth_origins: vec![truth],
        };
        assert!(matches!(
            check_evidence(Arc::clone(&checked), search.kernel(), &evidence),
            Err(EvidenceError::InvalidReason)
        ));
        let token = check_evidence_with_proofs(
            search.checked_arc(),
            search.kernel(),
            &evidence,
            search.proof_store().unwrap(),
        )
        .unwrap();
        let premise = token
            .premises()
            .iter()
            .find(|premise| premise.origin().index == index)
            .unwrap();
        assert_eq!(premise.proof().unwrap().id(), event.reason.unwrap());
        let mut alien_session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let alien_checked = self::checked(&mut alien_session);
        let alien_store = ProofStore::new(&alien_checked).unwrap();
        let invalid_ticks = Rc::new(Cell::new(0));
        let invalid_control = ticking_control(u64::MAX, Rc::clone(&invalid_ticks));
        assert!(matches!(
            check_evidence_with_proofs_controlled(
                Arc::clone(&checked),
                search.kernel(),
                &evidence,
                &alien_store,
                &invalid_control,
            ),
            Err(ProducerFailure::Invalid(EvidenceError::InvalidReason))
        ));
        let retained_clause = search
            .kernel()
            .validated_reason(event.occurrence)
            .unwrap()
            .unwrap();
        let retained_ticks = Rc::new(Cell::new(0));
        let retained_control = ticking_control(u64::MAX, Rc::clone(&retained_ticks));
        search
            .proof_store()
            .unwrap()
            .retain_checked_controlled(&retained_clause, &checked, &retained_control)
            .unwrap();
        assert!(retained_ticks.get() > 6);
        let stop_at = invalid_ticks.get() + retained_ticks.get() / 2;
        let stop_ticks = Rc::new(Cell::new(0));
        let stop_control = ticking_control(stop_at, Rc::clone(&stop_ticks));
        assert!(matches!(
            check_evidence_with_proofs_controlled(
                Arc::clone(&checked),
                search.kernel(),
                &evidence,
                search.proof_store().unwrap(),
                &stop_control,
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(stop_ticks.get(), stop_at);
        let replayed = check_evidence_with_proofs_controlled(
            Arc::clone(&checked),
            search.kernel(),
            &evidence,
            search.proof_store().unwrap(),
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(
            replayed
                .premises()
                .iter()
                .find(|premise| premise.origin().index == index)
                .unwrap()
                .proof()
                .unwrap()
                .id(),
            event.reason.unwrap()
        );
        drop(search);
        drop(checked);
        assert!(token.premises()[0]
            .proof()
            .unwrap()
            .check(token.checked())
            .is_ok());
    }
}
