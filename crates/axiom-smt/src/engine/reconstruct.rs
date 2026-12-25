use std::borrow::Cow;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_CAPTURE_TAG: AtomicU64 = AtomicU64::new(1);

use crate::query::{QueryCaptureIdentity, QuerySnapshot};
use crate::term::{Operator, Sort};

use super::artifact::{
    AnswerArtifactId, AnswerLedgerIdentity, ArtifactError, CheckedArtifactLedger,
};
use super::ir::{IrId, IrIdPrefix};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AnswerSlotId(u32);

impl AnswerSlotId {
    pub(crate) fn from_index(index: usize) -> Self {
        Self(
            index
                .try_into()
                .expect("answer value count exceeds u32 identity space"),
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AnswerValue {
    Bool(bool),
    DomainElement { sort: Sort, ordinal: u32 },
}

impl AnswerValue {
    fn from_encoded(
        encoded: u32,
        sort: Sort,
        bool_sort: Sort,
        original: IrId,
    ) -> Result<Self, ArtifactError> {
        if sort == bool_sort {
            return match encoded {
                0 => Ok(Self::Bool(false)),
                1 => Ok(Self::Bool(true)),
                _ => Err(ArtifactError::ReconstructionSortMismatch(original)),
            };
        }
        Ok(Self::DomainElement {
            sort,
            ordinal: encoded,
        })
    }

    fn sort(self, bool_sort: Sort) -> Sort {
        match self {
            Self::Bool(_) => bool_sort,
            Self::DomainElement { sort, .. } => sort,
        }
    }

    fn encoded(self) -> u32 {
        match self {
            Self::Bool(value) => u32::from(value),
            Self::DomainElement { ordinal, .. } => ordinal,
        }
    }
}

#[allow(
    dead_code,
    reason = "General reconstruction passes also consume original and constant values."
)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ValueSource {
    Original(IrId),
    AnswerSlot(AnswerSlotId),
    Constant(AnswerValue),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DefinitionKind {
    Boolean,
    FreshIte {
        condition: IrId,
        then_value: IrId,
        otherwise: IrId,
    },
}

#[allow(
    dead_code,
    reason = "The log validates general preprocessing records beyond Boolean definitions."
)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ReconstructionRecord {
    Substitution {
        original: IrId,
        replacement: IrId,
        artifact: AnswerArtifactId,
    },
    Definition {
        original: IrId,
        value: ValueSource,
        kind: DefinitionKind,
        artifact: AnswerArtifactId,
    },
    AckermannApplication {
        original: IrId,
        arguments: Box<[IrId]>,
        value: ValueSource,
        artifact: AnswerArtifactId,
    },
    BitMapping {
        original: IrId,
        bits: Box<[ValueSource]>,
        value: ValueSource,
        artifact: AnswerArtifactId,
    },
    SkolemWitness {
        original: IrId,
        witness: ValueSource,
        artifact: AnswerArtifactId,
    },
}

impl ReconstructionRecord {
    fn original(&self) -> IrId {
        match self {
            Self::Substitution { original, .. }
            | Self::Definition { original, .. }
            | Self::AckermannApplication { original, .. }
            | Self::BitMapping { original, .. }
            | Self::SkolemWitness { original, .. } => *original,
        }
    }

    fn artifact(&self) -> AnswerArtifactId {
        match self {
            Self::Substitution { artifact, .. }
            | Self::Definition { artifact, .. }
            | Self::AckermannApplication { artifact, .. }
            | Self::BitMapping { artifact, .. }
            | Self::SkolemWitness { artifact, .. } => *artifact,
        }
    }

    fn source(&self) -> ValueSource {
        match self {
            Self::Substitution { replacement, .. } => ValueSource::Original(*replacement),
            Self::Definition { value, .. }
            | Self::AckermannApplication { value, .. }
            | Self::BitMapping { value, .. } => *value,
            Self::SkolemWitness { witness, .. } => *witness,
        }
    }
}

#[allow(
    dead_code,
    reason = "The log validates general preprocessing passes beyond Boolean encoding."
)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReconstructionPass {
    BooleanEncoding,
    FreshIte,
    Substitution,
    Ackermann,
    BitMapping,
    Skolemization,
}

#[derive(Debug)]
struct ReconstructionStep {
    pass: ReconstructionPass,
    records: ReconstructionRecords,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct BooleanDefinition {
    capture_tag: u64,
    slot: AnswerSlotId,
    artifact: AnswerArtifactId,
}

impl BooleanDefinition {
    pub(crate) fn new(
        log: &ReconstructionLog,
        slot: AnswerSlotId,
        artifact: AnswerArtifactId,
    ) -> Self {
        Self {
            capture_tag: log.capture_tag,
            slot,
            artifact,
        }
    }

    fn validate_capture(&self, capture_tag: u64) -> Result<(), ArtifactError> {
        if self.capture_tag != capture_tag {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct FreshIteDefinition {
    definition: BooleanDefinition,
    operands: [u32; 3],
}

impl FreshIteDefinition {
    pub(crate) fn new(
        log: &ReconstructionLog,
        slot: AnswerSlotId,
        operands: [u32; 3],
        artifact: AnswerArtifactId,
    ) -> Self {
        Self {
            definition: BooleanDefinition::new(log, slot, artifact),
            operands,
        }
    }
}

#[derive(Debug)]
enum ReconstructionRecords {
    General(Box<[ReconstructionRecord]>),
    Boolean {
        capture: QueryCaptureIdentity,
        records: Vec<BooleanDefinition>,
    },
    FreshIte {
        capture: QueryCaptureIdentity,
        records: Vec<FreshIteDefinition>,
    },
}

impl ReconstructionRecords {
    fn len(&self) -> usize {
        match self {
            Self::General(records) => records.len(),
            Self::Boolean { records, .. } => records.len(),
            Self::FreshIte { records, .. } => records.len(),
        }
    }

    fn validate_capture(
        &self,
        snapshot: &QuerySnapshot,
        pass: ReconstructionPass,
    ) -> Result<(), ArtifactError> {
        let (capture, expected) = match self {
            Self::General(_) => return Ok(()),
            Self::Boolean { capture, .. } => (capture, ReconstructionPass::BooleanEncoding),
            Self::FreshIte { capture, .. } => (capture, ReconstructionPass::FreshIte),
        };
        if !capture.same_capture(snapshot) || pass != expected {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        Ok(())
    }

    fn get(
        &self,
        index: usize,
        snapshot: &QuerySnapshot,
        capture_tag: u64,
    ) -> Result<Cow<'_, ReconstructionRecord>, ArtifactError> {
        let (definition, operands) = match self {
            Self::General(records) => return Ok(Cow::Borrowed(&records[index])),
            Self::Boolean { records, .. } => (records[index], None),
            Self::FreshIte { records, .. } => {
                let record = records[index];
                (record.definition, Some(record.operands))
            }
        };
        definition.validate_capture(capture_tag)?;
        let ids = snapshot
            .ir_query_ids()
            .ok_or(ArtifactError::MissingIrCapture)?;
        let id = |index: u32| {
            ids.get_at(index as usize)
                .ok_or(ArtifactError::UnknownAnswerSlot(index))
        };
        let original = id(definition.slot.0)?;
        let kind = match operands {
            Some([condition, then_value, otherwise]) => DefinitionKind::FreshIte {
                condition: id(condition)?,
                then_value: id(then_value)?,
                otherwise: id(otherwise)?,
            },
            None => DefinitionKind::Boolean,
        };
        Ok(Cow::Owned(ReconstructionRecord::Definition {
            original,
            value: ValueSource::AnswerSlot(definition.slot),
            kind,
            artifact: definition.artifact,
        }))
    }
}

#[derive(Clone, Copy, Debug)]
struct ProjectionRecord {
    original: IrId,
    slot: AnswerSlotId,
}

#[derive(Debug)]
struct ProjectionRun {
    end: usize,
    artifact: AnswerArtifactId,
}

#[derive(Debug)]
struct Projections {
    capture: QueryCaptureIdentity,
    runs: Vec<ProjectionRun>,
    term_count: usize,
}

#[derive(Clone, Copy, Debug, Default)]
struct ReplayEntry {
    projection: Option<AnswerSlotId>,
    definition: Option<ValueSource>,
    resolved: Option<AnswerValue>,
    state: u8,
    slot_claimed: bool,
    slot_sort: Option<Sort>,
}

#[derive(Debug)]
pub(crate) struct ReconstructionLog {
    capture_tag: u64,
    artifact_identity: Option<AnswerLedgerIdentity>,
    projections: Projections,
    steps: Vec<ReconstructionStep>,
}

impl ReconstructionLog {
    pub(crate) fn identity(snapshot: &QuerySnapshot) -> Self {
        let capture_tag = NEXT_CAPTURE_TAG
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |tag| {
                tag.checked_add(1)
            })
            .expect("reconstruction capture identity space exhausted");
        Self {
            capture_tag,
            artifact_identity: None,
            projections: Projections {
                capture: snapshot.capture_identity(),
                runs: Vec::new(),
                term_count: 0,
            },
            steps: Vec::with_capacity(2),
        }
    }

    pub(crate) fn for_artifacts(snapshot: &QuerySnapshot, identity: AnswerLedgerIdentity) -> Self {
        let mut log = Self::identity(snapshot);
        log.artifact_identity = Some(identity);
        log
    }

    fn validate_artifact_ledger(
        &self,
        artifacts: &CheckedArtifactLedger,
    ) -> Result<(), ArtifactError> {
        if self.artifact_identity == Some(artifacts.identity()) {
            Ok(())
        } else {
            Err(ArtifactError::AnswerContextMismatch)
        }
    }

    pub(crate) fn project_identity(&mut self, artifact: AnswerArtifactId) {
        self.artifact_identity.get_or_insert(artifact.identity());
        let Projections {
            runs, term_count, ..
        } = &mut self.projections;
        *term_count += 1;
        if let Some(run) = runs.last_mut().filter(|run| run.artifact == artifact) {
            run.end = *term_count;
        } else {
            runs.push(ProjectionRun {
                end: *term_count,
                artifact,
            });
        }
    }

    #[allow(
        dead_code,
        reason = "General preprocessing passes use this insertion path alongside compact definitions."
    )]
    pub(crate) fn push_pass(
        &mut self,
        pass: ReconstructionPass,
        records: Vec<ReconstructionRecord>,
    ) {
        if !records.is_empty() {
            self.steps.push(ReconstructionStep {
                pass,
                records: ReconstructionRecords::General(records.into_boxed_slice()),
            });
        }
    }

    pub(crate) fn push_definitions(
        &mut self,
        snapshot: &QuerySnapshot,
        booleans: Vec<BooleanDefinition>,
        fresh_ites: Vec<FreshIteDefinition>,
    ) {
        let capture = snapshot.capture_identity();
        if !booleans.is_empty() {
            self.steps.push(ReconstructionStep {
                pass: ReconstructionPass::BooleanEncoding,
                records: ReconstructionRecords::Boolean {
                    capture: capture.clone(),
                    records: booleans,
                },
            });
        }
        if !fresh_ites.is_empty() {
            self.steps.push(ReconstructionStep {
                pass: ReconstructionPass::FreshIte,
                records: ReconstructionRecords::FreshIte {
                    capture,
                    records: fresh_ites,
                },
            });
        }
    }

    #[cfg(test)]
    pub(crate) fn record_count(&self) -> usize {
        self.projections.term_count
            + self
                .steps
                .iter()
                .map(|step| step.records.len())
                .sum::<usize>()
    }

    #[cfg(test)]
    pub(crate) fn pass_record_count(&self, pass: ReconstructionPass) -> usize {
        self.steps
            .iter()
            .filter(|step| step.pass == pass)
            .map(|step| step.records.len())
            .sum()
    }

    #[cfg(test)]
    fn remove_projection(&mut self) {
        let Projections {
            runs, term_count, ..
        } = &mut self.projections;
        if *term_count > 0 {
            *term_count -= 1;
            let start = runs
                .get(runs.len().saturating_sub(2))
                .filter(|_| runs.len() > 1)
                .map_or(0, |run| run.end);
            if start == *term_count {
                runs.pop();
            } else {
                runs.last_mut().expect("identity projection has a run").end = *term_count;
            }
        }
    }

    fn replay(
        &self,
        snapshot: &QuerySnapshot,
        slots: &mut [u32],
        artifacts: &CheckedArtifactLedger,
    ) -> Result<(), ArtifactError> {
        self.validate_artifact_ledger(artifacts)?;
        let table = snapshot.term_table();
        let term_count = table.query_len();
        if slots.len() != term_count {
            let unknown = u32::try_from(slots.len()).unwrap_or(u32::MAX);
            return Err(ArtifactError::UnknownAnswerSlot(unknown));
        }
        if self.replay_qf_uf_identity(snapshot, slots, artifacts)? {
            return Ok(());
        }

        let mut entries = vec![ReplayEntry::default(); term_count];
        self.for_each_projection(snapshot, artifacts, |projection| {
            let index = query_index(snapshot, projection.original)?;
            if entries[index].projection.replace(projection.slot).is_some() {
                return Err(ArtifactError::DuplicateReconstruction(projection.original));
            }
            let slot = projection.slot.0 as usize;
            let encoded = slots
                .get(slot)
                .copied()
                .ok_or(ArtifactError::UnknownAnswerSlot(projection.slot.0))?;
            if std::mem::replace(&mut entries[slot].slot_claimed, true) {
                return Err(ArtifactError::DuplicateAnswerSlot(projection.slot.0));
            }
            let sort = table.node(index as u32).sort;
            AnswerValue::from_encoded(encoded, sort, snapshot.bool_sort(), projection.original)?;
            entries[slot].slot_sort = Some(sort);
            Ok(())
        })?;
        for (index, entry) in entries.iter().enumerate() {
            if entry.projection.is_none() {
                let term = table.node(index as u32).term;
                let original = snapshot
                    .ir_id(term)
                    .expect("query term has a persistent IR identity");
                return Err(ArtifactError::MissingReconstruction(original));
            }
        }

        for step in self.steps.iter().rev() {
            step.records.validate_capture(snapshot, step.pass)?;
            for ordinal in 0..step.records.len() {
                let record = step.records.get(ordinal, snapshot, self.capture_tag)?;
                artifacts.try_get(record.artifact())?;
                let original = record.original();
                let index = identity_record_index(snapshot, &record)?;
                if entries[index].definition.replace(record.source()).is_some() {
                    return Err(ArtifactError::DuplicateReconstruction(original));
                }
                validate_record_ids(snapshot, &record)?;
            }
        }

        let mut path = Vec::with_capacity(term_count);
        for index in 0..term_count {
            resolve_index(index, snapshot, slots, &mut entries, &mut path)?;
        }

        for step in self.steps.iter().rev() {
            step.records.validate_capture(snapshot, step.pass)?;
            for ordinal in 0..step.records.len() {
                let record = step.records.get(ordinal, snapshot, self.capture_tag)?;
                validate_record_value(snapshot, slots, &entries, &record)?;
            }
        }

        snapshot
            .ir_assumptions()
            .ok_or(ArtifactError::MissingIrCapture)?
            .iter()
            .try_for_each(|&(term, atom)| {
                let term = query_index(snapshot, term)?;
                let atom = query_index(snapshot, atom)?;
                if entries[term].resolved.is_none() || entries[atom].resolved.is_none() {
                    return Err(ArtifactError::MissingReconstruction(
                        snapshot
                            .ir_id(table.node(term as u32).term)
                            .expect("assumption term has an IR identity"),
                    ));
                }
                Ok(())
            })?;

        for (index, entry) in entries.into_iter().enumerate() {
            let original = snapshot
                .ir_id(table.node(index as u32).term)
                .expect("query term has an IR identity");
            let value = entry
                .resolved
                .ok_or(ArtifactError::MissingReconstruction(original))?;
            if value.sort(snapshot.bool_sort()) != table.node(index as u32).sort {
                return Err(ArtifactError::ReconstructionSortMismatch(original));
            }
            slots[index] = value.encoded();
        }
        Ok(())
    }

    fn for_each_projection(
        &self,
        snapshot: &QuerySnapshot,
        artifacts: &CheckedArtifactLedger,
        mut visit: impl FnMut(ProjectionRecord) -> Result<(), ArtifactError>,
    ) -> Result<(), ArtifactError> {
        let ids = self.identity_ids(snapshot, artifacts)?;
        let mut start = 0;
        for run in &self.projections.runs {
            for (index, original) in ids.iter().enumerate().take(run.end).skip(start) {
                visit(ProjectionRecord {
                    original,
                    slot: AnswerSlotId::from_index(index),
                })?;
            }
            start = run.end;
        }
        Ok(())
    }

    fn identity_ids<'s>(
        &self,
        snapshot: &'s QuerySnapshot,
        artifacts: &CheckedArtifactLedger,
    ) -> Result<IrIdPrefix<'s>, ArtifactError> {
        self.validate_artifact_ledger(artifacts)?;
        let Projections {
            capture,
            term_count,
            runs,
        } = &self.projections;
        if !capture.same_capture(snapshot) {
            return Err(ArtifactError::AnswerContextMismatch);
        }
        let ids = snapshot
            .ir_query_ids()
            .ok_or(ArtifactError::MissingIrCapture)?;
        if *term_count < ids.len() {
            return Err(ArtifactError::MissingReconstruction(ids.get(*term_count)));
        }
        if *term_count > ids.len() {
            return Err(ArtifactError::UnknownAnswerSlot(
                u32::try_from(*term_count).unwrap_or(u32::MAX),
            ));
        }
        let covered = runs.last().map_or(0, |run| run.end);
        if covered < ids.len() {
            return Err(ArtifactError::MissingReconstruction(ids.get(covered)));
        }
        if covered > ids.len() {
            return Err(ArtifactError::UnknownAnswerSlot(
                u32::try_from(covered).unwrap_or(u32::MAX),
            ));
        }
        let mut end = 0;
        for run in runs {
            if run.end <= end {
                return Err(ArtifactError::DuplicateAnswerSlot(run.end as u32));
            }
            artifacts.try_get(run.artifact)?;
            end = run.end;
        }
        Ok(ids)
    }

    fn replay_qf_uf_identity(
        &self,
        snapshot: &QuerySnapshot,
        slots: &[u32],
        artifacts: &CheckedArtifactLedger,
    ) -> Result<bool, ArtifactError> {
        let ids = self.identity_ids(snapshot, artifacts)?;
        for (index, &encoded) in slots.iter().enumerate() {
            if snapshot.term_table().node(index as u32).sort == snapshot.bool_sort() && encoded > 1
            {
                return Err(ArtifactError::ReconstructionSortMismatch(ids.get(index)));
            }
        }

        let mut saw_boolean_pass = false;
        let mut saw_fresh_ite_pass = false;
        for step in self.steps.iter().rev() {
            if !matches!(
                step.pass,
                ReconstructionPass::BooleanEncoding | ReconstructionPass::FreshIte
            ) {
                return Ok(false);
            }
            let seen = match step.pass {
                ReconstructionPass::BooleanEncoding => &mut saw_boolean_pass,
                ReconstructionPass::FreshIte => &mut saw_fresh_ite_pass,
                _ => unreachable!("QF_UF identity passes checked above"),
            };
            if std::mem::replace(seen, true) {
                return Ok(false);
            }
            let mut previous = None;
            step.records.validate_capture(snapshot, step.pass)?;
            match &step.records {
                ReconstructionRecords::Boolean { records, .. } => {
                    for record in records {
                        record.validate_capture(self.capture_tag)?;
                        artifacts.try_get(record.artifact)?;
                        let index = record.slot.0 as usize;
                        let original = ids
                            .get_at(index)
                            .ok_or(ArtifactError::UnknownAnswerSlot(record.slot.0))?;
                        if previous.is_some_and(|previous| previous >= index) {
                            return Ok(false);
                        }
                        previous = Some(index);
                        validate_boolean_definition(snapshot, index, original)?;
                    }
                    continue;
                }
                ReconstructionRecords::FreshIte { records, .. } => {
                    for record in records {
                        record.definition.validate_capture(self.capture_tag)?;
                        artifacts.try_get(record.definition.artifact)?;
                        let index = record.definition.slot.0 as usize;
                        let original = ids
                            .get_at(index)
                            .ok_or(ArtifactError::UnknownAnswerSlot(record.definition.slot.0))?;
                        if previous.is_some_and(|previous| previous >= index) {
                            return Ok(false);
                        }
                        previous = Some(index);
                        for operand in record.operands {
                            ids.get_at(operand as usize)
                                .ok_or(ArtifactError::UnknownAnswerSlot(operand))?;
                        }
                        let table = snapshot.term_table();
                        if table.node(index as u32).operator != Operator::Ite
                            || table.args(index as u32) != record.operands
                        {
                            return Err(ArtifactError::InconsistentReconstruction(original));
                        }
                        if !validate_ite_selection(
                            snapshot,
                            slots,
                            index,
                            original,
                            record.operands.map(|operand| operand as usize),
                        )? {
                            return Ok(false);
                        }
                    }
                    continue;
                }
                ReconstructionRecords::General(_) => {}
            }
            for ordinal in 0..step.records.len() {
                let record = step.records.get(ordinal, snapshot, self.capture_tag)?;
                artifacts.try_get(record.artifact())?;
                let original = record.original();
                let index = identity_record_index(snapshot, &record)?;
                if previous.is_some_and(|previous| previous >= index) {
                    return Ok(false);
                }
                previous = Some(index);
                let ReconstructionRecord::Definition {
                    value: ValueSource::AnswerSlot(_),
                    kind,
                    ..
                } = record.as_ref()
                else {
                    validate_record_ids(snapshot, &record)?;
                    return Ok(false);
                };
                match (step.pass, kind) {
                    (ReconstructionPass::BooleanEncoding, DefinitionKind::Boolean) => {
                        validate_boolean_definition(snapshot, index, original)?;
                    }
                    (
                        ReconstructionPass::FreshIte,
                        DefinitionKind::FreshIte {
                            condition,
                            then_value,
                            otherwise,
                        },
                    ) => {
                        let operands = fresh_ite_indices(
                            snapshot,
                            index,
                            *condition,
                            *then_value,
                            *otherwise,
                        )?;
                        if !validate_ite_selection(snapshot, slots, index, original, operands)? {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
            }
        }

        for &(term, atom) in snapshot
            .ir_assumptions()
            .ok_or(ArtifactError::MissingIrCapture)?
        {
            query_index(snapshot, term)?;
            query_index(snapshot, atom)?;
        }
        Ok(true)
    }
}

fn validate_boolean_definition(
    snapshot: &QuerySnapshot,
    index: usize,
    original: IrId,
) -> Result<(), ArtifactError> {
    if snapshot.term_table().node(index as u32).sort != snapshot.bool_sort() {
        return Err(ArtifactError::ReconstructionSortMismatch(original));
    }
    Ok(())
}

fn validate_ite_selection(
    snapshot: &QuerySnapshot,
    slots: &[u32],
    index: usize,
    original: IrId,
    [condition_index, then_index, otherwise_index]: [usize; 3],
) -> Result<bool, ArtifactError> {
    let actual = query_value(snapshot, slots, index, original)?;
    if matches!(actual, AnswerValue::Bool(_)) {
        return Ok(false);
    }
    let ids = snapshot
        .ir_query_ids()
        .ok_or(ArtifactError::MissingIrCapture)?;
    let condition_id = ids.get(condition_index);
    let AnswerValue::Bool(condition) = query_value(snapshot, slots, condition_index, condition_id)?
    else {
        return Err(ArtifactError::ReconstructionSortMismatch(condition_id));
    };
    let selected_index = if condition {
        then_index
    } else {
        otherwise_index
    };
    let selected = query_value(snapshot, slots, selected_index, ids.get(selected_index))?;
    if actual != selected {
        return Err(ArtifactError::InconsistentReconstruction(original));
    }
    Ok(true)
}

fn identity_record_index(
    snapshot: &QuerySnapshot,
    record: &ReconstructionRecord,
) -> Result<usize, ArtifactError> {
    let original = record.original();
    if let ValueSource::AnswerSlot(slot) = record.source() {
        let projected = snapshot
            .ir_query_ids()
            .and_then(|ids| ids.get_at(slot.0 as usize));
        if projected == Some(original) {
            return Ok(slot.0 as usize);
        }
        if matches!(record, ReconstructionRecord::Definition { .. }) {
            query_index(snapshot, original)?;
            return Err(if projected.is_none() {
                ArtifactError::UnknownAnswerSlot(slot.0)
            } else {
                ArtifactError::InconsistentReconstruction(original)
            });
        }
    }
    query_index(snapshot, original)
}

fn fresh_ite_indices(
    snapshot: &QuerySnapshot,
    index: usize,
    condition: IrId,
    then_value: IrId,
    otherwise: IrId,
) -> Result<[usize; 3], ArtifactError> {
    let table = snapshot.term_table();
    let ids = snapshot
        .ir_query_ids()
        .ok_or(ArtifactError::MissingIrCapture)?;
    if table.node(index as u32).operator == Operator::Ite {
        if let [condition_index, then_index, otherwise_index] = table.args(index as u32) {
            if ids.get(*condition_index as usize) == condition
                && ids.get(*then_index as usize) == then_value
                && ids.get(*otherwise_index as usize) == otherwise
            {
                return Ok([
                    *condition_index as usize,
                    *then_index as usize,
                    *otherwise_index as usize,
                ]);
            }
        }
    }
    query_index(snapshot, condition)?;
    query_index(snapshot, then_value)?;
    query_index(snapshot, otherwise)?;
    Err(ArtifactError::InconsistentReconstruction(ids.get(index)))
}

fn query_value(
    snapshot: &QuerySnapshot,
    slots: &[u32],
    index: usize,
    original: IrId,
) -> Result<AnswerValue, ArtifactError> {
    let encoded = slots
        .get(index)
        .copied()
        .ok_or_else(|| ArtifactError::UnknownAnswerSlot(index.try_into().unwrap_or(u32::MAX)))?;
    AnswerValue::from_encoded(
        encoded,
        snapshot.term_table().node(index as u32).sort,
        snapshot.bool_sort(),
        original,
    )
}

fn query_index(snapshot: &QuerySnapshot, original: IrId) -> Result<usize, ArtifactError> {
    snapshot
        .ir_query_index(original)
        .map(|index| index as usize)
        .ok_or(ArtifactError::UnknownReconstructionId(original))
}

fn validate_record_ids(
    snapshot: &QuerySnapshot,
    record: &ReconstructionRecord,
) -> Result<(), ArtifactError> {
    match record {
        ReconstructionRecord::Substitution { replacement, .. } => {
            query_index(snapshot, *replacement)?;
        }
        ReconstructionRecord::Definition { kind, .. } => match kind {
            DefinitionKind::Boolean => {}
            DefinitionKind::FreshIte {
                condition,
                then_value,
                otherwise,
            } => {
                fresh_ite_indices(
                    snapshot,
                    query_index(snapshot, record.original())?,
                    *condition,
                    *then_value,
                    *otherwise,
                )?;
            }
        },
        ReconstructionRecord::AckermannApplication { arguments, .. } => {
            for &argument in arguments.iter() {
                query_index(snapshot, argument)?;
            }
        }
        ReconstructionRecord::BitMapping { .. } | ReconstructionRecord::SkolemWitness { .. } => {}
    }
    Ok(())
}

fn resolve_index(
    start: usize,
    snapshot: &QuerySnapshot,
    slots: &[u32],
    entries: &mut [ReplayEntry],
    path: &mut Vec<usize>,
) -> Result<AnswerValue, ArtifactError> {
    if entries[start].state == 2 {
        return Ok(entries[start].resolved.expect("resolved state has a value"));
    }
    path.clear();
    let mut current = start;
    let value = loop {
        match entries[current].state {
            2 => {
                break entries[current]
                    .resolved
                    .expect("resolved state has a value")
            }
            1 => {
                let original = snapshot
                    .ir_id(snapshot.term_table().node(current as u32).term)
                    .expect("query term has an IR identity");
                return Err(ArtifactError::ReconstructionCycle(original));
            }
            _ => {}
        }
        entries[current].state = 1;
        path.push(current);
        let original = snapshot
            .ir_id(snapshot.term_table().node(current as u32).term)
            .expect("query term has an IR identity");
        match entries[current].definition {
            Some(ValueSource::Original(original)) => {
                current = query_index(snapshot, original)?;
            }
            Some(ValueSource::AnswerSlot(slot)) => {
                break answer_slot_value(snapshot, slots, entries, slot, original)?;
            }
            Some(ValueSource::Constant(value)) => break value,
            None => {
                let slot = entries[current]
                    .projection
                    .expect("projection coverage checked");
                break answer_slot_value(snapshot, slots, entries, slot, original)?;
            }
        }
    };
    for &index in path.iter().rev() {
        let original = snapshot
            .ir_id(snapshot.term_table().node(index as u32).term)
            .expect("query term has an IR identity");
        if value.sort(snapshot.bool_sort()) != snapshot.term_table().node(index as u32).sort {
            return Err(ArtifactError::ReconstructionSortMismatch(original));
        }
        entries[index].resolved = Some(value);
        entries[index].state = 2;
    }
    Ok(value)
}

fn answer_slot_value(
    snapshot: &QuerySnapshot,
    slots: &[u32],
    entries: &[ReplayEntry],
    slot: AnswerSlotId,
    original: IrId,
) -> Result<AnswerValue, ArtifactError> {
    let index = slot.0 as usize;
    let encoded = slots
        .get(index)
        .copied()
        .ok_or(ArtifactError::UnknownAnswerSlot(slot.0))?;
    let sort = entries
        .get(index)
        .and_then(|entry| entry.slot_sort)
        .ok_or(ArtifactError::UnknownAnswerSlot(slot.0))?;
    AnswerValue::from_encoded(encoded, sort, snapshot.bool_sort(), original)
}

fn resolve_source(
    snapshot: &QuerySnapshot,
    slots: &[u32],
    entries: &[ReplayEntry],
    source: ValueSource,
    original: IrId,
) -> Result<AnswerValue, ArtifactError> {
    match source {
        ValueSource::Original(original) => entries[query_index(snapshot, original)?]
            .resolved
            .ok_or(ArtifactError::MissingReconstruction(original)),
        ValueSource::AnswerSlot(slot) => {
            answer_slot_value(snapshot, slots, entries, slot, original)
        }
        ValueSource::Constant(value) => Ok(value),
    }
}

fn validate_record_value(
    snapshot: &QuerySnapshot,
    slots: &[u32],
    entries: &[ReplayEntry],
    record: &ReconstructionRecord,
) -> Result<(), ArtifactError> {
    let original = record.original();
    let actual = entries[query_index(snapshot, original)?]
        .resolved
        .ok_or(ArtifactError::MissingReconstruction(original))?;
    let source = resolve_source(snapshot, slots, entries, record.source(), original)?;
    if actual != source {
        return Err(ArtifactError::InconsistentReconstruction(original));
    }
    match record {
        ReconstructionRecord::Definition {
            kind: DefinitionKind::Boolean,
            ..
        } => {
            if !matches!(actual, AnswerValue::Bool(_)) {
                return Err(ArtifactError::ReconstructionSortMismatch(original));
            }
        }
        ReconstructionRecord::Definition {
            kind:
                DefinitionKind::FreshIte {
                    condition,
                    then_value,
                    otherwise,
                },
            ..
        } => {
            let condition_id = *condition;
            let condition = entries[query_index(snapshot, condition_id)?]
                .resolved
                .ok_or(ArtifactError::MissingReconstruction(condition_id))?;
            let AnswerValue::Bool(condition) = condition else {
                return Err(ArtifactError::ReconstructionSortMismatch(condition_id));
            };
            let selected = if condition { then_value } else { otherwise };
            let selected = entries[query_index(snapshot, *selected)?]
                .resolved
                .ok_or(ArtifactError::MissingReconstruction(*selected))?;
            if actual != selected {
                return Err(ArtifactError::InconsistentReconstruction(original));
            }
        }
        ReconstructionRecord::BitMapping { bits, .. } => {
            for &bit in bits.iter() {
                if !matches!(
                    resolve_source(snapshot, slots, entries, bit, original)?,
                    AnswerValue::Bool(_)
                ) {
                    return Err(ArtifactError::ReconstructionSortMismatch(original));
                }
            }
        }
        ReconstructionRecord::Substitution { .. }
        | ReconstructionRecord::AckermannApplication { .. }
        | ReconstructionRecord::SkolemWitness { .. } => {}
    }
    Ok(())
}

#[derive(Debug)]
pub(crate) struct AnswerArtifacts {
    #[allow(
        dead_code,
        reason = "Answer artifacts retain reconstruction records for the published model lifetime."
    )]
    reconstruction: ReconstructionLog,
    artifacts: CheckedArtifactLedger,
}

impl AnswerArtifacts {
    #[cfg(test)]
    pub(crate) fn reconstruction_record_count(&self) -> usize {
        self.reconstruction.record_count()
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        self.artifacts.validate_for(snapshot)?;
        self.reconstruction
            .validate_artifact_ledger(&self.artifacts)
    }
}

#[cfg(any(test, feature = "certify"))]
#[derive(Debug)]
pub(crate) struct GroundExport {
    pub(crate) roots: Vec<u32>,
    pub(crate) disequalities: Vec<(u32, u32)>,
    pub(crate) undefined: Vec<u32>,
}

#[cfg(any(test, feature = "certify"))]
impl GroundExport {
    pub(crate) fn boxed(
        self,
        control: &crate::check_control::CheckControl,
    ) -> Result<Box<[Self; 1]>, crate::check_control::StopReason> {
        let memory = || {
            control
                .exhaust(crate::check_control::ResourceKind::Memory)
                .unwrap_err()
        };
        control.poll()?;
        let mut values = Vec::new();
        values.try_reserve_exact(1).map_err(|_| memory())?;
        values.push(self);
        // Equal capacity makes the boxed-array conversion transfer ownership without reallocating.
        if values.capacity() != values.len() {
            return Err(memory());
        }
        values.try_into().map_err(|_| memory())
    }
}

#[derive(Debug)]
pub(crate) struct EngineCandidate {
    values: Vec<u32>,
    reconstruction: ReconstructionLog,
    artifacts: CheckedArtifactLedger,
    #[cfg(any(test, feature = "certify"))]
    pub(crate) ground_export: Option<Box<[GroundExport; 1]>>,
}

impl EngineCandidate {
    pub(crate) fn new(
        values: Vec<u32>,
        reconstruction: ReconstructionLog,
        artifacts: CheckedArtifactLedger,
    ) -> Self {
        Self {
            values,
            reconstruction,
            artifacts,
            #[cfg(any(test, feature = "certify"))]
            ground_export: None,
        }
    }

    pub(crate) fn reconstruct(&mut self, snapshot: &QuerySnapshot) -> Result<(), ArtifactError> {
        self.artifacts.validate_for(snapshot)?;
        self.reconstruction
            .replay(snapshot, &mut self.values, &self.artifacts)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn values_for_conflict(&self) -> &[u32] {
        &self.values
    }

    pub(crate) fn into_parts(self) -> (Vec<u32>, AnswerArtifacts) {
        (
            self.values,
            AnswerArtifacts {
                reconstruction: self.reconstruction,
                artifacts: self.artifacts,
            },
        )
    }

    #[cfg(test)]
    pub(crate) fn reconstruction(&self) -> &ReconstructionLog {
        &self.reconstruction
    }

    #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
    pub(crate) fn set_value_for_test(&mut self, index: usize, value: u32) {
        self.values[index] = value;
    }

    #[cfg(test)]
    pub(crate) fn corrupt_answer_slot_for_test(&mut self) {
        let slot = AnswerSlotId::from_index(self.values.len());
        match &mut self.reconstruction.steps[0].records {
            ReconstructionRecords::General(records) => {
                if let ReconstructionRecord::Definition { value, .. } = &mut records[0] {
                    *value = ValueSource::AnswerSlot(slot);
                } else {
                    panic!("expected Boolean definition");
                }
            }
            ReconstructionRecords::Boolean { records, .. } => records[0].slot = slot,
            ReconstructionRecords::FreshIte { records, .. } => records[0].definition.slot = slot,
        }
    }

    #[cfg(test)]
    pub(crate) fn duplicate_conflicting_record_for_test(&mut self) {
        match &mut self.reconstruction.steps[0].records {
            ReconstructionRecords::General(records) => {
                let mut duplicate = records[0].clone();
                if let ReconstructionRecord::Definition { value, .. } = &mut duplicate {
                    *value = ValueSource::Constant(AnswerValue::Bool(false));
                } else {
                    panic!("expected Boolean definition");
                }
                let mut duplicated = records.to_vec();
                duplicated.push(duplicate);
                *records = duplicated.into_boxed_slice();
            }
            ReconstructionRecords::Boolean { records, .. } => records.push(records[0]),
            ReconstructionRecords::FreshIte { records, .. } => records.push(records[0]),
        }
    }

    #[cfg(test)]
    pub(crate) fn remove_projection_for_test(&mut self) {
        self.reconstruction.remove_projection();
    }

    #[cfg(test)]
    pub(crate) fn corrupt_first_value_for_test(&mut self) {
        if let Some(value) = self.values.first_mut() {
            *value = if *value == 0 { 1 } else { 0 };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::artifact::{
        ArtifactLedger, ArtifactMeta, PassDiscipline, ProvenanceSet, ValidityContext,
    };
    use crate::query::CheckLimits;
    use crate::session::Session;
    use crate::term::Operator;

    fn boolean(session: &mut Session, name: &str) -> crate::term::Term {
        let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn projected_candidate(
        snapshot: &QuerySnapshot,
    ) -> (
        Vec<u32>,
        ReconstructionLog,
        CheckedArtifactLedger,
        AnswerArtifactId,
    ) {
        let mut artifacts = ArtifactLedger::for_snapshot(snapshot, 1);
        let artifact = artifacts.insert(
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::Local,
            )
            .unwrap(),
        );
        let exported = artifacts.into_answer(snapshot).unwrap();
        let artifact = exported.ids.answer_id(artifact).unwrap();
        let mut log = ReconstructionLog::for_artifacts(snapshot, exported.ids.identity());
        for _ in 0..snapshot.term_table().query_len() {
            log.project_identity(artifact);
        }
        let values = vec![0; snapshot.term_table().query_len()];
        let artifacts = exported.ledger;
        (values, log, artifacts, artifact)
    }

    #[test]
    fn cyclic_reconstruction_is_rejected() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        log.push_pass(
            ReconstructionPass::Substitution,
            vec![
                ReconstructionRecord::Substitution {
                    original: snapshot.ir_id(p).unwrap(),
                    replacement: snapshot.ir_id(q).unwrap(),
                    artifact,
                },
                ReconstructionRecord::Substitution {
                    original: snapshot.ir_id(q).unwrap(),
                    replacement: snapshot.ir_id(p).unwrap(),
                    artifact,
                },
            ],
        );
        let mut candidate = EngineCandidate::new(values, log, artifacts);
        assert!(matches!(
            candidate.reconstruct(&snapshot),
            Err(ArtifactError::ReconstructionCycle(_))
        ));
    }

    #[test]
    fn retired_reconstruction_identity_is_rejected() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        session.assert(p, None).unwrap();
        session.push(1).unwrap();
        let q = boolean(&mut session, "q");
        session.assert(q, None).unwrap();
        let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let q_ir = scoped.ir_id(q).unwrap();
        session.pop(1).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();

        let (values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        log.push_pass(
            ReconstructionPass::BooleanEncoding,
            vec![ReconstructionRecord::Definition {
                original: q_ir,
                value: ValueSource::Constant(AnswerValue::Bool(true)),
                kind: DefinitionKind::Boolean,
                artifact,
            }],
        );
        let mut candidate = EngineCandidate::new(values, log, artifacts);
        assert_eq!(
            candidate.reconstruct(&snapshot),
            Err(ArtifactError::UnknownReconstructionId(q_ir))
        );
    }
    #[test]
    fn identity_projection_checks_capture_coverage_slots_and_sorts() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        log.replay(&snapshot.clone(), &mut values, &artifacts)
            .unwrap();
        values[0] = 2;
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::ReconstructionSortMismatch(
                snapshot.ir_id(p).unwrap()
            ))
        );
        values[0] = 0;
        assert_eq!(
            log.replay(&snapshot, &mut [], &artifacts),
            Err(ArtifactError::UnknownAnswerSlot(0))
        );
        log.project_identity(artifact);
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::UnknownAnswerSlot(2))
        );
        log.remove_projection();
        log.remove_projection();
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::MissingReconstruction(
                snapshot.ir_id(p).unwrap()
            ))
        );
        log.project_identity(artifact);
        let recaptured = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (_, _, current_artifacts, _) = projected_candidate(&recaptured);
        assert_eq!(
            log.replay(&recaptured, &mut values, &current_artifacts),
            Err(ArtifactError::AnswerContextMismatch)
        );
    }

    #[test]
    fn identity_projection_checks_every_artifact_run() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut values, _, artifacts, artifact) = projected_candidate(&snapshot);
        let mut log = ReconstructionLog::identity(&snapshot);
        log.project_identity(artifact);
        log.project_identity(artifact.with_index(1));
        log.project_identity(artifact);
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::UnknownArtifact)
        );
    }

    #[test]
    fn identity_projection_replays_substitutions_and_rejects_cycles() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        let p_ir = snapshot.ir_id(p).unwrap();
        let q_ir = snapshot.ir_id(q).unwrap();
        values[snapshot.ir_query_index(q_ir).unwrap() as usize] = 1;
        log.push_pass(
            ReconstructionPass::Substitution,
            vec![ReconstructionRecord::Substitution {
                original: p_ir,
                replacement: q_ir,
                artifact,
            }],
        );
        log.replay(&snapshot, &mut values, &artifacts).unwrap();
        assert_eq!(values[snapshot.ir_query_index(p_ir).unwrap() as usize], 1);
        log.push_pass(
            ReconstructionPass::Substitution,
            vec![ReconstructionRecord::Substitution {
                original: q_ir,
                replacement: p_ir,
                artifact,
            }],
        );
        assert!(matches!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::ReconstructionCycle(_))
        ));
    }

    #[test]
    fn identity_definitions_check_slots_duplicates_and_retired_ids() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        let original = snapshot.ir_id(p).unwrap();
        let record = ReconstructionRecord::Definition {
            original,
            value: ValueSource::AnswerSlot(AnswerSlotId::from_index(0)),
            kind: DefinitionKind::Boolean,
            artifact,
        };
        log.push_pass(ReconstructionPass::BooleanEncoding, vec![record.clone()]);
        log.replay(&snapshot, &mut values, &artifacts).unwrap();
        log.push_pass(ReconstructionPass::BooleanEncoding, vec![record]);
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::DuplicateReconstruction(original))
        );
        let mut log = ReconstructionLog::for_artifacts(&snapshot, artifact.identity());
        for _ in 0..snapshot.term_table().query_len() {
            log.project_identity(artifact);
        }
        session.push(1).unwrap();
        let retired = boolean(&mut session, "retired");
        session.assert(retired, None).unwrap();
        let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let retired = scoped.ir_id(retired).unwrap();
        session.pop(1).unwrap();
        log.push_pass(
            ReconstructionPass::BooleanEncoding,
            vec![ReconstructionRecord::Definition {
                original: retired,
                value: ValueSource::AnswerSlot(AnswerSlotId::from_index(0)),
                kind: DefinitionKind::Boolean,
                artifact,
            }],
        );
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::UnknownReconstructionId(retired))
        );
    }

    #[test]
    fn identity_definitions_reject_wrong_and_out_of_range_slots() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let original = snapshot.ir_id(p).unwrap();
        let wrong = snapshot.ir_query_index(snapshot.ir_id(q).unwrap()).unwrap() as usize;
        let outside = snapshot.term_table().query_len();
        for fallback in [false, true] {
            for (slot, expected) in [
                (wrong, ArtifactError::InconsistentReconstruction(original)),
                (outside, ArtifactError::UnknownAnswerSlot(outside as u32)),
            ] {
                let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
                log.push_pass(
                    ReconstructionPass::BooleanEncoding,
                    vec![ReconstructionRecord::Definition {
                        original,
                        value: ValueSource::AnswerSlot(AnswerSlotId::from_index(slot)),
                        kind: DefinitionKind::Boolean,
                        artifact,
                    }],
                );
                if fallback {
                    log.push_pass(
                        ReconstructionPass::Substitution,
                        vec![ReconstructionRecord::Substitution {
                            original: snapshot.ir_id(root).unwrap(),
                            replacement: snapshot.ir_id(q).unwrap(),
                            artifact,
                        }],
                    );
                }
                assert_eq!(
                    log.replay(&snapshot, &mut values, &artifacts),
                    Err(expected)
                );
            }
        }
    }

    #[test]
    fn identity_fresh_ite_rejects_wrong_and_out_of_query_arguments() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let ite = session.construct(Operator::Ite, &[p, a, b]).unwrap();
        let eq = session.construct(Operator::Equal, &[ite, a]).unwrap();
        let root = session.construct(Operator::Or, &[eq, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let original = snapshot.ir_id(ite).unwrap();
        let index = snapshot.ir_query_index(original).unwrap() as usize;
        let args = [
            snapshot.ir_id(p).unwrap(),
            snapshot.ir_id(a).unwrap(),
            snapshot.ir_id(b).unwrap(),
        ];
        let wrong = [snapshot.ir_id(q).unwrap(), args[2], args[1]];
        session.push(1).unwrap();
        let retired = boolean(&mut session, "retired");
        session.assert(retired, None).unwrap();
        let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let retired = scoped.ir_id(retired).unwrap();
        session.pop(1).unwrap();
        for fallback in [false, true] {
            for argument in 0..args.len() {
                for (replacement, expected) in [
                    (
                        wrong[argument],
                        ArtifactError::InconsistentReconstruction(original),
                    ),
                    (retired, ArtifactError::UnknownReconstructionId(retired)),
                ] {
                    let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
                    let mut corrupt = args;
                    corrupt[argument] = replacement;
                    log.push_pass(
                        ReconstructionPass::FreshIte,
                        vec![ReconstructionRecord::Definition {
                            original,
                            value: ValueSource::AnswerSlot(AnswerSlotId::from_index(index)),
                            kind: DefinitionKind::FreshIte {
                                condition: corrupt[0],
                                then_value: corrupt[1],
                                otherwise: corrupt[2],
                            },
                            artifact,
                        }],
                    );
                    if fallback {
                        log.push_pass(
                            ReconstructionPass::Substitution,
                            vec![ReconstructionRecord::Substitution {
                                original: snapshot.ir_id(root).unwrap(),
                                replacement: snapshot.ir_id(q).unwrap(),
                                artifact,
                            }],
                        );
                    }
                    assert_eq!(
                        log.replay(&snapshot, &mut values, &artifacts),
                        Err(expected)
                    );
                }
            }
        }
    }

    #[test]
    fn identity_fresh_ite_rejects_non_ite_target() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let eq = session.construct(Operator::Equal, &[a, b]).unwrap();
        let root = session.construct(Operator::And, &[p, eq]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let original = snapshot.ir_id(a).unwrap();
        let index = snapshot.ir_query_index(original).unwrap() as usize;
        for fallback in [false, true] {
            let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
            for term in [p, eq, root] {
                values[snapshot
                    .ir_query_index(snapshot.ir_id(term).unwrap())
                    .unwrap() as usize] = 1;
            }
            let control = crate::check_control::CheckControl::new(&CheckLimits::default());
            crate::model_eval::validate_term_values(&snapshot, &values, &control).unwrap();
            log.push_pass(
                ReconstructionPass::FreshIte,
                vec![ReconstructionRecord::Definition {
                    original,
                    value: ValueSource::AnswerSlot(AnswerSlotId::from_index(index)),
                    kind: DefinitionKind::FreshIte {
                        condition: snapshot.ir_id(p).unwrap(),
                        then_value: original,
                        otherwise: snapshot.ir_id(b).unwrap(),
                    },
                    artifact,
                }],
            );
            if fallback {
                log.push_pass(
                    ReconstructionPass::Substitution,
                    vec![ReconstructionRecord::Substitution {
                        original: snapshot.ir_id(root).unwrap(),
                        replacement: snapshot.ir_id(p).unwrap(),
                        artifact,
                    }],
                );
            }
            assert_eq!(
                log.replay(&snapshot, &mut values, &artifacts),
                Err(ArtifactError::InconsistentReconstruction(original)),
                "fallback={fallback}"
            );
        }
    }

    #[test]
    fn identity_projection_rejects_malformed_coalesced_ranges() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let ids = snapshot.ir_query_ids().unwrap();
        assert_eq!(ids.len(), 3);
        session.push(1).unwrap();
        let retired = boolean(&mut session, "retired");
        session.assert(retired, None).unwrap();
        let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let retired_end = scoped.term_table().query_len();
        assert!(retired_end > ids.len());
        session.pop(1).unwrap();
        for (ends, expected) in [
            (vec![2, 1, 3], ArtifactError::DuplicateAnswerSlot(1)),
            (vec![0, 3], ArtifactError::DuplicateAnswerSlot(0)),
            (vec![2], ArtifactError::MissingReconstruction(ids.get(2))),
            (vec![], ArtifactError::MissingReconstruction(ids.get(0))),
            (
                vec![retired_end],
                ArtifactError::UnknownAnswerSlot(retired_end as u32),
            ),
        ] {
            let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
            log.projections.runs = ends
                .into_iter()
                .map(|end| ProjectionRun { end, artifact })
                .collect();
            assert_eq!(
                log.replay(&snapshot, &mut values, &artifacts),
                Err(expected)
            );
        }
    }

    #[test]
    fn identity_fresh_ite_checks_selection_and_unselected_identity() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let ite = session.construct(Operator::Ite, &[p, a, b]).unwrap();
        let root = session.construct(Operator::Equal, &[ite, a]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[p], CheckLimits::default()).unwrap();
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        let original = snapshot.ir_id(ite).unwrap();
        let index = snapshot.ir_query_index(original).unwrap() as usize;
        let condition = snapshot.ir_id(p).unwrap();
        let then_value = snapshot.ir_id(a).unwrap();
        let otherwise = snapshot.ir_id(b).unwrap();
        values[snapshot.ir_query_index(condition).unwrap() as usize] = 1;
        values[snapshot.ir_query_index(then_value).unwrap() as usize] = 7;
        values[snapshot.ir_query_index(otherwise).unwrap() as usize] = 9;
        values[index] = 7;
        log.push_pass(
            ReconstructionPass::FreshIte,
            vec![ReconstructionRecord::Definition {
                original,
                value: ValueSource::AnswerSlot(AnswerSlotId::from_index(index)),
                kind: DefinitionKind::FreshIte {
                    condition,
                    then_value,
                    otherwise,
                },
                artifact,
            }],
        );
        log.replay(&snapshot, &mut values, &artifacts).unwrap();
        values[index] = 9;
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::InconsistentReconstruction(original))
        );
        values[snapshot.ir_query_index(condition).unwrap() as usize] = 0;
        log.replay(&snapshot, &mut values, &artifacts).unwrap();
        session.push(1).unwrap();
        let retired = boolean(&mut session, "retired");
        session.assert(retired, None).unwrap();
        let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let retired = scoped.ir_id(retired).unwrap();
        session.pop(1).unwrap();
        let ReconstructionRecords::General(records) = &mut log.steps[0].records else {
            unreachable!()
        };
        let ReconstructionRecord::Definition {
            kind: DefinitionKind::FreshIte { then_value, .. },
            ..
        } = &mut records[0]
        else {
            unreachable!()
        };
        *then_value = retired;
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::UnknownReconstructionId(retired))
        );
    }
    #[test]
    fn compact_boolean_definitions_check_capture_slots_artifacts_and_duplicates() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let root = session.construct(Operator::Or, &[p, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let ids = snapshot.ir_query_ids().unwrap();
        for fallback in [false, true] {
            for (slots, bad_artifact, expected) in [
                (vec![0, 1], false, None),
                (
                    vec![0, 0],
                    false,
                    Some(ArtifactError::DuplicateReconstruction(ids.get(0))),
                ),
                (
                    vec![0, ids.len()],
                    false,
                    Some(ArtifactError::UnknownAnswerSlot(ids.len() as u32)),
                ),
                (vec![0, 1], true, Some(ArtifactError::UnknownArtifact)),
            ] {
                let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
                let records = slots
                    .into_iter()
                    .map(|slot| {
                        BooleanDefinition::new(
                            &log,
                            AnswerSlotId::from_index(slot),
                            if bad_artifact && slot == 1 {
                                artifact.with_index(1)
                            } else {
                                artifact
                            },
                        )
                    })
                    .collect();
                log.push_definitions(&snapshot, records, vec![]);
                if fallback {
                    log.push_pass(
                        ReconstructionPass::Skolemization,
                        vec![ReconstructionRecord::SkolemWitness {
                            original: snapshot.ir_id(root).unwrap(),
                            witness: ValueSource::Constant(AnswerValue::Bool(false)),
                            artifact,
                        }],
                    );
                }
                assert_eq!(
                    log.replay(&snapshot, &mut values, &artifacts),
                    expected.map_or(Ok(()), Err)
                );
            }
        }
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        log.push_definitions(
            &snapshot,
            vec![BooleanDefinition::new(
                &log,
                AnswerSlotId::from_index(0),
                artifact,
            )],
            vec![],
        );
        log.replay(&snapshot, &mut values, &artifacts).unwrap();
        let recaptured = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let ReconstructionRecords::Boolean { capture, .. } = &mut log.steps[0].records else {
            unreachable!()
        };
        *capture = recaptured.capture_identity();
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::AnswerContextMismatch)
        );
        *match &mut log.steps[0].records {
            ReconstructionRecords::Boolean { capture, .. } => capture,
            _ => unreachable!(),
        } = snapshot.capture_identity();
        log.steps[0].pass = ReconstructionPass::FreshIte;
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::AnswerContextMismatch)
        );
        log.steps[0].pass = ReconstructionPass::BooleanEncoding;
        log.remove_projection();
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::MissingReconstruction(ids.get(2)))
        );
    }

    #[test]
    fn compact_fresh_ite_definitions_check_operands_sorts_and_general_replay() {
        let mut session = Session::new();
        let p = boolean(&mut session, "p");
        let q = boolean(&mut session, "q");
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let ite = session.construct(Operator::Ite, &[p, a, b]).unwrap();
        let eq = session.construct(Operator::Equal, &[ite, a]).unwrap();
        let root = session.construct(Operator::Or, &[eq, q]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let index = |term| {
            snapshot
                .ir_query_index(snapshot.ir_id(term).unwrap())
                .unwrap()
        };
        let operands = [index(p), index(a), index(b)];
        let original = snapshot.ir_id(ite).unwrap();
        for fallback in [false, true] {
            for condition in [0, 1] {
                let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
                values[index(p) as usize] = condition;
                values[index(a) as usize] = 7;
                values[index(b) as usize] = 9;
                values[index(ite) as usize] = if condition == 1 { 7 } else { 9 };
                log.push_definitions(
                    &snapshot,
                    vec![],
                    vec![FreshIteDefinition::new(
                        &log,
                        AnswerSlotId::from_index(index(ite) as usize),
                        operands,
                        artifact,
                    )],
                );
                if fallback {
                    log.push_pass(
                        ReconstructionPass::Skolemization,
                        vec![ReconstructionRecord::SkolemWitness {
                            original: snapshot.ir_id(root).unwrap(),
                            witness: ValueSource::Constant(AnswerValue::Bool(false)),
                            artifact,
                        }],
                    );
                }
                log.replay(&snapshot, &mut values, &artifacts).unwrap();
                values[index(ite) as usize] = 8;
                assert_eq!(
                    log.replay(&snapshot, &mut values, &artifacts),
                    Err(ArtifactError::InconsistentReconstruction(original))
                );
                values[index(ite) as usize] = if condition == 1 { 7 } else { 9 };
                for operand in 0..3 {
                    let wrong = [index(q), index(b), index(a)][operand];
                    for replacement in [wrong, snapshot.term_table().query_len() as u32] {
                        let ReconstructionRecords::FreshIte { records, .. } =
                            &mut log.steps[0].records
                        else {
                            unreachable!()
                        };
                        records[0].operands[operand] = replacement;
                        let expected = if replacement == wrong {
                            ArtifactError::InconsistentReconstruction(original)
                        } else {
                            ArtifactError::UnknownAnswerSlot(replacement)
                        };
                        assert_eq!(
                            log.replay(&snapshot, &mut values, &artifacts),
                            Err(expected)
                        );
                    }
                    let ReconstructionRecords::FreshIte { records, .. } = &mut log.steps[0].records
                    else {
                        unreachable!()
                    };
                    records[0].operands[operand] = operands[operand];
                }
                log.replay(&snapshot, &mut values, &artifacts).unwrap();
                values[index(p) as usize] = 2;
                assert_eq!(
                    log.replay(&snapshot, &mut values, &artifacts),
                    Err(ArtifactError::ReconstructionSortMismatch(
                        snapshot.ir_id(p).unwrap()
                    ))
                );
            }
        }
        let (mut values, mut log, artifacts, artifact) = projected_candidate(&snapshot);
        log.push_definitions(
            &snapshot,
            vec![BooleanDefinition::new(
                &log,
                AnswerSlotId::from_index(index(a) as usize),
                artifact,
            )],
            vec![],
        );
        assert_eq!(
            log.replay(&snapshot, &mut values, &artifacts),
            Err(ArtifactError::ReconstructionSortMismatch(
                snapshot.ir_id(a).unwrap()
            ))
        );
    }
    #[test]
    fn foreign_individual_compact_record_rejects_direct_replay() {
        foreign_individual_compact_record_transplant(false, false);
    }

    #[test]
    fn foreign_individual_compact_record_rejects_general_replay() {
        foreign_individual_compact_record_transplant(true, false);
    }

    #[test]
    fn foreign_individual_compact_ite_record_rejects_direct_replay() {
        foreign_individual_compact_record_transplant(false, true);
    }

    #[test]
    fn foreign_individual_compact_ite_record_rejects_general_replay() {
        foreign_individual_compact_record_transplant(true, true);
    }

    fn foreign_individual_compact_record_transplant(fallback: bool, fresh_ite: bool) {
        let prepare = |session: &mut Session| {
            let p = boolean(session, "p");
            let sort = session.declare_sort("U").unwrap();
            let a_decl = session.declare("a", &[], sort).unwrap();
            let b_decl = session.declare("b", &[], sort).unwrap();
            let a = session.apply(a_decl, &[]).unwrap();
            let b = session.apply(b_decl, &[]).unwrap();
            let ite = session.construct(Operator::Ite, &[p, a, b]).unwrap();
            let root = session.construct(Operator::Equal, &[ite, a]).unwrap();
            session.assert(root, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let term = if fresh_ite { ite } else { p };
            let slot = snapshot
                .ir_query_index(snapshot.ir_id(term).unwrap())
                .unwrap();
            let root_slot = snapshot
                .ir_query_index(snapshot.ir_id(root).unwrap())
                .unwrap();
            let witness = snapshot.ir_id(b).unwrap();
            (snapshot, slot, root_slot, witness, sort)
        };
        let mut local_session = Session::new();
        let (local, slot, root_slot, witness, sort) = prepare(&mut local_session);
        let (foreign, foreign_slot, foreign_root_slot, _, _) = prepare(&mut Session::new());
        assert_eq!(slot, foreign_slot);
        assert_eq!(root_slot, foreign_root_slot);
        let recaptured = local_session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let compact_candidate = |snapshot: &QuerySnapshot| {
            let (values, mut log, artifacts, artifact) = projected_candidate(snapshot);
            let answer_slot = AnswerSlotId::from_index(slot as usize);
            if fresh_ite {
                let operands = snapshot.term_table().args(slot).try_into().unwrap();
                let record = FreshIteDefinition::new(&log, answer_slot, operands, artifact);
                log.push_definitions(snapshot, vec![], vec![record]);
            } else {
                let record = BooleanDefinition::new(&log, answer_slot, artifact);
                let root_record = BooleanDefinition::new(
                    &log,
                    AnswerSlotId::from_index(root_slot as usize),
                    artifact,
                );
                log.push_definitions(snapshot, vec![record, root_record], vec![]);
            }
            (values, log, artifacts, artifact)
        };
        for source in [&foreign, &recaptured] {
            assert!(!source.capture_identity().same_capture(&local));
            let (_, foreign_log, _, foreign_artifact) = compact_candidate(source);
            let (mut values, mut local_log, artifacts, artifact) = compact_candidate(&local);
            assert_ne!(foreign_artifact, artifact);
            if fallback {
                local_log.push_pass(
                    ReconstructionPass::Skolemization,
                    vec![ReconstructionRecord::SkolemWitness {
                        original: witness,
                        witness: ValueSource::Constant(AnswerValue::DomainElement {
                            sort,
                            ordinal: 0,
                        }),
                        artifact,
                    }],
                );
            }
            local_log.replay(&local, &mut values, &artifacts).unwrap();
            match (
                &mut local_log.steps[0].records,
                &foreign_log.steps[0].records,
            ) {
                (
                    ReconstructionRecords::Boolean { records: local, .. },
                    ReconstructionRecords::Boolean {
                        records: foreign, ..
                    },
                ) => {
                    local[0] = foreign[0];
                }
                (
                    ReconstructionRecords::FreshIte { records: local, .. },
                    ReconstructionRecords::FreshIte {
                        records: foreign, ..
                    },
                ) => {
                    local[0] = foreign[0];
                }
                _ => unreachable!(),
            }
            assert_eq!(
                local_log.replay(&local, &mut values, &artifacts),
                Err(ArtifactError::AnswerContextMismatch),
                "fallback={fallback}, fresh_ite={fresh_ite}",
            );
        }
    }
    #[test]
    fn candidate_rejects_another_exports_ledger() {
        use crate::engine::artifact::{ArtifactRegistry, ScopeToken};
        let mut session = Session::new();
        let p = boolean(&mut session, "candidate");
        let first = session.assert(p, None).unwrap();
        let second = session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let export = |id| {
            let mut registry = ArtifactRegistry::with_capacity(0);
            let leaf = registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Scoped,
                        ProvenanceSet::for_snapshot([id], &snapshot).unwrap(),
                        ValidityContext::Scoped(ScopeToken::for_snapshot(&snapshot)),
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap();
            (leaf, registry.into_answer(&snapshot).unwrap())
        };
        let (left, old) = export(first);
        let (_, new) = export(second);
        let mut log = ReconstructionLog::identity(&snapshot);
        for _ in 0..snapshot.term_table().query_len() {
            log.project_identity(old.ids.answer_id(left).unwrap());
        }
        let values = vec![1; snapshot.term_table().query_len()];
        let mut candidate = EngineCandidate::new(values, log, new.ledger);
        assert!(
            candidate.reconstruct(&snapshot).is_err(),
            "candidate admitted mismatched export ledger"
        );
    }

    #[test]
    fn empty_candidate_rejects_another_exports_ledger() {
        use crate::engine::artifact::ArtifactRegistry;
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let export = || {
            let mut registry = ArtifactRegistry::with_capacity(0);
            registry
                .admit(
                    ArtifactMeta::new(
                        PassDiscipline::Local,
                        ProvenanceSet::for_local_scaffolding(&snapshot),
                        ValidityContext::Local,
                    )
                    .unwrap(),
                    &snapshot,
                )
                .unwrap();
            registry.into_answer(&snapshot).unwrap()
        };
        let old = export();
        let new = export();
        let log = ReconstructionLog::for_artifacts(&snapshot, old.ids.identity());
        let mut candidate = EngineCandidate::new(Vec::new(), log, new.ledger);
        assert!(matches!(
            candidate.reconstruct(&snapshot),
            Err(ArtifactError::AnswerContextMismatch)
        ));
    }
}
