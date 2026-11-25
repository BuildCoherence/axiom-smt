use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use crate::certify::candidate::{
    CandidateBuilder, CertifiedCandidate, CompletedCandidate, ExactValue, FunctionRow, ValueRef,
};
use crate::check_control::{CheckControl, ProducerFailure, ResourceKind};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::reconstruct::AnswerArtifacts;
#[cfg(feature = "proofs")]
use crate::model_candidate::SmtCandidate;
use crate::query::QuerySnapshot;
use crate::term::{Declaration, Operator, Sort, Term};

mod bit_vector;
pub(crate) use bit_vector::{
    certify_array_bit_vector, certify_bit_vector, certify_quantified_interpretation,
    BitVectorModelError,
};

static NEXT_MODEL: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ClassId {
    pub sort: Sort,
    pub ordinal: u32,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum GroundValue {
    Bool(bool),
    Uninterpreted(ClassId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Element {
    Bool(bool),
    Class(u32),
    BitVector(u32),
    Fresh,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ModelValue {
    model: u64,
    sort: Sort,
    element: Element,
}

impl ModelValue {
    pub(crate) fn sort(self) -> Sort {
        self.sort
    }

    pub(crate) fn as_bool(self) -> Option<bool> {
        match self.element {
            Element::Bool(value) => Some(value),
            Element::Class(_) | Element::BitVector(_) | Element::Fresh => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ModelError {
    IdentityExhausted,
    WrongCapture,
    UnknownSort(Sort),
    UnknownDeclaration(Declaration),
    InvalidGroundTerm(Term),
    MissingTermValues {
        expected: usize,
        actual: usize,
    },
    MissingGroundValue(Term),
    WrongArity {
        declaration: Declaration,
        expected: usize,
        actual: usize,
    },
    WrongSort {
        expected: Sort,
        actual: Sort,
    },
    AlienValue,
    UnknownValue,
    ConflictingRow(Declaration),
    InvalidRow(Declaration),
    InvalidBitVector(Term),
    BitVectorArtifact {
        node: u32,
        reason: crate::certify::bv_eval::BvArtifactReason,
    },
}

pub(crate) struct Domain {
    sort: Sort,
    values: Vec<ModelValue>,
    membership: FxHashSet<ModelValue>,
}

impl Domain {
    pub(crate) fn sort(&self) -> Sort {
        self.sort
    }

    pub(crate) fn values(&self) -> &[ModelValue] {
        &self.values
    }
}

pub(crate) struct Interpretation {
    declaration: Declaration,
    arguments: Vec<Sort>,
    result: Sort,
    rows: Vec<(Vec<ModelValue>, ModelValue)>,
    row_index: FxHashMap<Vec<ModelValue>, usize>,
    default: ModelValue,
}

impl Interpretation {
    pub(crate) fn declaration(&self) -> Declaration {
        self.declaration
    }

    pub(crate) fn arguments(&self) -> &[Sort] {
        &self.arguments
    }

    pub(crate) fn result(&self) -> Sort {
        self.result
    }

    pub(crate) fn rows(&self) -> &[(Vec<ModelValue>, ModelValue)] {
        &self.rows
    }

    pub(crate) fn default(&self) -> ModelValue {
        self.default
    }

    fn insert(&mut self, arguments: Vec<ModelValue>, output: ModelValue) -> Result<(), ModelError> {
        if let Some(&index) = self.row_index.get(&arguments) {
            if self.rows[index].1 != output {
                return Err(ModelError::ConflictingRow(self.declaration));
            }
        } else {
            let index = self.rows.len();
            self.row_index.insert(arguments.clone(), index);
            self.rows.push((arguments, output));
        }
        Ok(())
    }
}

pub(crate) struct FiniteModel {
    identity: u64,
    snapshot: QuerySnapshot,
    certified: Option<ModelCertificate>,
    bit_vectors: Option<Box<bit_vector::BitVectorModel>>,
    presentation: OnceLock<ModelPresentation>,
}

enum ModelCertificate {
    Ground(CertifiedCandidate),
    #[cfg(any(test, feature = "certify"))]
    Quantified(crate::certify::quantified_eval::handoff::CertifiedFiniteCandidate),
}

impl ModelCertificate {
    fn candidate(&self) -> &CompletedCandidate {
        match self {
            Self::Ground(candidate) => candidate.candidate(),
            #[cfg(any(test, feature = "certify"))]
            Self::Quantified(receipt) => receipt.candidate(),
        }
    }
}

#[derive(Default)]
struct ModelPresentation {
    domains: Vec<Domain>,
    domain_index: FxHashMap<Sort, usize>,
    interpretations: Vec<Interpretation>,
    interpretation_index: FxHashMap<Declaration, usize>,
    ground_values: FxHashMap<Term, ModelValue>,
    query_values: Vec<ModelValue>,
}

pub(crate) struct BuiltModel {
    model: FiniteModel,
    answer_artifacts: Option<AnswerArtifacts>,
}

impl BuiltModel {
    pub(crate) fn built(model: FiniteModel) -> Self {
        Self {
            model,
            answer_artifacts: None,
        }
    }

    pub(crate) fn with_artifacts(model: FiniteModel, answer_artifacts: AnswerArtifacts) -> Self {
        debug_assert!(answer_artifacts.validate_for(model.snapshot()).is_ok());
        Self {
            model,
            answer_artifacts: Some(answer_artifacts),
        }
    }

    #[cfg(test)]
    pub(crate) fn reconstruction_record_count(&self) -> usize {
        self.answer_artifacts
            .as_ref()
            .map_or(0, AnswerArtifacts::reconstruction_record_count)
    }

    pub(crate) fn get(&self) -> &FiniteModel {
        &self.model
    }
}

const COMPLETION_POLL_INTERVAL: usize = 1024;

struct CompletedTermValues {
    builder: CandidateBuilder,
    booleans: [ValueRef; 2],
    interned: FxHashMap<(Sort, u32), ValueRef>,
    domains: FxHashMap<Sort, Vec<ValueRef>>,
    terms: Vec<ValueRef>,
}

// Isolate the dense value pass from later completion state to limit hot-loop spills.
#[inline(never)]
fn complete_value_terms(
    snapshot: &QuerySnapshot,
    values: &[u32],
    control: &CheckControl,
) -> Result<CompletedTermValues, ProducerFailure<ModelError>> {
    let table = snapshot.term_table();
    let mut builder = CandidateBuilder::new(snapshot).map_err(|_| ModelError::IdentityExhausted)?;
    let booleans = [false, true].map(|value| builder.value(ExactValue::Bool(value)));
    let mut interned = FxHashMap::default();
    let mut domains = FxHashMap::<Sort, Vec<ValueRef>>::default();
    for (sort, _) in snapshot.live_sorts() {
        domains.insert(sort, Vec::new());
    }
    let mut terms = Vec::with_capacity(values.len());
    for (id, &encoded) in values.iter().enumerate() {
        if id.is_multiple_of(COMPLETION_POLL_INTERVAL) {
            poll(Some(control))?;
        }
        let node = table.node(id as u32);
        let value = if node.sort == snapshot.bool_sort() {
            *booleans
                .get(encoded as usize)
                .ok_or(ModelError::InvalidGroundTerm(node.term))?
        } else {
            let members = domains
                .get_mut(&node.sort)
                .ok_or(ModelError::UnknownSort(node.sort))?;
            *interned.entry((node.sort, encoded)).or_insert_with(|| {
                let value = builder.value(ExactValue::Uninterpreted {
                    sort: node.sort,
                    ordinal: encoded,
                });
                members.push(value);
                value
            })
        };
        terms.push(value);
        builder.reconstructed_term(id as u32, value);
    }
    Ok(CompletedTermValues {
        builder,
        booleans,
        interned,
        domains,
        terms,
    })
}

pub(crate) fn complete_term_values(
    snapshot: &QuerySnapshot,
    values: &[u32],
    control: &CheckControl,
) -> Result<CompletedCandidate, ProducerFailure<ModelError>> {
    poll(Some(control))?;
    let table = snapshot.term_table();
    if values.len() != table.query_len() {
        return Err(ModelError::MissingTermValues {
            expected: table.query_len(),
            actual: values.len(),
        }
        .into());
    }
    let CompletedTermValues {
        mut builder,
        booleans,
        // Keep interning storage alive through the remaining completion passes.
        interned: _interned,
        mut domains,
        terms,
    } = complete_value_terms(snapshot, values, control)?;
    let mut defaults = FxHashMap::default();
    defaults.insert(snapshot.bool_sort(), booleans[0]);
    let mut domain_position = FxHashMap::default();
    domain_position.insert(booleans[0], 0);
    domain_position.insert(booleans[1], 1);
    for (sort, _) in snapshot.live_sorts() {
        poll(Some(control))?;
        let mut members = domains.remove(&sort).expect("live sort has a domain");
        if members.is_empty() {
            members.push(builder.value(ExactValue::Uninterpreted { sort, ordinal: 0 }));
        }
        defaults.insert(sort, members[0]);
        for (position, &member) in members.iter().enumerate() {
            domain_position.insert(member, position);
        }
        builder.domain(sort, members);
    }
    let mut declaration_index = Vec::new();
    let mut interpretations = Vec::with_capacity(snapshot.live_declarations().len());
    for (declaration, signature) in snapshot.live_declarations() {
        poll(Some(control))?;
        let default = *defaults
            .get(&signature.result)
            .ok_or(ModelError::UnknownSort(signature.result))?;
        let (index, _) = snapshot
            .declaration_entry(declaration)
            .expect("captured live declaration");
        let index = index as usize;
        if declaration_index.len() <= index {
            declaration_index.resize(index + 1, None);
        }
        declaration_index[index] = Some(interpretations.len());
        interpretations.push((
            declaration,
            default,
            FxHashMap::<Vec<ValueRef>, ValueRef>::default(),
        ));
    }
    let mut arguments = Vec::new();
    for id in 0..terms.len() {
        if id.is_multiple_of(COMPLETION_POLL_INTERVAL) {
            poll(Some(control))?;
        }
        if let Some(declaration) = table.applied_declaration(id as u32) {
            let (index, _) = snapshot
                .declaration_entry(declaration)
                .ok_or(ModelError::UnknownDeclaration(declaration))?;
            let index = declaration_index
                .get(index as usize)
                .copied()
                .flatten()
                .ok_or(ModelError::UnknownDeclaration(declaration))?;
            let (_, default, rows) = &mut interpretations[index];
            if table.args(id as u32).is_empty() {
                *default = terms[id];
                continue;
            }
            arguments.clear();
            arguments.extend(
                table
                    .args(id as u32)
                    .iter()
                    .map(|&child| terms[child as usize]),
            );
            if let Some(&previous) = rows.get(arguments.as_slice()) {
                if previous != terms[id] {
                    return Err(ModelError::ConflictingRow(declaration).into());
                }
            } else {
                rows.insert(arguments.clone(), terms[id]);
            }
        }
    }
    for (declaration, default, rows) in interpretations {
        poll(Some(control))?;
        let mut rows = rows.into_iter().collect::<Vec<_>>();
        rows.sort_by(|left, right| {
            left.0
                .iter()
                .map(|argument| domain_position[argument])
                .cmp(right.0.iter().map(|argument| domain_position[argument]))
        });
        builder.interpretation(
            declaration,
            Some(default),
            rows.into_iter()
                .map(|(arguments, result)| FunctionRow::new(arguments, result))
                .collect(),
        );
    }
    poll(Some(control))?;
    Ok(builder.finish())
}

impl FiniteModel {
    pub(crate) fn from_certified(
        snapshot: QuerySnapshot,
        certified: CertifiedCandidate,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<ModelError>> {
        poll(Some(control))?;
        let identity = NEXT_MODEL
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            })
            .map_err(|_| {
                ProducerFailure::Stopped(
                    control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
                )
            })?;
        if !certified.candidate().binding().matches_snapshot(&snapshot) {
            return Err(ModelError::WrongCapture.into());
        }
        poll(Some(control))?;
        Ok(Self {
            identity,
            snapshot,
            certified: Some(ModelCertificate::Ground(certified)),
            bit_vectors: None,
            presentation: OnceLock::new(),
        })
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn from_quantified(
        snapshot: QuerySnapshot,
        receipt: crate::certify::quantified_eval::handoff::CertifiedFiniteCandidate,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<ModelError>> {
        poll(Some(control))?;
        receipt
            .authorize(&snapshot, receipt.candidate())
            .map_err(|_| ModelError::WrongCapture)?;
        let identity = NEXT_MODEL
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            })
            .map_err(|_| {
                ProducerFailure::Stopped(
                    control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
                )
            })?;
        poll(Some(control))?;
        let model = Self {
            identity,
            snapshot,
            certified: Some(ModelCertificate::Quantified(receipt)),
            bit_vectors: None,
            presentation: OnceLock::new(),
        };
        let presentation = model.materialize_controlled(
            model.certified.as_ref().unwrap().candidate(),
            control,
            crate::certify::quantified_eval::finite::FINITE_MEMORY_BYTES,
        )?;
        model
            .presentation
            .set(presentation)
            .map_err(|_| ModelError::WrongCapture)?;
        poll(Some(control))?;
        Ok(model)
    }

    pub(crate) fn is_quantified_finite(&self) -> bool {
        #[cfg(any(test, feature = "certify"))]
        if matches!(self.certified, Some(ModelCertificate::Quantified(_))) {
            return true;
        }
        false
    }

    fn presentation(&self) -> &ModelPresentation {
        self.presentation.get_or_init(|| {
            let candidate = self
                .certified
                .as_ref()
                .expect("certified model backing")
                .candidate();
            self.materialize(candidate)
        })
    }

    fn presentation_mut(&mut self) -> &mut ModelPresentation {
        self.presentation();
        self.presentation.get_mut().expect("model presentation")
    }

    fn materialize(&self, candidate: &CompletedCandidate) -> ModelPresentation {
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        self.materialize_controlled(candidate, &control, usize::MAX)
            .expect("validated model presentation")
    }

    fn materialize_controlled(
        &self,
        candidate: &CompletedCandidate,
        control: &CheckControl,
        memory: usize,
    ) -> Result<ModelPresentation, ProducerFailure<ModelError>> {
        use crate::certify::qf_uf::{CertifierFailure, Poller};
        let failure = |error| match error {
            CertifierFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
            CertifierFailure::Rejected(_) => ProducerFailure::Invalid(ModelError::WrongCapture),
        };
        let mut storage = Poller::bounded(control, memory);
        let mut values = Vec::new();
        storage
            .reserve(&mut values, candidate.values().len())
            .map_err(failure)?;
        for value in candidate.values() {
            poll(Some(control))?;
            values.push(match *value {
                ExactValue::Bool(value) => ModelValue {
                    model: self.identity,
                    sort: self.snapshot.bool_sort(),
                    element: Element::Bool(value),
                },
                ExactValue::Uninterpreted { sort, ordinal } => ModelValue {
                    model: self.identity,
                    sort,
                    element: Element::Class(ordinal),
                },
            });
        }
        let resolve = |value: ValueRef| values[value.index()];
        let mut presentation = ModelPresentation::default();
        storage
            .reserve(&mut presentation.domains, candidate.domains().len() + 1)
            .map_err(failure)?;
        storage
            .reserve_map(
                &mut presentation.domain_index,
                candidate.domains().len() + 1,
            )
            .map_err(failure)?;
        storage
            .reserve(
                &mut presentation.interpretations,
                candidate.interpretations().len(),
            )
            .map_err(failure)?;
        storage
            .reserve_map(
                &mut presentation.interpretation_index,
                candidate.interpretations().len(),
            )
            .map_err(failure)?;
        let mut booleans = Vec::new();
        storage.reserve(&mut booleans, 2).map_err(failure)?;
        booleans.extend([false, true].map(|value| self.boolean(value)));
        let mut membership = FxHashSet::default();
        storage.reserve_set(&mut membership, 2).map_err(failure)?;
        membership.extend(booleans.iter().copied());
        presentation
            .domain_index
            .insert(self.snapshot.bool_sort(), 0);
        presentation.domains.push(Domain {
            sort: self.snapshot.bool_sort(),
            values: booleans,
            membership,
        });
        for domain in candidate.domains() {
            poll(Some(control))?;
            let mut members = Vec::new();
            storage
                .reserve(&mut members, domain.members.len())
                .map_err(failure)?;
            let mut membership = FxHashSet::default();
            storage
                .reserve_set(&mut membership, domain.members.len())
                .map_err(failure)?;
            for &member in &domain.members {
                poll(Some(control))?;
                let value = resolve(member);
                members.push(value);
                membership.insert(value);
            }
            presentation
                .domain_index
                .insert(domain.sort, presentation.domains.len());
            presentation.domains.push(Domain {
                sort: domain.sort,
                values: members,
                membership,
            });
        }
        for interpretation in candidate.interpretations() {
            poll(Some(control))?;
            let declaration = interpretation.declaration;
            let signature = self
                .snapshot
                .declaration(declaration)
                .ok_or(ModelError::WrongCapture)?;
            let mut arguments = Vec::new();
            storage
                .reserve(&mut arguments, signature.arguments.len())
                .map_err(failure)?;
            arguments.extend_from_slice(&signature.arguments);
            let mut output = Interpretation {
                declaration,
                arguments,
                result: signature.result,
                rows: Vec::new(),
                row_index: FxHashMap::default(),
                default: resolve(interpretation.default.ok_or(ModelError::WrongCapture)?),
            };
            storage
                .reserve(&mut output.rows, interpretation.rows.len())
                .map_err(failure)?;
            storage
                .reserve_map(&mut output.row_index, interpretation.rows.len())
                .map_err(failure)?;
            for row in &interpretation.rows {
                poll(Some(control))?;
                let mut arguments = Vec::new();
                let mut key = Vec::new();
                storage
                    .reserve(&mut arguments, row.arguments.len())
                    .map_err(failure)?;
                storage
                    .reserve(&mut key, row.arguments.len())
                    .map_err(failure)?;
                for &argument in &row.arguments {
                    poll(Some(control))?;
                    let value = resolve(argument);
                    arguments.push(value);
                    key.push(value);
                }
                output.row_index.insert(key, output.rows.len());
                output.rows.push((arguments, resolve(row.result)));
            }
            presentation
                .interpretation_index
                .insert(declaration, presentation.interpretations.len());
            presentation.interpretations.push(output);
        }
        storage
            .reserve(
                &mut presentation.query_values,
                self.snapshot.term_table().query_len(),
            )
            .map_err(failure)?;
        presentation
            .query_values
            .resize(self.snapshot.term_table().query_len(), self.boolean(false));
        for &(id, value) in candidate.reconstructed_terms() {
            poll(Some(control))?;
            presentation.query_values[id as usize] = resolve(value);
        }
        Ok(presentation)
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn from_candidate(candidate: SmtCandidate) -> Result<Self, ModelError> {
        match Self::from_candidate_inner(candidate, None) {
            Ok(model) => Ok(model),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded model construction"),
        }
    }

    #[cfg(feature = "proofs")]
    pub(crate) fn from_candidate_controlled(
        candidate: SmtCandidate,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<ModelError>> {
        Self::from_candidate_inner(candidate, Some(control))
    }

    #[cfg(test)]
    fn from_term_values(snapshot: QuerySnapshot, values: &[u32]) -> Result<Self, ModelError> {
        let table = snapshot.term_table();
        let terms = (0..values.len() as u32)
            .map(|id| {
                let node = table.node(id);
                let value = values[id as usize];
                let ground = if node.sort == snapshot.bool_sort() {
                    GroundValue::Bool(value != 0)
                } else {
                    GroundValue::Uninterpreted(ClassId {
                        sort: node.sort,
                        ordinal: value,
                    })
                };
                (node.term, ground)
            })
            .collect();
        match Self::from_parts(snapshot, terms, None) {
            Ok(model) => Ok(model),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded model construction"),
        }
    }

    #[cfg(feature = "proofs")]
    fn from_candidate_inner(
        candidate: SmtCandidate,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<ModelError>> {
        let snapshot = candidate.checked().encoding().snapshot().clone();
        let values = candidate.values().collect();
        Self::from_parts(snapshot, values, control)
    }

    fn from_parts(
        snapshot: QuerySnapshot,
        mut terms: Vec<(Term, GroundValue)>,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<ModelError>> {
        poll(control)?;
        let identity =
            match NEXT_MODEL.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
                value.checked_add(1)
            }) {
                Ok(identity) => identity,
                Err(_) => {
                    return Err(match control {
                        Some(control) => ProducerFailure::Stopped(
                            control.exhaust(ResourceKind::IdentityCapacity).unwrap_err(),
                        ),
                        None => ProducerFailure::Invalid(ModelError::IdentityExhausted),
                    });
                }
            };
        let mut classes: FxHashMap<Sort, BTreeSet<u32>> = FxHashMap::default();
        for &(_, ground) in &terms {
            poll(control)?;
            if let GroundValue::Uninterpreted(class) = ground {
                let sort = snapshot
                    .sort(class.sort)
                    .ok_or(ModelError::UnknownSort(class.sort))?;
                if sort.name.is_none() {
                    return Err(ModelError::UnknownSort(class.sort).into());
                }
                classes.entry(class.sort).or_default().insert(class.ordinal);
            }
        }

        let mut model = Self {
            identity,
            snapshot,
            certified: None,
            bit_vectors: None,
            presentation: OnceLock::from(ModelPresentation::default()),
        };
        model.add_domain(model.snapshot.bool_sort(), &classes, control)?;
        let mut live_sorts = Vec::new();
        for (sort, _) in model.snapshot.live_sorts() {
            poll(control)?;
            live_sorts.push(sort);
        }
        for sort in live_sorts {
            poll(control)?;
            model.add_domain(sort, &classes, control)?;
        }
        let mut live_declarations = Vec::new();
        for (declaration, _) in model.snapshot.live_declarations() {
            poll(control)?;
            live_declarations.push(declaration);
        }
        for declaration in live_declarations {
            poll(control)?;
            model.add_declaration(declaration, &classes, control)?;
        }
        poll(control)?;
        terms.sort_by_key(|(term, _)| term.identity_key());
        let table = Arc::clone(model.snapshot.term_table());
        model.presentation_mut().ground_values.reserve(terms.len());
        for &(term, ground) in &terms {
            poll(control)?;
            let node = table
                .find(term)
                .map(|id| table.node(id))
                .ok_or(ModelError::InvalidGroundTerm(term))?;
            model.add_domain(node.sort, &classes, control)?;
            if let Operator::Apply(declaration) = node.operator {
                model.add_declaration(declaration, &classes, control)?;
            }
            let value = model.ground_value(ground)?;
            model.validate_value(value, node.sort)?;
            model.presentation_mut().ground_values.insert(term, value);
        }
        for (term, _) in terms {
            poll(control)?;
            let id = table
                .find(term)
                .ok_or(ModelError::InvalidGroundTerm(term))?;
            if let Operator::Apply(declaration) = table.node(id).operator {
                let mut arguments = Vec::with_capacity(table.args(id).len());
                for &child in table.args(id) {
                    poll(control)?;
                    let child = table.node(child).term;
                    arguments.push(
                        model
                            .presentation()
                            .ground_values
                            .get(&child)
                            .copied()
                            .ok_or(ModelError::MissingGroundValue(child))?,
                    );
                }
                let output = model
                    .presentation()
                    .ground_values
                    .get(&term)
                    .copied()
                    .ok_or(ModelError::MissingGroundValue(term))?;
                model.insert_row_inner(declaration, arguments, output, control)?;
            }
        }
        poll(control)?;
        Ok(model)
    }

    pub(crate) fn snapshot(&self) -> &QuerySnapshot {
        &self.snapshot
    }

    pub(crate) fn domains(&self) -> &[Domain] {
        &self.presentation().domains
    }

    pub(crate) fn interpretations(&self) -> &[Interpretation] {
        &self.presentation().interpretations
    }

    pub(crate) fn domain(&self, sort: Sort) -> Result<&[ModelValue], ModelError> {
        let index = self
            .presentation()
            .domain_index
            .get(&sort)
            .copied()
            .ok_or(ModelError::UnknownSort(sort))?;
        Ok(&self.presentation().domains[index].values)
    }

    pub(crate) fn value(&self, term: Term) -> Option<ModelValue> {
        self.snapshot
            .term_table()
            .find(term)
            .and_then(|id| self.presentation().query_values.get(id as usize))
            .copied()
            .or_else(|| self.presentation().ground_values.get(&term).copied())
    }

    pub(crate) fn boolean(&self, value: bool) -> ModelValue {
        ModelValue {
            model: self.identity,
            sort: self.snapshot.bool_sort(),
            element: Element::Bool(value),
        }
    }

    pub(crate) fn apply(
        &self,
        declaration: Declaration,
        arguments: &[ModelValue],
    ) -> Result<ModelValue, ModelError> {
        match self.apply_inner(declaration, arguments, None) {
            Ok(value) => Ok(value),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded model application"),
        }
    }

    pub(crate) fn apply_controlled(
        &self,
        declaration: Declaration,
        arguments: &[ModelValue],
        control: &CheckControl,
    ) -> Result<ModelValue, ProducerFailure<ModelError>> {
        self.apply_inner(declaration, arguments, Some(control))
    }

    fn apply_inner(
        &self,
        declaration: Declaration,
        arguments: &[ModelValue],
        control: Option<&CheckControl>,
    ) -> Result<ModelValue, ProducerFailure<ModelError>> {
        poll(control)?;
        let index = self
            .presentation()
            .interpretation_index
            .get(&declaration)
            .copied()
            .ok_or(ModelError::UnknownDeclaration(declaration))?;
        let interpretation = &self.presentation().interpretations[index];
        self.validate_arguments(interpretation, arguments, control)?;
        poll(control)?;
        let output = match interpretation.row_index.get(arguments) {
            Some(&index) => {
                let (stored_arguments, output) = interpretation
                    .rows
                    .get(index)
                    .ok_or(ModelError::InvalidRow(declaration))?;
                if stored_arguments.len() != arguments.len() {
                    return Err(ModelError::WrongArity {
                        declaration,
                        expected: arguments.len(),
                        actual: stored_arguments.len(),
                    }
                    .into());
                }
                if stored_arguments != arguments {
                    return Err(ModelError::InvalidRow(declaration).into());
                }
                *output
            }
            None => interpretation.default,
        };
        self.validate_value(output, interpretation.result)?;
        Ok(output)
    }

    fn add_domain(
        &mut self,
        sort: Sort,
        classes: &FxHashMap<Sort, BTreeSet<u32>>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ModelError>> {
        poll(control)?;
        if self.presentation().domain_index.contains_key(&sort) {
            return Ok(());
        }
        let description = self
            .snapshot
            .sort(sort)
            .ok_or(ModelError::UnknownSort(sort))?;
        let values = if description.name.is_none() {
            [false, true].map(|value| self.boolean(value)).to_vec()
        } else if let Some(ordinals) = classes.get(&sort) {
            let mut values = Vec::with_capacity(ordinals.len());
            for &ordinal in ordinals {
                poll(control)?;
                values.push(ModelValue {
                    model: self.identity,
                    sort,
                    element: Element::Class(ordinal),
                });
            }
            values
        } else {
            vec![ModelValue {
                model: self.identity,
                sort,
                element: Element::Fresh,
            }]
        };
        let index = self.presentation().domains.len();
        self.presentation_mut().domain_index.insert(sort, index);
        let mut membership = FxHashSet::with_capacity_and_hasher(values.len(), Default::default());
        for &value in &values {
            poll(control)?;
            membership.insert(value);
        }
        self.presentation_mut().domains.push(Domain {
            sort,
            values,
            membership,
        });
        Ok(())
    }

    fn add_declaration(
        &mut self,
        declaration: Declaration,
        classes: &FxHashMap<Sort, BTreeSet<u32>>,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ModelError>> {
        poll(control)?;
        if self
            .presentation()
            .interpretation_index
            .contains_key(&declaration)
        {
            return Ok(());
        }
        let signature = self
            .snapshot
            .declaration(declaration)
            .ok_or(ModelError::UnknownDeclaration(declaration))?
            .clone();
        for &sort in signature
            .arguments
            .iter()
            .chain(std::iter::once(&signature.result))
        {
            poll(control)?;
            self.add_domain(sort, classes, control)?;
        }
        let default = self.domain(signature.result)?[0];
        let index = self.presentation().interpretations.len();
        self.presentation_mut()
            .interpretation_index
            .insert(declaration, index);
        self.presentation_mut()
            .interpretations
            .push(Interpretation {
                declaration,
                arguments: signature.arguments,
                result: signature.result,
                rows: Vec::new(),
                row_index: FxHashMap::default(),
                default,
            });
        Ok(())
    }

    fn ground_value(&self, ground: GroundValue) -> Result<ModelValue, ModelError> {
        match ground {
            GroundValue::Bool(value) => Ok(self.boolean(value)),
            GroundValue::Uninterpreted(class) => {
                let value = ModelValue {
                    model: self.identity,
                    sort: class.sort,
                    element: Element::Class(class.ordinal),
                };
                self.validate_value(value, class.sort)?;
                Ok(value)
            }
        }
    }

    fn validate_value(&self, value: ModelValue, expected: Sort) -> Result<(), ModelError> {
        if value.model != self.identity {
            return Err(ModelError::AlienValue);
        }
        if value.sort != expected {
            return Err(ModelError::WrongSort {
                expected,
                actual: value.sort,
            });
        }
        if let Some(bit_vectors) = &self.bit_vectors {
            if matches!(value.element, Element::BitVector(_)) {
                return bit_vectors.validate_value(value);
            }
        }
        let index = self
            .presentation()
            .domain_index
            .get(&expected)
            .copied()
            .ok_or(ModelError::UnknownSort(expected))?;
        if !self.presentation().domains[index]
            .membership
            .contains(&value)
        {
            return Err(ModelError::UnknownValue);
        }
        Ok(())
    }

    fn validate_arguments(
        &self,
        interpretation: &Interpretation,
        arguments: &[ModelValue],
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ModelError>> {
        if arguments.len() != interpretation.arguments.len() {
            return Err(ModelError::WrongArity {
                declaration: interpretation.declaration,
                expected: interpretation.arguments.len(),
                actual: arguments.len(),
            }
            .into());
        }
        for (&value, &sort) in arguments.iter().zip(&interpretation.arguments) {
            poll(control)?;
            self.validate_value(value, sort)?;
        }
        Ok(())
    }

    #[cfg(test)]
    fn insert_row(
        &mut self,
        declaration: Declaration,
        arguments: Vec<ModelValue>,
        output: ModelValue,
    ) -> Result<(), ModelError> {
        match self.insert_row_inner(declaration, arguments, output, None) {
            Ok(()) => Ok(()),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded row insertion"),
        }
    }

    fn insert_row_inner(
        &mut self,
        declaration: Declaration,
        arguments: Vec<ModelValue>,
        output: ModelValue,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ModelError>> {
        poll(control)?;
        let index = self
            .presentation()
            .interpretation_index
            .get(&declaration)
            .copied()
            .ok_or(ModelError::UnknownDeclaration(declaration))?;
        let interpretation = &self.presentation().interpretations[index];
        self.validate_arguments(interpretation, &arguments, control)?;
        self.validate_value(output, interpretation.result)?;
        self.presentation_mut().interpretations[index].insert(arguments, output)?;
        Ok(())
    }
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

#[cfg(all(test, feature = "proofs"))]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;
    use std::sync::Arc;
    use std::time::Duration;

    use crate::check_control::{ProducerFailure, StopReason};
    use crate::encoding::{Encoding, TheoryAtom, Variable};
    use crate::encoding_check::check;
    use crate::model_candidate::{CandidateError, ClassId};
    use crate::model_eval::{
        evaluate_current_term, validate_original_roots, validate_original_roots_controlled,
        ModelEvalError,
    };
    use crate::query::CheckLimits;
    use crate::session::Session;

    fn empty_model() -> (FiniteModel, Sort, Declaration, Declaration, Declaration) {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let bool_sort = session.bool_sort();
        let constant = session.declare("unused", &[], v).unwrap();
        let function = session.declare("unused-f", &[u, v], u).unwrap();
        let predicate = session.declare("unused-p", &[u], bool_sort).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let candidate =
            SmtCandidate::from_partition(checked, HashMap::new(), HashMap::new()).unwrap();
        (
            FiniteModel::from_candidate(candidate).unwrap(),
            u,
            constant,
            function,
            predicate,
        )
    }

    struct GroundFixture {
        session: Session,
        checked: Arc<crate::encoding_check::CheckedEncoding>,
        assignment: HashMap<Variable, bool>,
        classes: HashMap<Term, ClassId>,
        u: Sort,
        v: Sort,
        a: Term,
        b: Term,
        c: Term,
        fa: Term,
        hc: Term,
        phc: Term,
        qc: Term,
        conditional: Term,
        a_decl: Declaration,
        b_decl: Declaration,
        c_decl: Declaration,
        f: Declaration,
        h: Declaration,
        p: Declaration,
        q: Declaration,
        unused: Declaration,
        alias: Declaration,
    }

    fn ground_fixture() -> GroundFixture {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let bool_sort = session.bool_sort();
        let a_decl = session.declare("a", &[], u).unwrap();
        let b_decl = session.declare("b", &[], u).unwrap();
        let c_decl = session.declare("c", &[], bool_sort).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let h = session.declare("h", &[bool_sort], u).unwrap();
        let p = session.declare("p", &[u], bool_sort).unwrap();
        let q = session.declare("q", &[bool_sort], bool_sort).unwrap();
        let unused = session.declare("unused", &[], v).unwrap();
        let alias = session.declare("alias", &[], u).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let c = session.apply(c_decl, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let hc = session.apply(h, &[c]).unwrap();
        let phc = session.apply(p, &[hc]).unwrap();
        let qc = session.apply(q, &[c]).unwrap();
        let conditional = session.construct(Operator::Ite, &[c, a, b]).unwrap();
        let eq_fa_b = session.construct(Operator::Equal, &[fa, b]).unwrap();
        let eq_ite_a = session
            .construct(Operator::Equal, &[conditional, a])
            .unwrap();
        for term in [phc, qc, eq_fa_b, eq_ite_a] {
            session.assert(term, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let u0 = ClassId {
            sort: u,
            ordinal: 7,
        };
        let u1 = ClassId {
            sort: u,
            ordinal: 11,
        };
        let classes = HashMap::from([(a, u0), (b, u1), (fa, u1), (hc, u0), (conditional, u0)]);
        let values: HashMap<_, _> = classes
            .iter()
            .map(|(&term, &class)| (term, GroundValue::Uninterpreted(class)))
            .chain([
                (c, GroundValue::Bool(true)),
                (phc, GroundValue::Bool(true)),
                (qc, GroundValue::Bool(true)),
                (eq_fa_b, GroundValue::Bool(true)),
                (eq_ite_a, GroundValue::Bool(true)),
            ])
            .collect();
        let encoded = checked.encoding();
        let variables: HashSet<_> = encoded
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(encoded.theory_atoms().iter().copied().map(Variable::Theory))
            .chain(
                encoded
                    .assertions()
                    .iter()
                    .map(|assertion| assertion.selector.variable),
            )
            .collect();
        let assignment = variables
            .into_iter()
            .map(|variable| {
                let value = match variable {
                    Variable::Selector(_) => true,
                    Variable::Theory(TheoryAtom::BooleanApplication(term))
                    | Variable::Definition(term) => values[&term] == GroundValue::Bool(true),
                    Variable::Theory(TheoryAtom::Equality(left, right)) => {
                        values[&left] == values[&right]
                    }
                    Variable::DistinctPair { term, left, right } => {
                        let arguments = &snapshot.term(term).unwrap().arguments;
                        values[&arguments[left]] != values[&arguments[right]]
                    }
                };
                (variable, value)
            })
            .collect();
        GroundFixture {
            session,
            checked,
            assignment,
            classes,
            u,
            v,
            a,
            b,
            c,
            fa,
            hc,
            phc,
            qc,
            conditional,
            a_decl,
            b_decl,
            c_decl,
            f,
            h,
            p,
            q,
            unused,
            alias,
        }
    }

    fn model_from_fixture(fixture: &GroundFixture) -> FiniteModel {
        let candidate = SmtCandidate::from_partition(
            fixture.checked.clone(),
            fixture.assignment.clone(),
            fixture.classes.clone(),
        )
        .unwrap();
        FiniteModel::from_candidate(candidate).unwrap()
    }

    #[test]
    fn original_validator_detects_corrupted_table_after_legal_candidate() {
        let fixture = ground_fixture();
        let mut model = model_from_fixture(&fixture);
        assert_eq!(validate_original_roots(&model), Ok(()));
        let index = model.presentation().interpretation_index[&fixture.p];
        let row = model.presentation().interpretations[index].row_index
            [&vec![model.value(fixture.hc).unwrap()]];
        model.presentation_mut().interpretations[index].rows[row].1 = model.boolean(false);
        assert_eq!(
            validate_original_roots(&model),
            Err(ModelEvalError::FalseAssertion(
                model.snapshot().assertions()[0].id
            ))
        );
        assert_eq!(
            validate_original_roots_controlled(&model, &CheckControl::new(&CheckLimits::default()),),
            Err(ProducerFailure::Invalid(ModelEvalError::FalseAssertion(
                model.snapshot().assertions()[0].id
            )))
        );
    }

    #[test]
    fn deep_original_validator_rejects_wrong_model_on_small_stack() {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let mut term = session.apply(declaration, &[]).unwrap();
        let mut values = HashMap::from([(term, true)]);
        for depth in 1..=5_000 {
            term = session.construct(Operator::Not, &[term]).unwrap();
            values.insert(term, depth % 2 == 0);
        }
        let assertion = session.assert(term, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let required: HashSet<_> = checked
            .encoding()
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(
                checked
                    .encoding()
                    .assertions()
                    .iter()
                    .map(|assertion| assertion.selector.variable),
            )
            .collect();
        let assignment = required
            .into_iter()
            .map(|variable| {
                let value = match variable {
                    Variable::Selector(_) => true,
                    Variable::Definition(term)
                    | Variable::Theory(TheoryAtom::BooleanApplication(term)) => values[&term],
                    other => panic!("unexpected variable {other:?}"),
                };
                (variable, value)
            })
            .collect();
        let candidate = SmtCandidate::from_partition(checked, assignment, HashMap::new()).unwrap();
        let mut model = FiniteModel::from_candidate(candidate).unwrap();
        std::thread::Builder::new()
            .stack_size(64 * 1024)
            .spawn(move || {
                assert_eq!(validate_original_roots(&model), Ok(()));
                let index = model.presentation().interpretation_index[&declaration];
                let row = model.presentation().interpretations[index].row_index[&Vec::new()];
                model.presentation_mut().interpretations[index].rows[row].1 = model.boolean(false);
                assert_eq!(
                    validate_original_roots(&model),
                    Err(ModelEvalError::FalseAssertion(assertion))
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn controlled_model_stops_while_building_many_rows() {
        let mut session = Session::new();
        let mut declarations = Vec::new();
        for index in 0..128 {
            let declaration = session
                .declare(format!("p{index}"), &[], session.bool_sort())
                .unwrap();
            let term = session.apply(declaration, &[]).unwrap();
            session.assert(term, None).unwrap();
            declarations.push(declaration);
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let required: HashSet<_> = checked
            .encoding()
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(
                checked
                    .encoding()
                    .assertions()
                    .iter()
                    .map(|assertion| assertion.selector.variable),
            )
            .chain(
                checked
                    .encoding()
                    .theory_atoms()
                    .iter()
                    .copied()
                    .map(Variable::Theory),
            )
            .collect();
        let assignment: HashMap<_, _> = required
            .into_iter()
            .map(|variable| (variable, true))
            .collect();
        let make_candidate = || {
            SmtCandidate::from_partition(checked.clone(), assignment.clone(), HashMap::new())
                .unwrap()
        };
        let baseline = FiniteModel::from_candidate(make_candidate()).unwrap();
        let row_count: usize = baseline
            .interpretations()
            .iter()
            .map(|table| table.rows().len())
            .sum();
        assert_eq!(row_count, declarations.len());
        let calls = Rc::new(Cell::new(0));
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                Duration::ZERO
            }
        });
        let controlled =
            FiniteModel::from_candidate_controlled(make_candidate(), &control).unwrap();
        for declaration in &declarations {
            assert_eq!(
                baseline.apply(*declaration, &[]),
                Ok(baseline.boolean(true))
            );
            assert_eq!(
                controlled.apply(*declaration, &[]),
                Ok(controlled.boolean(true))
            );
        }
        let stop_after = calls.get() - row_count / 2;
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                let count = calls.get() + 1;
                calls.set(count);
                if count >= stop_after {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        assert!(matches!(
            FiniteModel::from_candidate_controlled(make_candidate(), &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), stop_after);
    }

    #[test]
    fn original_validator_identifies_false_assumption() {
        let mut session = Session::new();
        let p = session.declare("p", &[], session.bool_sort()).unwrap();
        let term = session.apply(p, &[]).unwrap();
        let snapshot = session
            .prepare_query(&[term], CheckLimits::default())
            .unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        let encoded = checked.encoding();
        let required: HashSet<_> = encoded
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(
                encoded
                    .assumptions()
                    .iter()
                    .map(|assumption| assumption.literal.variable),
            )
            .chain(encoded.theory_atoms().iter().copied().map(Variable::Theory))
            .chain(encoded.term_literal(term).map(|literal| literal.variable))
            .collect();
        let assignment = required
            .into_iter()
            .map(|variable| (variable, true))
            .collect();
        let candidate = SmtCandidate::from_partition(checked, assignment, HashMap::new()).unwrap();
        let mut model = FiniteModel::from_candidate(candidate).unwrap();
        assert_eq!(validate_original_roots(&model), Ok(()));
        let index = model.presentation().interpretation_index[&p];
        let row = model.presentation().interpretations[index].row_index[&Vec::new()];
        model.presentation_mut().interpretations[index].rows[row].1 = model.boolean(false);
        assert_eq!(
            validate_original_roots(&model),
            Err(ModelEvalError::FalseAssumption(0))
        );
    }

    #[test]
    fn finite_ground_oracle_and_reordered_equivalents() {
        let mut fixture = ground_fixture();
        let model = model_from_fixture(&fixture);
        let s = &mut fixture.session;
        let u0 = model.value(fixture.a).unwrap();
        let u1 = model.value(fixture.b).unwrap();
        let false_term = s.bool_const(false).unwrap();
        let not_c = s.construct(Operator::Not, &[fixture.c]).unwrap();
        let alias = s.apply(fixture.alias, &[]).unwrap();
        let f_of_ite = s.apply(fixture.f, &[fixture.conditional]).unwrap();
        let f_of_b = s.apply(fixture.f, &[fixture.b]).unwrap();
        let h_of_false = s.apply(fixture.h, &[not_c]).unwrap();
        let p_of_h_false = s.apply(fixture.p, &[h_of_false]).unwrap();
        let q_of_false = s.apply(fixture.q, &[not_c]).unwrap();
        let equal_ab = s
            .construct(Operator::Equal, &[fixture.a, fixture.b])
            .unwrap();
        let equal_ba = s
            .construct(Operator::Equal, &[fixture.b, fixture.a])
            .unwrap();
        let equal_alias_a = s.construct(Operator::Equal, &[alias, fixture.a]).unwrap();
        let distinct_ab = s
            .construct(Operator::Distinct, &[fixture.a, fixture.b])
            .unwrap();
        let distinct_ba = s
            .construct(Operator::Distinct, &[fixture.b, fixture.a])
            .unwrap();
        let distinct_aba = s
            .construct(Operator::Distinct, &[fixture.a, fixture.b, alias])
            .unwrap();
        let distinct_baa = s
            .construct(Operator::Distinct, &[fixture.b, alias, fixture.a])
            .unwrap();
        let and = s
            .construct(Operator::And, &[fixture.c, fixture.phc, p_of_h_false])
            .unwrap();
        let or = s
            .construct(Operator::Or, &[false_term, q_of_false])
            .unwrap();
        let implies = s
            .construct(Operator::Implies, &[fixture.c, q_of_false])
            .unwrap();
        let xor = s
            .construct(Operator::Xor, &[fixture.c, q_of_false])
            .unwrap();
        let bool_ite = s.construct(Operator::Ite, &[not_c, fixture.c, or]).unwrap();
        let u_ite = s
            .construct(Operator::Ite, &[not_c, fixture.a, fixture.b])
            .unwrap();
        for (term, expected) in [
            (alias, u0),
            (f_of_ite, u1),
            (f_of_b, u0),
            (h_of_false, u0),
            (p_of_h_false, model.boolean(true)),
            (q_of_false, model.boolean(false)),
            (equal_ab, model.boolean(false)),
            (equal_ba, model.boolean(false)),
            (equal_alias_a, model.boolean(true)),
            (distinct_ab, model.boolean(true)),
            (distinct_ba, model.boolean(true)),
            (distinct_aba, model.boolean(false)),
            (distinct_baa, model.boolean(false)),
            (and, model.boolean(true)),
            (or, model.boolean(false)),
            (implies, model.boolean(false)),
            (xor, model.boolean(true)),
            (bool_ite, model.boolean(false)),
            (u_ite, u1),
        ] {
            assert_eq!(evaluate_current_term(&model, s, term), Ok(expected));
        }
        assert_eq!(validate_original_roots(&model), Ok(()));
    }

    #[test]
    fn bounded_boolean_and_uninterpreted_domain_oracle() {
        let mut fixture = ground_fixture();
        let model = model_from_fixture(&fixture);
        let session = &mut fixture.session;
        let boolean_terms = [
            session.bool_const(false).unwrap(),
            session.bool_const(true).unwrap(),
        ];
        let domain_terms = [fixture.a, fixture.b];
        for (left_bit, &left) in boolean_terms.iter().enumerate() {
            let left_bit = left_bit == 1;
            let not = session.construct(Operator::Not, &[left]).unwrap();
            assert_eq!(
                evaluate_current_term(&model, session, not),
                Ok(model.boolean(!left_bit))
            );
            for (right_bit, &right) in boolean_terms.iter().enumerate() {
                let right_bit = right_bit == 1;
                for (operator, expected) in [
                    (Operator::Equal, left_bit == right_bit),
                    (Operator::Distinct, left_bit != right_bit),
                    (Operator::And, left_bit && right_bit),
                    (Operator::Or, left_bit || right_bit),
                    (Operator::Implies, !left_bit || right_bit),
                    (Operator::Xor, left_bit != right_bit),
                ] {
                    let term = session.construct(operator, &[left, right]).unwrap();
                    assert_eq!(
                        evaluate_current_term(&model, session, term),
                        Ok(model.boolean(expected)),
                        "{operator:?} {left_bit} {right_bit}"
                    );
                }
                for (condition, &condition_term) in boolean_terms.iter().enumerate() {
                    let condition = condition == 1;
                    let ite = session
                        .construct(Operator::Ite, &[condition_term, left, right])
                        .unwrap();
                    assert_eq!(
                        evaluate_current_term(&model, session, ite),
                        Ok(model.boolean(if condition { left_bit } else { right_bit }))
                    );
                }
            }
        }
        for (left_index, &left) in domain_terms.iter().enumerate() {
            for (right_index, &right) in domain_terms.iter().enumerate() {
                for (operator, expected) in [
                    (Operator::Equal, left_index == right_index),
                    (Operator::Distinct, left_index != right_index),
                ] {
                    let term = session.construct(operator, &[left, right]).unwrap();
                    assert_eq!(
                        evaluate_current_term(&model, session, term),
                        Ok(model.boolean(expected))
                    );
                }
                for (condition, &condition_term) in boolean_terms.iter().enumerate() {
                    let ite = session
                        .construct(Operator::Ite, &[condition_term, left, right])
                        .unwrap();
                    let selected = if condition == 1 { left } else { right };
                    assert_eq!(
                        evaluate_current_term(&model, session, ite),
                        Ok(model.value(selected).unwrap())
                    );
                }
            }
        }
    }

    #[test]
    fn empty_capture_has_total_unused_symbols_and_fixed_boolean_domain() {
        let (model, u, constant, function, predicate) = empty_model();
        let bool_sort = model.snapshot().bool_sort();
        assert_eq!(
            model.domain(bool_sort).unwrap(),
            &[model.boolean(false), model.boolean(true)]
        );
        assert_eq!(model.boolean(true).sort(), bool_sort);
        assert_eq!(model.boolean(true).as_bool(), Some(true));
        assert_eq!(model.domain(u).unwrap().len(), 1);
        let v = model.snapshot().declaration(constant).unwrap().result;
        let fresh_v = model.apply(constant, &[]).unwrap();
        assert_eq!(fresh_v.sort(), v);
        assert_eq!(
            model.apply(function, &[model.domain(u).unwrap()[0], fresh_v]),
            Ok(model.domain(u).unwrap()[0])
        );
        assert_eq!(
            model.apply(predicate, &[model.domain(u).unwrap()[0]]),
            Ok(model.boolean(false))
        );
        assert_eq!(model.interpretations().len(), 3);
        assert!(model
            .interpretations()
            .iter()
            .all(|interpretation| interpretation.rows().is_empty()));
    }

    #[test]
    fn ground_rows_nested_ite_and_unseen_tuples_survive_session_disposal() {
        let fixture = ground_fixture();
        let model = model_from_fixture(&fixture);
        let u0 = model.value(fixture.a).unwrap();
        let u1 = model.value(fixture.b).unwrap();
        assert_ne!(u0, u1);
        assert_eq!(model.domain(fixture.u).unwrap(), &[u0, u1]);
        assert_eq!(model.domain(fixture.v).unwrap().len(), 1);
        assert_eq!(model.value(fixture.fa), Some(u1));
        assert_eq!(model.value(fixture.hc), Some(u0));
        assert_eq!(model.value(fixture.conditional), Some(u0));
        assert_eq!(model.value(fixture.phc), Some(model.boolean(true)));
        assert_eq!(model.value(fixture.qc), Some(model.boolean(true)));
        assert_eq!(model.apply(fixture.a_decl, &[]), Ok(u0));
        assert_eq!(model.apply(fixture.b_decl, &[]), Ok(u1));
        assert_eq!(model.apply(fixture.c_decl, &[]), Ok(model.boolean(true)));
        assert_eq!(model.apply(fixture.f, &[u0]), Ok(u1));
        assert_eq!(model.apply(fixture.h, &[model.boolean(true)]), Ok(u0));
        assert_eq!(model.apply(fixture.p, &[u0]), Ok(model.boolean(true)));
        assert_eq!(
            model.apply(fixture.q, &[model.boolean(true)]),
            Ok(model.boolean(true))
        );
        let table_len = model
            .interpretations()
            .iter()
            .map(|i| i.rows().len())
            .sum::<usize>();
        let (f, h, q, unused, v) = (fixture.f, fixture.h, fixture.q, fixture.unused, fixture.v);
        drop(fixture);
        assert_eq!(validate_original_roots(&model), Ok(()));
        assert_eq!(model.apply(f, &[u1]), Ok(u0));
        assert_eq!(model.apply(f, &[u1]), Ok(u0));
        assert_eq!(model.apply(h, &[model.boolean(false)]), Ok(u0));
        assert_eq!(
            model.apply(q, &[model.boolean(false)]),
            Ok(model.boolean(false))
        );
        assert_eq!(model.apply(unused, &[]), Ok(model.domain(v).unwrap()[0]));
        assert_eq!(
            table_len,
            model
                .interpretations()
                .iter()
                .map(|i| i.rows().len())
                .sum::<usize>()
        );
        assert_eq!(
            model
                .interpretations()
                .iter()
                .map(|i| i.declaration())
                .collect::<Vec<_>>(),
            model
                .snapshot()
                .live_declarations()
                .map(|(d, _)| d)
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn table_rejects_conflicts_wrong_sorts_and_foreign_values_without_mutation() {
        let fixture = ground_fixture();
        let mut model = model_from_fixture(&fixture);
        let other = model_from_fixture(&fixture);
        let u0 = model.value(fixture.a).unwrap();
        let u1 = model.value(fixture.b).unwrap();
        let true_value = model.boolean(true);
        let false_value = model.boolean(false);
        let rows_before = model
            .interpretations()
            .iter()
            .find(|i| i.declaration() == fixture.p)
            .unwrap()
            .rows()
            .len();
        assert_eq!(model.insert_row(fixture.p, vec![u0], true_value), Ok(()));
        assert_eq!(
            model.insert_row(fixture.p, vec![u0], false_value),
            Err(ModelError::ConflictingRow(fixture.p))
        );
        assert_eq!(
            model.insert_row(fixture.p, vec![true_value], true_value),
            Err(ModelError::WrongSort {
                expected: fixture.u,
                actual: model.snapshot().bool_sort()
            })
        );
        assert_eq!(
            model.insert_row(fixture.p, vec![u1], u0),
            Err(ModelError::WrongSort {
                expected: model.snapshot().bool_sort(),
                actual: fixture.u
            })
        );
        assert_eq!(
            model.insert_row(fixture.p, vec![other.value(fixture.a).unwrap()], true_value),
            Err(ModelError::AlienValue)
        );
        let forged = ModelValue {
            model: model.identity,
            sort: fixture.u,
            element: Element::Class(999),
        };
        assert_eq!(
            model.insert_row(fixture.p, vec![forged], true_value),
            Err(ModelError::UnknownValue)
        );
        assert_eq!(
            model.apply(fixture.p, &[other.value(fixture.a).unwrap()]),
            Err(ModelError::AlienValue)
        );
        let mut alien_session = Session::new();
        let alien_sort = alien_session.declare_sort("Foreign").unwrap();
        let alien_declaration = alien_session.declare("foreign", &[], alien_sort).unwrap();
        assert!(matches!(
            model.domain(alien_sort),
            Err(ModelError::UnknownSort(_))
        ));
        assert_eq!(
            model.apply(alien_declaration, &[]),
            Err(ModelError::UnknownDeclaration(alien_declaration))
        );
        assert_eq!(
            model.apply(fixture.p, &[]),
            Err(ModelError::WrongArity {
                declaration: fixture.p,
                expected: 1,
                actual: 0
            })
        );
        assert_eq!(
            model
                .interpretations()
                .iter()
                .find(|i| i.declaration() == fixture.p)
                .unwrap()
                .rows()
                .len(),
            rows_before
        );
        assert_eq!(model.apply(fixture.p, &[u0]), Ok(true_value));
        assert_eq!(model.apply(fixture.p, &[u1]), Ok(false_value));
    }

    #[test]
    fn impossible_partition_rejected_at_opaque_candidate_boundary() {
        let fixture = ground_fixture();
        let mut classes = fixture.classes.clone();
        classes.remove(&fixture.a);
        assert_eq!(
            SmtCandidate::from_partition(
                fixture.checked.clone(),
                fixture.assignment.clone(),
                classes
            )
            .err(),
            Some(CandidateError::MissingClass(fixture.a))
        );
        let mut classes = fixture.classes.clone();
        classes.insert(
            fixture.a,
            ClassId {
                sort: fixture.v,
                ordinal: 7,
            },
        );
        assert!(matches!(
            SmtCandidate::from_partition(
                fixture.checked.clone(),
                fixture.assignment.clone(),
                classes
            ),
            Err(CandidateError::WrongClassSort { .. })
        ));
        let mut assignment = fixture.assignment.clone();
        assignment.insert(
            Variable::Theory(TheoryAtom::BooleanApplication(fixture.c)),
            false,
        );
        assert!(SmtCandidate::from_partition(
            fixture.checked.clone(),
            assignment,
            fixture.classes.clone()
        )
        .is_err());
        let equality = fixture
            .checked
            .encoding()
            .theory_atoms()
            .iter()
            .copied()
            .find(|atom| matches!(atom, TheoryAtom::Equality(_, _)))
            .unwrap();
        let mut assignment = fixture.assignment.clone();
        let current = assignment[&Variable::Theory(equality)];
        assignment.insert(Variable::Theory(equality), !current);
        assert!(matches!(
            SmtCandidate::from_partition(
                fixture.checked.clone(),
                assignment,
                fixture.classes.clone()
            ),
            Err(CandidateError::EqualityDisagreement(_))
        ));
        let mut classes = fixture.classes.clone();
        let mut alien_session = Session::new();
        let alien_sort = alien_session.declare_sort("Alien").unwrap();
        let alien_declaration = alien_session.declare("alien", &[], alien_sort).unwrap();
        let alien_term = alien_session.apply(alien_declaration, &[]).unwrap();
        classes.insert(
            alien_term,
            ClassId {
                sort: fixture.u,
                ordinal: 7,
            },
        );
        assert_eq!(
            SmtCandidate::from_partition(fixture.checked, fixture.assignment, classes).err(),
            Some(CandidateError::UnexpectedClass(alien_term))
        );
    }
}

#[cfg(test)]
mod lookup_validation_tests {
    use super::*;
    use crate::model_eval::{
        evaluate_current_term, validate_original_roots, validate_original_roots_controlled,
        ModelEvalError,
    };
    use crate::query::CheckLimits;
    use crate::session::Session;

    fn fixture() -> (Session, FiniteModel, Declaration, Term, Term) {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], u).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let argument = session.apply(a, &[]).unwrap();
        let application = session.apply(f, &[argument]).unwrap();
        let root = session
            .construct(Operator::Equal, &[application, application])
            .unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut values = vec![0; snapshot.term_table().query_len()];
        values[snapshot.term_table().find(root).unwrap() as usize] = 1;
        let model = FiniteModel::from_term_values(snapshot, &values).unwrap();
        validate_original_roots(&model).unwrap();
        (session, model, f, argument, application)
    }

    fn assert_rejected(
        session: &Session,
        model: &FiniteModel,
        function: Declaration,
        argument: Term,
        application: Term,
        error: ModelError,
    ) {
        let arguments = [model.value(argument).unwrap()];
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(model.apply(function, &arguments), Err(error));
        assert_eq!(
            model.apply_controlled(function, &arguments, &control),
            Err(ProducerFailure::Invalid(error))
        );
        assert_eq!(
            validate_original_roots(model),
            Err(ModelEvalError::Model(error))
        );
        assert_eq!(
            validate_original_roots_controlled(model, &control),
            Err(ProducerFailure::Invalid(ModelEvalError::Model(error)))
        );
        assert_eq!(
            evaluate_current_term(model, session, application),
            Err(ModelEvalError::Model(error))
        );
    }

    #[test]
    fn outside_finite_universe() {
        let (session, mut model, f, argument, application) = fixture();
        let value = model.value(argument).unwrap();
        let outside = ModelValue {
            element: Element::Class(u32::MAX),
            ..value
        };
        assert_eq!(
            model.insert_row(f, vec![value], outside),
            Err(ModelError::UnknownValue)
        );
        let index = model.presentation().interpretation_index[&f];
        model.presentation_mut().interpretations[index].rows[0].1 = outside;
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::UnknownValue,
        );
    }

    #[test]
    fn wrong_arity_stored_uf_row() {
        let (session, mut model, f, argument, application) = fixture();
        let value = model.value(argument).unwrap();
        let error = ModelError::WrongArity {
            declaration: f,
            expected: 1,
            actual: 2,
        };
        assert_eq!(model.insert_row(f, vec![value, value], value), Err(error));
        let index = model.presentation().interpretation_index[&f];
        model.presentation_mut().interpretations[index].rows[0]
            .0
            .push(value);
        assert_rejected(&session, &model, f, argument, application, error);
    }

    #[test]
    fn mismatched_stored_uf_arguments() {
        let (session, mut model, f, argument, application) = fixture();
        let index = model.presentation().interpretation_index[&f];
        model.presentation_mut().interpretations[index].rows[0].0[0] = model.boolean(true);
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::InvalidRow(f),
        );
    }

    #[test]
    fn missing_indexed_uf_row() {
        let (session, mut model, f, argument, application) = fixture();
        let index = model.presentation().interpretation_index[&f];
        model.presentation_mut().interpretations[index].rows.clear();
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::InvalidRow(f),
        );
    }

    #[test]
    fn outside_finite_universe_default() {
        let (session, mut model, f, argument, application) = fixture();
        let index = model.presentation().interpretation_index[&f];
        model.presentation_mut().interpretations[index]
            .row_index
            .clear();
        validate_original_roots(&model).unwrap();
        model.presentation_mut().interpretations[index].default = ModelValue {
            element: Element::Class(u32::MAX),
            ..model.value(argument).unwrap()
        };
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::UnknownValue,
        );
    }

    #[test]
    fn wrong_sort_and_alien_uf_outputs() {
        let (session, mut model, f, argument, application) = fixture();
        let index = model.presentation().interpretation_index[&f];
        let value = model.value(argument).unwrap();
        model.presentation_mut().interpretations[index].rows[0].1 = model.boolean(true);
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::WrongSort {
                expected: value.sort,
                actual: model.snapshot.bool_sort(),
            },
        );
        let (_, other, _, _, _) = fixture();
        model.presentation_mut().interpretations[index].rows[0].1 = ModelValue {
            model: other.identity,
            ..value
        };
        assert_rejected(
            &session,
            &model,
            f,
            argument,
            application,
            ModelError::AlienValue,
        );
    }
}

#[cfg(test)]
mod completed_candidate_tests {
    use super::*;
    use crate::certify::qf_uf::{check_qf_uf, CandidateError, Certification, CertifierFailure};
    use crate::query::CheckLimits;
    use crate::session::Session;

    fn certified_fixture(snapshot: &QuerySnapshot, control: &CheckControl) -> CertifiedCandidate {
        let mut candidate = match crate::engine::encode::solve(
            snapshot,
            control,
            &mut crate::engine::encode::EngineStats::default(),
        ) {
            crate::engine::encode::EngineAnswer::Sat(candidate) => candidate,
            _ => panic!("expected SAT candidate"),
        };
        candidate.reconstruct(snapshot).unwrap();
        let (values, _) = candidate.into_parts();
        let completed = complete_term_values(snapshot, &values, control).unwrap();
        match check_qf_uf(snapshot, completed, control).unwrap() {
            Certification::Certified(candidate) => candidate,
            other => panic!("expected certification, got {other:?}"),
        }
    }

    #[test]
    fn certified_presentation_preserves_values_after_cancellation_and_cache_purge() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let unused = session.declare_sort("Unused").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let b = session.declare("b", &[], sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let distinct = session.construct(Operator::Distinct, &[a, b]).unwrap();
        let equality = session.construct(Operator::Equal, &[fa, b]).unwrap();
        session.assert(distinct, None).unwrap();
        session.assert(equality, None).unwrap();
        let cancellation = crate::query::CancellationToken::new();
        let snapshot = session
            .prepare_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation.clone()),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        let control = CheckControl::new(snapshot.limits());
        let certified = certified_fixture(&snapshot, &control);
        let mut model = FiniteModel::from_certified(snapshot.clone(), certified, &control).unwrap();
        let other = FiniteModel::from_certified(
            snapshot,
            certified_fixture(model.snapshot(), &control),
            &control,
        )
        .unwrap();
        assert!(model.presentation.get().is_none());
        cancellation.cancel();
        let a_value = model.value(a).unwrap();
        let b_value = model.value(b).unwrap();
        assert_ne!(a_value, b_value);
        assert_eq!(model.apply(f, &[a_value]), Ok(b_value));
        assert_eq!(model.domain(unused).unwrap().len(), 1);
        assert_eq!(
            model.apply(f, &[other.value(a).unwrap()]),
            Err(ModelError::AlienValue)
        );
        model.presentation.take();
        assert_eq!(model.value(a), Some(a_value));
        assert_eq!(model.value(b), Some(b_value));
        assert_eq!(model.value(fa), Some(b_value));
        assert_eq!(model.apply(f, &[a_value]), Ok(b_value));
        assert_eq!(model.domain(unused).unwrap().len(), 1);
    }

    #[test]
    fn certified_model_rejects_wrong_capture_and_stop_before_presentation() {
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(snapshot.limits());
        let certified = certified_fixture(&snapshot, &control);
        let changed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(matches!(
            FiniteModel::from_certified(changed, certified, &control),
            Err(ProducerFailure::Invalid(ModelError::WrongCapture))
        ));
        let certified = certified_fixture(&snapshot, &control);
        let cancellation = crate::query::CancellationToken::new();
        cancellation.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation),
            ..CheckLimits::default()
        });
        assert!(matches!(
            FiniteModel::from_certified(snapshot, certified, &stopped),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::Cancelled
            ))
        ));
    }

    #[test]
    fn completed_candidate_rejects_internal_retired_duplicate_and_foreign_declarations() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let unused_sort = session.declare_sort("WhollyUnused").unwrap();
        let live = session
            .declare("@internal-looking-user", &[], boolean)
            .unwrap();
        session.push(1).unwrap();
        let retired = session.declare("retired", &[], boolean).unwrap();
        session.pop(1).unwrap();
        let mut foreign = Session::new();
        let alien = foreign
            .declare("@internal-looking-user", &[], foreign.bool_sort())
            .unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(snapshot.limits());
        let candidate = complete_term_values(&snapshot, &[], &control).unwrap();
        assert_eq!(candidate.interpretations().len(), 1);
        assert_eq!(candidate.interpretations()[0].declaration, live);
        let domain = candidate
            .domains()
            .iter()
            .find(|domain| domain.sort == unused_sort)
            .unwrap();
        assert_eq!(domain.members.len(), 1);
        assert_eq!(
            candidate.exact_value(domain.members[0]),
            Some(&ExactValue::Uninterpreted {
                sort: unused_sort,
                ordinal: 0
            })
        );
        let certified = match check_qf_uf(&snapshot, candidate, &control).unwrap() {
            Certification::Certified(candidate) => candidate,
            other => panic!("expected certification, got {other:?}"),
        };
        let model = FiniteModel::from_certified(snapshot.clone(), certified, &control).unwrap();
        assert_eq!(model.domain(unused_sort).unwrap().len(), 1);
        let mut context = crate::term::Context::new();
        let internal = context
            .declare("ordinary-name", &[], context.bool_sort())
            .unwrap();
        let internal_term = context.apply(internal, &[]).unwrap();
        let internal_snapshot = QuerySnapshot::capture(
            &context,
            crate::query::CaptureInputs {
                scope: None,
                assertion_depths: vec![],
                generation: 0,
                assertions: vec![],
                assumptions: vec![crate::query::Assumption {
                    term: internal_term,
                    atom: internal_term,
                    negated: false,
                }],
                assumption_sources: vec![None],
                config: crate::query::SessionConfig::default(),
                limits: CheckLimits::default(),
                signature: crate::query::LiveSignature::default(),
            },
        )
        .unwrap();
        assert!(internal_snapshot.declaration(internal).is_some());
        assert_eq!(internal_snapshot.live_declarations().len(), 0);
        assert!(
            matches!(complete_term_values(&internal_snapshot, &[1], &control), Err(ProducerFailure::Invalid(ModelError::UnknownDeclaration(declaration))) if declaration == internal)
        );
        for declaration in [internal, retired, alien] {
            let mut candidate = complete_term_values(&snapshot, &[], &control).unwrap();
            candidate.replace_declaration_for_test(0, declaration);
            assert_eq!(
                check_qf_uf(&snapshot, candidate, &control).unwrap_err(),
                CertifierFailure::Rejected(CandidateError::ExtraDeclaration(declaration))
            );
        }
        let mut candidate = complete_term_values(&snapshot, &[], &control).unwrap();
        candidate.duplicate_declaration_for_test();
        assert_eq!(
            check_qf_uf(&snapshot, candidate, &control).unwrap_err(),
            CertifierFailure::Rejected(CandidateError::DuplicateDeclaration(live))
        );
    }

    fn interpretation_argument_positions(
        model: &FiniteModel,
        declaration: Declaration,
    ) -> Vec<Vec<usize>> {
        let interpretation = model
            .interpretations()
            .iter()
            .find(|table| table.declaration() == declaration)
            .expect("live declaration has an interpretation");
        let sort = interpretation.arguments()[0];
        let domain = model.domain(sort).unwrap();
        interpretation
            .rows()
            .iter()
            .map(|(arguments, _)| {
                arguments
                    .iter()
                    .map(|&argument| {
                        domain
                            .iter()
                            .position(|&value| value == argument)
                            .expect("argument is a domain value")
                    })
                    .collect()
            })
            .collect()
    }

    fn permutation_model(assertion_order: &[usize]) -> (FiniteModel, Declaration) {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut constants = Vec::new();
        for index in 0..5 {
            let constant = session.declare(format!("x{index}"), &[], sort).unwrap();
            constants.push(session.apply(constant, &[]).unwrap());
        }
        let function = session.declare("f", &[sort], sort).unwrap();
        let mut rows = Vec::new();
        for (index, &argument) in constants.iter().enumerate() {
            let result = constants[(index + 1) % constants.len()];
            rows.push((session.apply(function, &[argument]).unwrap(), result));
        }
        let distinct = session.construct(Operator::Distinct, &constants).unwrap();
        session.assert(distinct, None).unwrap();
        for &index in assertion_order {
            let (left, right) = rows[index];
            let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
            session.assert(equality, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(snapshot.limits());
        let certified = certified_fixture(&snapshot, &control);
        let model = FiniteModel::from_certified(snapshot, certified, &control).unwrap();
        (model, function)
    }

    #[test]
    fn function_rows_are_sorted_by_argument_domain_position() {
        let (model, function) = permutation_model(&[0, 1, 2, 3, 4]);
        let positions = interpretation_argument_positions(&model, function);
        let mut expected = positions.clone();
        expected.sort();
        assert_eq!(
            positions,
            expected,
            "row order is not sorted by argument domain position; actual argument positions {positions:?}"
        );
    }

    #[test]
    fn function_rows_are_stable_across_assertion_order() {
        let (first, first_function) = permutation_model(&[0, 1, 2, 3, 4]);
        let (second, second_function) = permutation_model(&[4, 2, 0, 3, 1]);
        assert_eq!(
            interpretation_argument_positions(&first, first_function),
            interpretation_argument_positions(&second, second_function),
            "reordering the same assertions changed the row order"
        );
    }
}
