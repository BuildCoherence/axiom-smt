use std::collections::{HashMap, HashSet};

use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::query::QuerySnapshot;
use crate::session::AssertionId;
use crate::term::{Declaration, Operator, Sort, SortDescriptor, Term};

use super::candidate::{
    CertifiedCandidate, CompletedCandidate, ExactValue, Interpretation, ValueRef,
};

const POLL_INTERVAL: usize = 1024;
const RECENT_SORTS: usize = 2;
const HASH_GROWTH_ALLOWANCE: usize = 4;
const HASH_CONTROL_ALLOWANCE: usize = 32;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertifierIncomplete {
    QuantifiedSatisfaction(Term),
    UnsupportedOperator(Term),
    UnsupportedSort(Sort),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CandidateError {
    WrongCapture,
    MissingDomain(Sort),
    DuplicateDomain(Sort),
    ExtraDomain(Sort),
    EmptyDomain(Sort),
    DuplicateDomainMember(Sort),
    ValueOutsideDomain(ValueRef),
    MissingDeclarationValue(Declaration),
    DuplicateDeclaration(Declaration),
    ExtraDeclaration(Declaration),
    MissingDefault(Declaration),
    AlienAbstractValue(ValueRef),
    UnknownValue(ValueRef),
    UnknownValueSort(Sort),
    MissingBooleanValue(bool),
    DuplicateExactValue(ValueRef),
    WrongValueSort {
        expected: Sort,
        actual: Sort,
    },
    WrongArity {
        declaration: Declaration,
        expected: usize,
        actual: usize,
    },
    InconsistentFunctionTable(Declaration),
    MissingTermValue(Term),
    DuplicateTermValue(Term),
    ExtraTermValue(Term),
    InconsistentTermValue(Term),
    FalseAssertion(AssertionId),
    FalseAssumption(usize),
}

#[derive(Debug)]
pub(crate) enum Certification {
    Certified(CertifiedCandidate),
    Incomplete(CertifierIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CertifierFailure {
    Rejected(CandidateError),
    Stopped(StopReason),
}

impl From<CandidateError> for CertifierFailure {
    fn from(error: CandidateError) -> Self {
        Self::Rejected(error)
    }
}

pub(crate) struct Poller<'a> {
    control: &'a CheckControl,
    remaining: usize,
    memory: Option<usize>,
}

impl<'a> Poller<'a> {
    pub(crate) fn new(control: &'a CheckControl) -> Self {
        Self {
            control,
            remaining: 0,
            memory: None,
        }
    }

    pub(crate) fn bounded(control: &'a CheckControl, memory: usize) -> Self {
        Self {
            control,
            remaining: 0,
            memory: Some(memory),
        }
    }

    pub(crate) fn memory_stop(&self) -> CertifierFailure {
        CertifierFailure::Stopped(self.control.exhaust(ResourceKind::Memory).unwrap_err())
    }

    fn allocate(&mut self, bytes: Option<usize>) -> Result<(), CertifierFailure> {
        let bytes = bytes.ok_or_else(|| self.memory_stop())?;
        if let Some(memory) = self.memory {
            self.control.poll().map_err(CertifierFailure::Stopped)?;
            self.memory = Some(
                memory
                    .checked_sub(bytes)
                    .ok_or_else(|| self.memory_stop())?,
            );
        }
        Ok(())
    }

    pub(crate) fn reserve<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), CertifierFailure> {
        let needed = values
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.memory_stop())?;
        if needed > values.capacity() {
            let target = needed.max(values.capacity().saturating_mul(2));
            self.allocate((target - values.capacity()).checked_mul(std::mem::size_of::<T>()))?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| self.memory_stop())?;
        }
        Ok(())
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn reserve_exact<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), CertifierFailure> {
        let needed = values
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.memory_stop())?;
        if needed > values.capacity() {
            self.allocate((needed - values.capacity()).checked_mul(std::mem::size_of::<T>()))?;
            values
                .try_reserve_exact(additional)
                .map_err(|_| self.memory_stop())?;
        }
        if values.capacity() != needed {
            return Err(self.memory_stop());
        }
        Ok(())
    }

    pub(crate) fn reserve_map<K: Eq + std::hash::Hash, V, S: std::hash::BuildHasher>(
        &mut self,
        values: &mut HashMap<K, V, S>,
        additional: usize,
    ) -> Result<(), CertifierFailure> {
        let needed = values
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.memory_stop())?;
        if needed > values.capacity() {
            let bytes = needed
                .checked_mul(std::mem::size_of::<(K, V)>().saturating_add(1))
                .and_then(|bytes| bytes.checked_mul(HASH_GROWTH_ALLOWANCE))
                .and_then(|bytes| bytes.checked_add(HASH_CONTROL_ALLOWANCE));
            self.allocate(bytes)?;
            values
                .try_reserve(additional)
                .map_err(|_| self.memory_stop())?;
        }
        Ok(())
    }

    pub(crate) fn reserve_set<T: Eq + std::hash::Hash, S: std::hash::BuildHasher>(
        &mut self,
        values: &mut HashSet<T, S>,
        additional: usize,
    ) -> Result<(), CertifierFailure> {
        let needed = values
            .len()
            .checked_add(additional)
            .ok_or_else(|| self.memory_stop())?;
        if needed > values.capacity() {
            self.allocate(
                needed
                    .checked_mul(std::mem::size_of::<T>().saturating_add(1))
                    .and_then(|bytes| bytes.checked_mul(HASH_GROWTH_ALLOWANCE))
                    .and_then(|bytes| bytes.checked_add(HASH_CONTROL_ALLOWANCE)),
            )?;
            values
                .try_reserve(additional)
                .map_err(|_| self.memory_stop())?;
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn visit(&mut self) -> Result<(), CertifierFailure> {
        if self.remaining == 0 {
            self.poll()?;
        }
        self.remaining -= 1;
        Ok(())
    }

    #[cold]
    fn poll(&mut self) -> Result<(), CertifierFailure> {
        self.control.poll().map_err(CertifierFailure::Stopped)?;
        self.remaining = POLL_INTERVAL;
        Ok(())
    }
}

/// The sorts one membership question last accepted, so a run of terms or values over few sorts asks once per sort.
struct RecentSorts {
    accepted: [Option<Sort>; RECENT_SORTS],
    oldest: usize,
}

impl RecentSorts {
    fn new() -> Self {
        Self {
            accepted: [None; RECENT_SORTS],
            oldest: 0,
        }
    }

    #[inline(always)]
    fn accepts(&mut self, sort: Sort, member: impl FnOnce(Sort) -> bool) -> bool {
        if self.accepted.contains(&Some(sort)) {
            return true;
        }
        if !member(sort) {
            return false;
        }
        self.accepted[self.oldest] = Some(sort);
        self.oldest = (self.oldest + 1) % RECENT_SORTS;
        true
    }
}

pub(super) struct CheckedInterpretation<'a> {
    pub(super) default: u32,
    pub(super) rows: HashMap<&'a [ValueRef], u32>,
}

/// The check tables hold value indices into the candidate's value table, not owned value references.
pub(super) struct CheckedCandidate<'a> {
    pub(super) booleans: [Option<u32>; 2],
    pub(super) interpretations: Vec<Option<CheckedInterpretation<'a>>>,
    pub(super) reconstructed: Vec<u32>,
}

pub(crate) fn check_qf_uf(
    snapshot: &QuerySnapshot,
    candidate: CompletedCandidate,
    control: &CheckControl,
) -> Result<Certification, CertifierFailure> {
    let mut poller = Poller::new(control);
    poller.visit()?;
    if !candidate.binding().matches_snapshot(snapshot) {
        return Err(CandidateError::WrongCapture.into());
    }
    if let Some(reason) = unsupported_reason(snapshot, &mut poller)? {
        return Ok(Certification::Incomplete(reason));
    }

    let checked = validate_candidate(snapshot, &candidate, &mut poller)?;
    evaluate(snapshot, &candidate, &checked, &mut poller)?;
    Ok(Certification::Certified(CertifiedCandidate::new(candidate)))
}

// Compiled on its own: merged into one body with the other passes, this loop runs more instructions.
#[inline(never)]
pub(super) fn unsupported_reason(
    snapshot: &QuerySnapshot,
    poller: &mut Poller<'_>,
) -> Result<Option<CertifierIncomplete>, CertifierFailure> {
    let mut supported = RecentSorts::new();
    for (sort, _) in snapshot.live_sorts() {
        poller.visit()?;
        if !supported.accepts(sort, |sort| supported_sort(snapshot, sort)) {
            return Ok(Some(CertifierIncomplete::UnsupportedSort(sort)));
        }
    }
    for (_, declaration) in snapshot.live_declarations() {
        poller.visit()?;
        for &sort in declaration.arguments.iter().chain([&declaration.result]) {
            if !supported.accepts(sort, |sort| supported_sort(snapshot, sort)) {
                return Ok(Some(CertifierIncomplete::UnsupportedSort(sort)));
            }
        }
    }
    if snapshot.has_bit_vector_operations() {
        unsupported_terms::<true>(snapshot, poller, &mut supported)
    } else {
        unsupported_terms::<false>(snapshot, poller, &mut supported)
    }
}

fn unsupported_terms<const CHECK_BIT_VECTORS: bool>(
    snapshot: &QuerySnapshot,
    poller: &mut Poller<'_>,
    supported: &mut RecentSorts,
) -> Result<Option<CertifierIncomplete>, CertifierFailure> {
    let table = snapshot.term_table();
    for id in 0..table.query_len() as u32 {
        poller.visit()?;
        let node = table.node(id);
        if !supported.accepts(node.sort, |sort| supported_sort(snapshot, sort)) {
            return Ok(Some(CertifierIncomplete::UnsupportedSort(node.sort)));
        }
        if CHECK_BIT_VECTORS && table.is_bit_vector(id) {
            return Ok(Some(CertifierIncomplete::UnsupportedOperator(node.term)));
        }
    }
    Ok(None)
}

pub(super) fn supported_sort(snapshot: &QuerySnapshot, sort: Sort) -> bool {
    matches!(
        snapshot.sort_descriptor(sort),
        Some(SortDescriptor::Boolean | SortDescriptor::Uninterpreted(_))
    )
}

// Compiled on its own: merged into one body with the other passes, this loop runs more instructions.
#[inline(never)]
pub(super) fn validate_candidate<'a>(
    snapshot: &QuerySnapshot,
    candidate: &'a CompletedCandidate,
    poller: &mut Poller<'_>,
) -> Result<CheckedCandidate<'a>, CertifierFailure> {
    let mut live_sorts = HashSet::new();
    poller.reserve_set(&mut live_sorts, snapshot.live_sorts().count())?;
    for (sort, _) in snapshot.live_sorts() {
        poller.visit()?;
        live_sorts.insert(sort);
    }
    let mut live_value_sorts = RecentSorts::new();
    let mut exact_values = HashSet::new();
    poller.reserve_set(&mut exact_values, candidate.values().len())?;
    let mut booleans: [Option<u32>; 2] = [None; 2];
    for (index, &value) in candidate.values().iter().enumerate() {
        poller.visit()?;
        let value_ref = ValueRef::at(candidate, index);
        if !exact_values.insert(value) {
            return Err(CandidateError::DuplicateExactValue(value_ref).into());
        }
        match value {
            ExactValue::Bool(value) => booleans[usize::from(value)] = Some(value_ref.table_index()),
            ExactValue::Uninterpreted { sort, .. }
                if !live_value_sorts.accepts(sort, |sort| live_sorts.contains(&sort)) =>
            {
                return Err(CandidateError::UnknownValueSort(sort).into());
            }
            ExactValue::Uninterpreted { .. } => {}
        }
    }

    let mut domain_sorts = HashSet::new();
    poller.reserve_set(&mut domain_sorts, candidate.domains().len())?;
    let mut domain_values = HashSet::new();
    poller.reserve_set(&mut domain_values, candidate.values().len())?;
    for domain in candidate.domains() {
        poller.visit()?;
        if !live_sorts.contains(&domain.sort) {
            return Err(CandidateError::ExtraDomain(domain.sort).into());
        }
        if !domain_sorts.insert(domain.sort) {
            return Err(CandidateError::DuplicateDomain(domain.sort).into());
        }
        if domain.members.is_empty() {
            return Err(CandidateError::EmptyDomain(domain.sort).into());
        }
        for &member in &domain.members {
            poller.visit()?;
            require_sort(snapshot, candidate, member, domain.sort)?;
            if !domain_values.insert(member) {
                return Err(CandidateError::DuplicateDomainMember(domain.sort).into());
            }
        }
    }
    for (sort, _) in snapshot.live_sorts() {
        if !domain_sorts.contains(&sort) {
            return Err(CandidateError::MissingDomain(sort).into());
        }
    }
    for (index, value) in candidate.values().iter().enumerate() {
        if matches!(value, ExactValue::Uninterpreted { .. }) {
            let value_ref = ValueRef::at(candidate, index);
            if !domain_values.contains(&value_ref) {
                return Err(CandidateError::ValueOutsideDomain(value_ref).into());
            }
        }
    }

    let mut live_declarations = Vec::new();
    for (declaration, _) in snapshot.live_declarations() {
        poller.visit()?;
        let (index, _) = snapshot
            .declaration_entry(declaration)
            .expect("captured live declaration");
        let index = index as usize;
        if live_declarations.len() <= index {
            let additional = index + 1 - live_declarations.len();
            poller.reserve(&mut live_declarations, additional)?;
            live_declarations.resize(index + 1, None);
        }
        live_declarations[index] = Some(declaration);
    }
    let mut interpretations: Vec<Option<CheckedInterpretation<'_>>> = Vec::new();
    poller.reserve(&mut interpretations, live_declarations.len())?;
    interpretations.resize_with(live_declarations.len(), || None);
    for interpretation in candidate.interpretations() {
        poller.visit()?;
        let declaration = interpretation.declaration;
        let (index, signature) = snapshot
            .declaration_entry(declaration)
            .ok_or(CandidateError::ExtraDeclaration(declaration))?;
        let index = index as usize;
        if live_declarations.get(index) != Some(&Some(declaration)) {
            return Err(CandidateError::ExtraDeclaration(declaration).into());
        }
        if interpretations[index].is_some() {
            return Err(CandidateError::DuplicateDeclaration(declaration).into());
        }
        let checked = validate_interpretation(
            snapshot,
            candidate,
            interpretation,
            signature.arguments.as_slice(),
            signature.result,
            poller,
        )?;
        interpretations[index] = Some(checked);
    }
    for (index, declaration) in live_declarations.into_iter().enumerate() {
        poller.visit()?;
        if let Some(declaration) = declaration {
            if interpretations[index].is_none() {
                return Err(CandidateError::MissingDeclarationValue(declaration).into());
            }
        }
    }

    let table = snapshot.term_table();
    let mut reconstructed: Vec<Option<u32>> = Vec::new();
    poller.reserve(&mut reconstructed, table.query_len())?;
    reconstructed.resize(table.query_len(), None);
    for &(id, value) in candidate.reconstructed_terms() {
        poller.visit()?;
        let id = id as usize;
        if id >= table.len() {
            return Err(CandidateError::WrongCapture.into());
        }
        let term = table.node(id as u32).term;
        if id >= table.query_len() {
            return Err(CandidateError::ExtraTermValue(term).into());
        }
        require_sort(snapshot, candidate, value, table.node(id as u32).sort)?;
        if reconstructed[id].replace(value.table_index()).is_some() {
            return Err(CandidateError::DuplicateTermValue(term).into());
        }
    }
    let mut complete = Vec::new();
    poller.reserve(&mut complete, reconstructed.len())?;
    for (id, value) in reconstructed.into_iter().enumerate() {
        complete.push(
            value.ok_or_else(|| CandidateError::MissingTermValue(table.node(id as u32).term))?,
        );
    }

    Ok(CheckedCandidate {
        booleans,
        interpretations,
        reconstructed: complete,
    })
}

fn validate_interpretation<'a>(
    snapshot: &QuerySnapshot,
    candidate: &'a CompletedCandidate,
    interpretation: &'a Interpretation,
    argument_sorts: &[Sort],
    result_sort: Sort,
    poller: &mut Poller<'_>,
) -> Result<CheckedInterpretation<'a>, CertifierFailure> {
    let declaration = interpretation.declaration;
    let default = interpretation
        .default
        .ok_or(CandidateError::MissingDefault(declaration))?;
    require_sort(snapshot, candidate, default, result_sort)?;
    let mut rows = HashMap::new();
    poller.reserve_map(&mut rows, interpretation.rows.len())?;
    for row in &interpretation.rows {
        poller.visit()?;
        if row.arguments.len() != argument_sorts.len() {
            return Err(CandidateError::WrongArity {
                declaration,
                expected: argument_sorts.len(),
                actual: row.arguments.len(),
            }
            .into());
        }
        for (&argument, &sort) in row.arguments.iter().zip(argument_sorts) {
            poller.visit()?;
            require_sort(snapshot, candidate, argument, sort)?;
        }
        require_sort(snapshot, candidate, row.result, result_sort)?;
        if rows
            .insert(row.arguments.as_ref(), row.result.table_index())
            .is_some()
        {
            return Err(CandidateError::InconsistentFunctionTable(declaration).into());
        }
    }
    Ok(CheckedInterpretation {
        default: default.table_index(),
        rows,
    })
}

fn require_sort(
    snapshot: &QuerySnapshot,
    candidate: &CompletedCandidate,
    value: ValueRef,
    expected: Sort,
) -> Result<(), CandidateError> {
    let actual = value_sort(snapshot, candidate, value)?;
    if actual == expected {
        Ok(())
    } else {
        Err(CandidateError::WrongValueSort { expected, actual })
    }
}

fn value_sort(
    snapshot: &QuerySnapshot,
    candidate: &CompletedCandidate,
    value: ValueRef,
) -> Result<Sort, CandidateError> {
    if !value.belongs_to(candidate) {
        return Err(CandidateError::AlienAbstractValue(value));
    }
    match candidate
        .values()
        .get(value.index())
        .ok_or(CandidateError::UnknownValue(value))?
    {
        ExactValue::Bool(_) => Ok(snapshot.bool_sort()),
        ExactValue::Uninterpreted { sort, .. } => Ok(*sort),
    }
}

// Compiled on its own: merged into one body with the other passes, this loop runs more instructions.
#[inline(never)]
pub(super) fn evaluate(
    snapshot: &QuerySnapshot,
    candidate: &CompletedCandidate,
    checked: &CheckedCandidate<'_>,
    poller: &mut Poller<'_>,
) -> Result<(), CertifierFailure> {
    let table = snapshot.term_table();
    let mut computed: Vec<u32> = Vec::with_capacity(table.query_len());
    let mut argument_values: Vec<ValueRef> = Vec::new();
    let mut distinct_marks = vec![0_u32; candidate.values().len()];
    let mut distinct_epoch = 0_u32;

    for id in 0..table.query_len() as u32 {
        poller.visit()?;
        let node = table.node(id);
        let arguments = table.args(id);
        let argument = |index: usize| computed[arguments[index] as usize];
        let value = match node.operator {
            Operator::BitVector(_) => {
                return Err(CertifierFailure::Rejected(
                    CandidateError::InconsistentTermValue(node.term),
                ))
            }
            Operator::BoolConst(value) => boolean_value(checked, value)?,
            Operator::Apply(declaration) => {
                argument_values.clear();
                argument_values.extend(
                    arguments
                        .iter()
                        .map(|&child| ValueRef::at(candidate, computed[child as usize] as usize)),
                );
                let (index, _) = snapshot
                    .declaration_entry(declaration)
                    .expect("captured application");
                let interpretation = checked.interpretations[index as usize]
                    .as_ref()
                    .expect("candidate validation covered every live declaration");
                interpretation
                    .rows
                    .get(argument_values.as_slice())
                    .copied()
                    .unwrap_or(interpretation.default)
            }
            Operator::Equal => boolean_value(checked, argument(0) == argument(1))?,
            Operator::Distinct => {
                distinct_epoch = distinct_epoch.wrapping_add(1);
                if distinct_epoch == 0 {
                    distinct_marks.fill(0);
                    distinct_epoch = 1;
                }
                let mut distinct = true;
                for &child in arguments {
                    let mark = &mut distinct_marks[computed[child as usize] as usize];
                    if *mark == distinct_epoch {
                        distinct = false;
                        break;
                    }
                    *mark = distinct_epoch;
                }
                boolean_value(checked, distinct)?
            }
            Operator::Not => {
                boolean_value(checked, !expect_bool(snapshot, candidate, argument(0))?)?
            }
            Operator::And => {
                let mut result = true;
                for &child in arguments {
                    result &= expect_bool(snapshot, candidate, computed[child as usize])?;
                }
                boolean_value(checked, result)?
            }
            Operator::Or => {
                let mut result = false;
                for &child in arguments {
                    result |= expect_bool(snapshot, candidate, computed[child as usize])?;
                }
                boolean_value(checked, result)?
            }
            Operator::Implies => boolean_value(
                checked,
                !expect_bool(snapshot, candidate, argument(0))?
                    || expect_bool(snapshot, candidate, argument(1))?,
            )?,
            Operator::Xor => boolean_value(
                checked,
                expect_bool(snapshot, candidate, argument(0))?
                    ^ expect_bool(snapshot, candidate, argument(1))?,
            )?,
            Operator::Ite => {
                if expect_bool(snapshot, candidate, argument(0))? {
                    argument(1)
                } else {
                    argument(2)
                }
            }
        };
        if value != checked.reconstructed[id as usize] {
            return Err(CandidateError::InconsistentTermValue(node.term).into());
        }
        computed.push(value);
    }

    for (assertion, &node) in snapshot.assertions().iter().zip(table.assertion_nodes()) {
        poller.visit()?;
        if !expect_bool(snapshot, candidate, computed[node as usize])? {
            return Err(CandidateError::FalseAssertion(assertion.id).into());
        }
    }
    for (ordinal, &(node, _)) in table.assumption_nodes().iter().enumerate() {
        poller.visit()?;
        if !expect_bool(snapshot, candidate, computed[node as usize])? {
            return Err(CandidateError::FalseAssumption(ordinal).into());
        }
    }
    Ok(())
}

pub(super) fn boolean_value(
    checked: &CheckedCandidate<'_>,
    value: bool,
) -> Result<u32, CandidateError> {
    checked.booleans[usize::from(value)].ok_or(CandidateError::MissingBooleanValue(value))
}

pub(super) fn expect_bool(
    snapshot: &QuerySnapshot,
    candidate: &CompletedCandidate,
    value: u32,
) -> Result<bool, CandidateError> {
    let value = ValueRef::at(candidate, value as usize);
    match candidate.exact_value(value) {
        Some(ExactValue::Bool(value)) => Ok(*value),
        Some(ExactValue::Uninterpreted { sort, .. }) => Err(CandidateError::WrongValueSort {
            expected: snapshot.bool_sort(),
            actual: *sort,
        }),
        None if value.belongs_to(candidate) => Err(CandidateError::UnknownValue(value)),
        None => Err(CandidateError::AlienAbstractValue(value)),
    }
}
