use std::sync::atomic::{AtomicU64, Ordering};

use crate::query::QuerySnapshot;
use crate::term::{Declaration, Sort};

use super::schema::{CheckBinding, CheckBindingError};

static NEXT_CANDIDATE: AtomicU64 = AtomicU64::new(1);

/// The low half of a candidate's process-wide serial. Candidates whose serials differ by a
/// multiple of 2^32 share a key, so the key tells a candidate from its neighbours without bounding
/// how many candidates a process may build.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct CandidateKey(u32);

impl CandidateKey {
    fn fresh() -> Self {
        let serial = NEXT_CANDIDATE
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .expect("candidate identities exhausted");
        Self::from_serial(serial)
    }

    fn from_serial(serial: u64) -> Self {
        Self(serial as u32)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ValueRef {
    owner: CandidateKey,
    index: u32,
}

impl ValueRef {
    pub(super) fn at(candidate: &CompletedCandidate, index: usize) -> Self {
        Self {
            owner: candidate.owner,
            index: u32::try_from(index).expect("candidate value index is representable"),
        }
    }

    pub(crate) fn index(self) -> usize {
        self.index as usize
    }

    pub(super) fn table_index(self) -> u32 {
        self.index
    }

    pub(super) fn belongs_to(self, candidate: &CompletedCandidate) -> bool {
        self.owner == candidate.owner
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ExactValue {
    Bool(bool),
    Uninterpreted { sort: Sort, ordinal: u32 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SortDomain {
    pub(crate) sort: Sort,
    pub(crate) members: Box<[ValueRef]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct FunctionRow {
    pub(crate) arguments: Box<[ValueRef]>,
    pub(crate) result: ValueRef,
}

impl FunctionRow {
    pub(crate) fn new(arguments: Vec<ValueRef>, result: ValueRef) -> Self {
        Self {
            arguments: arguments.into_boxed_slice(),
            result,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Interpretation {
    pub(crate) declaration: Declaration,
    pub(crate) default: Option<ValueRef>,
    pub(crate) rows: Box<[FunctionRow]>,
}

#[derive(Debug)]
pub(crate) struct CompletedCandidate {
    binding: CheckBinding,
    owner: CandidateKey,
    values: Vec<ExactValue>,
    domains: Vec<SortDomain>,
    interpretations: Vec<Interpretation>,
    reconstructed_terms: Vec<(u32, ValueRef)>,
}

impl CompletedCandidate {
    pub(crate) fn exact_value(&self, value: ValueRef) -> Option<&ExactValue> {
        value
            .belongs_to(self)
            .then(|| self.values.get(value.index()))
            .flatten()
    }

    pub(crate) fn values(&self) -> &[ExactValue] {
        &self.values
    }

    pub(crate) fn domains(&self) -> &[SortDomain] {
        &self.domains
    }

    pub(crate) fn interpretations(&self) -> &[Interpretation] {
        &self.interpretations
    }

    pub(crate) fn reconstructed_terms(&self) -> &[(u32, ValueRef)] {
        &self.reconstructed_terms
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn set_reconstructed_terms(&mut self, terms: Vec<(u32, ValueRef)>) {
        self.reconstructed_terms = terms;
    }

    #[cfg(test)]
    pub(crate) fn replace_declaration_for_test(&mut self, index: usize, declaration: Declaration) {
        self.interpretations[index].declaration = declaration;
    }

    #[cfg(test)]
    pub(crate) fn duplicate_declaration_for_test(&mut self) {
        let mut interpretations = self.interpretations.to_vec();
        interpretations.push(interpretations[0].clone());
        self.interpretations = interpretations;
    }

    pub(crate) fn binding(&self) -> &CheckBinding {
        &self.binding
    }
}

#[derive(Debug)]
pub(crate) struct CertifiedCandidate(CompletedCandidate);

impl CertifiedCandidate {
    pub(super) fn new(candidate: CompletedCandidate) -> Self {
        Self(candidate)
    }

    pub(crate) fn candidate(&self) -> &CompletedCandidate {
        &self.0
    }

    pub(crate) fn exact_value(&self, value: ValueRef) -> Option<&ExactValue> {
        self.0.exact_value(value)
    }
}

pub(crate) struct CandidateBuilder {
    binding: CheckBinding,
    owner: CandidateKey,
    values: Vec<ExactValue>,
    domains: Vec<SortDomain>,
    interpretations: Vec<Interpretation>,
    reconstructed_terms: Vec<(u32, ValueRef)>,
}

impl CandidateBuilder {
    pub(crate) fn new(snapshot: &QuerySnapshot) -> Result<Self, CheckBindingError> {
        Ok(Self {
            binding: CheckBinding::for_snapshot(snapshot)?,
            owner: CandidateKey::fresh(),
            values: Vec::new(),
            domains: Vec::with_capacity(snapshot.live_sorts().len()),
            interpretations: Vec::with_capacity(snapshot.live_declarations().len()),
            reconstructed_terms: Vec::with_capacity(snapshot.term_table().query_len()),
        })
    }

    pub(crate) fn value(&mut self, value: ExactValue) -> ValueRef {
        let index = u32::try_from(self.values.len()).expect("candidate value capacity exhausted");
        self.values.push(value);
        ValueRef {
            owner: self.owner,
            index,
        }
    }

    pub(crate) fn domain(&mut self, sort: Sort, members: Vec<ValueRef>) {
        self.domains.push(SortDomain {
            sort,
            members: members.into_boxed_slice(),
        });
    }

    pub(crate) fn interpretation(
        &mut self,
        declaration: Declaration,
        default: Option<ValueRef>,
        rows: Vec<FunctionRow>,
    ) {
        self.interpretations.push(Interpretation {
            declaration,
            default,
            rows: rows.into_boxed_slice(),
        });
    }

    pub(crate) fn reconstructed_term(&mut self, id: u32, value: ValueRef) {
        self.reconstructed_terms.push((id, value));
    }

    pub(crate) fn finish(self) -> CompletedCandidate {
        CompletedCandidate {
            binding: self.binding,
            owner: self.owner,
            values: self.values,
            domains: self.domains,
            interpretations: self.interpretations,
            reconstructed_terms: self.reconstructed_terms,
        }
    }
}

#[cfg(any(test, feature = "certify"))]
pub(crate) struct ControlledCandidateBuilder<'a> {
    builder: CandidateBuilder,
    storage: super::qf_uf::Poller<'a>,
}

#[cfg(any(test, feature = "certify"))]
impl<'a> ControlledCandidateBuilder<'a> {
    pub(crate) fn new(
        snapshot: &QuerySnapshot,
        control: &'a crate::check_control::CheckControl,
        memory: usize,
    ) -> Result<Self, super::qf_uf::CertifierFailure> {
        let mut storage = super::qf_uf::Poller::bounded(control, memory);
        let binding = CheckBinding::for_snapshot_controlled(snapshot, &mut storage)?;
        Ok(Self {
            builder: CandidateBuilder {
                binding,
                owner: CandidateKey::fresh(),
                values: Vec::new(),
                domains: Vec::new(),
                interpretations: Vec::new(),
                reconstructed_terms: Vec::new(),
            },
            storage,
        })
    }

    pub(crate) fn value(
        &mut self,
        value: ExactValue,
    ) -> Result<ValueRef, super::qf_uf::CertifierFailure> {
        if self.builder.values.len() >= u32::MAX as usize {
            return Err(self.storage.memory_stop());
        }
        self.storage.reserve(&mut self.builder.values, 1)?;
        Ok(self.builder.value(value))
    }

    pub(crate) fn domain(
        &mut self,
        sort: Sort,
        members: &[ValueRef],
    ) -> Result<(), super::qf_uf::CertifierFailure> {
        let mut owned = Vec::new();
        self.storage.reserve_exact(&mut owned, members.len())?;
        owned.extend_from_slice(members);
        self.storage.reserve(&mut self.builder.domains, 1)?;
        self.builder.domain(sort, owned);
        Ok(())
    }

    pub(crate) fn row(
        &mut self,
        rows: &mut Vec<FunctionRow>,
        arguments: &[ValueRef],
        result: ValueRef,
    ) -> Result<(), super::qf_uf::CertifierFailure> {
        let mut owned = Vec::new();
        self.storage.reserve_exact(&mut owned, arguments.len())?;
        owned.extend_from_slice(arguments);
        self.storage.reserve(rows, 1)?;
        rows.push(FunctionRow::new(owned, result));
        Ok(())
    }

    pub(crate) fn interpretation(
        &mut self,
        declaration: Declaration,
        default: ValueRef,
        rows: Vec<FunctionRow>,
    ) -> Result<(), super::qf_uf::CertifierFailure> {
        self.storage.reserve(&mut self.builder.interpretations, 1)?;
        let mut exact = Vec::new();
        self.storage.reserve_exact(&mut exact, rows.len())?;
        exact.extend(rows);
        self.builder
            .interpretation(declaration, Some(default), exact);
        Ok(())
    }

    pub(crate) fn reconstructed_term(
        &mut self,
        id: u32,
        value: ValueRef,
    ) -> Result<(), super::qf_uf::CertifierFailure> {
        self.storage
            .reserve(&mut self.builder.reconstructed_terms, 1)?;
        self.builder.reconstructed_term(id, value);
        Ok(())
    }

    pub(crate) fn finish(self) -> CompletedCandidate {
        self.builder.finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum DomainCoverage {
    FiniteUniverse,
    Observed,
    UnresolvedNonFinite,
}

#[derive(Debug)]
pub(crate) struct CandidateEnvelope {
    candidate: CompletedCandidate,
    coverage: DomainCoverage,
}

impl CandidateEnvelope {
    pub(crate) fn new(candidate: CompletedCandidate, coverage: DomainCoverage) -> Self {
        Self {
            candidate,
            coverage,
        }
    }

    pub(crate) fn finite(candidate: CompletedCandidate) -> Self {
        Self::new(candidate, DomainCoverage::FiniteUniverse)
    }

    pub(crate) fn candidate(&self) -> &CompletedCandidate {
        &self.candidate
    }

    pub(crate) fn coverage(&self) -> DomainCoverage {
        self.coverage
    }

    pub(crate) fn into_candidate(self) -> CompletedCandidate {
        self.candidate
    }

    #[cfg(test)]
    pub(crate) fn replace_default_for_test(&mut self, index: usize, value: ValueRef) {
        self.candidate.interpretations[index].default = Some(value);
    }
}

#[cfg(test)]
mod tests {
    use super::CandidateKey;

    #[test]
    fn candidate_key_is_the_low_half_of_the_serial() {
        let boundary = u64::from(u32::MAX);
        assert_ne!(
            CandidateKey::from_serial(boundary),
            CandidateKey::from_serial(boundary + 1)
        );
        assert_ne!(
            CandidateKey::from_serial(boundary + 1),
            CandidateKey::from_serial(boundary + 2)
        );
        assert_eq!(
            CandidateKey::from_serial(7),
            CandidateKey::from_serial(7 + (1 << 32))
        );
    }
}
