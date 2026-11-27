/// Opaque authority issued by a retained SAT owner for one query transaction.
#[derive(Clone, Debug)]
pub struct RetainedCertificateIssuer {
    pub(crate) owner: u64,
    pub(crate) incarnation: u64,
    pub(crate) ordinal: u64,
    pub(crate) capture: crate::query::QueryCaptureIdentity,
}

use crate::query::QuerySnapshot;
use crate::session::AssertionId;
use crate::term::{Operator, Sort};

use super::schema::CheckBindingError;

use super::schema::{
    AcceptedClauseId, CertificateIncomplete, CertificateOutcome, CertificateStep, TheoryPayload,
};
use super::schema::{
    BoundAssumption, CertificateRule, CheckBinding, Clause, DefinitionDirection, FreshAtomId,
    FreshTermId, InputOccurrence, OrbitRuleId, QfUfOrbitBlockId, QfUfOrbitPermutationV1,
    QfUfOrbitRestrictionV1, RewriteRuleId, ScopeId, StepId, TermRef,
};

pub(crate) trait CertificateSink {
    fn submit(&mut self, step: CertificateStep) -> CertificateOutcome;

    fn wants_steps(&self) -> bool {
        true
    }

    fn submit_with(&mut self, build: impl FnOnce() -> CertificateStep) -> CertificateOutcome
    where
        Self: Sized,
    {
        if self.wants_steps() {
            self.submit(build())
        } else {
            CertificateOutcome::Incomplete(CertificateIncomplete::CertificationDisabled)
        }
    }
}

#[derive(Default)]
pub struct DisabledCertificateSink;

impl CertificateSink for DisabledCertificateSink {
    fn submit(&mut self, _step: CertificateStep) -> CertificateOutcome {
        CertificateOutcome::Incomplete(CertificateIncomplete::CertificationDisabled)
    }

    fn wants_steps(&self) -> bool {
        false
    }
}

pub(crate) struct CertificateBuilder {
    binding: CheckBinding,
    next_step: u32,
    next_fresh_term: u32,
    next_fresh_atom: u32,
    next_scope: u32,
    next_orbit_block: u32,
}

impl CertificateBuilder {
    pub(crate) fn new(snapshot: &QuerySnapshot) -> Result<Self, CheckBindingError> {
        Ok(Self {
            binding: CheckBinding::for_snapshot(snapshot)?,
            next_step: 0,
            next_fresh_term: 0,
            next_fresh_atom: 0,
            next_scope: 1,
            next_orbit_block: 0,
        })
    }

    pub(crate) fn binding(&self) -> &CheckBinding {
        &self.binding
    }

    pub(crate) fn step(&mut self, rule: CertificateRule) -> CertificateStep {
        let id = StepId::new(self.next_step);
        self.next_step = self
            .next_step
            .checked_add(1)
            .expect("certificate step identity exhausted");
        CertificateStep {
            id,
            check: self.binding.capture().clone(),
            rule,
        }
    }

    pub(crate) fn fresh_term(
        &mut self,
        sort: Sort,
        operator: Operator,
        arguments: Box<[TermRef]>,
    ) -> (FreshTermId, CertificateStep) {
        let id = FreshTermId::new(self.next_fresh_term);
        self.next_fresh_term = self
            .next_fresh_term
            .checked_add(1)
            .expect("fresh term identity exhausted");
        let step = self.step(CertificateRule::FreshTerm {
            id,
            sort,
            operator,
            arguments,
        });
        (id, step)
    }

    pub(crate) fn definitional_cnf(
        &mut self,
        term: TermRef,
        direction: DefinitionDirection,
        clauses: Box<[Clause]>,
        scope: ScopeId,
    ) -> (FreshAtomId, CertificateStep) {
        self.definitional_cnf_with(term, direction, scope, |_| clauses)
    }

    pub(crate) fn definitional_cnf_with(
        &mut self,
        term: TermRef,
        direction: DefinitionDirection,
        scope: ScopeId,
        clauses: impl FnOnce(FreshAtomId) -> Box<[Clause]>,
    ) -> (FreshAtomId, CertificateStep) {
        let defined = FreshAtomId::new(self.next_fresh_atom);
        self.next_fresh_atom = self
            .next_fresh_atom
            .checked_add(1)
            .expect("fresh atom identity exhausted");
        let clauses = clauses(defined);
        let step = self.step(CertificateRule::DefinitionalCnf {
            defined,
            term,
            direction,
            clauses,
            scope,
        });
        (defined, step)
    }

    pub(crate) fn guarded_scope(
        &mut self,
        support: Box<[AssertionId]>,
        assumptions: Box<[BoundAssumption]>,
    ) -> (ScopeId, CertificateStep) {
        let id = ScopeId::new(self.next_scope);
        self.next_scope = self
            .next_scope
            .checked_add(1)
            .expect("certificate scope identity exhausted");
        let step = self.step(CertificateRule::GuardedScope {
            id,
            support,
            assumptions,
        });
        (id, step)
    }

    pub(crate) fn rewrite(
        &mut self,
        rule: RewriteRuleId,
        from: TermRef,
        to: TermRef,
        premises: Box<[super::schema::AcceptedStepId]>,
        scope: ScopeId,
    ) -> CertificateStep {
        self.step(CertificateRule::Rewrite {
            rule,
            from,
            to,
            premises,
            scope,
        })
    }

    pub(crate) fn theory_lemma(
        &mut self,
        clause: Clause,
        payload: TheoryPayload,
        scope: ScopeId,
    ) -> CertificateStep {
        self.step(CertificateRule::TheoryLemma {
            clause,
            payload,
            scope,
        })
    }

    pub(crate) fn rup(
        &mut self,
        clause: Clause,
        hints: Box<[AcceptedClauseId]>,
        scope: ScopeId,
    ) -> CertificateStep {
        self.step(CertificateRule::Rup {
            clause,
            hints,
            scope,
        })
    }

    pub(crate) fn trusted_learned_clause(
        &mut self,
        clause: Clause,
        scope: ScopeId,
    ) -> CertificateStep {
        self.step(CertificateRule::TrustedLearnedClause { clause, scope })
    }

    pub(crate) fn delete_clauses(&mut self, clauses: Box<[AcceptedClauseId]>) -> CertificateStep {
        self.step(CertificateRule::DeleteClauses { clauses })
    }

    pub(crate) fn qf_uf_implied_equality(
        &mut self,
        source: InputOccurrence,
        positive: bool,
        equality: TermRef,
        scope: ScopeId,
    ) -> CertificateStep {
        self.step(CertificateRule::QfUfImpliedEquality {
            source,
            positive,
            equality,
            scope,
        })
    }

    pub(crate) fn begin_qf_uf_orbit_block_v1(&mut self) -> QfUfOrbitBlockId {
        let id = QfUfOrbitBlockId::new(self.next_orbit_block);
        self.next_orbit_block = self
            .next_orbit_block
            .checked_add(1)
            .expect("QF_UF orbit block identity exhausted");
        id
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn qf_uf_orbit_restriction_v1(
        &mut self,
        block: QfUfOrbitBlockId,
        position: u32,
        permutation: QfUfOrbitPermutationV1,
        range_premise: super::schema::AcceptedStepId,
        candidate: TermRef,
        fresh: TermRef,
        clause: Clause,
    ) -> CertificateStep {
        let restriction = QfUfOrbitRestrictionV1 {
            binding: self.binding.clone(),
            block,
            position,
            permutation,
            range_premise,
            candidate,
            fresh,
            clause,
        };
        self.step(CertificateRule::QfUfOrbitRestrictionV1 {
            rule: OrbitRuleId::QF_UF_ORBIT_RESTRICTION_V1,
            restriction,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TransientSite {
    RequestConflict,
    TheoryConflict,
    FalsePropagation,
    RootExplanation,
    CachedExplanation,
    UncachedExplanation,
    CallbackLemma,
    ChoiceConflict,
    AssumptionAnalysis,
    LearnedClause,
    TerminalConflict,
}

#[derive(Debug)]
pub(crate) enum ExactChoicePayload {}

#[derive(Debug)]
pub(crate) enum TransientPayload {
    Theory(Option<TheoryPayload>),
    ExactChoice(Option<ExactChoicePayload>),
    TrustedLearnedClause,
    Rup { hints: Box<[AcceptedClauseId]> },
    Delete { clauses: Box<[AcceptedClauseId]> },
}

#[derive(Debug)]
pub struct TransientEvidence {
    pub(crate) site: TransientSite,
    pub(crate) clause: super::schema::SatClause,
    pub(crate) payload: TransientPayload,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TransientFailureKind {
    MissingPayload,
    Rejected(super::schema::CertificateError),
    Incomplete(CertificateIncomplete),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TransientCertificateFailure {
    pub(crate) kind: TransientFailureKind,
}

impl TransientCertificateFailure {
    pub(crate) const MISSING_PAYLOAD: Self = Self {
        kind: TransientFailureKind::MissingPayload,
    };

    pub(crate) fn is_rejected(self) -> bool {
        matches!(self.kind, TransientFailureKind::Rejected(_))
    }

    pub(crate) fn rejected(error: super::schema::CertificateError) -> Self {
        Self {
            kind: TransientFailureKind::Rejected(error),
        }
    }

    pub(crate) fn incomplete(reason: CertificateIncomplete) -> Self {
        Self {
            kind: TransientFailureKind::Incomplete(reason),
        }
    }
}

pub trait TransientCertificateSink {
    type Failure: Copy + std::fmt::Debug + Eq + Into<TransientCertificateFailure>;

    const CHECK_TRANSIENT: bool;

    /// Whether the consuming solver records artifact joins as antecedent lists and checks them at conclusion.
    const DEFERS_ARTIFACT_JOINS: bool = false;
    /// False for a solver other than the search `hot-text.ld` places: its propagation stays out of that section.
    const PLACED_PROPAGATION: bool = true;
    /// True for a solver whose every assumption is an activation selector: clause quality counts assumption levels
    /// as base facts.
    const ACTIVATION_ASSUMPTIONS: bool = false;
    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Self::Failure>;

    /// Bounds reuse to the closed witnesses of one conflict event.
    fn begin_theory_event(&mut self) {}
    fn end_theory_event(&mut self) {}

    fn has_clause_projection(&self) -> bool {
        false
    }

    /// Authenticate a projected event against its actual consuming SAT owner before payload export.
    fn check_projection_issuer(
        &self,
        _issuer: Option<&RetainedCertificateIssuer>,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }

    fn project_literal(
        &self,
        literal: super::schema::SatLiteral,
    ) -> Result<Option<super::schema::SatLiteral>, Self::Failure> {
        Ok(Some(literal))
    }

    fn check_raw_clause(
        &mut self,
        _raw: &[super::schema::SatLiteral],
        _semantic: &[super::schema::SatLiteral],
    ) -> Result<(), Self::Failure> {
        Ok(())
    }

    fn wants_rup(&self) -> bool {
        false
    }

    fn accepted_clause(&self, _clause: &[super::schema::SatLiteral]) -> Option<AcceptedClauseId> {
        None
    }
}

impl TransientCertificateSink for DisabledCertificateSink {
    type Failure = std::convert::Infallible;

    const CHECK_TRANSIENT: bool = false;

    fn check_transient(&mut self, _evidence: TransientEvidence) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl From<std::convert::Infallible> for TransientCertificateFailure {
    fn from(error: std::convert::Infallible) -> Self {
        match error {}
    }
}
