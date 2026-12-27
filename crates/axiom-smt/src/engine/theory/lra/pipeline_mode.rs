use super::*;
use crate::certify::integer_refutation::IntegerRefutation;
use crate::certify::{AcceptedClauseId, AtomRef, Clause, Literal, SatLiteral};
use crate::engine::sat::certificate::{NoLrat, ProofIds};

pub(super) trait Mode: ProofPolicy {
    fn refute_assertions(&mut self) -> Result<bool, RealArithmeticRefusal>;
    fn context_mut(&mut self) -> &mut RealArithmeticContext;
    fn boolean(&mut self, step: &RealBooleanStep) -> Result<(), RealArithmeticRefusal>;
    fn arithmetic(
        &mut self,
        evidence: &RealArithmeticEvidence,
        clause: &Clause,
    ) -> Result<(), RealArithmeticRefusal>;
    fn transient(&mut self, evidence: TransientEvidence)
        -> Result<(), TransientCertificateFailure>;
    fn finish(&mut self) -> Result<Answer, RealArithmeticRefusal>;
    fn wants_rup(&self) -> bool;
    fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId>;
}

pub(super) struct Lemma(pub(super) RealArithmeticContext);

impl ProofPolicy for Lemma {
    type ProofClauses = NoLrat;
}

impl Mode for Lemma {
    fn refute_assertions(&mut self) -> Result<bool, RealArithmeticRefusal> {
        Ok(self.0.conflict_premises().is_some())
    }

    fn context_mut(&mut self) -> &mut RealArithmeticContext {
        &mut self.0
    }

    fn boolean(&mut self, step: &RealBooleanStep) -> Result<(), RealArithmeticRefusal> {
        self.0.check_boolean_step(step).map(|_| ())
    }

    fn arithmetic(
        &mut self,
        evidence: &RealArithmeticEvidence,
        clause: &Clause,
    ) -> Result<(), RealArithmeticRefusal> {
        self.0.check(evidence, clause)
    }

    fn transient(
        &mut self,
        evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        match evidence.payload {
            TransientPayload::TrustedLearnedClause => Ok(()),
            _ => Err(TransientCertificateFailure::MISSING_PAYLOAD),
        }
    }

    fn finish(&mut self) -> Result<Answer, RealArithmeticRefusal> {
        Ok(Answer::CheckedUnsat {
            level: UnsatEvidenceLevel::Lemma,
        })
    }

    fn wants_rup(&self) -> bool {
        false
    }

    fn accepted_clause(&self, _clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        None
    }
}

pub(super) struct Full {
    refutation: IntegerRefutation,
    binding: Rc<()>,
    control: Rc<CheckControl>,
}

impl Full {
    pub(super) fn new(
        context: RealArithmeticContext,
        binding: Rc<()>,
        control: Rc<CheckControl>,
    ) -> Self {
        Self {
            refutation: IntegerRefutation::new(context, binding.clone(), control.clone()),
            binding,
            control,
        }
    }

    fn refusal(&self, _error: CertificateError) -> RealArithmeticRefusal {
        if let Err(stop) = self.control.poll() {
            return RealArithmeticRefusal::Stopped(stop);
        }
        match self.refutation.semantic_refusal() {
            Some(
                reason @ (RealArithmeticRefusal::Stopped(_) | RealArithmeticRefusal::Incomplete),
            ) => reason.clone(),
            _ => RealArithmeticRefusal::ClauseMismatch,
        }
    }
}

impl ProofPolicy for Full {
    type ProofClauses = ProofIds;
}

impl Mode for Full {
    fn refute_assertions(&mut self) -> Result<bool, RealArithmeticRefusal> {
        self.refutation
            .refute_assertions()
            .map_err(|error| self.refusal(error))
    }

    fn context_mut(&mut self) -> &mut RealArithmeticContext {
        self.refutation.context_mut()
    }

    fn boolean(&mut self, step: &RealBooleanStep) -> Result<(), RealArithmeticRefusal> {
        self.refutation
            .boolean(step)
            .map_err(|error| self.refusal(error))
    }

    fn arithmetic(
        &mut self,
        evidence: &RealArithmeticEvidence,
        clause: &Clause,
    ) -> Result<(), RealArithmeticRefusal> {
        let previous = clause
            .iter()
            .map(|literal| match literal.atom {
                AtomRef::SatVariable(variable) => Some(SatLiteral {
                    variable,
                    positive: literal.positive,
                }),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
            .and_then(|clause| self.refutation.accepted_clause(&clause));
        let result = (|| {
            self.refutation.arithmetic(evidence, clause)?;
            if let Some(previous) = previous {
                self.refutation.rup(clause, &[previous])?;
            }
            Ok(())
        })();
        result.map_err(|error| self.refusal(error))
    }

    fn transient(
        &mut self,
        evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        let result = match evidence.payload {
            TransientPayload::Rup { hints } => {
                let clause = evidence
                    .clause
                    .iter()
                    .map(|literal| Literal {
                        atom: AtomRef::SatVariable(literal.variable),
                        positive: literal.positive,
                    })
                    .collect();
                self.refutation.rup(&clause, &hints)
            }
            TransientPayload::Delete { clauses } => self.refutation.delete(&clauses),
            _ => return Err(TransientCertificateFailure::MISSING_PAYLOAD),
        };
        result.map_err(TransientCertificateFailure::rejected)
    }

    fn finish(&mut self) -> Result<Answer, RealArithmeticRefusal> {
        let receipt = self
            .refutation
            .finish()
            .map_err(|error| self.refusal(error))?;
        self.control
            .poll()
            .map_err(RealArithmeticRefusal::Stopped)?;
        if !receipt.verifies(&self.binding, &self.control) {
            return Err(RealArithmeticRefusal::ClauseMismatch);
        }
        Ok(Answer::FullUnsat { receipt })
    }

    fn wants_rup(&self) -> bool {
        true
    }

    fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        self.refutation.accepted_clause(clause)
    }
}
