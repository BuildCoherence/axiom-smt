use super::structural_capture::{
    CapturedAtom, CapturedLiteral, CapturedTerm, CapturedUfNode, CapturedUfStep, CapturedUfTerm,
    IntroductionRecipe,
};
use super::*;
use crate::certify::{
    AtomRef, CertificateStep, QfUfNode, QfUfOrbitBlockId, QfUfOrbitPermutationV1, QfUfOrderedStep,
    QfUfTerm, TheoryPayload,
};
use crate::engine::retained::ReplayIncompatibility;

#[derive(Default)]
#[allow(
    dead_code,
    reason = "The checked retained driver is fenced until replay coverage is complete."
)]
pub(super) struct ReplayBindings {
    terms: FxHashMap<usize, TermRef>,
    steps: FxHashMap<usize, AcceptedStepId>,
    scopes: FxHashMap<usize, ScopeId>,
    blocks: FxHashMap<usize, QfUfOrbitBlockId>,
}

#[allow(
    dead_code,
    reason = "The checked retained driver is fenced until replay coverage is complete."
)]
pub(super) struct PreparedReplay {
    pub(super) step: CertificateStep,
    term: Option<TermRef>,
    scope: Option<ScopeId>,
    block: Option<(usize, QfUfOrbitBlockId)>,
}

impl ReplayBindings {
    #[cfg(test)]
    pub(super) fn forget_record_for_test(&mut self, record: usize) {
        self.terms.remove(&record);
        self.steps.remove(&record);
        self.scopes.remove(&record);
        self.blocks.remove(&record);
    }

    fn term(
        &self,
        term: CapturedTerm,
        snapshot: &QuerySnapshot,
    ) -> Result<TermRef, ReplayIncompatibility> {
        match term {
            CapturedTerm::Original(id) => snapshot.ir_term(id).map(TermRef::Original),
            CapturedTerm::Derived(index) => self.terms.get(&index).copied(),
        }
        .ok_or(ReplayIncompatibility::MissingRecipe)
    }

    fn premise(&self, index: usize) -> Result<AcceptedStepId, ReplayIncompatibility> {
        self.steps
            .get(&index)
            .copied()
            .ok_or(ReplayIncompatibility::MissingRecipe)
    }

    fn scope(&self, index: usize) -> Result<ScopeId, ReplayIncompatibility> {
        self.scopes
            .get(&index)
            .copied()
            .ok_or(ReplayIncompatibility::MissingRecipe)
    }

    fn optional_scope(&self, index: Option<usize>) -> Result<ScopeId, ReplayIncompatibility> {
        index
            .map(|index| self.scope(index))
            .transpose()
            .map(|scope| scope.unwrap_or(ScopeId::FULL))
    }

    fn literal(
        &self,
        literal: &CapturedLiteral,
        snapshot: &QuerySnapshot,
    ) -> Result<crate::certify::Literal, ReplayIncompatibility> {
        Ok(crate::certify::Literal {
            atom: match literal.atom {
                CapturedAtom::Term(term) => AtomRef::Term(self.term(term, snapshot)?),
                CapturedAtom::SatVariable(variable) => AtomRef::SatVariable(variable.0),
            },
            positive: literal.positive,
        })
    }

    fn clause(
        &self,
        clause: &[CapturedLiteral],
        snapshot: &QuerySnapshot,
    ) -> Result<crate::certify::Clause, ReplayIncompatibility> {
        clause
            .iter()
            .map(|literal| self.literal(literal, snapshot))
            .collect()
    }

    fn uf_term(
        &self,
        term: &CapturedUfTerm,
        snapshot: &QuerySnapshot,
    ) -> Result<QfUfTerm, ReplayIncompatibility> {
        Ok(match term {
            CapturedUfTerm::Term(term) => QfUfTerm::Term(self.term(*term, snapshot)?),
            CapturedUfTerm::Bool(value) => QfUfTerm::Bool(*value),
        })
    }

    fn uf_node(
        &self,
        node: &CapturedUfNode,
        snapshot: &QuerySnapshot,
    ) -> Result<QfUfNode, ReplayIncompatibility> {
        Ok(match node {
            CapturedUfNode::Term(term) => QfUfNode::Term(self.term(*term, snapshot)?),
            CapturedUfNode::Bool(value) => QfUfNode::Bool(*value),
            CapturedUfNode::Equality([left, right]) => QfUfNode::Equality([
                self.uf_term(left, snapshot)?,
                self.uf_term(right, snapshot)?,
            ]),
        })
    }

    fn uf_step(
        &self,
        step: &CapturedUfStep,
        snapshot: &QuerySnapshot,
    ) -> Result<QfUfOrderedStep, ReplayIncompatibility> {
        Ok(match step {
            CapturedUfStep::Congruence {
                left,
                right,
                swapped,
            } => QfUfOrderedStep::Congruence {
                left: self.uf_node(left, snapshot)?,
                right: self.uf_node(right, snapshot)?,
                swapped: *swapped,
            },
            CapturedUfStep::EqualityTrue { node } => QfUfOrderedStep::EqualityTrue {
                node: self.uf_node(node, snapshot)?,
            },
            CapturedUfStep::EqualityFalse { node } => QfUfOrderedStep::EqualityFalse {
                node: self.uf_node(node, snapshot)?,
            },
            CapturedUfStep::EqualityArguments { node } => QfUfOrderedStep::EqualityArguments {
                node: self.uf_node(node, snapshot)?,
            },
        })
    }

    #[allow(
        dead_code,
        reason = "The checked retained driver is fenced until replay coverage is complete."
    )]
    pub(super) fn prepare(
        &self,
        recipe: &IntroductionRecipe,
        snapshot: &QuerySnapshot,
        builder: &mut CertificateBuilder,
    ) -> Result<PreparedReplay, ReplayIncompatibility> {
        let resolve = |term| self.term(term, snapshot);
        let auxiliaries = |arguments: &[(Var, CapturedTerm)]| -> Result<Box<[(u32, TermRef)]>, ReplayIncompatibility> {
            arguments.iter().map(|&(variable, term)| Ok((variable.0, resolve(term)?))).collect()
        };
        let mut term = None;
        let mut scope = None;
        let mut block = None;
        let step = match recipe {
            IntroductionRecipe::Root {
                occurrence,
                clauses,
                lowered,
            } => {
                let clauses = sat_clauses(clauses);
                builder.step(if *lowered {
                    CertificateRule::SatRootLowering {
                        occurrence: *occurrence,
                        clauses,
                    }
                } else {
                    let [clause] = clauses.as_ref() else {
                        return Err(ReplayIncompatibility::InvalidRecipe);
                    };
                    CertificateRule::SatRoot {
                        occurrence: *occurrence,
                        clause: clause.clone(),
                    }
                })
            }
            IntroductionRecipe::OriginalRoot { occurrence, term } => {
                builder.step(CertificateRule::OriginalRoot {
                    occurrence: *occurrence,
                    term: resolve(*term)?,
                })
            }
            IntroductionRecipe::Rewrite {
                rule,
                from,
                to,
                premises,
                scope,
            } => builder.rewrite(
                *rule,
                resolve(*from)?,
                resolve(*to)?,
                premises
                    .iter()
                    .map(|&index| self.premise(index))
                    .collect::<Result<_, _>>()?,
                self.scope(*scope)?,
            ),
            IntroductionRecipe::Conjunct {
                premise,
                path,
                term,
            } => builder.step(CertificateRule::ConjunctElimination {
                premise: self.premise(*premise)?,
                path: path.clone(),
                term: resolve(*term)?,
            }),
            IntroductionRecipe::TermIte {
                term,
                clauses,
                scope,
            } => builder.step(CertificateRule::SatTermIte {
                term: resolve(*term)?,
                clauses: sat_clauses(clauses),
                scope: self.scope(*scope)?,
            }),
            IntroductionRecipe::Proxy {
                variable,
                term,
                source,
                clauses,
                scope,
            } => builder.step(CertificateRule::SatProxy {
                variable: variable.0,
                term: resolve(*term)?,
                source: (*source).into(),
                clauses: sat_clauses(clauses),
                scope: self.scope(*scope)?,
            }),
            IntroductionRecipe::ImpliedEquality {
                source,
                clause,
                scope,
            } => builder.step(CertificateRule::SatImpliedEquality {
                source: *source,
                clause: sat_clause(clause),
                scope: self.scope(*scope)?,
            }),
            IntroductionRecipe::Orbit(witness) => {
                let members = witness
                    .members
                    .iter()
                    .map(|&term| resolve(term))
                    .collect::<Result<_, _>>()?;
                let transposition = witness
                    .transposition
                    .iter()
                    .map(|&term| resolve(term))
                    .collect::<Result<_, _>>()?;
                let cycle = witness
                    .cycle
                    .iter()
                    .map(|&term| resolve(term))
                    .collect::<Result<_, _>>()?;
                let premise = self.premise(witness.range_premise)?;
                let candidate = resolve(witness.candidate)?;
                let fresh = resolve(witness.fresh)?;
                let clause = self.clause(&witness.clause, snapshot)?;
                let current = if witness.position == 0 {
                    let current = builder.begin_qf_uf_orbit_block_v1();
                    block = Some((witness.block, current));
                    current
                } else {
                    self.blocks
                        .get(&witness.block)
                        .copied()
                        .ok_or(ReplayIncompatibility::MissingRecipe)?
                };
                let mut step = builder.qf_uf_orbit_restriction_v1(
                    current,
                    witness.position,
                    QfUfOrbitPermutationV1 {
                        members,
                        transposition,
                        cycle,
                    },
                    premise,
                    candidate,
                    fresh,
                    clause,
                );
                if let CertificateRule::QfUfOrbitRestrictionV1 { rule, .. } = &mut step.rule {
                    *rule = witness.rule;
                }
                step
            }
            IntroductionRecipe::Theory(witness) => builder.theory_lemma(
                self.clause(&witness.clause, snapshot)?,
                TheoryPayload::QfUfOrderedConflict {
                    literals: witness
                        .literals
                        .iter()
                        .map(|node| self.uf_node(node, snapshot))
                        .collect::<Result<_, _>>()?,
                    steps: witness
                        .steps
                        .iter()
                        .map(|step| self.uf_step(step, snapshot))
                        .collect::<Result<_, _>>()?,
                },
                self.optional_scope(witness.scope)?,
            ),
            IntroductionRecipe::TrustedLearned { clause, scope } => builder.trusted_learned_clause(
                self.clause(clause, snapshot)?,
                self.optional_scope(*scope)?,
            ),
            IntroductionRecipe::Delete { clauses } => builder.delete_clauses(
                clauses
                    .iter()
                    .map(|&(index, ordinal)| {
                        Ok(AcceptedClauseId::new(self.premise(index)?, ordinal))
                    })
                    .collect::<Result<_, ReplayIncompatibility>>()?,
            ),
            IntroductionRecipe::Final { premise, requested } => {
                builder.step(CertificateRule::FinalConflict {
                    premise: self.premise(*premise)?,
                    requested: *requested,
                })
            }
            IntroductionRecipe::Scope {
                support,
                assumptions,
            } => {
                let original = |term| match resolve(term)? {
                    TermRef::Original(term) => Ok(term),
                    TermRef::Fresh(_) => Err(ReplayIncompatibility::InvalidRecipe),
                };
                let assumptions = assumptions
                    .iter()
                    .map(|assumption| {
                        Ok(BoundAssumption {
                            ordinal: assumption.ordinal,
                            term: original(assumption.term)?,
                            atom: original(assumption.atom)?,
                            negated: assumption.negated,
                        })
                    })
                    .collect::<Result<_, ReplayIncompatibility>>()?;
                let (id, step) = builder.guarded_scope(support.clone(), assumptions);
                scope = Some(id);
                step
            }
            IntroductionRecipe::Definition {
                variable,
                term,
                direction,
                auxiliaries: arguments,
                clauses,
                scope,
            } => builder.step(CertificateRule::SatDefinition {
                variable: variable.0,
                term: resolve(*term)?,
                direction: *direction,
                auxiliaries: auxiliaries(arguments)?,
                clauses: sat_clauses(clauses),
                scope: self.scope(*scope)?,
            }),
            IntroductionRecipe::DefaultEncoding {
                term,
                literal,
                direction,
                auxiliaries: arguments,
                clauses,
                scope,
            } => builder.step(CertificateRule::SatDefaultEncoding {
                term: resolve(*term)?,
                literal: (*literal).into(),
                direction: *direction,
                auxiliaries: auxiliaries(arguments)?,
                clauses: sat_clauses(clauses),
                scope: self.scope(*scope)?,
            }),
            IntroductionRecipe::Term {
                sort,
                operator,
                arguments,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|&term| resolve(term))
                    .collect::<Result<_, _>>()?;
                let (id, step) = builder.fresh_term(*sort, *operator, arguments);
                term = Some(TermRef::Fresh(id));
                step
            }
            IntroductionRecipe::Atom { variable, term } => builder.step(CertificateRule::SatAtom {
                variable: variable.0,
                term: resolve(*term)?,
            }),
            IntroductionRecipe::EqualityAtom {
                variable,
                left,
                right,
            } => builder.step(CertificateRule::SatEqualityAtom {
                variable: variable.0,
                left: resolve(*left)?,
                right: resolve(*right)?,
            }),
            IntroductionRecipe::Alias { term, literal } => {
                builder.step(CertificateRule::SatLiteralAlias {
                    term: resolve(*term)?,
                    literal: (*literal).into(),
                })
            }
            IntroductionRecipe::EqualityAlias {
                left,
                right,
                literal,
            } => builder.step(CertificateRule::SatEqualityAlias {
                left: resolve(*left)?,
                right: resolve(*right)?,
                literal: (*literal).into(),
            }),
            IntroductionRecipe::ReflexiveEquality {
                left,
                right,
                literal,
            } => builder.step(CertificateRule::SatReflexiveEquality {
                left: resolve(*left)?,
                right: resolve(*right)?,
                literal: (*literal).into(),
            }),
        };
        Ok(PreparedReplay {
            step,
            term,
            scope,
            block,
        })
    }
}

pub(super) struct ReplayCommit {
    term: Option<TermRef>,
    scope: Option<ScopeId>,
    block: Option<(usize, QfUfOrbitBlockId)>,
}

impl PreparedReplay {
    pub(super) fn into_parts(self) -> (CertificateStep, ReplayCommit) {
        (
            self.step,
            ReplayCommit {
                term: self.term,
                scope: self.scope,
                block: self.block,
            },
        )
    }

    #[cfg(test)]
    pub(super) fn commit(
        self,
        index: usize,
        accepted: AcceptedStepId,
        bindings: &mut ReplayBindings,
    ) {
        self.into_parts().1.commit(index, accepted, bindings);
    }
}

impl ReplayCommit {
    #[allow(
        dead_code,
        reason = "The checked retained driver is fenced until replay coverage is complete."
    )]
    pub(super) fn commit(
        self,
        index: usize,
        accepted: AcceptedStepId,
        bindings: &mut ReplayBindings,
    ) {
        bindings.steps.insert(index, accepted);
        if let Some(term) = self.term {
            bindings.terms.insert(index, term);
        }
        if let Some(scope) = self.scope {
            bindings.scopes.insert(index, scope);
        }
        if let Some((captured, current)) = self.block {
            bindings.blocks.insert(captured, current);
        }
    }
}

fn sat_clause(clause: &[Lit]) -> SatClause {
    clause.iter().copied().map(Into::into).collect()
}

fn sat_clauses(clauses: &[Box<[Lit]>]) -> Box<[SatClause]> {
    clauses.iter().map(|clause| sat_clause(clause)).collect()
}
