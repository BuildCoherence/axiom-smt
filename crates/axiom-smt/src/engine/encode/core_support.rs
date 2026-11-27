use super::*;
use crate::engine::hash::FxHashSet;
use crate::session::AssertionId;

/// Tracks source support for proposals; isolated replay supplies authority.
#[derive(Default)]
pub(super) struct CoreSupport {
    steps: FxHashMap<AcceptedStepId, FxHashSet<AssertionId>>,
    scopes: FxHashMap<ScopeId, FxHashSet<AssertionId>>,
}

impl CoreSupport {
    pub(super) fn record(&mut self, handle: AcceptedStepId, rule: &CertificateRule) {
        let mut support = FxHashSet::default();
        match rule {
            CertificateRule::SatRoot { occurrence, .. }
            | CertificateRule::SatRootLowering { occurrence, .. }
            | CertificateRule::OriginalRoot { occurrence, .. }
            | CertificateRule::SatImpliedEquality {
                source: occurrence, ..
            }
            | CertificateRule::QfUfImpliedEquality {
                source: occurrence, ..
            } => {
                if let InputOccurrence::Assertion(id) = occurrence {
                    support.insert(*id);
                }
            }
            CertificateRule::GuardedScope {
                id, support: ids, ..
            } => {
                self.scopes.insert(*id, ids.iter().copied().collect());
            }
            CertificateRule::Rup { hints, .. } => {
                for hint in hints {
                    support.extend(self.steps.get(&hint.premise).into_iter().flatten().copied());
                }
            }
            CertificateRule::Rewrite { premises, .. } => {
                for premise in premises {
                    support.extend(self.steps.get(premise).into_iter().flatten().copied());
                }
            }
            CertificateRule::FinalConflict { premise, .. }
            | CertificateRule::ConjunctElimination { premise, .. } => {
                support.extend(self.steps.get(premise).into_iter().flatten().copied());
            }
            CertificateRule::Delete { steps } => {
                for step in steps {
                    self.steps.remove(step);
                }
            }
            _ => {}
        }
        let scope = match rule {
            CertificateRule::SatDefinition { scope, .. }
            | CertificateRule::SatTermIte { scope, .. }
            | CertificateRule::SatProxy { scope, .. }
            | CertificateRule::SatImpliedEquality { scope, .. }
            | CertificateRule::DefinitionalCnf { scope, .. }
            | CertificateRule::Rewrite { scope, .. }
            | CertificateRule::TheoryLemma { scope, .. }
            | CertificateRule::QfUfImpliedEquality { scope, .. }
            | CertificateRule::Rup { scope, .. }
            | CertificateRule::TrustedLearnedClause { scope, .. }
            | CertificateRule::SatDefaultEncoding { scope, .. } => Some(scope),
            _ => None,
        };
        if let Some(ids) = scope.and_then(|scope| self.scopes.get(scope)) {
            support.extend(ids);
        }
        self.steps.insert(handle, support);
    }

    pub(super) fn metadata(&mut self, handle: AcceptedStepId, metadata: &ArtifactMeta) {
        self.steps
            .entry(handle)
            .or_default()
            .extend(metadata.provenance().as_slice());
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn terminal(&self, handle: AcceptedStepId) -> Option<Vec<AssertionId>> {
        self.steps
            .get(&handle)
            .map(|support| support.iter().copied().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terminal_support_tracks_lowered_roots_and_learned_clauses_without_history() {
        for learned in [false, true] {
            let mut session = crate::session::Session::new();
            let p = session.declare("p", &[], session.bool_sort()).unwrap();
            let q = session.declare("q", &[], session.bool_sort()).unwrap();
            let p = session.apply(p, &[]).unwrap();
            let q = session.apply(q, &[]).unwrap();
            let not_p = session.construct(Operator::Not, &[p]).unwrap();
            let not_q = session.construct(Operator::Not, &[q]).unwrap();
            let roots = if learned {
                vec![
                    session.construct(Operator::Or, &[p, q]).unwrap(),
                    session.construct(Operator::Or, &[not_p, q]).unwrap(),
                    session.construct(Operator::Or, &[p, not_q]).unwrap(),
                    session.construct(Operator::Or, &[not_p, not_q]).unwrap(),
                ]
            } else {
                vec![p, not_p]
            };
            let spare = session.construct(Operator::BoolConst(true), &[]).unwrap();
            let spare = session.assert(spare, None).unwrap();
            let required: FxHashSet<_> = roots
                .into_iter()
                .map(|root| session.assert(root, None).unwrap())
                .collect();
            let query = session
                .prepare_query(&[], crate::query::CheckLimits::default())
                .unwrap();
            let control = CheckControl::new(&crate::query::CheckLimits::default());
            let (answer, checker, support) = solve_fully_checked_with_support(
                &query,
                &control,
                &mut EngineStats::default(),
                true,
            );
            assert!(matches!(answer, EngineAnswer::Unsat(_)));
            assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Full));
            let support: FxHashSet<_> = support.unwrap().into_iter().collect();
            assert!(!support.contains(&spare));
            assert_eq!(support, required);
            let (_, checker, support) = solve_fully_checked_with_support(
                &query,
                &control,
                &mut EngineStats::default(),
                false,
            );
            assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Full));
            assert!(support.is_none());
        }
    }
}
