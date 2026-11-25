use super::*;

fn captured_assertions_are_current(
    binding: &crate::certify::CheckBinding,
    snapshot: &QuerySnapshot,
) -> bool {
    let current = binding
        .assertion_ids()
        .all(|id| snapshot.contains_assertion(id));
    #[cfg(test)]
    compare_current_assertion_membership(current, binding, snapshot);
    current
}

#[cfg(test)]
fn compare_current_assertion_membership(
    current: bool,
    binding: &crate::certify::CheckBinding,
    snapshot: &QuerySnapshot,
) {
    if crate::engine::recompute_switch::gate_assertion_membership() {
        let reference = binding.assertion_ids().all(|id| {
            snapshot
                .assertions()
                .iter()
                .any(|assertion| assertion.id == id)
        });
        assert_eq!(current, reference, "current assertion membership differs");
    }
}

struct SemanticRetirement<'a> {
    closure: NeededRecords<'a>,
    obsolete: Vec<bool>,
    variables: FxHashSet<Var>,
}

impl SemanticRetirement<'_> {
    fn term(&self, term: CapturedTerm, before: usize) -> PlanResult<bool> {
        match term {
            CapturedTerm::Original(id) => Ok(self.closure.snapshot.ir_term(id).is_none()),
            CapturedTerm::Derived(index) => {
                if index >= before {
                    return Err(rejected(ReplayIncompatibility::CyclicRecipe));
                }
                if !matches!(
                    self.closure.capture.introductions().get(index),
                    Some(IntroductionRecipe::Term { .. })
                ) {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                Ok(self.obsolete[index])
            }
        }
    }

    fn variable(&self, variable: Var, before: usize) -> PlanResult<bool> {
        let provider = self
            .closure
            .index
            .variables
            .get(&variable)
            .copied()
            .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
        if provider >= before {
            return Err(rejected(ReplayIncompatibility::CyclicRecipe));
        }
        Ok(self.obsolete[provider] || self.variables.contains(&variable))
    }

    fn literal(&self, literal: &CapturedLiteral, before: usize) -> PlanResult<bool> {
        match literal.atom {
            CapturedAtom::SatVariable(variable) => self.variable(variable, before),
            CapturedAtom::Term(term) => {
                let (provider, _) = self
                    .closure
                    .provider(term, before)
                    .ok_or_else(|| rejected(ReplayIncompatibility::MissingRecipe))?;
                Ok(self.term(term, before)? || self.obsolete[provider])
            }
        }
    }

    fn node(&self, node: CapturedUfNode, before: usize) -> PlanResult<bool> {
        match node {
            CapturedUfNode::Term(term) => self.term(term, before),
            CapturedUfNode::Bool(_) => Ok(false),
            CapturedUfNode::Equality(terms) => {
                let mut absent = false;
                for term in terms {
                    if let CapturedUfTerm::Term(term) = term {
                        absent |= self.term(term, before)?;
                    }
                }
                Ok(absent)
            }
        }
    }

    fn record(&self, index: usize) -> PlanResult<bool> {
        let recipe = &self.closure.capture.introductions()[index];
        let mut absent = false;
        let mut terms = Vec::new();
        let mut variables = Vec::new();
        match recipe {
            IntroductionRecipe::Term { arguments, .. } => terms.extend(arguments.iter().copied()),
            IntroductionRecipe::OriginalRoot { term, .. }
            | IntroductionRecipe::Conjunct { term, .. }
            | IntroductionRecipe::Atom { term, .. } => terms.push(*term),
            IntroductionRecipe::Rewrite {
                from, to, premises, ..
            } => {
                terms.extend([*from, *to]);
                absent |= premises.iter().any(|&premise| self.obsolete[premise]);
            }
            IntroductionRecipe::TermIte { term, clauses, .. }
            | IntroductionRecipe::Definition { term, clauses, .. }
            | IntroductionRecipe::DefaultEncoding { term, clauses, .. }
            | IntroductionRecipe::Proxy { term, clauses, .. } => {
                terms.push(*term);
                variables.extend(
                    clauses
                        .iter()
                        .flat_map(|clause| clause.iter())
                        .map(|literal| literal.var()),
                );
                if let IntroductionRecipe::Definition { auxiliaries, .. }
                | IntroductionRecipe::DefaultEncoding { auxiliaries, .. } = recipe
                {
                    terms.extend(auxiliaries.iter().map(|&(_, term)| term));
                }
                if let IntroductionRecipe::Proxy { source, .. } = recipe {
                    variables.push(source.var());
                }
            }
            IntroductionRecipe::EqualityAtom { left, right, .. }
            | IntroductionRecipe::EqualityAlias { left, right, .. }
            | IntroductionRecipe::ReflexiveEquality { left, right, .. } => {
                terms.extend([*left, *right])
            }
            IntroductionRecipe::Alias { term, literal } => {
                terms.push(*term);
                variables.push(literal.var());
            }
            IntroductionRecipe::Root { clauses, .. } => variables.extend(
                clauses
                    .iter()
                    .flat_map(|clause| clause.iter())
                    .map(|literal| literal.var()),
            ),
            IntroductionRecipe::ImpliedEquality { clause, .. } => {
                variables.extend(clause.iter().map(|literal| literal.var()))
            }
            IntroductionRecipe::Theory(theory) => {
                for literal in &theory.clause {
                    absent |= self.literal(literal, index)?;
                }
                for &node in &theory.literals {
                    absent |= self.node(node, index)?;
                }
                for step in &theory.steps {
                    match step {
                        CapturedUfStep::Congruence { left, right, .. } => {
                            absent |= self.node(*left, index)?;
                            absent |= self.node(*right, index)?;
                        }
                        CapturedUfStep::EqualityTrue { node }
                        | CapturedUfStep::EqualityFalse { node }
                        | CapturedUfStep::EqualityArguments { node } => {
                            absent |= self.node(*node, index)?
                        }
                    }
                }
            }
            IntroductionRecipe::TrustedLearned { clause, .. } => {
                for literal in clause {
                    absent |= self.literal(literal, index)?;
                }
            }
            IntroductionRecipe::Orbit(orbit) => {
                terms.extend(
                    orbit
                        .members
                        .iter()
                        .chain(orbit.transposition.iter())
                        .chain(orbit.cycle.iter())
                        .copied(),
                );
                terms.extend([orbit.candidate, orbit.fresh]);
                absent |= self.obsolete[orbit.range_premise];
                for literal in &orbit.clause {
                    absent |= self.literal(literal, index)?;
                }
            }
            IntroductionRecipe::Final { premise, .. } => absent |= self.obsolete[*premise],
            IntroductionRecipe::Delete { .. } | IntroductionRecipe::Scope { .. } => {}
        }
        for term in terms {
            absent |= self.term(term, index)?;
        }
        for variable in variables {
            absent |= self.variable(variable, index)?;
        }
        Ok(absent)
    }

    fn validate_scope(&mut self, record: usize) -> PlanResult<()> {
        if let Some(metadata) = self.closure.capture.metadata().get(&record) {
            metadata
                .validate_for(self.closure.snapshot)
                .map_err(|_| rejected(ReplayIncompatibility::MissingRecipe))?;
        }
        let scope = match &self.closure.capture.introductions()[record] {
            IntroductionRecipe::Definition { scope, .. }
            | IntroductionRecipe::DefaultEncoding { scope, .. }
            | IntroductionRecipe::Proxy { scope, .. }
            | IntroductionRecipe::TermIte { scope, .. } => Some(*scope),
            IntroductionRecipe::Theory(theory) => theory.scope,
            IntroductionRecipe::TrustedLearned { scope, .. } => *scope,
            _ => return Err(rejected(ReplayIncompatibility::MissingRecipe)),
        };
        if let Some(scope) = scope {
            self.closure.scope(scope, record)?;
        }
        Ok(())
    }
}

impl ReplayPlan {
    pub(in crate::engine) fn obsolete_occurrences(
        capture: &StructuralCapture,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        view: &SelectorProjection,
        survivors: &[(CheckedOccurrenceSource, InspectedRawEmission, bool)],
    ) -> PlanResult<FxHashSet<CheckedOccurrenceSource>> {
        // Current inputs keep their complete captured term support; only a removed input
        // can leave an accepted Original outside the current query.
        if capture.capture_binding().is_some_and(|binding| {
            captured_assertions_are_current(binding, snapshot)
                && binding
                    .assumptions()
                    .iter()
                    .all(|assumption| snapshot.ir_id(assumption.term).is_some())
        }) {
            return Ok(Default::default());
        }
        capture.audit_structure(snapshot, control)?;
        let mut state = SemanticRetirement {
            closure: NeededRecords::new(capture, snapshot, control)?,
            obsolete: Vec::with_capacity(capture.introductions().len()),
            variables: FxHashSet::default(),
        };
        for (index, recipe) in capture.introductions().iter().enumerate() {
            state.closure.poll()?;
            let absent = state.record(index)?;
            state.obsolete.push(absent);
            if absent {
                match recipe {
                    IntroductionRecipe::Atom { variable, .. } => {
                        state.variables.insert(*variable);
                    }
                    IntroductionRecipe::Definition {
                        variable, clauses, ..
                    } if !clauses.is_empty() => {
                        state.variables.insert(*variable);
                    }
                    IntroductionRecipe::DefaultEncoding {
                        literal, clauses, ..
                    } if !clauses.is_empty() => {
                        state.variables.insert(literal.var());
                    }
                    _ => {}
                }
            }
        }
        // A current captured binding cannot share a retired semantic provider.
        for recipe in capture.introductions() {
            state.closure.poll()?;
            let binding = match recipe {
                IntroductionRecipe::Atom { term, variable } => Some((*term, *variable)),
                IntroductionRecipe::Alias { term, literal } => Some((*term, literal.var())),
                _ => None,
            };
            if let Some((CapturedTerm::Original(id), variable)) = binding {
                if snapshot.ir_term(id).is_some() && state.variables.contains(&variable) {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
            }
        }
        let mut selected = FxHashSet::default();
        let mut validated = FxHashSet::default();
        for (source, emission, administrative) in survivors {
            state.closure.poll()?;
            if *administrative {
                continue;
            }
            let Some((origin, _, _)) = state.closure.resolve(*source, emission, view)? else {
                return Err(rejected(ReplayIncompatibility::MissingRecipe));
            };
            // A clause occurrence's origin record follows every variable of its
            // clause, so an occurrence mentioning a retired variable always has
            // an obsolete origin record.
            let absent = state.obsolete[origin.record];
            debug_assert!(
                absent
                    || !emission
                        .raw()
                        .iter()
                        .any(|literal| state.variables.contains(&literal.var())),
                "a surviving occurrence mentions a retired variable under a current origin record"
            );
            if absent {
                if matches!(source, CheckedOccurrenceSource::Reason { .. }) {
                    return Err(rejected(ReplayIncompatibility::MissingRecipe));
                }
                if validated.insert(origin.record) {
                    state.validate_scope(origin.record)?;
                }
                selected.insert(*source);
            }
        }
        while let Some(index) = state.closure.pending.pop() {
            state.closure.dependencies(index)?;
        }
        Ok(selected)
    }
}

#[cfg(test)]
#[path = "replay_retirement_tests.rs"]
mod tests;

#[cfg(test)]
mod assertion_membership_tests {
    use super::*;
    use crate::certify::CheckBinding;
    use crate::engine::encode::tests::prepared_script;
    use crate::engine::recompute_switch;
    use crate::query::CheckLimits;

    const SCRIPT: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert q)(push 1)(assert p)(check-sat)";

    #[test]
    fn captured_assertions_current_matches_same_snapshot() {
        let _on = recompute_switch::set_off_for_test(false);
        let (_, snapshot, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let before = recompute_switch::assertion_memberships();
        assert!(captured_assertions_are_current(&binding, &snapshot));
        assert_eq!(recompute_switch::assertion_memberships(), before + 1);
    }

    #[test]
    fn captured_assertions_current_keeps_empty_binding() {
        let _on = recompute_switch::set_off_for_test(false);
        let (_, snapshot, _) = prepared_script("(set-logic QF_UF)(check-sat)");
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        assert!(captured_assertions_are_current(&binding, &snapshot));
    }

    #[test]
    fn captured_assertions_current_keeps_old_ids_after_append() {
        let _on = recompute_switch::set_off_for_test(false);
        let (mut session, first, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&first).unwrap();
        session.assert(first.assertions()[0].term, None).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(captured_assertions_are_current(&binding, &next));
    }

    #[test]
    fn captured_assertions_current_rejects_a_popped_id_after_a_live_id() {
        let _on = recompute_switch::set_off_for_test(false);
        let (mut session, first, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&first).unwrap();
        session.pop(1).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(next.contains_assertion(first.assertions()[0].id));
        assert!(!next.contains_assertion(first.assertions()[1].id));
        assert!(!captured_assertions_are_current(&binding, &next));
    }

    #[test]
    fn captured_assertions_current_rejects_a_replacement_with_the_same_term() {
        let _on = recompute_switch::set_off_for_test(false);
        let (mut session, first, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&first).unwrap();
        let old = &first.assertions()[1];
        session.pop(1).unwrap();
        session.push(1).unwrap();
        let replacement = session.assert(old.term, None).unwrap();
        assert_ne!(replacement, old.id);
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(next.contains_assertion(replacement));
        assert!(!captured_assertions_are_current(&binding, &next));
    }

    #[test]
    fn captured_assertions_current_checks_later_ids_against_earlier_snapshot() {
        let _on = recompute_switch::set_off_for_test(false);
        let (mut session, first, _) = prepared_script(SCRIPT);
        session.assert(first.assertions()[0].term, None).unwrap();
        let next = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let later = CheckBinding::for_snapshot(&next).unwrap();
        assert!(!captured_assertions_are_current(&later, &first));
    }

    #[test]
    fn captured_assertions_reference_rejects_changed_answer() {
        let _on = recompute_switch::set_off_for_test(false);
        let (_, snapshot, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            compare_current_assertion_membership(false, &binding, &snapshot);
        }));
        assert!(result.is_err());
    }

    #[test]
    fn captured_assertions_reference_switch_disables_comparison_and_count() {
        let _off = recompute_switch::set_off_for_test(true);
        let (_, snapshot, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let before = recompute_switch::assertion_memberships();
        assert!(captured_assertions_are_current(&binding, &snapshot));
        compare_current_assertion_membership(false, &binding, &snapshot);
        assert_eq!(recompute_switch::assertion_memberships(), before);
    }

    #[test]
    fn captured_assertions_current_has_one_independent_gate_per_use() {
        let _on = recompute_switch::set_off_for_test(false);
        let (_, snapshot, _) = prepared_script(SCRIPT);
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let counters = || {
            [
                recompute_switch::reference_walks(),
                recompute_switch::differential_seals(),
                recompute_switch::plan_recomputes(),
                recompute_switch::census_recaptures(),
                recompute_switch::structural_audits(),
                recompute_switch::plan_inputs(),
                recompute_switch::readiness_consumptions(),
                recompute_switch::preview_handoffs(),
                recompute_switch::replay_records(),
                recompute_switch::introduction_indexes(),
                recompute_switch::query_dags(),
                recompute_switch::detach_comparisons(),
                recompute_switch::artifact_lookups(),
            ]
        };
        let old = counters();
        let before = recompute_switch::assertion_memberships();
        assert!(captured_assertions_are_current(&binding, &snapshot));
        assert!(captured_assertions_are_current(&binding, &snapshot));
        assert_eq!(recompute_switch::assertion_memberships(), before + 2);
        assert_eq!(counters(), old);
    }
}
