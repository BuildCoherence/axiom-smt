mod plan_memo;
use super::*;
use crate::engine::encode::structural_capture::{CapturedTerm, IntroductionRecipe};
use crate::engine::hash::FxHashSet;
use crate::engine::sat::retained::{CheckedReplayStamp, CheckedSelectorView};
pub(super) use plan_memo::PlanMemo;
#[cfg(test)]
pub(super) fn plan_observations_for_test() -> (usize, usize, usize, usize) {
    let counts = plan_memo::observations_for_test();
    (
        counts.computed,
        counts.reused,
        counts.compared,
        counts.mismatches,
    )
}
use std::sync::Arc;
#[cfg(test)]
#[derive(Clone, Copy, Eq, PartialEq)]
enum SealPath {
    External,
    Inductive,
    Full,
}

#[cfg(test)]
thread_local! {
    static SEAL_PATH: std::cell::Cell<SealPath> = const { std::cell::Cell::new(SealPath::External) };
}

#[cfg(test)]
struct SealPathGuard(SealPath);

#[cfg(test)]
impl SealPathGuard {
    fn enter(path: SealPath) -> Self {
        Self(SEAL_PATH.with(|current| current.replace(path)))
    }
}

#[cfg(test)]
impl Drop for SealPathGuard {
    fn drop(&mut self) {
        SEAL_PATH.with(|current| current.set(self.0));
    }
}

#[cfg(test)]
pub(super) fn readiness_oracle_active_for_test() -> bool {
    SEAL_PATH.with(|path| path.get() == SealPath::Full)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::engine::encode) enum ReadinessFailure {
    Originals,
    Providers,
    Consumers,
    Epoch,
    Manifest,
    Assumptions,
}

type Consumer = (CheckedOccurrenceSource, InspectedRawEmission, bool);
type Provider = (
    IrId,
    Option<(NodeId, crate::certify::QfUfNode)>,
    Option<(Lit, TermRef, bool)>,
);

pub(super) struct CurrentReplayReady {
    epoch: u64,
    stamp: CheckedReplayStamp,
    view: Arc<CheckedSelectorView>,
    consumers: Vec<Consumer>,
    records: Vec<usize>,
    originals: Vec<crate::session::AssertionId>,
    assumptions: Vec<(crate::query::Assumption, Lit)>,
    providers: Vec<Provider>,
    theory_providers: Vec<(Var, AtomKind, Lit, TermRef, bool)>,
}

pub(super) struct AcrossSearchReady(CurrentReplayReady);

impl AcrossSearchReady {
    #[cfg(test)]
    pub(super) fn inject_for_test(&mut self) {
        let selected = FAULT.with(|fault| *fault.borrow());
        let Some(Fault::AcrossSearch(field)) = selected else {
            return;
        };
        assert!(hit_fault(Fault::AcrossSearch(field)));
        match field {
            0 => self.0.stamp.stream = std::sync::Arc::new(()),
            1 => self.0.stamp.epoch = u32::MAX,
            2 => {
                let mut view = (*self.0.view).clone();
                view.corrupt_current_readiness_for_test(false);
                self.0.view = Arc::new(view);
            }
            3 => {
                let mut view = (*self.0.view).clone();
                view.corrupt_current_readiness_for_test(true);
                self.0.view = Arc::new(view);
            }
            4 => {
                self.0.originals.pop().unwrap();
            }
            5 => {
                self.0.providers.pop().unwrap();
            }
            6 => {
                self.0.theory_providers.pop().unwrap();
            }
            7 => {
                self.0.assumptions.pop().unwrap();
            }
            _ => unreachable!(),
        }
    }
    pub(super) fn revalidate(&self, current: &CurrentReplayReady) -> Result<(), RepeatFailure> {
        let before = &self.0;
        if !std::sync::Arc::ptr_eq(&before.stamp.stream, &current.stamp.stream)
            || before.stamp.epoch > current.stamp.epoch
            || !before.view.same_transaction(&current.view)
            || before.view.limit() != current.view.limit()
        {
            return Err(failed(ReadinessFailure::Manifest));
        }
        if before.assumptions != current.assumptions {
            return Err(failed(ReadinessFailure::Assumptions));
        }
        if before.originals != current.originals {
            return Err(failed(ReadinessFailure::Originals));
        }
        if before.providers != current.providers
            || before.theory_providers != current.theory_providers
        {
            return Err(failed(ReadinessFailure::Providers));
        }
        if current.epoch < before.epoch
            || (!before.same_consumers(current) && before.epoch == current.epoch)
        {
            return Err(failed(ReadinessFailure::Epoch));
        }
        Ok(())
    }
}

fn failed(reason: ReadinessFailure) -> RepeatFailure {
    RepeatFailure::Readiness(reason)
}

// This index answers the same capture queries without rescanning the record stream.
#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
pub(super) struct IntroductionIndex {
    bindings: FxHashSet<(CapturedTerm, Lit)>,
    equalities: FxHashSet<(CapturedTerm, CapturedTerm, Lit)>,
    originals: FxHashSet<(InputOccurrence, CapturedTerm)>,
    roots: FxHashSet<InputOccurrence>,
    reflexive: FxHashSet<(CapturedTerm, CapturedTerm, Lit)>,
    assumptions: FxHashMap<u32, Lit>,
}

impl IntroductionIndex {
    pub(super) fn new(graph: &structural_capture::StructuralCapture) -> Self {
        let mut index = Self {
            bindings: FxHashSet::default(),
            equalities: FxHashSet::default(),
            originals: FxHashSet::default(),
            roots: FxHashSet::default(),
            reflexive: FxHashSet::default(),
            assumptions: FxHashMap::default(),
        };
        let accepted = graph.accepted_steps_by_record();
        for (record, recipe) in graph.introductions().iter().enumerate() {
            match recipe {
                IntroductionRecipe::Atom { variable, term } => {
                    index.bindings.insert((*term, variable.pos()));
                }
                IntroductionRecipe::Alias { term, literal }
                | IntroductionRecipe::DefaultEncoding { term, literal, .. } => {
                    index.bindings.insert((*term, *literal));
                }
                IntroductionRecipe::EqualityAtom {
                    variable,
                    left,
                    right,
                } => {
                    index.equalities.insert((*left, *right, variable.pos()));
                }
                IntroductionRecipe::EqualityAlias {
                    left,
                    right,
                    literal,
                } => {
                    index.equalities.insert((*left, *right, *literal));
                }
                IntroductionRecipe::ReflexiveEquality {
                    left,
                    right,
                    literal,
                } if accepted.contains_key(&record) => {
                    index.reflexive.insert((*left, *right, *literal));
                }
                IntroductionRecipe::OriginalRoot { occurrence, term } => {
                    index.originals.insert((*occurrence, *term));
                }
                IntroductionRecipe::Root {
                    occurrence,
                    clauses,
                    lowered,
                } => {
                    index.roots.insert(*occurrence);
                    if let InputOccurrence::Assumption(ordinal) = *occurrence {
                        if !lowered && clauses.len() == 1 && clauses[0].len() == 1 {
                            index.assumptions.entry(ordinal).or_insert(clauses[0][0]);
                        }
                    }
                }
                _ => {}
            }
        }
        index
    }

    pub(super) fn has_original(&self, occurrence: InputOccurrence, term: CapturedTerm) -> bool {
        self.originals.contains(&(occurrence, term)) || self.roots.contains(&occurrence)
    }

    fn binding(&self, term: CapturedTerm, literal: Lit) -> bool {
        self.bindings.contains(&(term, literal))
    }

    fn equality(&self, left: CapturedTerm, right: CapturedTerm, literal: Lit) -> bool {
        self.equalities.contains(&(left, right, literal))
            || self.equalities.contains(&(right, left, literal))
    }
}

impl CurrentReplayReady {
    fn same_consumers(&self, current: &Self) -> bool {
        self.consumers.len() == current.consumers.len()
            && self
                .consumers
                .iter()
                .zip(&current.consumers)
                .all(|(old, new)| {
                    old.0 == new.0
                        && old.2 == new.2
                        && old.1.artifact() == new.1.artifact()
                        && old.1.raw() == new.1.raw()
                        && old.1.semantic() == new.1.semantic()
                        && old.1.positions() == new.1.positions()
                })
    }
    pub(super) fn bind_search_producers(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        memo: &mut PlanMemo<'_>,
    ) -> Result<(), RepeatFailure> {
        let dag = memo.dag(snapshot, control)?;
        let mut aliases = FxHashSet::default();
        for id in 0..dag.len() as u32 {
            control.poll().map_err(repeat_stopped)?;
            let data = dag.node(id);
            if dag.boolean(id) {
                continue;
            }
            let term = dag.ir_id(id);
            let Some(node) = owner.solver.theory().term_node(term) else {
                continue;
            };
            let Some(crate::certify::QfUfNode::Term(TermRef::Original(other))) =
                owner.solver.theory().certificate_node(node).copied()
            else {
                continue;
            };
            if data.term == other || !aliases.insert((data.term, other)) {
                continue;
            }
            // The shared native node is insufficient authority: the current checker
            // independently accepts the exact normalized equality and truth literal.
            let truth = owner.true_lit;
            if !owner.solver.certificate.reflexive_equality(
                TermRef::Original(data.term),
                TermRef::Original(other),
                truth,
            ) {
                return Err(RepeatFailure::Execution(Failure::Certificate(
                    owner
                        .solver
                        .certificate
                        .symmetry_failure()
                        .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
                )));
            }
        }
        let introductions =
            memo.introductions(&owner.solver.certificate.structural_capture, control)?;
        let variables: Vec<_> = owner.solver.current_theory_variables().collect();
        let producers = owner.solver.theory().producers_by_variable();
        for variable in variables {
            control.poll().map_err(repeat_stopped)?;
            if owner
                .solver
                .certificate
                .sat_terms
                .get(variable.index())
                .copied()
                .flatten()
                .is_some()
            {
                if let Some((AtomKind::Equality(left, right), literal)) =
                    producers.get(&variable).copied()
                {
                    if !introductions.equality(
                        CapturedTerm::Original(left),
                        CapturedTerm::Original(right),
                        literal,
                    ) {
                        let original = |id| {
                            snapshot
                                .ir_term(id)
                                .map(TermRef::Original)
                                .ok_or_else(|| failed(ReadinessFailure::Providers))
                        };
                        let sink = &mut owner.solver.certificate;
                        if !sink.equality_alias(original(left)?, original(right)?, literal) {
                            return Err(RepeatFailure::Execution(Failure::Certificate(
                                sink.symmetry_failure()
                                    .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
                            )));
                        }
                    }
                }
                continue;
            }
            let (kind, literal) = producers
                .get(&variable)
                .copied()
                .ok_or_else(|| failed(ReadinessFailure::Providers))?;
            if literal.is_negated() {
                return Err(failed(ReadinessFailure::Providers));
            }
            let original = |id| {
                snapshot
                    .ir_term(id)
                    .map(TermRef::Original)
                    .ok_or_else(|| failed(ReadinessFailure::Providers))
            };
            let sink = &mut owner.solver.certificate;
            let (term, equality) = match kind {
                AtomKind::Boolean(term) => (original(term)?, None),
                AtomKind::Equality(left, right) => {
                    let (left, right) = (original(left)?, original(right)?);
                    let Some(term) = sink.fresh_boolean(
                        snapshot,
                        FreshBoolean {
                            operator: Operator::Equal,
                            arguments: Box::new([left, right]),
                        },
                    ) else {
                        return Err(RepeatFailure::Execution(Failure::Certificate(
                            sink.symmetry_failure()
                                .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
                        )));
                    };
                    (term, Some((left, right)))
                }
            };
            let accepted = sink.atom(term, variable.pos())
                && equality
                    .is_none_or(|(left, right)| sink.remember_equality(left, right, literal));
            if !accepted {
                return Err(RepeatFailure::Execution(Failure::Certificate(
                    sink.symmetry_failure()
                        .unwrap_or(TransientCertificateFailure::MISSING_PAYLOAD),
                )));
            }
        }
        Ok(())
    }
    #[cfg(test)]
    pub(super) fn corrupt_provider_for_test(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        stage: usize,
    ) {
        let selected = FAULT.with(|fault| *fault.borrow());
        if selected == Some(Fault::CurrentEquality(stage))
            && hit_fault(Fault::CurrentEquality(stage))
        {
            let (left, right) = owner
                .solver
                .current_theory_variables()
                .find_map(
                    |variable| match owner.solver.theory().producer_for_variable(variable) {
                        Some((AtomKind::Equality(left, right), _)) => Some((left, right)),
                        _ => None,
                    },
                )
                .expect("current equality producer reached");
            let atom = AtomProjection::new(snapshot).equality_atom(left, right).0;
            owner.solver.theory_mut().reverse_atom_for_test(atom);
            return;
        }
        if selected == Some(Fault::CurrentUnboundTheory(stage))
            && hit_fault(Fault::CurrentUnboundTheory(stage))
        {
            let variable = owner.solver.new_var();
            owner.solver.set_theory_var(variable);
            assert!(owner
                .solver
                .certificate
                .sat_terms
                .get(variable.index())
                .copied()
                .flatten()
                .is_none());
            return;
        }
        if let Some(Fault::CurrentSemantic(expected, hub)) = selected {
            if expected == stage && hit_fault(Fault::CurrentSemantic(stage, hub)) {
                let dag = Dag::build(snapshot, control).unwrap();
                let id = (0..dag.len() as u32)
                    .find(|&id| {
                        dag.boolean(id) && matches!(dag.node(id).operator, Operator::Apply(_))
                    })
                    .expect("current Boolean model atom reached");
                let atom = AtomProjection::new(snapshot).boolean_atom(dag.ir_id(id)).0;
                let literal = owner.solver.theory().atom_lit(atom).unwrap();
                if hub {
                    owner.solver.theory_mut().reverse_atom_for_test(atom);
                } else {
                    let slot = owner.solver.certificate.sat_terms[literal.var().index()]
                        .as_mut()
                        .unwrap();
                    slot.1 = !slot.1;
                }
            }
            return;
        }
        let Some(Fault::CurrentProvider(expected, wrong)) = selected else {
            return;
        };
        if expected != stage || !hit_fault(Fault::CurrentProvider(stage, wrong)) {
            return;
        }
        let dag = Dag::build(snapshot, control).unwrap();
        let id = (0..dag.len() as u32)
            .find(|&id| !dag.boolean(id))
            .expect("populated non-Boolean model provider reached");
        let node = owner.solver.theory().term_node(dag.ir_id(id)).unwrap();
        assert!(owner.solver.theory().certificate_node(node).is_some());
        if wrong {
            owner
                .solver
                .theory_mut()
                .bind_certificate_node(node, crate::certify::QfUfNode::Bool(false));
        } else {
            owner.solver.theory_mut().clear_certificate_nodes();
        }
    }
    #[cfg(test)]
    pub(super) fn corrupt_assumptions_for_test(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        literals: &mut Vec<Lit>,
        stage: usize,
    ) {
        let selected = FAULT.with(|fault| *fault.borrow());
        let Some(Fault::AppendAssumptions(expected, case)) = selected else {
            return;
        };
        if stage != expected || case >= 4 || !hit_fault(Fault::AppendAssumptions(stage, case)) {
            return;
        }
        assert_eq!(literals.len(), 3);
        assert_eq!(literals[0], literals[1]);
        assert_ne!(literals[0], literals[2]);
        match case {
            0 => {
                literals.pop().unwrap();
            }
            1 => literals.swap(0, 2),
            2 => literals[2] = !literals[2],
            3 => {
                let root = owner
                    .solver
                    .certificate
                    .structural_capture
                    .introductions_mut_for_test()
                    .iter_mut()
                    .find(|record| {
                        matches!(
                            record,
                            IntroductionRecipe::Root {
                                occurrence: InputOccurrence::Assumption(0),
                                ..
                            }
                        )
                    })
                    .unwrap();
                if let IntroductionRecipe::Root { occurrence, .. } = root {
                    *occurrence = InputOccurrence::Assumption(1);
                }
            }
            _ => unreachable!(),
        }
    }
    #[cfg(test)]
    pub(super) fn inject_for_test(&mut self, stage: usize, old_epoch: u64) {
        let selected = FAULT.with(|fault| *fault.borrow());
        if let Some(Fault::AppendAssumptions(expected, case)) = selected {
            if expected == stage && case >= 4 && hit_fault(Fault::AppendAssumptions(stage, case)) {
                assert_eq!(self.assumptions.len(), 3);
                if case == 4 {
                    self.assumptions.remove(1);
                } else {
                    self.assumptions.swap(0, 2);
                }
            }
            return;
        }
        let Some(Fault::CurrentReady(expected, case)) = selected else {
            return;
        };
        if expected != stage || !hit_fault(Fault::CurrentReady(stage, case)) {
            return;
        }
        match case {
            0..=3 => {
                let index = self
                    .consumers
                    .iter()
                    .position(|(source, _, _)| {
                        matches!(
                            (case, source),
                            (0, CheckedOccurrenceSource::Unit { .. })
                                | (1, CheckedOccurrenceSource::Binary { .. })
                                | (2, CheckedOccurrenceSource::Long { .. })
                                | (3, CheckedOccurrenceSource::Reason { .. })
                        )
                    })
                    .expect("requested populated consumer family must be reached");
                self.consumers.remove(index);
            }
            4 => {
                self.originals.pop().expect("current originals reached");
            }
            5 => {
                self.providers
                    .pop()
                    .expect("current model providers reached");
            }
            6 => {
                self.epoch += 1;
            }
            7 => {
                self.stamp.epoch += 1;
            }
            8 => {
                self.stamp.stream = std::sync::Arc::new(());
            }
            9 => {
                self.records.pop().expect("needed producer closure reached");
            }
            10 => {
                let record = self
                    .consumers
                    .iter_mut()
                    .find(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Binary { .. }))
                    .expect("physical binary reached");
                if let CheckedOccurrenceSource::Binary { slot, .. } = &mut record.0 {
                    *slot += 1;
                }
            }
            11 => {
                assert_ne!(self.epoch, old_epoch, "second search must mutate its epoch");
                self.epoch = old_epoch;
            }
            12 => {}
            13 | 14 => {
                let mut view = (*self.view).clone();
                view.corrupt_current_readiness_for_test(case == 14);
                self.view = Arc::new(view);
            }
            15 => {
                self.theory_providers
                    .pop()
                    .expect("current theory producer reached");
            }
            _ => unreachable!(),
        }
    }
    #[cfg(test)]
    pub(super) fn corrupt_completion_for_test(&mut self, case: u8) {
        match case {
            4..=6 => {
                let index = self
                    .consumers
                    .iter()
                    .position(|(source, _, _)| {
                        matches!(
                            (case, source),
                            (4, CheckedOccurrenceSource::Binary { .. })
                                | (5, CheckedOccurrenceSource::Long { .. })
                                | (6, CheckedOccurrenceSource::Reason { .. })
                        )
                    })
                    .expect("populated completion consumer family");
                self.consumers.remove(index);
            }
            7 | 8 => {
                self.originals.pop().expect("original occurrence reached");
            }
            13 => {
                let mut view = (*self.view).clone();
                view.corrupt_current_readiness_for_test(false);
                self.view = Arc::new(view);
            }
            14 => {
                let entry = self
                    .consumers
                    .iter_mut()
                    .find(|(source, _, _)| matches!(source, CheckedOccurrenceSource::Binary { .. }))
                    .expect("binary occurrence reached");
                if let CheckedOccurrenceSource::Binary { slot, .. } = &mut entry.0 {
                    *slot += 1;
                }
            }
            15 => self.stamp.epoch += 1,
            _ => unreachable!(),
        }
    }
    #[cfg(test)]
    fn seal_differential_for_test(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<Self, RepeatFailure> {
        let result = {
            let _path = SealPathGuard::enter(SealPath::Inductive);
            Self::seal_with_plan(owner, snapshot, control, activation, user_assumptions, memo)
        };
        let _span = sat::observe::AttributionSpan::new("readiness_oracle");
        let mut oracle = {
            let _path = SealPathGuard::enter(SealPath::Full);
            Self::seal_with_plan(
                owner,
                snapshot,
                control,
                activation,
                user_assumptions,
                &mut PlanMemo::new(snapshot, control),
            )
        };
        if sat::retained::take_full_seal_result_damage_for_test() {
            oracle
                .as_mut()
                .expect("a genuine completed full seal must precede its probe")
                .providers
                .pop()
                .expect("a genuine model provider must precede its probe");
        }
        let stopped = |result: &Result<Self, RepeatFailure>| {
            matches!(
                result,
                Err(RepeatFailure::Execution(Failure::Preparation(
                    RetainedPreparationError::Aborted(RetainedAbort::Stopped(_))
                )))
            )
        };
        if !stopped(&result) && !stopped(&oracle) {
            let equal = match (&result, &oracle) {
                (Ok(left), Ok(right)) => {
                    left.epoch == right.epoch
                        && left.view.same_check(&right.view)
                        && left.compare_audited(right).is_ok()
                        && sat::retained::same_occurrence_ancestries_for_test(
                            &left.consumers,
                            &right.consumers,
                        )
                }
                (Err(left), Err(right)) => left == right,
                _ => false,
            };
            sat::retained::record_whole_seal_comparison_for_test(equal);
            assert!(
                equal,
                "inductive readiness seal disagrees with full native seal"
            );
        }
        result
    }

    #[cfg(test)]
    pub(super) fn seal(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
    ) -> Result<Self, RepeatFailure> {
        Self::seal_with_plan(
            owner,
            snapshot,
            control,
            activation,
            user_assumptions,
            &mut PlanMemo::new(snapshot, control),
        )
    }

    pub(super) fn seal_with_plan(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<Self, RepeatFailure> {
        #[cfg(test)]
        let result = if SEAL_PATH.with(|path| path.get() == SealPath::External) {
            Self::seal_differential_or_inner(
                owner,
                snapshot,
                control,
                activation,
                user_assumptions,
                memo,
            )
        } else {
            Self::seal_inner(owner, snapshot, control, activation, user_assumptions, memo)
        };
        #[cfg(not(test))]
        let result = Self::seal_inner(owner, snapshot, control, activation, user_assumptions, memo);
        if result.is_err() {
            memo.clear();
        }
        result
    }

    fn seal_inner(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<Self, RepeatFailure> {
        #[cfg(not(any(test, feature = "certify")))]
        let (view, consumers, registry) = owner
            .solver
            .current_occurrence_records(snapshot, control)
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
        #[cfg(all(not(test), feature = "certify"))]
        let ((view, consumers, registry), baseline) = owner
            .solver
            .current_occurrence_records_by_induction(snapshot, control)
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
        #[cfg(test)]
        let ((view, consumers, registry), baseline) = if readiness_oracle_active_for_test() {
            (
                owner
                    .solver
                    .current_occurrence_records(snapshot, control)
                    .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?,
                None,
            )
        } else {
            let (occurrences, baseline) = owner
                .solver
                .current_occurrence_records_by_induction(snapshot, control)
                .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
            (occurrences, Some(baseline))
        };
        let sink = &owner.solver.certificate;
        let graph = &sink.structural_capture;
        graph
            .audit_structure(snapshot, control)
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
        let selection = memo.selection(graph, snapshot, control, &view, &consumers, registry)?;
        let introductions = memo.introductions(graph, control)?;
        let producers_by_variable = owner.solver.theory().producers_by_variable();
        let mut originals = Vec::new();
        for assertion in snapshot.assertions() {
            control.poll().map_err(repeat_stopped)?;
            let expected = InputOccurrence::Assertion(assertion.id);
            let captured = captured_original(snapshot, assertion.term)?;
            if !introductions.has_original(expected, captured) {
                return Err(failed(ReadinessFailure::Originals));
            }
            originals.push(assertion.id);
        }
        let dag = memo.dag(snapshot, control)?;
        let mut providers = Vec::new();
        for id in 0..dag.len() as u32 {
            control.poll().map_err(repeat_stopped)?;
            let term = dag.ir_id(id);
            let enode = owner.solver.theory().term_node(term);
            let bound = enode.and_then(|node| {
                owner
                    .solver
                    .theory()
                    .certificate_node(node)
                    .cloned()
                    .map(|term| (node, term))
            });
            let expected = match dag.node(id).operator {
                Operator::BoolConst(value) => crate::certify::QfUfNode::Bool(value),
                _ => crate::certify::QfUfNode::Term(TermRef::Original(dag.node(id).term)),
            };
            let matches_bound = bound.as_ref().is_none_or(|(node, actual)| {
                if *actual == expected {
                    return true;
                }
                if dag.boolean(id) {
                    return false;
                }
                let crate::certify::QfUfNode::Term(TermRef::Original(other)) = actual else {
                    return false;
                };
                let Some(other) = snapshot.ir_id(*other) else {
                    return false;
                };
                let left = CapturedTerm::Original(term);
                let right = CapturedTerm::Original(other);
                owner.solver.theory().term_node(other) == Some(*node)
                    && (introductions
                        .reflexive
                        .contains(&(left, right, owner.true_lit))
                        || introductions
                            .reflexive
                            .contains(&(right, left, owner.true_lit)))
            });
            if (!dag.boolean(id) && bound.is_none()) || !matches_bound {
                return Err(failed(ReadinessFailure::Providers));
            }
            let atom = if dag.boolean(id) && matches!(dag.node(id).operator, Operator::Apply(_)) {
                let (atom, _) = AtomProjection::new(snapshot).boolean_atom(term);
                let literal = owner
                    .solver
                    .theory()
                    .atom_lit(atom)
                    .ok_or_else(|| failed(ReadinessFailure::Providers))?;
                let (semantic, positive) = sink
                    .sat_terms
                    .get(literal.var().index())
                    .copied()
                    .flatten()
                    .ok_or_else(|| failed(ReadinessFailure::Providers))?;
                let captured = graph
                    .term(snapshot, semantic)
                    .map_err(|_| failed(ReadinessFailure::Providers))?;
                if !introductions.binding(CapturedTerm::Original(term), literal)
                    || !introductions.binding(captured, literal.var().lit(!positive))
                {
                    return Err(failed(ReadinessFailure::Providers));
                }
                Some((literal, semantic, positive))
            } else {
                None
            };
            providers.push((term, bound, atom));
        }
        let mut theory_providers = Vec::new();
        for variable in owner.solver.current_theory_variables() {
            control.poll().map_err(repeat_stopped)?;
            let (term, positive) = sink
                .sat_terms
                .get(variable.index())
                .copied()
                .flatten()
                .ok_or_else(|| failed(ReadinessFailure::Providers))?;
            let captured = graph
                .term(snapshot, term)
                .map_err(|_| failed(ReadinessFailure::Providers))?;
            if !introductions.binding(captured, variable.lit(!positive)) {
                return Err(failed(ReadinessFailure::Providers));
            }
            let (kind, literal) = producers_by_variable
                .get(&variable)
                .copied()
                .ok_or_else(|| failed(ReadinessFailure::Providers))?;
            let matches = match kind {
                AtomKind::Boolean(term) => {
                    introductions.binding(CapturedTerm::Original(term), literal)
                }
                AtomKind::Equality(left, right) => introductions.equality(
                    CapturedTerm::Original(left),
                    CapturedTerm::Original(right),
                    literal,
                ),
            };
            if !matches {
                return Err(failed(ReadinessFailure::Providers));
            }
            theory_providers.push((variable, kind, literal, term, positive));
        }
        let stamp = sink
            .checked_replay_stamp(&view)
            .ok_or_else(|| failed(ReadinessFailure::Manifest))?;
        if view.activation() != activation {
            return Err(failed(ReadinessFailure::Manifest));
        }
        if snapshot.assumptions().len() != user_assumptions.len() {
            return Err(failed(ReadinessFailure::Assumptions));
        }
        let mut assumptions = Vec::new();
        for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
            control.poll().map_err(repeat_stopped)?;
            let literal = introductions
                .assumptions
                .get(&(ordinal as u32))
                .copied()
                .ok_or_else(|| failed(ReadinessFailure::Assumptions))?;
            if user_assumptions[ordinal] != literal {
                return Err(failed(ReadinessFailure::Assumptions));
            }
            assumptions.push((*assumption, literal));
        }
        #[cfg(all(not(test), feature = "certify"))]
        owner
            .solver
            .publish_occurrence_baseline(baseline, control)
            .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
        #[cfg(test)]
        if let Some(baseline) = baseline {
            owner
                .solver
                .publish_occurrence_baseline(baseline, control)
                .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
        }
        control.poll().map_err(repeat_stopped)?;
        let ready = Self {
            epoch: graph.mutation_epoch(),
            stamp,
            view,
            consumers,
            records: selection.plan.records.clone(),
            originals,
            assumptions,
            providers,
            theory_providers,
        };
        memo.publish(selection);
        Ok(ready)
    }

    pub(super) fn seal_for_search(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<AcrossSearchReady, RepeatFailure> {
        let ready =
            Self::seal_with_plan(owner, snapshot, control, activation, user_assumptions, memo)?;
        #[cfg(test)]
        let ready = {
            let old_epoch = owner.solver.certificate.structural_capture.mutation_epoch();
            let mut ready = ready;
            ready.inject_for_test(0, old_epoch);
            ready
        };
        #[cfg(test)]
        if crate::engine::recompute_switch::gate_readiness_consumption() {
            return ready.consume(owner, snapshot, control, activation, user_assumptions, memo);
        }
        // Readiness remains private under this owner borrow, with no intervening mutation.
        control.poll().map_err(repeat_stopped)?;
        Ok(AcrossSearchReady(ready))
    }

    pub(super) fn consume(
        self,
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<AcrossSearchReady, RepeatFailure> {
        if self.epoch != owner.solver.certificate.structural_capture.mutation_epoch() {
            memo.clear();
            return Err(failed(ReadinessFailure::Epoch));
        }
        let current =
            Self::seal_with_plan(owner, snapshot, control, activation, user_assumptions, memo)?;
        if let Err(error) = self.compare_audited(&current) {
            memo.clear();
            return Err(error);
        }
        Ok(AcrossSearchReady(self))
    }

    pub(super) fn validate_after_search(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        across_search: AcrossSearchReady,
        memo: &mut PlanMemo<'_>,
    ) -> Result<(), RepeatFailure> {
        let audited =
            Self::seal_with_plan(owner, snapshot, control, activation, user_assumptions, memo)?;
        #[cfg(test)]
        let candidate = if FAULT.with(|fault| {
            matches!(
                *fault.borrow(),
                Some(Fault::CurrentReady(1, _) | Fault::AppendAssumptions(1, _))
            )
        }) {
            // Inspected emissions have no Clone; the test copy uses the read-only native census.
            let (_, consumers, _) = owner
                .solver
                .current_occurrence_records(snapshot, control)
                .map_err(|error| RepeatFailure::Execution(consuming(error.into())))?;
            let mut candidate = Self {
                epoch: audited.epoch,
                stamp: audited.stamp.clone(),
                view: audited.view.clone(),
                consumers,
                records: audited.records.clone(),
                originals: audited.originals.clone(),
                assumptions: audited.assumptions.clone(),
                providers: audited.providers.clone(),
                theory_providers: audited.theory_providers.clone(),
            };
            candidate.inject_for_test(1, across_search.0.epoch);
            OBSERVATION.with(|state| state.borrow_mut().readiness_copies += 1);
            Some(candidate)
        } else {
            None
        };
        #[cfg(test)]
        let subject = candidate.as_ref().unwrap_or(&audited);
        #[cfg(not(test))]
        let subject = &audited;
        across_search.revalidate(subject)?;
        #[cfg(test)]
        if let Some(candidate) = candidate {
            if candidate.epoch != owner.solver.certificate.structural_capture.mutation_epoch() {
                return Err(failed(ReadinessFailure::Epoch));
            }
            candidate.compare_audited(&audited)?;
        }
        Ok(())
    }

    fn compare_audited(&self, current: &Self) -> Result<(), RepeatFailure> {
        if !std::sync::Arc::ptr_eq(&self.stamp.stream, &current.stamp.stream)
            || self.stamp.epoch != current.stamp.epoch
            || !self.view.same_transaction(&current.view)
            || self.view.limit() != current.view.limit()
            || self.records != current.records
        {
            return Err(failed(ReadinessFailure::Manifest));
        }
        if self.assumptions != current.assumptions {
            return Err(failed(ReadinessFailure::Assumptions));
        }
        if self.originals != current.originals {
            return Err(failed(ReadinessFailure::Originals));
        }
        if self.providers != current.providers || self.theory_providers != current.theory_providers
        {
            return Err(failed(ReadinessFailure::Providers));
        }
        if !self.same_consumers(current) {
            return Err(failed(ReadinessFailure::Consumers));
        }
        Ok(())
    }
}

#[cfg(test)]
impl CurrentReplayReady {
    pub(super) fn seal_differential_or_inner(
        owner: &mut Owner<'_, sat::certificate::NoLrat>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        activation: &[Lit],
        user_assumptions: &[Lit],
        memo: &mut PlanMemo<'_>,
    ) -> Result<Self, RepeatFailure> {
        if crate::engine::recompute_switch::gate_differential_seal() {
            Self::seal_differential_for_test(
                owner,
                snapshot,
                control,
                activation,
                user_assumptions,
                memo,
            )
        } else {
            Self::seal_inner(owner, snapshot, control, activation, user_assumptions, memo)
        }
    }
}
