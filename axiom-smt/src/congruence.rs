use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::check_control::{CheckControl, ProducerFailure, ResourceKind, StopReason};
use crate::encoding_check::CheckedEncoding;
use crate::model_candidate::ClassId;
use crate::query::QuerySnapshot;
use crate::term::{Declaration, Operator, Sort, Term};

static NEXT_CLOSURE: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct WitnessId {
    closure: u64,
    index: usize,
}

impl WitnessId {
    pub(crate) fn index(self) -> usize {
        self.index
    }

    pub(crate) fn same_closure(self, other: Self) -> bool {
        self.closure == other.closure
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArgumentWitness {
    pub left: Term,
    pub right: Term,
    pub prior_path: Vec<WitnessId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum WitnessKind {
    Explicit,
    BooleanValue {
        value: bool,
    },
    Congruence {
        declaration: Declaration,
        arguments: Vec<ArgumentWitness>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Witness {
    pub id: WitnessId,
    pub left: Term,
    pub right: Term,
    pub kind: WitnessKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CongruenceError {
    IdentityExhausted,
    AbsentTerm(Term),
    SortMismatch { left: Sort, right: Sort },
    NonBooleanTerm(Term),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct MergeReport {
    pub explicit: Option<WitnessId>,
    pub implied_applications: Vec<WitnessId>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Signature {
    declaration: Declaration,
    arguments: Vec<Term>,
}

#[derive(Clone, Debug)]
struct Application {
    declaration: Declaration,
    arguments: Vec<Term>,
}

struct Class {
    parent: Term,
    rank: usize,
    uses: Vec<Term>,
}

pub(crate) struct Congruence {
    stopped: Option<StopReason>,
    identity: u64,
    snapshot: QuerySnapshot,
    classes: HashMap<Term, Class>,
    applications: HashMap<Term, Application>,
    signatures: HashMap<Signature, Term>,
    indexed_signatures: HashMap<Term, Signature>,
    pending: VecDeque<Term>,
    queued: HashSet<Term>,
    witnesses: Vec<Witness>,
    witness_edges: HashMap<Term, Vec<(Term, WitnessId)>>,
    explicit_merges: Vec<WitnessId>,
}

impl Congruence {
    pub(crate) fn from_checked(checked: &CheckedEncoding) -> Result<Self, CongruenceError> {
        match Self::from_checked_impl(checked, None) {
            Ok(closure) => Ok(closure),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled closure cannot stop"),
        }
    }

    pub(crate) fn from_checked_controlled(
        checked: &CheckedEncoding,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<CongruenceError>> {
        Self::from_checked_impl(checked, Some(control))
    }

    fn from_checked_impl(
        checked: &CheckedEncoding,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<CongruenceError>> {
        poll(control).map_err(ProducerFailure::Stopped)?;
        let identity = NEXT_CLOSURE
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .map_err(|_| identity_exhausted(control))?;
        let snapshot = checked.encoding().snapshot().clone();
        let mut classes = HashMap::new();
        let mut applications = HashMap::new();
        let mut pending = Vec::new();
        for assertion in snapshot.assertions() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            pending.push(assertion.term);
        }
        for assumption in snapshot.assumptions() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            pending.push(assumption.term);
        }
        while let Some(term) = pending.pop() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            if classes.contains_key(&term) {
                continue;
            }
            let node = snapshot.term(term).expect("checked reachable term");
            classes.insert(
                term,
                Class {
                    parent: term,
                    rank: 0,
                    uses: Vec::new(),
                },
            );
            if let Operator::Apply(declaration) = node.operator {
                applications.insert(
                    term,
                    Application {
                        declaration,
                        arguments: node.arguments.clone(),
                    },
                );
            }
            pending.extend(node.arguments.iter().copied());
        }

        let mut application_terms = Vec::with_capacity(applications.len());
        for &term in applications.keys() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            application_terms.push(term);
        }
        application_terms.sort_unstable_by_key(|term| term.identity_key());
        for &term in &application_terms {
            poll(control).map_err(ProducerFailure::Stopped)?;
            for &argument in &applications[&term].arguments {
                poll(control).map_err(ProducerFailure::Stopped)?;
                classes
                    .get_mut(&argument)
                    .expect("checked child in query support")
                    .uses
                    .push(term);
            }
        }
        let mut closure = Self {
            stopped: None,
            identity,
            snapshot,
            classes,
            applications,
            signatures: HashMap::new(),
            indexed_signatures: HashMap::new(),
            pending: VecDeque::new(),
            queued: HashSet::new(),
            witnesses: Vec::new(),
            witness_edges: HashMap::new(),
            explicit_merges: Vec::new(),
        };
        for term in application_terms {
            poll(control).map_err(ProducerFailure::Stopped)?;
            closure.enqueue(term);
        }
        closure
            .close(&mut Vec::new(), control)
            .map_err(ProducerFailure::Stopped)?;
        poll(control).map_err(ProducerFailure::Stopped)?;
        Ok(closure)
    }

    pub(crate) fn snapshot(&self) -> &QuerySnapshot {
        &self.snapshot
    }

    pub(crate) fn witnesses(&self) -> &[Witness] {
        assert!(self.stopped.is_none(), "stopped closure must be discarded");
        &self.witnesses
    }

    pub(crate) fn witness(&self, id: WitnessId) -> Option<&Witness> {
        assert!(self.stopped.is_none(), "stopped closure must be discarded");
        (id.closure == self.identity)
            .then(|| self.witnesses.get(id.index))
            .flatten()
    }

    pub(crate) fn explicit_merges(&self) -> &[WitnessId] {
        assert!(self.stopped.is_none(), "stopped closure must be discarded");
        &self.explicit_merges
    }

    pub(crate) fn equivalent(&self, left: Term, right: Term) -> Result<bool, CongruenceError> {
        assert!(self.stopped.is_none(), "stopped closure must be discarded");
        self.validate_pair(left, right)?;
        Ok(self.root(left) == self.root(right))
    }

    pub(crate) fn representative(&self, term: Term) -> Result<Term, CongruenceError> {
        assert!(self.stopped.is_none(), "stopped closure must be discarded");
        if !self.classes.contains_key(&term) {
            return Err(CongruenceError::AbsentTerm(term));
        }
        Ok(self.root(term))
    }

    pub(crate) fn stable_partition(&self) -> Result<HashMap<Term, ClassId>, CongruenceError> {
        match self.stable_partition_impl(None) {
            Ok(partition) => Ok(partition),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled partition cannot stop"),
        }
    }

    pub(crate) fn stable_partition_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<HashMap<Term, ClassId>, ProducerFailure<CongruenceError>> {
        self.stable_partition_impl(Some(control))
    }

    fn stable_partition_impl(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<HashMap<Term, ClassId>, ProducerFailure<CongruenceError>> {
        self.check_live()?;
        let bool_sort = self.snapshot.bool_sort();
        let mut groups: HashMap<(Sort, Term), Vec<Term>> = HashMap::new();
        for &term in self.classes.keys() {
            poll(control).map_err(ProducerFailure::Stopped)?;
            let sort = self.snapshot.term(term).expect("indexed term").sort;
            if sort != bool_sort {
                groups
                    .entry((sort, self.root(term)))
                    .or_default()
                    .push(term);
            }
        }
        let mut by_sort: HashMap<Sort, Vec<Vec<Term>>> = HashMap::new();
        for ((sort, _), mut members) in groups {
            poll(control).map_err(ProducerFailure::Stopped)?;
            members.sort_unstable_by_key(|term| term.identity_key());
            by_sort.entry(sort).or_default().push(members);
        }
        let mut partition = HashMap::new();
        for (sort, mut classes) in by_sort {
            poll(control).map_err(ProducerFailure::Stopped)?;
            classes.sort_unstable_by_key(|members| members[0].identity_key());
            for (ordinal, members) in classes.into_iter().enumerate() {
                poll(control).map_err(ProducerFailure::Stopped)?;
                let ordinal = u32::try_from(ordinal).map_err(|_| identity_exhausted(control))?;
                for term in members {
                    poll(control).map_err(ProducerFailure::Stopped)?;
                    partition.insert(term, ClassId { sort, ordinal });
                }
            }
        }
        poll(control).map_err(ProducerFailure::Stopped)?;
        Ok(partition)
    }

    pub(crate) fn witness_path(
        &self,
        left: Term,
        right: Term,
    ) -> Result<Option<Vec<WitnessId>>, CongruenceError> {
        match self.witness_path_impl(left, right, None) {
            Ok(path) => Ok(path),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled path cannot stop"),
        }
    }

    pub(crate) fn witness_path_controlled(
        &self,
        left: Term,
        right: Term,
        control: &CheckControl,
    ) -> Result<Option<Vec<WitnessId>>, ProducerFailure<CongruenceError>> {
        self.witness_path_impl(left, right, Some(control))
    }

    fn witness_path_impl(
        &self,
        left: Term,
        right: Term,
        control: Option<&CheckControl>,
    ) -> Result<Option<Vec<WitnessId>>, ProducerFailure<CongruenceError>> {
        self.check_live()?;
        self.validate_pair(left, right)?;
        poll(control).map_err(ProducerFailure::Stopped)?;
        Ok(if self.root(left) == self.root(right) {
            Some(
                self.path(left, right, control)
                    .map_err(ProducerFailure::Stopped)?
                    .expect("merged classes have witness paths"),
            )
        } else {
            None
        })
    }

    pub(crate) fn merge(
        &mut self,
        left: Term,
        right: Term,
    ) -> Result<MergeReport, CongruenceError> {
        match self.merge_with_kind(left, right, WitnessKind::Explicit, None) {
            Ok(report) => Ok(report),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled merge cannot stop"),
        }
    }

    pub(crate) fn merge_controlled(
        &mut self,
        left: Term,
        right: Term,
        control: &CheckControl,
    ) -> Result<MergeReport, ProducerFailure<CongruenceError>> {
        self.merge_with_kind(left, right, WitnessKind::Explicit, Some(control))
    }

    pub(crate) fn merge_boolean(
        &mut self,
        left: Term,
        right: Term,
        value: bool,
    ) -> Result<MergeReport, CongruenceError> {
        self.validate_boolean_pair(left, right)?;
        match self.merge_with_kind(left, right, WitnessKind::BooleanValue { value }, None) {
            Ok(report) => Ok(report),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("uncontrolled merge cannot stop"),
        }
    }

    pub(crate) fn merge_boolean_controlled(
        &mut self,
        left: Term,
        right: Term,
        value: bool,
        control: &CheckControl,
    ) -> Result<MergeReport, ProducerFailure<CongruenceError>> {
        self.check_live()?;
        self.validate_boolean_pair(left, right)?;
        self.merge_with_kind(
            left,
            right,
            WitnessKind::BooleanValue { value },
            Some(control),
        )
    }

    fn merge_with_kind(
        &mut self,
        left: Term,
        right: Term,
        kind: WitnessKind,
        control: Option<&CheckControl>,
    ) -> Result<MergeReport, ProducerFailure<CongruenceError>> {
        self.check_live()?;
        self.validate_pair(left, right)?;
        if let Err(reason) = poll(control) {
            self.stopped = Some(reason);
            return Err(ProducerFailure::Stopped(reason));
        }
        let result = self.merge_validated(left, right, kind, control);
        if let Err(ProducerFailure::Stopped(reason)) = result {
            self.stopped = Some(reason);
        }
        result
    }

    fn merge_validated(
        &mut self,
        left: Term,
        right: Term,
        kind: WitnessKind,
        control: Option<&CheckControl>,
    ) -> Result<MergeReport, ProducerFailure<CongruenceError>> {
        let explicit = self.record_witness(left, right, kind.clone());
        if kind == WitnessKind::Explicit {
            self.explicit_merges.push(explicit);
        }
        let mut report = MergeReport {
            explicit: Some(explicit),
            ..MergeReport::default()
        };
        self.union(left, right, control)
            .map_err(ProducerFailure::Stopped)?;
        self.close(&mut report.implied_applications, control)
            .map_err(ProducerFailure::Stopped)?;
        Ok(report)
    }

    fn validate_boolean_pair(&self, left: Term, right: Term) -> Result<(), CongruenceError> {
        self.validate_pair(left, right)?;
        let sort = self.snapshot.term(left).expect("indexed term").sort;
        if self
            .snapshot
            .sort(sort)
            .expect("captured sort")
            .name
            .is_some()
        {
            return Err(CongruenceError::NonBooleanTerm(left));
        }
        Ok(())
    }

    fn check_live(&self) -> Result<(), ProducerFailure<CongruenceError>> {
        match self.stopped {
            Some(reason) => Err(ProducerFailure::Stopped(reason)),
            None => Ok(()),
        }
    }

    fn validate_pair(&self, left: Term, right: Term) -> Result<(), CongruenceError> {
        if !self.classes.contains_key(&left) {
            return Err(CongruenceError::AbsentTerm(left));
        }
        if !self.classes.contains_key(&right) {
            return Err(CongruenceError::AbsentTerm(right));
        }
        let left_sort = self.snapshot.term(left).expect("indexed term").sort;
        let right_sort = self.snapshot.term(right).expect("indexed term").sort;
        if left_sort != right_sort {
            return Err(CongruenceError::SortMismatch {
                left: left_sort,
                right: right_sort,
            });
        }
        Ok(())
    }

    fn root(&self, mut term: Term) -> Term {
        while self.classes[&term].parent != term {
            term = self.classes[&term].parent;
        }
        term
    }

    fn enqueue(&mut self, term: Term) {
        if self.queued.insert(term) {
            self.pending.push_back(term);
        }
    }

    fn union(
        &mut self,
        left: Term,
        right: Term,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        poll(control)?;
        let mut parent = self.root(left);
        let mut child = self.root(right);
        if parent == child {
            return Ok(());
        }
        if self.classes[&parent].rank < self.classes[&child].rank {
            std::mem::swap(&mut parent, &mut child);
        }
        if self.classes[&parent].rank == self.classes[&child].rank {
            self.classes.get_mut(&parent).expect("root").rank += 1;
        }
        let uses = std::mem::take(&mut self.classes.get_mut(&child).expect("root").uses);
        self.classes.get_mut(&child).expect("root").parent = parent;
        self.classes
            .get_mut(&parent)
            .expect("root")
            .uses
            .extend(uses.iter().copied());
        for application in uses {
            poll(control)?;
            self.enqueue(application);
        }
        Ok(())
    }

    fn signature(
        &self,
        term: Term,
        control: Option<&CheckControl>,
    ) -> Result<Signature, StopReason> {
        let application = &self.applications[&term];
        let mut arguments = Vec::with_capacity(application.arguments.len());
        for &argument in &application.arguments {
            poll(control)?;
            arguments.push(self.root(argument));
        }
        Ok(Signature {
            declaration: application.declaration,
            arguments,
        })
    }

    fn close(
        &mut self,
        inferred: &mut Vec<WitnessId>,
        control: Option<&CheckControl>,
    ) -> Result<(), StopReason> {
        while !self.pending.is_empty() {
            poll(control)?;
            let term = self.pending.pop_front().expect("nonempty queue");
            self.queued.remove(&term);
            let signature = self.signature(term, control)?;
            if let Some(previous) = self.indexed_signatures.insert(term, signature.clone()) {
                if self.signatures.get(&previous) == Some(&term) {
                    self.signatures.remove(&previous);
                }
            }
            let candidate = self.signatures.get(&signature).copied();
            let candidate = match candidate {
                Some(other) if self.signature(other, control)? == signature => Some(other),
                _ => None,
            };
            if candidate.is_none() {
                self.signatures.insert(signature, term);
                continue;
            }
            let other = candidate.expect("validated candidate");
            if self.root(term) == self.root(other) {
                continue;
            }
            let left = &self.applications[&term];
            let right = &self.applications[&other];
            let mut arguments = Vec::with_capacity(left.arguments.len());
            for (&left, &right) in left.arguments.iter().zip(&right.arguments) {
                poll(control)?;
                arguments.push(ArgumentWitness {
                    left,
                    right,
                    prior_path: self
                        .path(left, right, control)?
                        .expect("same signature classes"),
                });
            }
            let witness = self.record_witness(
                term,
                other,
                WitnessKind::Congruence {
                    declaration: left.declaration,
                    arguments,
                },
            );
            inferred.push(witness);
            self.union(term, other, control)?;
        }
        Ok(())
    }

    fn record_witness(&mut self, left: Term, right: Term, kind: WitnessKind) -> WitnessId {
        let id = WitnessId {
            closure: self.identity,
            index: self.witnesses.len(),
        };
        self.witnesses.push(Witness {
            id,
            left,
            right,
            kind,
        });
        self.witness_edges
            .entry(left)
            .or_default()
            .push((right, id));
        if left != right {
            self.witness_edges
                .entry(right)
                .or_default()
                .push((left, id));
        }
        id
    }

    fn path(
        &self,
        left: Term,
        right: Term,
        control: Option<&CheckControl>,
    ) -> Result<Option<Vec<WitnessId>>, StopReason> {
        if left == right {
            return Ok(Some(Vec::new()));
        }
        let mut seen = HashSet::from([left]);
        let mut queue = VecDeque::from([left]);
        let mut parents = HashMap::new();
        while let Some(term) = queue.pop_front() {
            poll(control)?;
            for &(next, witness) in self.witness_edges.get(&term).into_iter().flatten() {
                poll(control)?;
                if !seen.insert(next) {
                    continue;
                }
                parents.insert(next, (term, witness));
                if next == right {
                    let mut path = Vec::new();
                    let mut cursor = right;
                    while cursor != left {
                        poll(control)?;
                        let (parent, id) = parents[&cursor];
                        path.push(id);
                        cursor = parent;
                    }
                    path.reverse();
                    return Ok(Some(path));
                }
                queue.push_back(next);
            }
        }
        Ok(None)
    }
}

fn poll(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

fn identity_exhausted(control: Option<&CheckControl>) -> ProducerFailure<CongruenceError> {
    match control {
        Some(control) => ProducerFailure::Stopped(
            control
                .exhaust(ResourceKind::IdentityCapacity)
                .expect_err("exhausted identity capacity must stop"),
        ),
        None => ProducerFailure::Invalid(CongruenceError::IdentityExhausted),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoding::{Encoding, TheoryAtom};
    use crate::encoding_check::check;
    use crate::query::CheckLimits;
    use crate::session::Session;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    fn checked(session: &mut Session) -> CheckedEncoding {
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        check(
            Encoding::from_snapshot(snapshot.clone()).unwrap(),
            &snapshot,
        )
        .unwrap()
    }

    fn constant(session: &mut Session, name: &str, sort: Sort) -> Term {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn assert_pair(session: &mut Session, left: Term, right: Term) {
        let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
        session.assert(equality, None).unwrap();
    }

    fn canonical(left: Term, right: Term) -> TheoryAtom {
        if left.identity_key() < right.identity_key() {
            TheoryAtom::Equality(left, right)
        } else {
            TheoryAtom::Equality(right, left)
        }
    }

    fn entailed_encoded_equalities(
        checked: &CheckedEncoding,
        closure: &Congruence,
    ) -> Vec<TheoryAtom> {
        let mut entailed: Vec<_> = checked
            .encoding()
            .theory_atoms()
            .iter()
            .copied()
            .filter(|atom| match atom {
                TheoryAtom::Equality(left, right) => closure.equivalent(*left, *right) == Ok(true),
                TheoryAtom::BooleanApplication(_) => false,
            })
            .collect();
        entailed.sort_unstable_by_key(|atom| match atom {
            TheoryAtom::Equality(left, right) => (left.identity_key(), right.identity_key()),
            TheoryAtom::BooleanApplication(_) => unreachable!(),
        });
        entailed
    }

    fn stopping_control(limit: usize, polls: Rc<Cell<usize>>) -> CheckControl {
        CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(limit as u64)),
                ..CheckLimits::default()
            },
            move || {
                let count = polls.get() + 1;
                polls.set(count);
                Duration::from_nanos(count as u64)
            },
        )
    }

    #[test]
    fn stop_during_merge_queue_discards_partial_closure_and_fresh_replay_completes() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", sort);
        let b = constant(&mut session, "b", sort);
        let mut pairs = Vec::new();
        for index in 0..12 {
            let function = session.declare(format!("f{index}"), &[sort], sort).unwrap();
            let fa = session.apply(function, &[a]).unwrap();
            let fb = session.apply(function, &[b]).unwrap();
            assert_pair(&mut session, fa, fb);
            pairs.push((fa, fb));
        }
        let checked = checked(&mut session);
        let mut observed_queue_stop = false;
        for limit in 1..200 {
            let mut closure = Congruence::from_checked(&checked).unwrap();
            let indexed_before = closure.indexed_signatures.clone();
            let polls = Rc::new(Cell::new(0));
            let control = stopping_control(limit, Rc::clone(&polls));
            let result = closure.merge_controlled(a, b, &control);
            if result == Err(ProducerFailure::Stopped(StopReason::TimedOut))
                && closure.indexed_signatures != indexed_before
                && !closure.pending.is_empty()
            {
                assert!(closure.stopped.is_some());
                assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || closure.equivalent(a, b)
                ))
                .is_err());
                assert_eq!(
                    closure.merge_controlled(a, b, &CheckControl::new(&CheckLimits::default())),
                    Err(ProducerFailure::Stopped(StopReason::TimedOut))
                );
                assert!(polls.get() > 1);
                observed_queue_stop = true;
                break;
            }
        }
        assert!(
            observed_queue_stop,
            "no stop observed after queued closure work"
        );

        let mut fresh = Congruence::from_checked(&checked).unwrap();
        fresh.merge(a, b).unwrap();
        let partition = fresh.stable_partition().unwrap();
        for (fa, fb) in pairs {
            assert_eq!(fresh.equivalent(fa, fb), Ok(true));
            assert_eq!(partition.get(&fa), partition.get(&fb));
        }
        assert!(partition.contains_key(&a));
        assert!(partition.contains_key(&b));
    }

    #[test]
    fn controlled_path_partition_and_invalid_input_are_distinct() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let terms: Vec<Term> = (0..20)
            .map(|index| constant(&mut session, &format!("a{index}"), sort))
            .collect();
        for &term in &terms {
            assert_pair(&mut session, term, term);
        }
        let absent = constant(&mut session, "absent", sort);
        let checked = checked(&mut session);
        let mut closure = Congruence::from_checked(&checked).unwrap();
        for pair in terms.windows(2) {
            closure.merge(pair[0], pair[1]).unwrap();
        }
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(8, Rc::clone(&polls));
        assert_eq!(
            closure.witness_path_controlled(terms[0], terms[19], &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert!(polls.get() >= 8);
        assert_eq!(
            closure
                .witness_path(terms[0], terms[19])
                .unwrap()
                .unwrap()
                .len(),
            19
        );

        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(8, Rc::clone(&polls));
        assert_eq!(
            closure.stable_partition_controlled(&control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        );
        assert_eq!(closure.stable_partition().unwrap().len(), terms.len());

        let expired = stopping_control(1, Rc::new(Cell::new(0)));
        assert_eq!(
            closure.witness_path_controlled(terms[0], absent, &expired),
            Err(ProducerFailure::Invalid(CongruenceError::AbsentTerm(
                absent
            )))
        );
    }

    #[test]
    fn controlled_construction_stops_after_traversing_checked_terms() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let terms: Vec<Term> = (0..20)
            .map(|index| constant(&mut session, &format!("x{index}"), sort))
            .collect();
        for &term in &terms {
            assert_pair(&mut session, term, term);
        }
        let checked = checked(&mut session);
        let polls = Rc::new(Cell::new(0));
        let control = stopping_control(12, Rc::clone(&polls));
        assert!(matches!(
            Congruence::from_checked_controlled(&checked, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(polls.get(), 12);
        let complete = Congruence::from_checked(&checked).unwrap();
        let partition = complete.stable_partition().unwrap();
        assert!(terms.iter().all(|term| partition.contains_key(term)));
    }

    fn verify_witness_ancestry(closure: &Congruence) {
        for witness in closure.witnesses() {
            let WitnessKind::Congruence { arguments, .. } = &witness.kind else {
                continue;
            };
            for argument in arguments {
                assert_eq!(closure.equivalent(argument.left, argument.right), Ok(true));
                let mut connected = HashSet::from([argument.left]);
                for &premise in &argument.prior_path {
                    assert_eq!(premise.closure, witness.id.closure);
                    assert!(premise.index < witness.id.index);
                }
                loop {
                    let mut changed = false;
                    for &premise in &argument.prior_path {
                        let edge = closure.witness(premise).unwrap();
                        if connected.contains(&edge.left) {
                            changed |= connected.insert(edge.right);
                        }
                        if connected.contains(&edge.right) {
                            changed |= connected.insert(edge.left);
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                assert!(connected.contains(&argument.right));
            }
        }
    }

    #[test]
    fn nested_and_boolean_applications_close_without_assigning_truth() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let g = session.declare("g", &[u], u).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[session.bool_sort()], u).unwrap();
        let ga = session.apply(g, &[a]).unwrap();
        let gb = session.apply(g, &[b]).unwrap();
        let fga = session.apply(f, &[ga]).unwrap();
        let fgb = session.apply(f, &[gb]).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let qpa = session.apply(q, &[pa]).unwrap();
        let qpb = session.apply(q, &[pb]).unwrap();
        assert_pair(&mut session, fga, fgb);
        assert_pair(&mut session, qpa, qpb);
        let checked = checked(&mut session);
        let mut closure = Congruence::from_checked(&checked).unwrap();
        assert_eq!(closure.equivalent(fga, fgb), Ok(false));
        assert_eq!(closure.equivalent(pa, pb), Ok(false));
        assert!(entailed_encoded_equalities(&checked, &closure).is_empty());

        let report = closure.merge(a, b).unwrap();
        assert!(report.explicit.is_some());
        for (left, right) in [(ga, gb), (fga, fgb), (pa, pb), (qpa, qpb)] {
            assert_eq!(closure.equivalent(left, right), Ok(true));
            assert!(report.implied_applications.iter().any(|&id| {
                let witness = closure.witness(id).unwrap();
                (witness.left, witness.right) == (left, right)
                    || (witness.left, witness.right) == (right, left)
            }));
        }
        assert_eq!(
            entailed_encoded_equalities(&checked, &closure),
            vec![canonical(fga, fgb), canonical(qpa, qpb)]
        );
        verify_witness_ancestry(&closure);
    }

    #[test]
    fn argument_order_and_distinct_signatures_do_not_collapse() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let h = session.declare("h", &[u, u], u).unwrap();
        let j = session.declare("j", &[u, u], u).unwrap();
        let hab = session.apply(h, &[a, b]).unwrap();
        let hba = session.apply(h, &[b, a]).unwrap();
        let jab = session.apply(j, &[a, b]).unwrap();
        assert_pair(&mut session, hab, hba);
        assert_pair(&mut session, hab, jab);
        let checked = checked(&mut session);
        let mut closure = Congruence::from_checked(&checked).unwrap();
        assert_eq!(closure.equivalent(hab, hba), Ok(false));
        assert_eq!(closure.equivalent(hab, jab), Ok(false));
        assert!(entailed_encoded_equalities(&checked, &closure).is_empty());
        closure.merge(a, b).unwrap();
        assert_eq!(closure.equivalent(hab, hba), Ok(true));
        assert_eq!(closure.equivalent(hab, jab), Ok(false));
        assert_eq!(
            entailed_encoded_equalities(&checked, &closure),
            vec![canonical(hab, hba)]
        );
    }

    #[test]
    fn invalid_inputs_are_atomic_and_captured_terms_survive_reset() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let boolean = session.bool_const(true).unwrap();
        assert_pair(&mut session, fa, fb);
        session.assert(boolean, None).unwrap();
        let checked = checked(&mut session);
        let mut closure = Congruence::from_checked(&checked).unwrap();
        let foreign = Session::new().bool_const(false).unwrap();
        let absent = session.bool_const(false).unwrap();
        let mut retired_incarnation = None;
        let _: Result<(), ()> = session.with_term_batch(|batch| {
            retired_incarnation = Some(batch.construct(Operator::Not, &[boolean]).unwrap());
            Err(())
        });
        let retired_incarnation = retired_incarnation.unwrap();
        let replacement = session.construct(Operator::Not, &[boolean]).unwrap();
        assert_ne!(retired_incarnation, replacement);
        let before = closure.witnesses().len();
        for invalid in [foreign, absent, retired_incarnation, replacement] {
            assert_eq!(
                closure.representative(invalid),
                Err(CongruenceError::AbsentTerm(invalid))
            );
            assert_eq!(
                closure.merge(a, invalid),
                Err(CongruenceError::AbsentTerm(invalid))
            );
        }
        assert_eq!(
            closure.merge(a, boolean),
            Err(CongruenceError::SortMismatch {
                left: u,
                right: session.bool_sort(),
            })
        );
        assert_eq!(closure.witnesses().len(), before);
        assert_eq!(closure.equivalent(fa, fb), Ok(false));
        assert!(entailed_encoded_equalities(&checked, &closure).is_empty());

        session.reset().unwrap();
        assert!(closure.snapshot().term(fa).is_some());
        closure.merge(a, b).unwrap();
        assert_eq!(closure.equivalent(fa, fb), Ok(true));
        assert_eq!(closure.representative(fa), closure.representative(fb));
        assert_eq!(
            entailed_encoded_equalities(&checked, &closure),
            vec![canonical(fa, fb)]
        );
    }

    #[test]
    fn same_name_redeclaration_isolated_across_checked_captures() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);

        session.push(1).unwrap();
        let old_f = session.declare("f", &[u], u).unwrap();
        let old_fa = session.apply(old_f, &[a]).unwrap();
        let old_fb = session.apply(old_f, &[b]).unwrap();
        assert_pair(&mut session, old_fa, old_fb);
        let old_checked = checked(&mut session);
        let mut old = Congruence::from_checked(&old_checked).unwrap();
        session.pop(1).unwrap();

        session.push(1).unwrap();
        let new_f = session.declare("f", &[u], u).unwrap();
        assert_ne!(old_f, new_f);
        let new_fa = session.apply(new_f, &[a]).unwrap();
        let new_fb = session.apply(new_f, &[b]).unwrap();
        assert_pair(&mut session, new_fa, new_fb);
        let new_checked = checked(&mut session);
        let mut new = Congruence::from_checked(&new_checked).unwrap();
        assert_eq!(
            new.merge(a, old_fa),
            Err(CongruenceError::AbsentTerm(old_fa))
        );
        assert_eq!(
            old.merge(a, new_fa),
            Err(CongruenceError::AbsentTerm(new_fa))
        );
        assert!(entailed_encoded_equalities(&old_checked, &old).is_empty());
        assert!(entailed_encoded_equalities(&new_checked, &new).is_empty());
        let old_report = old.merge(a, b).unwrap();
        let new_report = new.merge(a, b).unwrap();
        assert_ne!(old_report.explicit, new_report.explicit);
        assert_eq!(
            entailed_encoded_equalities(&old_checked, &old),
            vec![canonical(old_fa, old_fb)]
        );
        assert_eq!(
            entailed_encoded_equalities(&new_checked, &new),
            vec![canonical(new_fa, new_fb)]
        );
        assert_eq!(old.equivalent(old_fa, old_fb), Ok(true));
        assert_eq!(new.equivalent(new_fa, new_fb), Ok(true));
    }

    fn oracle_classes(
        snapshot: &QuerySnapshot,
        universe: &[Term],
        explicit: &[(Term, Term)],
    ) -> HashMap<Term, usize> {
        let positions: HashMap<Term, usize> = universe
            .iter()
            .copied()
            .enumerate()
            .map(|(index, term)| (term, index))
            .collect();
        let mut labels: Vec<usize> = (0..universe.len()).collect();
        let join = |labels: &mut Vec<usize>, left: Term, right: Term| -> bool {
            let source = labels[positions[&right]];
            let destination = labels[positions[&left]];
            if source == destination {
                return false;
            }
            for label in labels {
                if *label == source {
                    *label = destination;
                }
            }
            true
        };
        for &(left, right) in explicit {
            join(&mut labels, left, right);
        }
        loop {
            let mut changed = false;
            for (left_index, &left) in universe.iter().enumerate() {
                let left_node = snapshot.term(left).unwrap();
                let Operator::Apply(left_decl) = left_node.operator else {
                    continue;
                };
                for &right in &universe[left_index + 1..] {
                    let right_node = snapshot.term(right).unwrap();
                    let Operator::Apply(right_decl) = right_node.operator else {
                        continue;
                    };
                    if left_decl == right_decl
                        && left_node
                            .arguments
                            .iter()
                            .zip(&right_node.arguments)
                            .all(|(a, b)| labels[positions[a]] == labels[positions[b]])
                    {
                        changed |= join(&mut labels, left, right);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        universe.iter().copied().zip(labels).collect()
    }

    fn next(seed: &mut u64) -> usize {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (*seed >> 32) as usize
    }

    #[test]
    fn generated_dags_match_independent_pairwise_fixed_point() {
        for initial_seed in [1, 19, 2026] {
            let mut seed = initial_seed;
            let mut session = Session::new();
            let u = session.declare_sort("U").unwrap();
            let f = session.declare("f", &[u], u).unwrap();
            let g = session.declare("g", &[u], u).unwrap();
            let h = session.declare("h", &[u, u], u).unwrap();
            let mut terms = vec![
                constant(&mut session, "a", u),
                constant(&mut session, "b", u),
                constant(&mut session, "c", u),
            ];
            for _ in 0..14 {
                let term = match next(&mut seed) % 3 {
                    0 => {
                        let argument = terms[next(&mut seed) % terms.len()];
                        session.apply(f, &[argument]).unwrap()
                    }
                    1 => {
                        let argument = terms[next(&mut seed) % terms.len()];
                        session.apply(g, &[argument]).unwrap()
                    }
                    _ => {
                        let left = terms[next(&mut seed) % terms.len()];
                        let right = terms[next(&mut seed) % terms.len()];
                        session.apply(h, &[left, right]).unwrap()
                    }
                };
                terms.push(term);
            }
            terms.sort_unstable_by_key(|term| term.identity_key());
            terms.dedup();
            for &term in &terms {
                assert_pair(&mut session, term, term);
            }
            let checked = checked(&mut session);
            let mut closure = Congruence::from_checked(&checked).unwrap();
            assert_eq!(
                entailed_encoded_equalities(&checked, &closure).len(),
                terms.len()
            );
            let mut merges = Vec::new();
            for _ in 0..10 {
                let left = terms[next(&mut seed) % terms.len()];
                let right = terms[next(&mut seed) % terms.len()];
                merges.push((left, right));
                closure.merge(left, right).unwrap();
                let oracle = oracle_classes(closure.snapshot(), &terms, &merges);
                for &a in &terms {
                    for &b in &terms {
                        assert_eq!(
                            closure.equivalent(a, b),
                            Ok(oracle[&a] == oracle[&b]),
                            "seed {initial_seed} after {merges:?}: {a:?} {b:?}"
                        );
                    }
                }
                let entailed = entailed_encoded_equalities(&checked, &closure);
                for &atom in checked.encoding().theory_atoms() {
                    if let TheoryAtom::Equality(a, b) = atom {
                        assert_eq!(entailed.contains(&atom), oracle[&a] == oracle[&b]);
                    }
                }
                verify_witness_ancestry(&closure);
            }
        }
    }
}
