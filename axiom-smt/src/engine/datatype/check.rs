use std::cell::RefCell;
use std::rc::Rc;

use crate::certify::{
    AcceptedClauseId, AcceptedStepId, CertificateError, QfUfNode, QfUfOrderedStep, QfUfTerm,
    SatLiteral, StepId, TermRef, TheoryPayload, TransientCertificateFailure,
    TransientCertificateSink, TransientEvidence, TransientPayload, TransientSite,
};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::{AtomId, AtomKind, IrId};
use crate::engine::lit::{Lit, Var};
use crate::engine::sat::certificate::{AttachmentSink, ProofPolicy};
use crate::engine::theory::{ExplanationKey, PluginId, TheoryWitnessEvidence, TheoryWitnessRecord};
use crate::term::{Declaration, Operator};

use super::signature::DeclaredSort;
use super::{Input, InputConstructor};

const DATATYPE_PLUGIN: PluginId = PluginId::new(2);

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Schema {
    Project {
        projection: usize,
    },
    Tester {
        tester: usize,
        constructor: usize,
    },
    Constructor {
        base: usize,
        choice: usize,
    },
    Cases {
        base: usize,
    },
    Unique {
        first: usize,
        second: usize,
    },
    Disjoint {
        first: usize,
        second: usize,
    },
    Injective {
        first: usize,
        second: usize,
        field: usize,
    },
    Cycle {
        edges: Vec<(usize, usize, usize)>,
    },
    Cardinality {
        sort: usize,
        members: Vec<IrId>,
    },
}

impl Schema {
    fn index(&self) -> usize {
        match self {
            Self::Project { .. } => 0,
            Self::Tester { .. } => 1,
            Self::Constructor { .. } => 2,
            Self::Cases { .. } => 3,
            Self::Unique { .. } => 4,
            Self::Disjoint { .. } => 5,
            Self::Injective { .. } => 6,
            Self::Cycle { .. } => 7,
            Self::Cardinality { .. } => 8,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Witness {
    pub(crate) schema: Schema,
    pub(crate) clause: Vec<Lit>,
    pub(crate) equalities: Vec<(IrId, IrId)>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Receipt {
    pub(crate) checked: usize,
    pub(crate) datatype: [usize; 9],
    pub(crate) euf_steps: usize,
    pub(crate) rup: usize,
    pub(crate) terminal: bool,
    pub(crate) records_consumed: usize,
    pub(crate) seed_reintroductions: usize,
    pub(crate) assumption_reintroductions: usize,
    pub(crate) proof_reintroductions: usize,
    /// The slot reduction whose reduced query the terminal refuted, when it came through one.
    pub(crate) slots: Option<super::slots::SlotBound>,
}

#[derive(Clone)]
enum ArchivedProof {
    Datatype(Witness),
    Euf {
        clause: Vec<Lit>,
        literals: Vec<QfUfNode>,
        steps: Vec<QfUfOrderedStep>,
    },
    Rup {
        premises: Vec<Vec<Lit>>,
    },
}

struct AcceptedLog {
    active: FxHashMap<AcceptedClauseId, Vec<Lit>>,
    by_clause: FxHashMap<Vec<Lit>, AcceptedClauseId>,
    next: u32,
}

pub(crate) struct CheckedSink {
    input: Rc<Input>,
    revoked: bool,
    log: RefCell<AcceptedLog>,
    archive: RefCell<FxHashMap<Vec<Lit>, ArchivedProof>>,
    seeds: FxHashSet<Vec<Lit>>,
    projection_units: FxHashMap<Lit, Vec<usize>>,
    assumptions: FxHashSet<Vec<Lit>>,
    scope_ids: RefCell<FxHashSet<AcceptedClauseId>>,
    receipt: Rc<RefCell<Receipt>>,
    records: Rc<RefCell<Vec<TheoryWitnessRecord>>>,
    record_cursor: usize,
    reason_keys: FxHashMap<(PluginId, ExplanationKey, Vec<Lit>), Witness>,
}

fn canonical(clause: &[Lit]) -> Vec<Lit> {
    let mut clause = clause.to_vec();
    clause.sort_unstable();
    clause.dedup();
    clause
}

fn failure() -> TransientCertificateFailure {
    TransientCertificateFailure::rejected(CertificateError::InvalidTheoryLemma)
}

impl CheckedSink {
    pub(crate) fn new(
        input: Rc<Input>,
        seeds: Vec<Vec<Lit>>,
        records: Rc<RefCell<Vec<TheoryWitnessRecord>>>,
    ) -> Result<Self, String> {
        let mut projection_units: FxHashMap<Lit, Vec<usize>> = FxHashMap::default();
        for (index, projection) in input.projections.iter().enumerate() {
            projection_units
                .entry(input.atom(projection.equality).lit)
                .or_default()
                .push(index);
        }
        let sink = Self {
            input,
            revoked: false,
            projection_units,
            assumptions: FxHashSet::default(),
            scope_ids: RefCell::new(FxHashSet::default()),
            archive: RefCell::new(FxHashMap::default()),
            log: RefCell::new(AcceptedLog {
                active: FxHashMap::default(),
                by_clause: FxHashMap::default(),
                next: 0,
            }),
            seeds: seeds.iter().map(|seed| canonical(seed)).collect(),
            receipt: Rc::new(RefCell::new(Receipt::default())),
            records,
            record_cursor: 0,
            reason_keys: FxHashMap::default(),
        };
        for (index, projection) in sink.input.projections.iter().enumerate() {
            let clause = vec![sink.input.atom(projection.equality).lit];
            if !sink.seeds.contains(&clause) {
                return Err("Missing matching projection seed".into());
            }
            check_witness(
                &sink.input,
                &Witness {
                    schema: Schema::Project { projection: index },
                    clause,
                    equalities: Vec::new(),
                },
            )?;
            let mut receipt = sink.receipt.borrow_mut();
            receipt.checked += 1;
            receipt.datatype[0] += 1;
        }
        for clause in seeds {
            sink.accept(clause).map_err(|e| format!("{e:?}"))?;
        }
        Ok(sink)
    }

    pub(crate) fn receipt(&self) -> Rc<RefCell<Receipt>> {
        self.receipt.clone()
    }

    fn accept(&self, clause: Vec<Lit>) -> Result<AcceptedClauseId, TransientCertificateFailure> {
        let clause = canonical(&clause);
        if let Some(&id) = self.log.borrow().by_clause.get(&clause) {
            return Ok(id);
        }
        self.issue(clause)
    }

    fn issue(&self, clause: Vec<Lit>) -> Result<AcceptedClauseId, TransientCertificateFailure> {
        let clause = canonical(&clause);
        let mut log = self.log.borrow_mut();
        let next = log.next.checked_add(1).ok_or_else(failure)?;
        let id = AcceptedClauseId::new(AcceptedStepId::new(0, StepId::new(log.next)), 0);
        log.next = next;
        log.by_clause.insert(clause.clone(), id);
        log.active.insert(id, clause);
        Ok(id)
    }

    fn global(&self, clause: &[Lit]) -> Option<AcceptedClauseId> {
        let id = self.log.borrow().by_clause.get(clause).copied()?;
        (!self.scope_ids.borrow().contains(&id)).then_some(id)
    }

    fn archive(&self, clause: &[Lit], proof: ArchivedProof) {
        let clause = canonical(clause);
        if !self.seeds.contains(&clause) {
            self.archive.borrow_mut().entry(clause).or_insert(proof);
        }
    }

    fn replay(&self, clause: &[Lit]) -> Option<AcceptedClauseId> {
        let target = canonical(clause);
        let mut pending = vec![(target.clone(), false)];
        let mut visiting = FxHashSet::default();
        while let Some((clause, expanded)) = pending.pop() {
            if self.global(&clause).is_some() {
                continue;
            }
            if self.seeds.contains(&clause) {
                let mut projections = 0;
                if let [literal] = clause.as_slice() {
                    if let Some(indices) = self.projection_units.get(literal) {
                        for &index in indices {
                            check_witness(
                                &self.input,
                                &Witness {
                                    schema: Schema::Project { projection: index },
                                    clause: clause.clone(),
                                    equalities: Vec::new(),
                                },
                            )
                            .ok()?;
                            projections += 1;
                        }
                    }
                }
                self.issue(clause).ok()?;
                let mut receipt = self.receipt.borrow_mut();
                receipt.checked += 1;
                receipt.seed_reintroductions += 1;
                receipt.datatype[0] += projections;
                continue;
            }
            let proof = self.archive.borrow().get(&clause)?.clone();
            if !expanded {
                if !visiting.insert(clause.clone()) {
                    return None;
                }
                pending.push((clause, true));
                if let ArchivedProof::Rup { premises } = proof {
                    pending.extend(premises.into_iter().rev().map(|premise| (premise, false)));
                }
                continue;
            }
            visiting.remove(&clause);
            match proof {
                ArchivedProof::Datatype(mut witness) => {
                    witness.clause = clause.clone();
                    check_witness(&self.input, &witness).ok()?;
                    self.receipt.borrow_mut().datatype[witness.schema.index()] += 1;
                }
                ArchivedProof::Euf {
                    clause: original,
                    literals,
                    steps,
                } => {
                    for &literal in &clause {
                        let position = original.iter().position(|&old| old == literal)?;
                        if !node_matches_atom(&self.input, literal, literals[position]) {
                            return None;
                        }
                    }
                    check_ordered_euf(&self.input, &clause, &steps).ok()?;
                    self.receipt.borrow_mut().euf_steps += steps.len();
                }
                ArchivedProof::Rup { premises } => {
                    let hints = premises
                        .iter()
                        .map(|premise| self.global(premise))
                        .collect::<Option<Vec<_>>>()?;
                    self.rup(&clause, &hints).ok()?;
                    self.receipt.borrow_mut().rup += 1;
                }
            }
            self.issue(clause).ok()?;
            let mut receipt = self.receipt.borrow_mut();
            receipt.checked += 1;
            receipt.proof_reintroductions += 1;
        }
        self.global(&target)
    }

    /// The seed clauses the archived proof of the empty clause rests on: its reverse unit
    /// propagation premises followed back to seeds; theory lemmas hold on their own and end a
    /// path. `None` without an archived empty clause or when a premise has no archived proof.
    pub(crate) fn refutation_seeds(&self) -> Option<FxHashSet<Vec<Lit>>> {
        let archive = self.archive.borrow();
        let mut seeds = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut pending = vec![Vec::new()];
        while let Some(clause) = pending.pop() {
            if !seen.insert(clause.clone()) {
                continue;
            }
            if self.seeds.contains(&clause) {
                seeds.insert(clause);
                continue;
            }
            if let ArchivedProof::Rup { premises } = archive.get(&clause)? {
                pending.extend(premises.iter().cloned());
            }
        }
        Some(seeds)
    }

    pub(crate) fn set_assumptions(&mut self, assumptions: &[Lit]) -> Result<(), String> {
        if self.revoked {
            return Err("Revoked datatype checker".into());
        }
        if assumptions
            .iter()
            .any(|&literal| bound_atom(&self.input, literal).is_none())
        {
            return Err("Unbound assumption literal".into());
        }
        {
            let mut log = self.log.borrow_mut();
            for id in self.scope_ids.borrow_mut().drain() {
                if let Some(clause) = log.active.remove(&id) {
                    if log.by_clause.get(&clause) == Some(&id) {
                        log.by_clause.remove(&clause);
                    }
                }
            }
        }
        self.assumptions = assumptions.iter().map(|&literal| vec![literal]).collect();
        self.receipt.borrow_mut().terminal = false;
        for clause in &self.assumptions {
            let existing = self.log.borrow().by_clause.contains_key(clause);
            let id = self.accept(clause.clone()).map_err(|e| format!("{e:?}"))?;
            if !existing && !self.seeds.contains(clause) {
                self.scope_ids.borrow_mut().insert(id);
            }
        }
        Ok(())
    }

    fn rup(
        &self,
        clause: &[Lit],
        hints: &[AcceptedClauseId],
    ) -> Result<(), TransientCertificateFailure> {
        let log = self.log.borrow();
        let mut values = FxHashMap::default();
        for &literal in clause {
            let value = literal.is_negated();
            if values
                .insert(literal.var(), value)
                .is_some_and(|old| old != value)
            {
                return Err(TransientCertificateFailure::rejected(
                    CertificateError::RupTautologicalClause,
                ));
            }
        }
        let mut seen = FxHashSet::default();
        for (position, &hint) in hints.iter().enumerate() {
            if !seen.insert(hint) {
                return Err(TransientCertificateFailure::rejected(
                    CertificateError::RupHintDuplicate,
                ));
            }
            let premise = log.active.get(&hint).ok_or_else(|| {
                TransientCertificateFailure::rejected(CertificateError::RupHintMissing)
            })?;
            let mut undecided = Vec::new();
            for &literal in premise {
                match values.get(&literal.var()) {
                    Some(&value) if value != literal.is_negated() => {
                        return Err(TransientCertificateFailure::rejected(
                            CertificateError::RupHintSatisfied {
                                position: u32::try_from(position).map_err(|_| failure())?,
                            },
                        ))
                    }
                    Some(_) => {}
                    None => undecided.push(literal),
                }
            }
            match undecided.as_slice() {
                [] if position + 1 == hints.len() => return Ok(()),
                [] => {
                    return Err(TransientCertificateFailure::rejected(
                        CertificateError::RupConflictBeforeEnd {
                            position: u32::try_from(position).map_err(|_| failure())?,
                        },
                    ))
                }
                [literal] => {
                    values.insert(literal.var(), !literal.is_negated());
                }
                _ => {
                    return Err(TransientCertificateFailure::rejected(
                        CertificateError::RupHintNotUnit {
                            position: u32::try_from(position).map_err(|_| failure())?,
                        },
                    ))
                }
            }
        }
        Err(TransientCertificateFailure::rejected(
            CertificateError::RupConflictExpected,
        ))
    }
}

impl ProofPolicy for CheckedSink {
    type ProofClauses = crate::engine::sat::certificate::ProofIds;

    fn check_theory_witness_record(
        &mut self,
        record: &TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), CertificateError> {
        let rejected = |_| CertificateError::InvalidTheoryLemma;
        if self.revoked {
            return Err(CertificateError::InvalidTheoryLemma);
        }
        self.consume_record(record, clause).map_err(rejected)?;
        self.receipt.borrow_mut().checked += 1;
        self.accept(clause.to_vec()).map_err(rejected)?;
        Ok(())
    }
}

impl CheckedSink {
    /// Checks the next witness record the theory bound for `clause`: the
    /// records are consumed once each, in the order the theory bound them.
    fn consume_record(
        &mut self,
        presented: &TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), TransientCertificateFailure> {
        let records = self.records.borrow();
        let record = records
            .get(self.record_cursor)
            .ok_or(TransientCertificateFailure::MISSING_PAYLOAD)?;
        let TheoryWitnessEvidence::Datatype { witness, binding } = &record.evidence else {
            return Err(TransientCertificateFailure::MISSING_PAYLOAD);
        };
        if record != presented
            || record.owner != DATATYPE_PLUGIN
            || record.clause != clause
            || record.explanation != Some(binding.reason)
            || !binding.matches(record.owner, binding.reason, clause)
            || !record.is_bound_to(record.owner, clause)
        {
            return Err(failure());
        }
        if witness.clause != clause {
            return Err(failure());
        }
        let key = (record.owner, binding.reason, clause.to_vec());
        if self
            .reason_keys
            .get(&key)
            .is_some_and(|previous| previous != witness.as_ref())
        {
            return Err(failure());
        }
        check_witness(&self.input, witness).map_err(|_| failure())?;
        let witness = witness.as_ref().clone();
        drop(records);
        self.archive(clause, ArchivedProof::Datatype(witness.clone()));
        self.reason_keys.insert(key, witness.clone());
        self.record_cursor += 1;
        let mut receipt = self.receipt.borrow_mut();
        receipt.datatype[witness.schema.index()] += 1;
        receipt.records_consumed += 1;
        Ok(())
    }
}

impl AttachmentSink for CheckedSink {
    fn revoke_retained_authority(&mut self) {
        self.revoked = true;
    }
    fn attachment_failure(&self) -> Option<Self::Failure> {
        self.revoked
            .then_some(TransientCertificateFailure::MISSING_PAYLOAD)
    }
    fn attachment_matches(
        &self,
        _snapshot: &crate::query::QuerySnapshot,
        _control: &crate::check_control::CheckControl,
    ) -> bool {
        false
    }
}

impl TransientCertificateSink for CheckedSink {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    const PLACED_PROPAGATION: bool = false;

    fn wants_rup(&self) -> bool {
        true
    }

    fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        if self.revoked {
            return None;
        }
        let clause = canonical(
            &clause
                .iter()
                .map(|literal| Var(literal.variable).lit(!literal.positive))
                .collect::<Vec<_>>(),
        );
        if let Some(&id) = self.log.borrow().by_clause.get(&clause) {
            return Some(id);
        }
        if self.seeds.contains(&clause) || self.archive.borrow().contains_key(&clause) {
            return self.replay(&clause);
        }
        if !self.assumptions.contains(&clause) {
            return None;
        }
        let id = self.issue(clause).ok()?;
        self.scope_ids.borrow_mut().insert(id);
        let mut receipt = self.receipt.borrow_mut();
        receipt.checked += 1;
        receipt.assumption_reintroductions += 1;
        Some(id)
    }

    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Self::Failure> {
        if self.revoked {
            return Err(TransientCertificateFailure::MISSING_PAYLOAD);
        }
        let clause: Vec<_> = evidence
            .clause
            .iter()
            .map(|literal| Var(literal.variable).lit(!literal.positive))
            .collect();
        let mut conditional_terminal = false;
        match evidence.payload {
            // A datatype lemma reaches this checker only through its bound
            // witness record; a theory clause without payload has no evidence.
            TransientPayload::Theory(None) => {
                return Err(TransientCertificateFailure::MISSING_PAYLOAD)
            }
            TransientPayload::Theory(Some(TheoryPayload::QfUfOrderedConflict {
                literals,
                steps,
            })) => {
                if literals.len() != clause.len() {
                    return Err(failure());
                }
                for (&literal, &node) in clause.iter().zip(literals.iter()) {
                    if !node_matches_atom(&self.input, literal, node) {
                        return Err(failure());
                    }
                }
                check_ordered_euf(&self.input, &clause, &steps).map_err(|_| failure())?;
                self.archive(
                    &clause,
                    ArchivedProof::Euf {
                        clause: clause.clone(),
                        literals: literals.to_vec(),
                        steps: steps.to_vec(),
                    },
                );
                self.receipt.borrow_mut().euf_steps += steps.len();
            }
            TransientPayload::Rup { hints } => {
                let scoped = self.scope_ids.borrow();
                conditional_terminal = hints.iter().any(|id| scoped.contains(id));
                if conditional_terminal
                    && !(clause.is_empty() && evidence.site == TransientSite::TerminalConflict)
                {
                    return Err(TransientCertificateFailure::rejected(
                        CertificateError::RupHintScopeMismatch,
                    ));
                }
                drop(scoped);
                self.rup(&clause, &hints)?;
                if !conditional_terminal {
                    let premises = hints
                        .iter()
                        .map(|id| self.log.borrow().active[id].clone())
                        .collect();
                    self.archive(&clause, ArchivedProof::Rup { premises });
                }
                let mut receipt = self.receipt.borrow_mut();
                receipt.rup += 1;
                receipt.terminal |= clause.is_empty();
            }
            TransientPayload::Delete { clauses } => {
                let mut log = self.log.borrow_mut();
                let mut seen = FxHashSet::default();
                for &id in &clauses {
                    if !seen.insert(id) || !log.active.contains_key(&id) {
                        return Err(failure());
                    }
                }
                for &id in &clauses {
                    if let Some(clause) = log.active.remove(&id) {
                        if log.by_clause.get(&clause) == Some(&id) {
                            log.by_clause.remove(&clause);
                        }
                    }
                }
                return Ok(());
            }
            TransientPayload::ExactChoice(_) => {
                return Err(TransientCertificateFailure::MISSING_PAYLOAD)
            }
            TransientPayload::TrustedLearnedClause => {
                return Err(TransientCertificateFailure::rejected(
                    CertificateError::InvalidTrustedLearnedClause,
                ))
            }
        }
        self.receipt.borrow_mut().checked += 1;
        let id = self.accept(clause)?;
        if conditional_terminal {
            self.scope_ids.borrow_mut().insert(id);
        }
        Ok(())
    }
}

fn bound_atom(input: &Input, literal: Lit) -> Option<&super::BoundAtom> {
    input
        .atoms
        .get(literal.var().index())
        .filter(|atom| atom.lit.var() == literal.var())
}

fn node_term(input: &Input, node: QfUfTerm) -> Option<NodeKey> {
    match node {
        QfUfTerm::Bool(value) => Some(NodeKey::Boolean(value)),
        QfUfTerm::Term(TermRef::Original(term)) => input
            .by_term
            .get(&term)
            .copied()
            .map(|id| source_key(input, id)),
        QfUfTerm::Term(TermRef::Fresh(_)) => None,
    }
}

fn node_matches_atom(input: &Input, literal: Lit, node: QfUfNode) -> bool {
    let Some(atom) = bound_atom(input, literal) else {
        return false;
    };
    let expected = match atom.kind {
        AtomKind::Boolean(term) => source_key(input, term),
        AtomKind::Equality(left, right) => NodeKey::Equality(left, right),
    };
    let actual = node_key(input, node);
    actual == Some(expected)
}

fn node_key(input: &Input, node: QfUfNode) -> Option<NodeKey> {
    match node {
        QfUfNode::Bool(value) => Some(NodeKey::Boolean(value)),
        QfUfNode::Term(term) => node_term(input, QfUfTerm::Term(term)),
        QfUfNode::Equality([left, right]) => {
            match (node_term(input, left), node_term(input, right)) {
                (Some(left), Some(right)) => {
                    let left = key_ir(input, left);
                    let right = key_ir(input, right);
                    left.zip(right)
                        .map(|(left, right)| NodeKey::Equality(left, right))
                }
                _ => None,
            }
        }
    }
}

fn key_ir(input: &Input, key: NodeKey) -> Option<IrId> {
    match key {
        NodeKey::Term(id) => Some(id),
        NodeKey::Boolean(true) => Some(input.true_id),
        NodeKey::Boolean(false) => Some(input.false_id),
        NodeKey::Equality(left, right) => input
            .terms
            .iter()
            .find(|term| term.operator == Operator::Equal && term.arguments == [left, right])
            .map(|term| term.id),
    }
}

/// The declaration of signature sort `sort`, once its translated constructor list is checked to
/// be the declared one, name for name: a list that drops a constructor would make a cases or
/// cardinality lemma invalid.
fn declaration(input: &Input, sort: usize) -> Result<&DeclaredSort, String> {
    let instance = input
        .signature
        .sorts
        .get(sort)
        .ok_or("Unknown datatype instance")?;
    let declared = input
        .declared
        .get(sort)
        .filter(|declared| declared.sort == instance.sort)
        .ok_or("Datatype instance without its declaration")?;
    if declared.constructors.len() != instance.constructors.len() {
        return Err("Constructors unlike the declaration".into());
    }
    for (declared, constructor) in declared.constructors.iter().zip(&instance.constructors) {
        let name = input
            .context
            .declaration_name(constructor.declaration)
            .map_err(|e| format!("{e:?}"))?;
        if name != declared.name {
            return Err("Constructors unlike the declaration".into());
        }
    }
    Ok(declared)
}

/// The literal of every equality atom of the input, by its unordered pair of terms.
fn equality_literals(input: &Input) -> FxHashMap<(IrId, IrId), Lit> {
    input
        .atoms
        .iter()
        .filter_map(|atom| match atom.kind {
            AtomKind::Equality(left, right) => Some(((left.min(right), left.max(right)), atom.lit)),
            _ => None,
        })
        .collect()
}

fn atom_equality(input: &Input, atom: AtomId, left: IrId, right: IrId) -> bool {
    matches!(input.atom(atom).kind, AtomKind::Equality(a,b) if (a,b)==(left,right) || (a,b)==(right,left))
}

fn constructor(input: &Input, index: usize) -> Result<&InputConstructor, String> {
    let term = input
        .constructors
        .get(index)
        .ok_or("Unknown constructor application")?;
    let instance = input
        .signature
        .sorts
        .get(term.sort_index)
        .ok_or("Unknown datatype instance")?;
    let metadata = instance
        .constructors
        .get(term.constructor_index)
        .ok_or("Unknown constructor head")?;
    let source = input.term(term.id);
    if source.operator != Operator::Apply(metadata.declaration)
        || source.sort != instance.sort
        || source.arguments != term.arguments
        || term.arguments.len() != metadata.fields.len()
        || metadata.selectors.len() != metadata.fields.len()
    {
        return Err("Invalid constructor application".into());
    }
    for (&argument, &sort) in term.arguments.iter().zip(&metadata.fields) {
        if input.term(argument).sort != sort {
            return Err("Invalid constructor field sort".into());
        }
    }
    let declaration = input
        .context
        .declaration(metadata.declaration)
        .map_err(|e| format!("{e:?}"))?;
    if declaration.arguments != metadata.fields || declaration.result != instance.sort {
        return Err("Invalid constructor declaration".into());
    }
    Ok(term)
}

fn tester(input: &Input, index: usize) -> Result<&super::InputTester, String> {
    let tester = input
        .testers
        .get(index)
        .ok_or("Unknown tester application")?;
    let instance = input
        .signature
        .sorts
        .get(tester.sort_index)
        .ok_or("Unknown tester instance")?;
    let metadata = instance
        .constructors
        .get(tester.constructor_index)
        .ok_or("Unknown tester owner")?;
    let AtomKind::Boolean(node) = input.atom(tester.id).kind else {
        return Err("Tester is not a Boolean atom".into());
    };
    let node = input.term(node);
    if node.operator != Operator::Apply(metadata.tester)
        || node.arguments != [tester.argument]
        || input.term(tester.argument).sort != instance.sort
    {
        return Err("Invalid tester application".into());
    }
    let declaration = input
        .context
        .declaration(metadata.tester)
        .map_err(|e| format!("{e:?}"))?;
    if declaration.arguments != [instance.sort] || declaration.result != input.context.bool_sort() {
        return Err("Invalid tester declaration".into());
    }
    Ok(tester)
}

pub(crate) fn check_witness(input: &Input, witness: &Witness) -> Result<(), String> {
    let mut expected_equalities = Vec::new();
    let mut needed = Vec::new();
    match &witness.schema {
        Schema::Project { projection } => {
            let projection = input
                .projections
                .get(*projection)
                .ok_or("Unknown projection")?;
            let application = constructor(input, projection.constructor)?;
            let metadata = &input.signature.sorts[application.sort_index].constructors
                [application.constructor_index];
            let selector = *metadata
                .selectors
                .get(projection.field_index)
                .ok_or("Unknown projection field")?;
            let argument = *application
                .arguments
                .get(projection.field_index)
                .ok_or("Unknown projection argument")?;
            let source = input.term(projection.selector);
            let declaration = input
                .context
                .declaration(selector)
                .map_err(|e| format!("{e:?}"))?;
            if source.operator != Operator::Apply(selector)
                || source.arguments != [application.id]
                || projection.argument != argument
                || declaration.arguments != [input.signature.sorts[application.sort_index].sort]
                || declaration.result != input.term(argument).sort
                || !atom_equality(input, projection.equality, projection.selector, argument)
                || witness.clause != [input.atom(projection.equality).lit]
            {
                return Err("Invalid matching projection".into());
            }
        }
        Schema::Tester {
            tester: index,
            constructor: ctor,
        } => {
            let tester = tester(input, *index)?;
            let application = constructor(input, *ctor)?;
            if tester.sort_index != application.sort_index {
                return Err("Cross-sort tester rule".into());
            }
            let literal = input.atom(tester.id).lit;
            let conclusion = if tester.constructor_index == application.constructor_index {
                literal
            } else {
                !literal
            };
            if !witness.clause.contains(&conclusion) {
                return Err("Wrong tester conclusion".into());
            }
            expected_equalities.push((tester.argument, application.id));
        }
        Schema::Constructor { base, choice } => {
            let base = input
                .bases
                .get(*base)
                .ok_or("Unknown reconstruction base")?;
            let choice = base
                .choices
                .get(*choice)
                .ok_or("Unknown reconstruction choice")?;
            let instance = input
                .signature
                .sorts
                .get(base.sort_index)
                .ok_or("Unknown reconstruction instance")?;
            let metadata = instance
                .constructors
                .get(choice.constructor_index)
                .ok_or("Unknown reconstruction constructor")?;
            let reconstruction = input.term(choice.reconstruction);
            if input.term(base.id).sort != instance.sort
                || reconstruction.operator != Operator::Apply(metadata.declaration)
                || reconstruction.arguments.len() != metadata.selectors.len()
                || !atom_equality(input, choice.equality, base.id, choice.reconstruction)
            {
                return Err("Invalid reconstruction equality".into());
            }
            let AtomKind::Boolean(tester_node) = input.atom(choice.tester).kind else {
                return Err("Invalid reconstruction tester".into());
            };
            let tester_node = input.term(tester_node);
            if tester_node.operator != Operator::Apply(metadata.tester)
                || tester_node.arguments != [base.id]
            {
                return Err("Invalid reconstruction guard".into());
            }
            for (&argument, &selector) in reconstruction.arguments.iter().zip(&metadata.selectors) {
                let argument = input.term(argument);
                if argument.operator != Operator::Apply(selector) || argument.arguments != [base.id]
                {
                    return Err("Invalid reconstruction selector".into());
                }
            }
            let expected = [
                input.atom(choice.equality).lit,
                !input.atom(choice.tester).lit,
            ];
            if canonical(&witness.clause) != canonical(&expected) {
                return Err("Wrong reconstruction clause".into());
            }
        }
        Schema::Cases { base } => {
            let base = input.bases.get(*base).ok_or("Unknown cases base")?;
            let instance = input
                .signature
                .sorts
                .get(base.sort_index)
                .ok_or("Unknown cases instance")?;
            let declared = declaration(input, base.sort_index)?;
            if base.choices.len() != declared.constructors.len() || base.choices.is_empty() {
                return Err("Incomplete datatype cases".into());
            }
            let mut seen = FxHashSet::default();
            let mut expected = Vec::new();
            for choice in &base.choices {
                if !seen.insert(choice.constructor_index) {
                    return Err("Repeated datatype case".into());
                }
                let metadata = instance
                    .constructors
                    .get(choice.constructor_index)
                    .ok_or("Unknown datatype case")?;
                let AtomKind::Boolean(node) = input.atom(choice.tester).kind else {
                    return Err("Invalid case atom".into());
                };
                if input.term(node).operator != Operator::Apply(metadata.tester)
                    || input.term(node).arguments != [base.id]
                {
                    return Err("Invalid datatype case tester".into());
                }
                expected.push(input.atom(choice.tester).lit);
            }
            if canonical(&witness.clause) != canonical(&expected) {
                return Err("Wrong datatype cases clause".into());
            }
        }
        Schema::Unique { first, second } => {
            let first = tester(input, *first)?;
            let second = tester(input, *second)?;
            if first.sort_index != second.sort_index
                || first.constructor_index == second.constructor_index
                || !witness.clause.contains(&!input.atom(first.id).lit)
                || !witness.clause.contains(&!input.atom(second.id).lit)
            {
                return Err("Invalid tester uniqueness".into());
            }
            expected_equalities.push((first.argument, second.argument));
        }
        Schema::Disjoint { first, second } => {
            let first = constructor(input, *first)?;
            let second = constructor(input, *second)?;
            if first.sort_index != second.sort_index
                || first.constructor_index == second.constructor_index
            {
                return Err("Invalid constructor disjointness".into());
            }
            expected_equalities.push((first.id, second.id));
        }
        Schema::Injective {
            first,
            second,
            field,
        } => {
            let first = constructor(input, *first)?;
            let second = constructor(input, *second)?;
            if first.sort_index != second.sort_index
                || first.constructor_index != second.constructor_index
            {
                return Err("Invalid injectivity heads".into());
            }
            let left = *first
                .arguments
                .get(*field)
                .ok_or("Invalid injectivity field")?;
            let right = *second
                .arguments
                .get(*field)
                .ok_or("Invalid injectivity field")?;
            if !input.atoms.iter().any(|atom| {
                atom_equality(input, atom.id, left, right) && witness.clause.contains(&atom.lit)
            }) {
                return Err("Missing injectivity conclusion".into());
            }
            expected_equalities.push((first.id, second.id));
        }
        Schema::Cycle { edges } => {
            if edges.is_empty() {
                return Err("Empty constructor cycle".into());
            }
            for (index, &(source, field, target)) in edges.iter().enumerate() {
                let source = constructor(input, source)?;
                let target_ctor = constructor(input, target)?;
                let argument = *source.arguments.get(field).ok_or("Invalid cycle field")?;
                let metadata = &input.signature.sorts[source.sort_index].constructors
                    [source.constructor_index];
                let field_sort = *metadata
                    .fields
                    .get(field)
                    .ok_or("Invalid cycle field sort")?;
                if input.signature.sort_index(field_sort).is_none()
                    || input.term(argument).sort != field_sort
                    || input.term(target_ctor.id).sort != field_sort
                    || target != edges[(index + 1) % edges.len()].0
                {
                    return Err("Invalid constructor cycle chain".into());
                }
                expected_equalities.push((argument, target_ctor.id));
            }
        }
        Schema::Cardinality { sort, members } => {
            let instance = input
                .signature
                .sorts
                .get(*sort)
                .ok_or("Unknown cardinality instance")?;
            if instance.constructors.is_empty()
                || !instance
                    .constructors
                    .iter()
                    .all(|constructor| constructor.fields.is_empty())
            {
                return Err("Cardinality over a sort with a constructor field".into());
            }
            let declared = declaration(input, *sort)?;
            if declared
                .constructors
                .iter()
                .any(|declared| declared.fields != 0)
            {
                return Err("Cardinality over a sort declared with a constructor field".into());
            }
            let distinct: FxHashSet<_> = members.iter().collect();
            if members.len() != declared.constructors.len() + 1 || distinct.len() != members.len() {
                return Err("Cardinality needs one member more than the constructors".into());
            }
            for member in members {
                let index = input
                    .by_id
                    .get(member)
                    .ok_or("Unknown cardinality member")?;
                if input.terms[*index].sort != instance.sort {
                    return Err("Cardinality member of another sort".into());
                }
            }
            let pairs = equality_literals(input);
            let mut expected = Vec::with_capacity(members.len() * (members.len() - 1) / 2);
            for (at, &left) in members.iter().enumerate() {
                for &right in &members[at + 1..] {
                    expected.push(
                        *pairs
                            .get(&(left.min(right), left.max(right)))
                            .ok_or("Cardinality pair without an input equality")?,
                    );
                }
            }
            if canonical(&witness.clause) != canonical(&expected) {
                return Err("Wrong cardinality clause".into());
            }
        }
    }
    if witness.equalities != expected_equalities {
        return Err("Wrong datatype equality witness list".into());
    }
    if expected_equalities.is_empty() {
        return Ok(());
    }
    needed.extend(
        expected_equalities
            .iter()
            .flat_map(|&(left, right)| [left, right]),
    );
    let closure = Closure::new(input, &witness.clause, &needed)?;
    if expected_equalities
        .iter()
        .any(|&(left, right)| !closure.equal(input, left, right))
    {
        return Err("Unproved datatype equality premise".into());
    }
    Ok(())
}

fn check_ordered_euf(
    input: &Input,
    clause: &[Lit],
    steps: &[QfUfOrderedStep],
) -> Result<(), String> {
    let mut keys = Vec::new();
    for step in steps {
        match *step {
            QfUfOrderedStep::Congruence { left, right, .. } => {
                keys.push(node_key(input, left).ok_or("Unknown EUF witness node")?);
                keys.push(node_key(input, right).ok_or("Unknown EUF witness node")?);
            }
            QfUfOrderedStep::EqualityTrue { node }
            | QfUfOrderedStep::EqualityFalse { node }
            | QfUfOrderedStep::EqualityArguments { node } => {
                keys.push(node_key(input, node).ok_or("Unknown EUF equality witness")?);
            }
        }
    }
    let mut closure = Closure::prepare(input, clause, &[], &keys)?;
    for step in steps {
        match *step {
            QfUfOrderedStep::Congruence {
                left,
                right,
                swapped,
            } => {
                let left =
                    closure.indices[&node_key(input, left).ok_or("Unknown EUF left node")?];
                let right =
                    closure.indices[&node_key(input, right).ok_or("Unknown EUF right node")?];
                let a = &closure.nodes[left];
                let b = &closure.nodes[right];
                if a.function.is_none()
                    || a.function != b.function
                    || a.arguments.len() != b.arguments.len()
                    || (swapped
                        && (a.function != Some(Function::Equality) || a.arguments.len() != 2))
                {
                    return Err("Invalid EUF congruence symbols".into());
                }
                for (index, &argument) in a.arguments.iter().enumerate() {
                    let other = b.arguments[if swapped { 1 - index } else { index }];
                    if closure.root(argument) != closure.root(other) {
                        return Err("Unproved EUF congruence argument".into());
                    }
                }
                closure.union(left, right);
            }
            QfUfOrderedStep::EqualityTrue { node } => {
                let node = closure.indices[&node_key(input, node).ok_or("Unknown EUF equality")?];
                let term = &closure.nodes[node];
                if !term.equality
                    || closure.root(term.arguments[0]) != closure.root(term.arguments[1])
                {
                    return Err("Invalid EUF equality-true step".into());
                }
                closure.union(node, closure.truth);
            }
            QfUfOrderedStep::EqualityFalse { node } => {
                let node = closure.indices[&node_key(input, node).ok_or("Unknown EUF equality")?];
                let term = &closure.nodes[node];
                if !term.equality {
                    return Err("Invalid EUF equality-false node".into());
                }
                let left = closure.root(term.arguments[0]);
                let right = closure.root(term.arguments[1]);
                let truth = closure.root(closure.truth);
                let falsity = closure.root(closure.falsity);
                if (left, right) != (truth, falsity) && (left, right) != (falsity, truth) {
                    return Err("Invalid EUF equality-false step".into());
                }
                closure.union(node, closure.falsity);
            }
            QfUfOrderedStep::EqualityArguments { node } => {
                let node = closure.indices[&node_key(input, node).ok_or("Unknown EUF equality")?];
                let term = &closure.nodes[node];
                if !term.equality || closure.root(node) != closure.root(closure.truth) {
                    return Err("Invalid EUF equality-arguments step".into());
                }
                let [left, right] = term.arguments.as_slice() else {
                    return Err("Invalid EUF equality arity".into());
                };
                closure.union(*left, *right);
            }
        }
    }
    if !closure.conflict() {
        return Err("EUF witness does not derive a conflict".into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum NodeKey {
    Term(IrId),
    Boolean(bool),
    Equality(IrId, IrId),
}

fn source_key(input: &Input, id: IrId) -> NodeKey {
    let term = input.term(id);
    match term.operator {
        Operator::BoolConst(value) => NodeKey::Boolean(value),
        Operator::Equal if term.arguments.len() == 2 => {
            NodeKey::Equality(term.arguments[0], term.arguments[1])
        }
        _ => NodeKey::Term(id),
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Function {
    Apply(Declaration),
    Equality,
}

struct Node {
    function: Option<Function>,
    arguments: Vec<usize>,
    equality: bool,
}

struct Closure {
    indices: FxHashMap<NodeKey, usize>,
    nodes: Vec<Node>,
    parents: Vec<usize>,
    disequalities: Vec<(usize, usize)>,
    truth: usize,
    falsity: usize,
}

impl Closure {
    fn root(&self, mut node: usize) -> usize {
        while self.parents[node] != node {
            node = self.parents[node];
        }
        node
    }

    fn union(&mut self, left: usize, right: usize) -> bool {
        let left = self.root(left);
        let right = self.root(right);
        if left == right {
            false
        } else {
            self.parents[left.max(right)] = left.min(right);
            true
        }
    }

    fn add(&mut self, input: &Input, key: NodeKey) -> usize {
        let mut pending = vec![(key, false)];
        while let Some((key, finish)) = pending.pop() {
            if self.indices.contains_key(&key) {
                continue;
            }
            let (function, arguments, equality) = match key {
                NodeKey::Boolean(_) => (None, Vec::new(), false),
                NodeKey::Equality(left, right) => (
                    Some(Function::Equality),
                    vec![source_key(input, left), source_key(input, right)],
                    true,
                ),
                NodeKey::Term(id) => {
                    let term = input.term(id);
                    match term.operator {
                        Operator::Apply(declaration) => (
                            Some(Function::Apply(declaration)),
                            term.arguments
                                .iter()
                                .map(|&id| source_key(input, id))
                                .collect(),
                            false,
                        ),
                        _ => (None, Vec::new(), false),
                    }
                }
            };
            if !finish
                && arguments
                    .iter()
                    .any(|argument| !self.indices.contains_key(argument))
            {
                pending.push((key, true));
                pending.extend(
                    arguments
                        .into_iter()
                        .rev()
                        .map(|argument| (argument, false)),
                );
                continue;
            }
            let arguments = arguments
                .iter()
                .map(|argument| self.indices[argument])
                .collect();
            let index = self.nodes.len();
            self.indices.insert(key, index);
            self.parents.push(index);
            self.nodes.push(Node {
                function,
                arguments,
                equality,
            });
        }
        self.indices[&key]
    }

    fn prepare(
        input: &Input,
        clause: &[Lit],
        needed: &[IrId],
        keys: &[NodeKey],
    ) -> Result<Self, String> {
        let mut closure = Self {
            indices: FxHashMap::default(),
            nodes: Vec::new(),
            parents: Vec::new(),
            disequalities: Vec::new(),
            truth: 0,
            falsity: 0,
        };
        closure.truth = closure.add(input, NodeKey::Boolean(true));
        closure.falsity = closure.add(input, NodeKey::Boolean(false));
        for &key in keys {
            closure.add(input, key);
        }
        for &id in needed {
            closure.add(input, source_key(input, id));
        }
        for &literal in clause {
            let atom = bound_atom(input, literal).ok_or("Unbound literal in datatype witness")?;
            let assumed = literal.is_negated() != atom.lit.is_negated();
            let value = if assumed {
                closure.truth
            } else {
                closure.falsity
            };
            match atom.kind {
                AtomKind::Boolean(id) => {
                    let node = closure.add(input, source_key(input, id));
                    closure.union(node, value);
                }
                AtomKind::Equality(left, right) => {
                    let equality = closure.add(input, NodeKey::Equality(left, right));
                    closure.union(equality, value);
                    let left = closure.add(input, source_key(input, left));
                    let right = closure.add(input, source_key(input, right));
                    if assumed {
                        closure.union(left, right);
                    } else {
                        closure.disequalities.push((left, right));
                    }
                }
            }
        }
        Ok(closure)
    }

    fn new(input: &Input, clause: &[Lit], needed: &[IrId]) -> Result<Self, String> {
        let mut closure = Self::prepare(input, clause, needed, &[])?;
        loop {
            let mut changed = false;
            let mut functions = FxHashMap::default();
            for index in 0..closure.nodes.len() {
                if let Some(function) = closure.nodes[index].function {
                    let mut arguments: Vec<_> = closure.nodes[index]
                        .arguments
                        .iter()
                        .map(|&id| closure.root(id))
                        .collect();
                    if closure.nodes[index].equality {
                        arguments.sort_unstable();
                    }
                    if let Some(&first) = functions.get(&(function, arguments.clone())) {
                        changed |= closure.union(first, index);
                    } else {
                        functions.insert((function, arguments), index);
                    }
                }
                if closure.nodes[index].equality {
                    let left = closure.nodes[index].arguments[0];
                    let right = closure.nodes[index].arguments[1];
                    if closure.root(index) == closure.root(closure.truth) {
                        changed |= closure.union(left, right);
                    }
                    if closure.root(left) == closure.root(right) {
                        changed |= closure.union(index, closure.truth);
                    }
                    let left = closure.root(left);
                    let right = closure.root(right);
                    let truth = closure.root(closure.truth);
                    let falsity = closure.root(closure.falsity);
                    if (left, right) == (truth, falsity) || (left, right) == (falsity, truth) {
                        changed |= closure.union(index, closure.falsity);
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Ok(closure)
    }

    fn equal(&self, input: &Input, left: IrId, right: IrId) -> bool {
        let left = self.indices.get(&source_key(input, left));
        let right = self.indices.get(&source_key(input, right));
        left.zip(right)
            .is_some_and(|(&left, &right)| self.root(left) == self.root(right))
    }

    fn conflict(&self) -> bool {
        self.root(self.truth) == self.root(self.falsity)
            || self
                .disequalities
                .iter()
                .any(|&(left, right)| self.root(left) == self.root(right))
            || self.nodes.iter().enumerate().any(|(index, node)| {
                node.equality
                    && self.root(index) == self.root(self.falsity)
                    && self.root(node.arguments[0]) == self.root(node.arguments[1])
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::TransientSite;
    use crate::engine::hash::FxHashMap;
    use crate::engine::ir::IrArena;
    use crate::term::Context;

    fn sink(seeds: Vec<Vec<Lit>>) -> CheckedSink {
        let mut context = Context::try_new().unwrap();
        let truth = context.bool_const(true).unwrap();
        let falsity = context.bool_const(false).unwrap();
        let sort = context.bool_sort();
        let mut arena = IrArena::try_new(sort).unwrap();
        let true_id = arena
            .intern_captured(truth, Operator::BoolConst(true), sort, &[], None)
            .unwrap();
        let false_id = arena
            .intern_captured(falsity, Operator::BoolConst(false), sort, &[], None)
            .unwrap();
        let terms = vec![
            super::super::InputTerm {
                id: true_id,
                term: truth,
                sort,
                operator: Operator::BoolConst(true),
                arguments: Vec::new(),
            },
            super::super::InputTerm {
                id: false_id,
                term: falsity,
                sort,
                operator: Operator::BoolConst(false),
                arguments: Vec::new(),
            },
        ];
        let by_id = terms
            .iter()
            .enumerate()
            .map(|(index, term)| (term.id, index))
            .collect();
        let by_term = terms.iter().map(|term| (term.term, term.id)).collect();
        let input = Rc::new(Input {
            source: None,
            context: Rc::new(context),
            signature: Rc::new(super::super::signature::Signature::default()),
            declared: Rc::default(),
            terms,
            by_id,
            by_term,
            constructors: Vec::new(),
            testers: Vec::new(),
            bases: Vec::new(),
            projections: Vec::new(),
            atoms: Vec::new(),
            atoms_by_id: FxHashMap::default(),
            original_assertions: Vec::new(),
            true_id,
            false_id,
            cardinality: true,
        });
        CheckedSink::new(input, seeds, Rc::default()).unwrap()
    }

    fn rup(
        sink: &mut CheckedSink,
        clause: &[Lit],
        hints: &[AcceptedClauseId],
    ) -> Result<(), TransientCertificateFailure> {
        sink.check_transient(TransientEvidence {
            site: TransientSite::LearnedClause,
            clause: clause.iter().copied().map(SatLiteral::from).collect(),
            payload: TransientPayload::Rup {
                hints: hints.to_vec().into_boxed_slice(),
            },
        })
    }

    fn handle(sink: &CheckedSink, clause: &[Lit]) -> AcceptedClauseId {
        sink.accepted_clause(
            &clause
                .iter()
                .copied()
                .map(SatLiteral::from)
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }

    #[test]
    fn checker_accepts_ordered_rup_and_requires_terminal_conflict() {
        let x = Var(0).pos();
        let y = Var(1).pos();
        let mut sink = sink(vec![vec![x], vec![!x, y]]);
        let hints = [handle(&sink, &[x]), handle(&sink, &[!x, y])];
        rup(&mut sink, &[y], &hints).unwrap();
        assert_eq!(sink.receipt.borrow().rup, 1);
        assert!(!sink.receipt.borrow().terminal);
        assert!(rup(&mut sink, &[], &[]).is_err());
    }

    #[test]
    fn checker_rejects_reordered_and_missing_rup_premises() {
        let x = Var(0).pos();
        let z = Var(1).pos();
        let y = Var(2).pos();
        let mut sink = sink(vec![vec![x], vec![!x, z], vec![!z, y]]);
        let hints = [
            handle(&sink, &[!x, z]),
            handle(&sink, &[x]),
            handle(&sink, &[!z, y]),
        ];
        assert!(rup(&mut sink, &[y], &hints).is_err());
        let unknown = AcceptedClauseId::new(AcceptedStepId::new(0, StepId::new(100)), 0);
        assert!(rup(&mut sink, &[y], &[unknown]).is_err());
    }

    #[test]
    fn checker_checks_empty_rup_and_rejects_deleted_hints() {
        let x = Var(0).pos();
        let mut sink = sink(vec![vec![x], vec![!x]]);
        let hints = [handle(&sink, &[x]), handle(&sink, &[!x])];
        rup(&mut sink, &[], &hints).unwrap();
        assert!(sink.receipt.borrow().terminal);
        sink.check_transient(TransientEvidence {
            site: TransientSite::LearnedClause,
            clause: Box::new([]),
            payload: TransientPayload::Delete {
                clauses: vec![hints[0]].into_boxed_slice(),
            },
        })
        .unwrap();
        assert!(rup(&mut sink, &[], &hints).is_err());
    }

    #[test]
    fn checker_rejects_missing_side_records_and_trusted_steps() {
        let mut sink = sink(Vec::new());
        assert!(sink
            .check_transient(TransientEvidence {
                site: TransientSite::CallbackLemma,
                clause: Box::new([]),
                payload: TransientPayload::Theory(None)
            })
            .is_err());
        assert!(sink
            .check_transient(TransientEvidence {
                site: TransientSite::LearnedClause,
                clause: Box::new([]),
                payload: TransientPayload::TrustedLearnedClause
            })
            .is_err());
        assert_eq!(sink.receipt.borrow().checked, 0);
    }

    fn schemas() -> (Rc<Input>, Vec<Vec<Lit>>, Vec<Witness>) {
        let (input,seeds) = super::super::encode::input_for_test(
            "(declare-datatype N ((z) (s (p N)))) (declare-const x N) (declare-const y N) (assert (= x (s z))) (assert (= y (s z))) (assert (= (p x) z)) (assert ((_ is s) x)) (assert ((_ is z) y)) (assert (= (s x) (s y))) (assert (= x y)) (assert (= (s x) z)) (assert (= x (s x)))"
        ).unwrap();
        let named = |name: &str| {
            input.terms.iter().find(|term| matches!(term.operator, Operator::Apply(declaration) if input.context.declaration(declaration).unwrap().name==name)).unwrap().id
        };
        let x = named("x");
        let y = named("y");
        let ctor = |kind: usize, args: &[IrId]| {
            input
                .constructors
                .iter()
                .position(|ctor| ctor.constructor_index == kind && ctor.arguments == args)
                .unwrap()
        };
        let z = ctor(0, &[]);
        let z_id = input.constructors[z].id;
        let sx = ctor(1, &[x]);
        let sy = ctor(1, &[y]);
        let sz = ctor(1, &[z_id]);
        let sx_id = input.constructors[sx].id;
        let sy_id = input.constructors[sy].id;
        let sz_id = input.constructors[sz].id;
        let equality = |left: IrId, right: IrId| {
            input
                .atoms
                .iter()
                .find(|atom| atom_equality(&input, atom.id, left, right))
                .unwrap()
                .lit
        };
        let test = |kind: usize, arg: IrId| {
            input
                .testers
                .iter()
                .position(|tester| tester.constructor_index == kind && tester.argument == arg)
                .unwrap()
        };
        let sx_test = test(1, x);
        let zy_test = test(0, y);
        let base = input.bases.iter().position(|base| base.id == x).unwrap();
        let choice = input.bases[base]
            .choices
            .iter()
            .position(|choice| choice.constructor_index == 1)
            .unwrap();
        let reconstruction = &input.bases[base].choices[choice];
        let projection = input
            .projections
            .iter()
            .position(|projection| projection.constructor == sx && projection.field_index == 0)
            .unwrap();
        let witnesses = vec![
            Witness {
                schema: Schema::Project { projection },
                clause: vec![input.atom(input.projections[projection].equality).lit],
                equalities: Vec::new(),
            },
            Witness {
                schema: Schema::Tester {
                    tester: sx_test,
                    constructor: sz,
                },
                clause: vec![
                    input.atom(input.testers[sx_test].id).lit,
                    !equality(x, sz_id),
                ],
                equalities: vec![(x, sz_id)],
            },
            Witness {
                schema: Schema::Constructor { base, choice },
                clause: vec![
                    input.atom(reconstruction.equality).lit,
                    !input.atom(reconstruction.tester).lit,
                ],
                equalities: Vec::new(),
            },
            Witness {
                schema: Schema::Cases { base },
                clause: input.bases[base]
                    .choices
                    .iter()
                    .map(|choice| input.atom(choice.tester).lit)
                    .collect(),
                equalities: Vec::new(),
            },
            Witness {
                schema: Schema::Unique {
                    first: sx_test,
                    second: zy_test,
                },
                clause: vec![
                    !input.atom(input.testers[sx_test].id).lit,
                    !input.atom(input.testers[zy_test].id).lit,
                    !equality(x, y),
                ],
                equalities: vec![(x, y)],
            },
            Witness {
                schema: Schema::Disjoint {
                    first: sx,
                    second: z,
                },
                clause: vec![!equality(sx_id, z_id)],
                equalities: vec![(sx_id, z_id)],
            },
            Witness {
                schema: Schema::Injective {
                    first: sx,
                    second: sy,
                    field: 0,
                },
                clause: vec![equality(x, y), !equality(sx_id, sy_id)],
                equalities: vec![(sx_id, sy_id)],
            },
            Witness {
                schema: Schema::Cycle {
                    edges: vec![(sx, 0, sx)],
                },
                clause: vec![!equality(x, sx_id)],
                equalities: vec![(x, sx_id)],
            },
        ];
        (input, seeds, witnesses)
    }

    fn valid_schema(index: usize) {
        let (input, _, witnesses) = schemas();
        check_witness(&input, &witnesses[index]).unwrap();
    }

    macro_rules! schema_test {
        ($name:ident,$index:expr) => {
            #[test]
            fn $name() {
                valid_schema($index);
            }
        };
    }
    schema_test!(checker_valid_project, 0);
    schema_test!(checker_valid_tester, 1);
    schema_test!(checker_valid_constructor, 2);
    schema_test!(checker_valid_cases, 3);
    schema_test!(checker_valid_unique, 4);
    schema_test!(checker_valid_disjoint, 5);
    schema_test!(checker_valid_injective, 6);
    schema_test!(checker_valid_cycle, 7);

    fn corruptions() -> (Rc<Input>, Vec<Witness>) {
        let (input, _, witnesses) = schemas();
        let mut plants = Vec::new();
        let mut witness = witnesses[0].clone();
        witness.schema = Schema::Project {
            projection: usize::MAX,
        };
        plants.push(witness);
        let mut witness = witnesses[0].clone();
        witness.clause[0] = !witness.clause[0];
        plants.push(witness);
        let mut witness = witnesses[1].clone();
        if let Schema::Tester {
            ref mut constructor,
            ..
        } = witness.schema
        {
            *constructor = usize::MAX;
        }
        plants.push(witness);
        let mut witness = witnesses[1].clone();
        witness.clause[0] = !witness.clause[0];
        plants.push(witness);
        let mut witness = witnesses[2].clone();
        witness.clause[1] = !witness.clause[1];
        plants.push(witness);
        let mut witness = witnesses[2].clone();
        if let Schema::Constructor { ref mut choice, .. } = witness.schema {
            *choice = usize::MAX;
        }
        plants.push(witness);
        let mut witness = witnesses[3].clone();
        witness.clause.pop();
        plants.push(witness);
        let mut witness = witnesses[3].clone();
        witness.clause[0] = !witness.clause[0];
        plants.push(witness);
        let mut witness = witnesses[4].clone();
        if let Schema::Unique {
            first,
            ref mut second,
        } = witness.schema
        {
            *second = first;
        }
        plants.push(witness);
        let mut witness = witnesses[5].clone();
        if let Schema::Disjoint {
            first,
            ref mut second,
        } = witness.schema
        {
            *second = first;
        }
        plants.push(witness);
        let mut witness = witnesses[6].clone();
        if let Schema::Injective { ref mut field, .. } = witness.schema {
            *field = usize::MAX;
        }
        plants.push(witness);
        let mut witness = witnesses[6].clone();
        witness.clause[0] = !witness.clause[0];
        plants.push(witness);
        let mut witness = witnesses[7].clone();
        witness.schema = Schema::Cycle { edges: Vec::new() };
        plants.push(witness);
        let mut witness = witnesses[7].clone();
        if let Schema::Cycle { ref mut edges } = witness.schema {
            edges[0].1 = usize::MAX;
        }
        plants.push(witness);
        let mut witness = witnesses[7].clone();
        witness.equalities.clear();
        plants.push(witness);
        let mut witness = witnesses[1].clone();
        witness.equalities[0] = (witness.equalities[0].1, witness.equalities[0].0);
        plants.push(witness);
        let mut witness = witnesses[1].clone();
        witness.clause[1] = !witness.clause[1];
        plants.push(witness);
        let mut witness = witnesses[7].clone();
        if let Schema::Cycle { ref mut edges } = witness.schema {
            edges[0].2 = usize::MAX;
        }
        plants.push(witness);
        (input, plants)
    }

    fn red_plant(index: usize) {
        let (input, plants) = corruptions();
        assert!(
            check_witness(&input, &plants[index]).is_err(),
            "corruption plant {index} survived"
        );
    }

    macro_rules! plant_test {
        ($name:ident,$index:expr) => {
            #[test]
            fn $name() {
                red_plant($index);
            }
        };
    }
    plant_test!(checker_plant_unknown_project, 0);
    plant_test!(checker_plant_project_sign, 1);
    plant_test!(checker_plant_tester_owner, 2);
    plant_test!(checker_plant_tester_sign, 3);
    plant_test!(checker_plant_constructor_guard, 4);
    plant_test!(checker_plant_constructor_choice, 5);
    plant_test!(checker_plant_missing_case, 6);
    plant_test!(checker_plant_case_sign, 7);
    plant_test!(checker_plant_unique_owner, 8);
    plant_test!(checker_plant_disjoint_owner, 9);
    plant_test!(checker_plant_injective_field, 10);
    plant_test!(checker_plant_injective_sign, 11);
    plant_test!(checker_plant_cycle_empty, 12);
    plant_test!(checker_plant_cycle_field, 13);
    plant_test!(checker_plant_cycle_missing_equality, 14);
    plant_test!(checker_plant_equality_order, 15);
    plant_test!(checker_plant_equality_premise_sign, 16);
    plant_test!(checker_plant_cycle_target, 17);

    fn side_record(witness: Witness) -> TheoryWitnessRecord {
        let binding = crate::engine::theory::causal::Binding::new(
            DATATYPE_PLUGIN,
            ExplanationKey(0),
            witness.clause.clone(),
        );
        let clause = witness.clause.clone();
        TheoryWitnessRecord::datatype(DATATYPE_PLUGIN, binding, clause.clone(), witness, &clause)
            .unwrap()
    }

    fn theory(
        sink: &mut CheckedSink,
        record: &TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Result<(), CertificateError> {
        sink.check_theory_witness_record(record, clause)
    }

    #[test]
    fn checker_refuses_reconstructed_but_different_explanation_key() {
        let (input, seeds, witnesses) = schemas();
        let witness = witnesses[3].clone();
        let mut record = side_record(witness.clone());
        record.explanation = Some(ExplanationKey(1));
        let records = Rc::new(RefCell::new(vec![record.clone()]));
        let mut sink = CheckedSink::new(input, seeds, records).unwrap();
        assert!(theory(&mut sink, &record, &witness.clause).is_err());
    }

    #[test]
    fn checker_side_records_bind_exact_order_and_one_consumption() {
        let (input, seeds, witnesses) = schemas();
        let witness = witnesses[3].clone();
        let record = side_record(witness.clone());
        let records = Rc::new(RefCell::new(vec![record.clone()]));
        let mut sink = CheckedSink::new(input, seeds, records).unwrap();
        let mut reordered = witness.clause.clone();
        reordered.reverse();
        assert!(theory(&mut sink, &record, &reordered).is_err());
        theory(&mut sink, &record, &witness.clause).unwrap();
        assert_eq!(sink.receipt.borrow().records_consumed, 1);
        assert!(theory(&mut sink, &record, &witness.clause).is_err());
    }

    #[test]
    fn checker_rejects_foreign_payload_and_plugin_records() {
        let (input, seeds, witnesses) = schemas();
        let witness = witnesses[3].clone();
        let mut record = side_record(witness.clone());
        record.evidence = TheoryWitnessEvidence::Arithmetic(Box::new(
            crate::certify::real_arithmetic::RealArithmeticEvidence::Conflict {
                clause: Box::new([]),
                rows: Box::new([]),
                bounds: Box::new([]),
                premises: Box::new([]),
            },
        ));
        let records = Rc::new(RefCell::new(vec![record.clone()]));
        let mut sink = CheckedSink::new(input.clone(), seeds.clone(), records).unwrap();
        assert!(theory(&mut sink, &record, &witness.clause).is_err());
        let mut record = side_record(witness.clone());
        record.owner = PluginId::EUF;
        let records = Rc::new(RefCell::new(vec![record.clone()]));
        let mut sink = CheckedSink::new(input, seeds, records).unwrap();
        assert!(theory(&mut sink, &record, &witness.clause).is_err());
    }

    #[test]
    fn checker_reintroduces_validated_seed_with_a_fresh_id() {
        let x = Var(0).pos();
        let mut sink = sink(vec![vec![x]]);
        let old = handle(&sink, &[x]);
        sink.check_transient(TransientEvidence {
            site: TransientSite::LearnedClause,
            clause: Box::new([]),
            payload: TransientPayload::Delete {
                clauses: vec![old].into_boxed_slice(),
            },
        })
        .unwrap();
        let new = handle(&sink, &[x]);
        assert_ne!(old, new);
        assert_eq!(sink.receipt.borrow().seed_reintroductions, 1);
        assert!(rup(&mut sink, &[x], &[old]).is_err());
        rup(&mut sink, &[x], &[new]).unwrap();
    }

    #[test]
    fn checker_does_not_reintroduce_an_arbitrary_unit() {
        let x = Var(0).pos();
        let y = Var(1).pos();
        let sink = sink(vec![vec![x]]);
        assert!(sink.accepted_clause(&[SatLiteral::from(y)]).is_none());
        assert!(sink.accepted_clause(&[SatLiteral::from(!x)]).is_none());
    }

    fn guarded_sink() -> (CheckedSink, Lit) {
        let (input, seeds) =
            super::super::encode::input_for_test("(declare-const g Bool) (assert g)").unwrap();
        let guard = input
            .atoms
            .iter()
            .find(|atom| {
                let AtomKind::Boolean(id) = atom.kind else {
                    return false;
                };
                let Operator::Apply(declaration) = input.term(id).operator else {
                    return false;
                };
                input.context.declaration(declaration).unwrap().name == "g"
            })
            .unwrap()
            .lit;
        (
            CheckedSink::new(input, seeds, Rc::default()).unwrap(),
            guard,
        )
    }

    #[test]
    fn checker_scopes_assumptions_and_the_conditional_empty_clause() {
        let (mut sink, guard) = guarded_sink();
        sink.set_assumptions(&[!guard]).unwrap();
        let positive = handle(&sink, &[guard]);
        let negative = handle(&sink, &[!guard]);
        sink.check_transient(TransientEvidence {
            site: TransientSite::TerminalConflict,
            clause: Box::new([]),
            payload: TransientPayload::Rup {
                hints: vec![positive, negative].into_boxed_slice(),
            },
        })
        .unwrap();
        assert!(sink.receipt.borrow().terminal);
        assert!(sink.accepted_clause(&[]).is_some());
        sink.set_assumptions(&[]).unwrap();
        assert!(!sink.receipt.borrow().terminal);
        assert!(sink.accepted_clause(&[]).is_none());
        assert!(sink.accepted_clause(&[SatLiteral::from(!guard)]).is_none());
        assert!(rup(&mut sink, &[], &[positive, negative]).is_err());
        assert!(sink.set_assumptions(&[Var(u32::MAX).pos()]).is_err());
    }

    #[test]
    fn checker_rejects_assumption_premises_in_a_global_rup_clause() {
        let (mut sink, guard) = guarded_sink();
        sink.set_assumptions(&[!guard]).unwrap();
        let assumption = handle(&sink, &[!guard]);
        assert!(rup(&mut sink, &[!guard], &[assumption]).is_err());
        assert!(sink.accepted_clause(&[SatLiteral::from(!guard)]).is_some());
    }

    fn named_in(input: &Input, name: &str) -> IrId {
        input
            .terms
            .iter()
            .find(|term| matches!(term.operator, Operator::Apply(declaration) if input.context.declaration(declaration).unwrap().name == name))
            .unwrap()
            .id
    }

    fn cardinality_input(script: &str) -> Rc<Input> {
        super::super::encode::input_for_test(script).unwrap().0
    }

    /// The witness over `members`, counted on `sort`, with the input literal of every pair that has
    /// an equality atom.
    fn cardinality_witness(input: &Input, sort: usize, members: Vec<IrId>) -> Witness {
        let mut clause = Vec::new();
        for (at, &left) in members.iter().enumerate() {
            for &right in &members[at + 1..] {
                if let Some(atom) = input
                    .atoms
                    .iter()
                    .find(|atom| atom_equality(input, atom.id, left, right))
                {
                    clause.push(atom.lit);
                }
            }
        }
        Witness {
            schema: Schema::Cardinality { sort, members },
            clause,
            equalities: Vec::new(),
        }
    }

    /// The witness over the named members, counted on the first member's sort.
    fn cardinality_over(input: &Input, names: &[&str]) -> Witness {
        let members: Vec<_> = names.iter().map(|name| named_in(input, name)).collect();
        let sort = input
            .signature
            .sort_index(input.term(members[0]).sort)
            .unwrap();
        cardinality_witness(input, sort, members)
    }

    fn sort_named(input: &Input, name: &str) -> usize {
        input
            .signature
            .sort_index(input.term(named_in(input, name)).sort)
            .unwrap()
    }

    const PIGEONS: &str = "(declare-datatype U ((u0) (u1))) (declare-const x U) \
        (declare-const y U) (declare-const z U) (assert (distinct x y z))";

    #[test]
    fn checker_valid_cardinality_in_any_order_and_with_repeats() {
        let input = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        check_witness(&input, &witness).unwrap();
        witness.clause.reverse();
        witness.clause.push(witness.clause[0]);
        check_witness(&input, &witness).unwrap();
    }

    #[test]
    fn checker_valid_cardinality_of_a_single_constant() {
        let input = cardinality_input(
            "(declare-datatype S1 ((only))) (declare-const x S1) (declare-const y S1) \
             (assert (not (= x y)))",
        );
        check_witness(&input, &cardinality_over(&input, &["x", "y"])).unwrap();
    }

    /// Any term of the sort is a member: an ite, an uninterpreted application, a selector on the
    /// wrong constructor, an inlined definition, a parametric instance.
    #[test]
    fn checker_valid_cardinality_over_any_terms_of_the_sort() {
        let scripts = [
            "(declare-datatype U ((u0) (u1))) (declare-const x U) (declare-const y U) \
             (declare-const p Bool) (assert (distinct x y (ite p x u1)))",
            "(declare-datatype Place ((p1) (p2) (p3))) (declare-datatype Unit ((c0) (c1))) \
             (declare-fun u (Place) Unit) (assert (distinct (u p1) (u p2) (u p3)))",
            "(declare-datatype U ((u0) (u1))) (declare-datatype R ((mk (f U)) (nul))) \
             (declare-const x U) (declare-const y U) (assert (distinct x y (f nul)))",
            "(declare-datatype U ((u0) (u1))) (declare-const x U) (declare-const y U) \
             (define-fun g ((a U)) U (ite (= a u0) u1 u0)) \
             (assert (let ((z (g x))) (distinct x z y)))",
            "(declare-datatype P (par (T) ((a) (b)))) (declare-const x (P Bool)) \
             (declare-const y (P Bool)) (declare-const z (P Bool)) (assert (distinct x y z))",
        ];
        for script in scripts {
            let input = cardinality_input(script);
            let distinct = input
                .terms
                .iter()
                .find(|term| term.operator == Operator::Distinct)
                .unwrap();
            let members = distinct.arguments.clone();
            let sort = input
                .signature
                .sort_index(input.term(members[0]).sort)
                .unwrap();
            check_witness(&input, &cardinality_witness(&input, sort, members))
                .unwrap_or_else(|reason| panic!("{reason}: {script}"));
        }
    }

    /// A sort without constructors, which the reader refuses, would make the lemma the empty
    /// clause.
    #[test]
    fn checker_refuses_cardinality_over_a_sort_without_constructors() {
        let mut input = Rc::try_unwrap(cardinality_input(PIGEONS)).ok().unwrap();
        let sort = sort_named(&input, "x");
        let mut signature = (*input.signature).clone();
        signature.sorts[sort].constructors.clear();
        input.signature = Rc::new(signature);
        let witness = Witness {
            schema: Schema::Cardinality {
                sort,
                members: vec![named_in(&input, "x")],
            },
            clause: Vec::new(),
            equalities: Vec::new(),
        };
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A sort with a constructor field has more values than constructors.
    #[test]
    fn checker_refuses_cardinality_over_a_sort_with_a_field() {
        let cases = [
            "(declare-datatype U ((u0) (u1))) (declare-datatype O ((none) (some (val U)))) \
             (declare-const x O) (declare-const y O) (declare-const z O) (assert (distinct x y z))",
            "(declare-datatype U ((u0) (u1))) (declare-datatype R ((mk (f U)))) \
             (declare-const x R) (declare-const y R) (assert (distinct x y))",
            "(declare-datatype W ((w (b Bool)))) (declare-const x W) (declare-const y W) \
             (assert (distinct x y))",
            "(declare-datatypes ((A 0) (B 0)) (((a1) (a2)) ((b1) (b2 (f A))))) \
             (declare-const x B) (declare-const y B) (declare-const z B) (assert (distinct x y z))",
            "(declare-datatype M (par (T) ((nothing) (just (get T))))) \
             (declare-datatype U ((u0) (u1))) (declare-const x (M U)) (declare-const y (M U)) \
             (declare-const z (M U)) (assert (distinct x y z))",
        ];
        for (script, members) in cases.iter().zip([3, 2, 2, 3, 3]) {
            let input = cardinality_input(script);
            let names = &["x", "y", "z"][..members];
            assert!(
                check_witness(&input, &cardinality_over(&input, names)).is_err(),
                "{script}"
            );
        }
    }

    #[test]
    fn checker_refuses_cardinality_over_an_unknown_sort() {
        let input = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        if let Schema::Cardinality { ref mut sort, .. } = witness.schema {
            *sort = usize::MAX;
        }
        assert!(check_witness(&input, &witness).is_err());
    }

    /// k terms of a sort with k constants can all differ.
    #[test]
    fn checker_refuses_cardinality_with_only_k_members() {
        let input = cardinality_input(
            "(declare-datatype U ((u0) (u1) (u2))) (declare-const x U) (declare-const y U) \
             (declare-const z U) (declare-const w U) (assert (distinct x y)) \
             (assert (distinct x z)) (assert (distinct y z)) (assert (distinct w x)) \
             (assert (distinct w y))",
        );
        assert!(check_witness(&input, &cardinality_over(&input, &["x", "y", "z"])).is_err());
    }

    /// Exactly k + 1 members, even where k + 2 would also collide; the sort counted first has
    /// three constants, so a count read from it would take four members of `V` as k + 1.
    #[test]
    fn checker_refuses_cardinality_with_k_plus_two_members() {
        let input = cardinality_input(
            "(declare-datatype U ((u0) (u1) (u2))) (declare-datatype V ((v0) (v1))) \
             (declare-const a U) (declare-const x V) (declare-const y V) (declare-const z V) \
             (declare-const w V) (assert (= a u0)) (assert (distinct x y z w))",
        );
        assert_eq!(input.signature.sorts[0].constructors.len(), 3);
        assert!(check_witness(&input, &cardinality_over(&input, &["x", "y", "z", "w"])).is_err());
    }

    /// A repeated member, with the clause read with and without the self-pair's own atom.
    #[test]
    fn checker_refuses_cardinality_with_a_repeated_member() {
        let input = cardinality_input(
            "(declare-datatype U ((u0) (u1))) (declare-const x U) (declare-const y U) \
             (assert (= x x)) (assert (distinct x y))",
        );
        let (x, y) = (named_in(&input, "x"), named_in(&input, "y"));
        let sort = sort_named(&input, "x");
        let with_self = cardinality_witness(&input, sort, vec![x, x, y]);
        assert_eq!(with_self.clause.len(), 3);
        assert!(check_witness(&input, &with_self).is_err());
        let mut without_self = with_self.clone();
        without_self.clause = cardinality_witness(&input, sort, vec![x, y]).clause;
        assert!(check_witness(&input, &without_self).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_with_a_foreign_member() {
        let input = cardinality_input(PIGEONS);
        let other = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        if let Schema::Cardinality {
            ref mut members, ..
        } = witness.schema
        {
            members[2] = named_in(&other, "z");
        }
        assert!(check_witness(&input, &witness).is_err());
    }

    /// Members of one sort counted on another: three terms of a three-constant sort against the
    /// two constants of `V`, of another instance of the same head, or of an uninterpreted sort.
    #[test]
    fn checker_refuses_cardinality_counted_on_another_sort() {
        let input = cardinality_input(
            "(declare-datatype U ((u0) (u1) (u2))) (declare-datatype V ((v0) (v1))) \
             (declare-const a U) (declare-const b U) (declare-const c U) (declare-const x V) \
             (assert (distinct a b c)) (assert (= x v0))",
        );
        let members = ["a", "b", "c"].map(|name| named_in(&input, name)).to_vec();
        let witness = cardinality_witness(&input, sort_named(&input, "x"), members);
        assert_eq!(witness.clause.len(), 3);
        assert!(check_witness(&input, &witness).is_err());
        let input = cardinality_input(
            "(declare-datatype P (par (T) ((a) (b)))) (declare-const x (P Bool)) \
             (declare-const y (P Bool)) (declare-const z (P (P Bool))) \
             (declare-const v (P (P Bool))) (assert (distinct x y)) (assert (distinct z v)) \
             (assert (= x (as a (P Bool)))) (assert (= z (as b (P (P Bool)))))",
        );
        let members = ["x", "y", "z"].map(|name| named_in(&input, name)).to_vec();
        let witness = cardinality_witness(&input, sort_named(&input, "x"), members);
        assert!(check_witness(&input, &witness).is_err());
        let input = cardinality_input(
            "(declare-sort V 0) (declare-datatype U ((u0) (u1))) (declare-const x V) \
             (declare-const y V) (declare-const z V) (declare-const a U) (declare-const b U) \
             (assert (distinct x y z)) (assert (distinct a b))",
        );
        let members = ["x", "y", "z"].map(|name| named_in(&input, name)).to_vec();
        let witness = cardinality_witness(&input, sort_named(&input, "a"), members);
        assert_eq!(witness.clause.len(), 3);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A pair the input has no equality atom for.
    #[test]
    fn checker_refuses_cardinality_with_a_pair_missing_from_the_input() {
        let input = cardinality_input(
            "(declare-datatype U ((u0) (u1))) (declare-const x U) (declare-const y U) \
             (declare-const z U) (assert (distinct x y)) (assert (distinct y z))",
        );
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert_eq!(witness.clause.len(), 2);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// The pairs are looked up whatever order the members arrive in: the producer emits them in
    /// clique order, not term order.
    #[test]
    fn checker_valid_cardinality_with_members_in_descending_order() {
        let input = cardinality_input(PIGEONS);
        let witness = cardinality_over(&input, &["z", "y", "x"]);
        let Schema::Cardinality { ref members, .. } = witness.schema else {
            unreachable!()
        };
        assert!(
            members.windows(2).all(|pair| pair[0] > pair[1]),
            "{members:?}"
        );
        check_witness(&input, &witness).unwrap();
    }

    /// `script`'s input with the signature entry of `name`'s sort altered by `forge`, as a faulty
    /// translation would leave it.
    fn forged(
        script: &str,
        name: &str,
        forge: impl FnOnce(&mut super::super::signature::DatatypeSort),
    ) -> Input {
        let mut input = Rc::try_unwrap(cardinality_input(script)).ok().unwrap();
        let sort = sort_named(&input, name);
        let mut signature = (*input.signature).clone();
        forge(&mut signature.sorts[sort]);
        input.signature = Rc::new(signature);
        input
    }

    /// A translation that drops one of a sort's three constants would count k as two: three
    /// terms of the sort can all differ.
    #[test]
    fn checker_refuses_cardinality_counted_on_an_incomplete_constructor_list() {
        let input = forged(
            "(declare-datatype U ((u0) (u1) (u2))) (declare-const x U) (declare-const y U) \
             (declare-const z U) (assert (distinct x y z))",
            "x",
            |instance| {
                instance.constructors.pop();
            },
        );
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_over_a_constructor_the_declaration_lacks() {
        let input = forged(PIGEONS, "x", |instance| {
            instance.constructors.push(instance.constructors[0].clone());
        });
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_over_reordered_constructors() {
        let input = forged(PIGEONS, "x", |instance| instance.constructors.swap(0, 1));
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A recursive constructor makes the sort infinite even when a translation drops its field.
    #[test]
    fn checker_refuses_cardinality_over_a_recursive_constructor_shown_as_constant() {
        let input = forged(
            "(declare-datatype L ((nil) (cons (tail L)))) (declare-const x L) \
             (declare-const y L) (declare-const z L) (assert (distinct x y z))",
            "x",
            |instance| {
                for constructor in &mut instance.constructors {
                    constructor.fields.clear();
                    constructor.selectors.clear();
                }
            },
        );
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A field of an uninterpreted sort makes the sort infinite even when a translation drops it.
    #[test]
    fn checker_refuses_cardinality_over_an_uninterpreted_field_shown_as_constant() {
        let input = forged(
            "(declare-sort V 0) (declare-datatype U ((u0) (w (value V)))) (declare-const x U) \
             (declare-const y U) (declare-const z U) (assert (distinct x y z))",
            "x",
            |instance| {
                for constructor in &mut instance.constructors {
                    constructor.fields.clear();
                    constructor.selectors.clear();
                }
            },
        );
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A signature entry that names another sort than its declaration would count three
    /// constants with the two of `U`.
    #[test]
    fn checker_refuses_cardinality_on_a_sort_its_declaration_does_not_name() {
        let script = "(declare-datatype U ((u0) (u1))) (declare-datatype W ((w0) (w1) (w2))) \
            (declare-const a U) (declare-const b U) (declare-const x W) (declare-const y W) \
            (declare-const z W) (assert (distinct a b)) (assert (distinct x y z))";
        let mut input = Rc::try_unwrap(cardinality_input(script)).ok().unwrap();
        let narrow = sort_named(&input, "a");
        let members = ["x", "y", "z"].map(|name| named_in(&input, name)).to_vec();
        let mut signature = (*input.signature).clone();
        signature.sorts[narrow].sort = input.term(members[0]).sort;
        input.signature = Rc::new(signature);
        let witness = cardinality_witness(&input, narrow, members);
        assert!(check_witness(&input, &witness).is_err());
    }

    /// A translation that drops a sort's last constructor, with the case it offers, would make
    /// the cases lemma of a term exclude a value the term can take.
    #[test]
    fn checker_refuses_cases_over_an_incomplete_constructor_list() {
        let script = "(declare-datatype U ((u0) (u1) (u2))) (declare-const x U) \
            (assert (not (= x u0)))";
        let mut input = forged(script, "x", |instance| {
            instance.constructors.pop();
        });
        let base = input
            .bases
            .iter()
            .position(|base| base.id == named_in(&input, "x"))
            .unwrap();
        let choices = &mut input.bases[base].choices;
        assert_eq!(choices.len(), 3);
        choices.retain(|choice| choice.constructor_index != 2);
        let witness = Witness {
            schema: Schema::Cases { base },
            clause: input.bases[base]
                .choices
                .iter()
                .map(|choice| input.atom(choice.tester).lit)
                .collect(),
            equalities: Vec::new(),
        };
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_with_a_pair_left_out() {
        let input = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        witness.clause.pop();
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_with_a_negated_pair() {
        let input = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        witness.clause[1] = !witness.clause[1];
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_with_an_extra_literal() {
        let input = cardinality_input(&format!("{PIGEONS} (declare-const p Bool) (assert p)"));
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        let p = input
            .atoms
            .iter()
            .find(|atom| matches!(atom.kind, AtomKind::Boolean(id) if id == named_in(&input, "p")))
            .unwrap()
            .lit;
        witness.clause.push(p);
        assert!(check_witness(&input, &witness).is_err());
    }

    #[test]
    fn checker_refuses_cardinality_with_an_equality_premise() {
        let input = cardinality_input(PIGEONS);
        let mut witness = cardinality_over(&input, &["x", "y", "z"]);
        witness
            .equalities
            .push((named_in(&input, "x"), named_in(&input, "y")));
        assert!(check_witness(&input, &witness).is_err());
    }

    /// The consumed lemma is archived; deleted, it is checked again when the solver asks for it in
    /// another literal order.
    #[test]
    fn checker_replays_a_deleted_cardinality_lemma_in_any_order() {
        let (input, seeds) = super::super::encode::input_for_test(PIGEONS).unwrap();
        let witness = cardinality_over(&input, &["x", "y", "z"]);
        let record = side_record(witness.clone());
        let records = Rc::new(RefCell::new(vec![record.clone()]));
        let mut sink = CheckedSink::new(input, seeds, records).unwrap();
        theory(&mut sink, &record, &witness.clause).unwrap();
        assert_eq!(sink.receipt.borrow().datatype[8], 1);
        let accepted = handle(&sink, &witness.clause);
        sink.check_transient(TransientEvidence {
            site: TransientSite::LearnedClause,
            clause: Box::new([]),
            payload: TransientPayload::Delete {
                clauses: vec![accepted].into_boxed_slice(),
            },
        })
        .unwrap();
        let mut reordered = witness.clause.clone();
        reordered.reverse();
        assert_ne!(handle(&sink, &reordered), accepted);
        assert_eq!(sink.receipt.borrow().datatype[8], 2);
    }
}
