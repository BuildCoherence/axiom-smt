//! The checker of a Boolean refutation over string atoms, run inside the
//! SAT engine as its certificate sink.
//!
//! Its seeds are the skeleton's clauses and the closure clauses; an extended
//! skeleton's refutation stands only once its clauses are admitted. Folded
//! closures require independently checked fixing premises and values.
//! An extended skeleton's integer-conflict
//! clauses are pending: the refutation stands only once each is justified.
//! A closure clause negates the query literals a
//! stabilization closure refutes: the memberships the closure checker
//! accepted the closure over, each named by its position in the query, and
//! the query's equations, which the kernel's preprocessing may have used to
//! move memberships onto the closure's variable. It is seeded only when it
//! is exactly that clause. A learned clause is accepted
//! only by reverse unit propagation over active clauses, a deleted clause is
//! no longer a premise, and the refutation stands only when the empty clause
//! passes that check with every seed justified.

use std::cell::RefCell;
use std::rc::Rc;

use crate::certify::{
    AcceptedClauseId, AcceptedStepId, CertificateError, SatLiteral, StepId,
    TransientCertificateFailure, TransientCertificateSink, TransientEvidence, TransientPayload,
};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::lit::{Lit, Var};
use crate::engine::sat::certificate::ProofPolicy;

use super::stab_cert::Checked;
use super::RegExpr;

/// The membership a literal stands for in the kernel query, when it is one:
/// the String variable's index, the expression, and the polarity.
pub(super) type Shape = (u32, RegExpr, bool);

/// What the checker accepted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Receipt {
    /// Skeleton clauses seeded.
    pub(crate) inputs: usize,
    /// Closure clauses seeded after their closure matched.
    pub(crate) closures: usize,
    pub(crate) pinned_closures: usize,
    pub(crate) folded_closures: usize,
    pub(crate) folded_terminal: bool,
    /// Blocking clauses seeded without a justification.
    pub(crate) unjustified: usize,
    /// Integer-conflict clauses whose justification the refutation checks
    /// before it stands, each in canonical order.
    pub(crate) pending: Vec<Vec<Lit>>,
    /// Learned clauses accepted by reverse unit propagation.
    pub(crate) rup: usize,
    /// The empty clause was accepted.
    pub(crate) terminal: bool,
}

impl Receipt {
    /// The refutation stands: the empty clause was checked and every seed
    /// is a skeleton clause or a matched closure clause.
    pub(crate) fn refutes(&self) -> bool {
        self.terminal && self.unjustified == 0 && self.pending.is_empty()
    }

    /// The refutation stands once every pending clause is justified.
    pub(crate) fn refutes_pending(&self) -> bool {
        self.terminal && self.unjustified == 0
    }
}

/// Why a closure clause was not seeded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClosureRefusal {
    /// The closure refutes a letter-chain rewrite, not memberships of the query.
    Rewrite,
    /// A refuted membership names no query literal.
    Position,
    /// A refuted membership is not the membership its query literal stands for.
    Membership,
    /// The clause is not the negation of the refuted literals and the equations.
    Mismatch,
    Context,
}

#[derive(Default)]
struct Log {
    active: FxHashMap<AcceptedClauseId, Vec<Lit>>,
    by_clause: FxHashMap<Vec<Lit>, AcceptedClauseId>,
    next: u32,
    folded: FxHashSet<AcceptedClauseId>,
}

pub(crate) struct RefutationSink {
    /// Per literal index, the membership that literal stands for.
    shapes: Vec<Option<Shape>>,
    log: RefCell<Log>,
    seeds: FxHashSet<Vec<Lit>>,
    receipt: Rc<RefCell<Receipt>>,
    issuer: Rc<()>,
    folded_seeds: FxHashSet<Vec<Lit>>,
}

fn canonical(clause: &[Lit]) -> Vec<Lit> {
    let mut clause = clause.to_vec();
    clause.sort_unstable();
    clause.dedup();
    clause
}

fn rejected(error: CertificateError) -> TransientCertificateFailure {
    TransientCertificateFailure::rejected(error)
}

impl RefutationSink {
    /// A sink whose literal `l` stands for `shapes[l.index()]` in the kernel
    /// query.
    #[cfg(test)]
    pub(crate) fn new(shapes: Vec<Option<Shape>>) -> Self {
        Self::with_issuer(shapes, Rc::new(()))
    }

    pub(super) fn with_issuer(shapes: Vec<Option<Shape>>, issuer: Rc<()>) -> Self {
        Self {
            shapes,
            log: RefCell::new(Log::default()),
            seeds: FxHashSet::default(),
            receipt: Rc::new(RefCell::new(Receipt::default())),
            issuer,
            folded_seeds: FxHashSet::default(),
        }
    }

    /// The membership `literal` stands for in the kernel query, if any.
    pub(crate) fn shape(&self, literal: Lit) -> Option<&Shape> {
        self.shapes.get(literal.index()).and_then(Option::as_ref)
    }

    pub(crate) fn receipt(&self) -> Rc<RefCell<Receipt>> {
        self.receipt.clone()
    }

    /// Seeds a skeleton clause.
    pub(crate) fn seed_input(&mut self, clause: &[Lit]) {
        self.seed(clause);
        self.receipt.borrow_mut().inputs += 1;
    }

    /// Seeds a blocking clause no closure justifies; the refutation can no
    /// longer stand.
    pub(crate) fn seed_unjustified(&mut self, clause: &[Lit]) {
        self.seed(clause);
        self.receipt.borrow_mut().unjustified += 1;
    }

    /// Seeds an integer-conflict clause whose justification is checked only
    /// when the refutation would otherwise stand.
    pub(crate) fn seed_pending(&mut self, clause: &[Lit]) {
        self.seed(clause);
        self.receipt.borrow_mut().pending.push(canonical(clause));
    }

    pub(super) fn seed_checked(
        &mut self,
        checked: &super::boolean::pin::CheckedClause,
    ) -> Result<(), ClosureRefusal> {
        if !checked.belongs_to(&self.issuer) {
            return Err(ClosureRefusal::Context);
        }
        if checked.folded() {
            self.folded_seeds.insert(canonical(checked.clause()));
        }
        self.seed(checked.clause());
        let id = self
            .issue(canonical(checked.clause()))
            .map_err(|_| ClosureRefusal::Context)?;
        if checked.folded() {
            self.log.borrow_mut().folded.insert(id);
            self.receipt.borrow_mut().folded_closures += 1;
        } else {
            self.receipt.borrow_mut().pinned_closures += 1;
        }
        self.receipt.borrow_mut().closures += 1;
        #[cfg(test)]
        checked.record(id);
        Ok(())
    }

    /// Seeds `clause` when it is exactly the clause `closure` justifies over
    /// `query`, the literals of the kernel query in its assertion order: the
    /// negation of each refuted membership's literal and of every equation
    /// literal.
    pub(crate) fn seed_closure(
        &mut self,
        clause: &[Lit],
        closure: &Checked,
        query: &[Lit],
    ) -> Result<(), ClosureRefusal> {
        self.match_closure(clause, closure, query)?;
        self.seed(clause);
        self.receipt.borrow_mut().closures += 1;
        Ok(())
    }

    /// Matches a closure whose query can include unchecked derived facts.
    /// Its clause remains unjustified even when the closure itself checks.
    pub(crate) fn seed_unjustified_closure(
        &mut self,
        clause: &[Lit],
        closure: &Checked,
        query: &[Lit],
    ) -> Result<(), ClosureRefusal> {
        self.match_closure(clause, closure, query)?;
        self.seed_unjustified(clause);
        Ok(())
    }

    /// Whether `clause` is exactly the clause `closure` justifies over `query`.
    fn match_closure(
        &self,
        clause: &[Lit],
        closure: &Checked,
        query: &[Lit],
    ) -> Result<(), ClosureRefusal> {
        if closure.rewrite().is_some() {
            return Err(ClosureRefusal::Rewrite);
        }
        let mut expected = Vec::new();
        for membership in closure.memberships() {
            let literal = usize::try_from(membership.idx)
                .ok()
                .and_then(|i| query.get(i))
                .copied()
                .ok_or(ClosureRefusal::Position)?;
            match self.shape(literal) {
                Some((_, expr, positive))
                    if *expr == membership.expr && *positive == membership.positive =>
                {
                    expected.push(!literal);
                }
                _ => return Err(ClosureRefusal::Membership),
            }
        }
        for &literal in query {
            if self.shape(literal).is_none() && !literal.is_negated() {
                expected.push(!literal);
            }
        }
        if canonical(clause) != canonical(&expected) {
            return Err(ClosureRefusal::Mismatch);
        }
        Ok(())
    }

    fn seed(&mut self, clause: &[Lit]) {
        let clause = canonical(clause);
        self.seeds.insert(clause.clone());
        let _ = self.issue(clause);
    }

    fn issue(&self, clause: Vec<Lit>) -> Result<AcceptedClauseId, TransientCertificateFailure> {
        let mut log = self.log.borrow_mut();
        if let Some(&id) = log.by_clause.get(&clause) {
            return Ok(id);
        }
        let next = log
            .next
            .checked_add(1)
            .ok_or_else(|| rejected(CertificateError::InvalidTheoryLemma))?;
        let id = AcceptedClauseId::new(AcceptedStepId::new(0, StepId::new(log.next)), 0);
        log.next = next;
        if self.folded_seeds.contains(&clause) {
            log.folded.insert(id);
        }
        log.by_clause.insert(clause.clone(), id);
        log.active.insert(id, clause);
        Ok(id)
    }

    /// Reverse unit propagation of `clause` from the active premises
    /// `hints`, in order: each premise is unit under the negated clause and
    /// the values it forced, and the last one is falsified.
    fn rup(
        &self,
        clause: &[Lit],
        hints: &[AcceptedClauseId],
    ) -> Result<(), TransientCertificateFailure> {
        let log = self.log.borrow();
        let mut values: FxHashMap<Var, bool> = FxHashMap::default();
        for &literal in clause {
            let value = literal.is_negated();
            if values
                .insert(literal.var(), value)
                .is_some_and(|old| old != value)
            {
                return Err(rejected(CertificateError::RupTautologicalClause));
            }
        }
        let mut seen = FxHashSet::default();
        for (position, &hint) in hints.iter().enumerate() {
            let position = u32::try_from(position)
                .map_err(|_| rejected(CertificateError::RupConflictExpected))?;
            if !seen.insert(hint) {
                return Err(rejected(CertificateError::RupHintDuplicate));
            }
            let premise = log
                .active
                .get(&hint)
                .ok_or_else(|| rejected(CertificateError::RupHintMissing))?;
            let mut undecided = Vec::new();
            for &literal in premise {
                match values.get(&literal.var()) {
                    Some(&value) if value != literal.is_negated() => {
                        return Err(rejected(CertificateError::RupHintSatisfied { position }))
                    }
                    Some(_) => {}
                    None => undecided.push(literal),
                }
            }
            match undecided.as_slice() {
                [] if usize::try_from(position).is_ok_and(|p| p + 1 == hints.len()) => {
                    return Ok(())
                }
                [] => {
                    return Err(rejected(CertificateError::RupConflictBeforeEnd {
                        position,
                    }))
                }
                [literal] => {
                    values.insert(literal.var(), !literal.is_negated());
                }
                _ => return Err(rejected(CertificateError::RupHintNotUnit { position })),
            }
        }
        Err(rejected(CertificateError::RupConflictExpected))
    }
}

fn lits(clause: &[SatLiteral]) -> Vec<Lit> {
    canonical(
        &clause
            .iter()
            .map(|literal| Var(literal.variable).lit(!literal.positive))
            .collect::<Vec<_>>(),
    )
}

impl ProofPolicy for RefutationSink {
    type ProofClauses = crate::engine::sat::certificate::ProofIds;
}

impl TransientCertificateSink for RefutationSink {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = true;
    const PLACED_PROPAGATION: bool = false;

    fn wants_rup(&self) -> bool {
        true
    }

    /// An active clause's id; a seed the search deleted is issued again,
    /// under a new id.
    fn accepted_clause(&self, clause: &[SatLiteral]) -> Option<AcceptedClauseId> {
        let clause = lits(clause);
        if let Some(&id) = self.log.borrow().by_clause.get(&clause) {
            return Some(id);
        }
        if !self.seeds.contains(&clause) {
            return None;
        }
        self.issue(clause).ok()
    }

    fn check_transient(&mut self, evidence: TransientEvidence) -> Result<(), Self::Failure> {
        let clause = lits(&evidence.clause);
        let folded;
        match evidence.payload {
            TransientPayload::Rup { hints } => {
                self.rup(&clause, &hints)?;
                folded = hints.iter().any(|id| self.log.borrow().folded.contains(id));
                let mut receipt = self.receipt.borrow_mut();
                receipt.rup += 1;
                receipt.terminal |= clause.is_empty();
                receipt.folded_terminal |= clause.is_empty() && folded;
                #[cfg(test)]
                if clause.is_empty() && folded {
                    super::boolean::pin::folded_terminal();
                }
            }
            TransientPayload::Delete { clauses } => {
                let mut log = self.log.borrow_mut();
                let mut seen = FxHashSet::default();
                for &id in clauses.iter() {
                    if !seen.insert(id) || !log.active.contains_key(&id) {
                        return Err(rejected(CertificateError::RupHintMissing));
                    }
                }
                for id in clauses.iter() {
                    if let Some(clause) = log.active.remove(id) {
                        log.folded.remove(id);
                        if log.by_clause.get(&clause) == Some(id) {
                            log.by_clause.remove(&clause);
                        }
                    }
                }
                return Ok(());
            }
            TransientPayload::Theory(_) | TransientPayload::ExactChoice(_) => {
                return Err(TransientCertificateFailure::MISSING_PAYLOAD)
            }
            TransientPayload::TrustedLearnedClause => {
                return Err(rejected(CertificateError::InvalidTrustedLearnedClause))
            }
        }
        let id = self.issue(clause)?;
        if folded {
            self.log.borrow_mut().folded.insert(id);
        }
        Ok(())
    }
}
