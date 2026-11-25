//! The theory lemmas two checked workers of one base exchange.

use std::sync::mpsc::{Receiver, SyncSender, TrySendError};

use crate::certify::{
    CertificateRule, QfUfNode, QfUfOrderedStep, QfUfTerm, SatLiteral, TermRef, TheoryPayload,
};

use super::super::hash::FxHashMap;
use super::super::ir::AtomId;
use super::super::lit::Lit;
use super::super::symmetry::MemberOrder;
use super::base::{BaseVariable, WorkerBase};

/// The most literals a shared lemma carries.
pub(crate) const MAX_SHARED_LITERALS: usize = 8;
/// The most witness steps a shared lemma carries.
pub(crate) const MAX_SHARED_STEPS: usize = 256;

/// One literal of a shared lemma: a base atom and its polarity, in no worker's numbering.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SharedLiteral {
    pub(crate) atom: AtomId,
    pub(crate) negated: bool,
}

/// A theory lemma over base atoms with the witness its producer's checker accepted. The witness
/// slots follow the clause order.
#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
pub(crate) struct SharedLemma {
    clause: Box<[SharedLiteral]>,
    witness: TheoryPayload,
}

impl SharedLemma {
    /// Returns the lemma when it is within the size bounds and its witness names original terms
    /// only: a fresh term is numbered by the checker stream that introduced it.
    pub(crate) fn new(clause: Box<[SharedLiteral]>, witness: &TheoryPayload) -> Option<Self> {
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = witness;
        let bounded =
            (1..=MAX_SHARED_LITERALS).contains(&clause.len()) && steps.len() <= MAX_SHARED_STEPS;
        let original = literals.iter().all(names_original_terms)
            && steps.iter().all(|step| match step {
                QfUfOrderedStep::Congruence { left, right, .. } => {
                    names_original_terms(left) && names_original_terms(right)
                }
                QfUfOrderedStep::EqualityTrue { node }
                | QfUfOrderedStep::EqualityFalse { node }
                | QfUfOrderedStep::EqualityArguments { node } => names_original_terms(node),
            });
        (bounded && original).then(|| Self {
            clause,
            witness: witness.clone(),
        })
    }

    pub(crate) fn clause(&self) -> &[SharedLiteral] {
        &self.clause
    }

    pub(crate) fn witness(&self) -> &TheoryPayload {
        &self.witness
    }

    pub(crate) fn into_parts(self) -> (Box<[SharedLiteral]>, TheoryPayload) {
        (self.clause, self.witness)
    }
}

fn names_original_terms(node: &QfUfNode) -> bool {
    match node {
        QfUfNode::Term(term) => matches!(term, TermRef::Original(_)),
        QfUfNode::Bool(_) => true,
        QfUfNode::Equality(sides) => sides.iter().all(|side| {
            matches!(
                side,
                QfUfTerm::Bool(_) | QfUfTerm::Term(TermRef::Original(_))
            )
        }),
    }
}

/// What became of the theory lemmas a worker offered while it had an outbox.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ExchangeCounts {
    /// Lemmas the outbox took.
    pub(crate) sent: u64,
    /// Lemmas dropped at a full outbox.
    pub(crate) full: u64,
    /// Lemmas outside the shareable class.
    pub(crate) withheld: u64,
    /// Lemmas with the literals of the lemma offered just before them.
    pub(crate) repeated: u64,
}

/// What became of the lemmas a worker took from its inbox.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ImportCounts {
    /// Lemmas the worker's checker accepted and its SAT core took.
    pub(crate) imported: u64,
    /// Lemmas not admitted: invalid witnesses, stopped submissions, or refused SAT admission.
    pub(crate) refused: u64,
    /// Lemmas over an atom the worker registered no literal for.
    pub(crate) foreign: u64,
}

/// A checked worker's side of the exchange. The default exchange shares nothing.
#[derive(Default)]
pub(crate) struct LemmaExchange {
    // Each shareable atom with the first literal the worker's encoder registered it on.
    shareable: FxHashMap<AtomId, Option<Lit>>,
    bindings: Vec<Option<(AtomId, Lit)>>,
    held: Option<SharedLemma>,
    last_offered: Option<Vec<(u32, bool)>>,
    outbox: Option<SyncSender<SharedLemma>>,
    inbox: Option<Receiver<SharedLemma>>,
    // True while the worker submits a lemma of its peer.
    importing: bool,
    counts: ExchangeCounts,
    imports: ImportCounts,
    member_order: MemberOrder,
    decides_true_first: bool,
}

impl LemmaExchange {
    /// An exchange over the base's semantic atoms that sends and takes no lemma yet.
    pub(crate) fn over(base: &WorkerBase) -> Self {
        let variables = base.variables();
        Self {
            shareable: base
                .atoms()
                .iter()
                .filter(|binding| {
                    variables[binding.literal.variable.index()] == BaseVariable::SemanticAtom
                })
                .map(|binding| (binding.atom, None))
                .collect(),
            ..Self::default()
        }
    }

    /// An exchange that sends the lemmas over the base's semantic atoms to `outbox`.
    pub(crate) fn exporting(base: &WorkerBase, outbox: SyncSender<SharedLemma>) -> Self {
        Self {
            outbox: Some(outbox),
            ..Self::over(base)
        }
    }

    /// Takes the peer's lemmas from `inbox` as well.
    pub(crate) fn with_inbox(mut self, inbox: Receiver<SharedLemma>) -> Self {
        self.inbox = Some(inbox);
        self
    }

    /// Makes the worker's check take the members of each orbit in `order`. Two workers with
    /// different orders search under restrictions that do not hold together, and still exchange
    /// lemmas: a theory lemma depends on no restriction.
    pub(crate) fn with_member_order(mut self, order: MemberOrder) -> Self {
        self.member_order = order;
        self
    }

    /// Makes the worker's search decide each variable true first, where its peer decides it
    /// false first.
    pub(crate) fn deciding_true_first(mut self) -> Self {
        self.decides_true_first = true;
        self
    }

    /// Records the first literal the worker's encoder registers a shareable atom on, and the
    /// first shareable atom it registers on a variable.
    pub(crate) fn register_atom(&mut self, atom: AtomId, literal: Lit) {
        let Some(own) = self.shareable.get_mut(&atom) else {
            return;
        };
        own.get_or_insert(literal);
        let index = literal.var().index();
        if self.bindings.len() <= index {
            self.bindings.resize(index + 1, None);
        }
        self.bindings[index].get_or_insert((atom, literal));
    }

    /// Holds the lemma of a theory-lemma rule under submission when it is in the shareable class.
    /// `clause` is the rule's clause in the worker's own numbering.
    pub(crate) fn offer(&mut self, clause: &[SatLiteral], rule: &CertificateRule) {
        self.held = None;
        let CertificateRule::TheoryLemma {
            clause: checked,
            payload,
            ..
        } = rule
        else {
            return;
        };
        if self.outbox.is_none() || self.importing {
            return;
        }
        // The SAT core submits each theory conflict twice, the second time possibly reordered.
        let mut offered: Vec<_> = clause
            .iter()
            .map(|literal| (literal.variable, literal.positive))
            .collect();
        offered.sort_unstable();
        offered.dedup();
        if self.last_offered.as_ref() == Some(&offered) {
            self.counts.repeated += 1;
            return;
        }
        self.last_offered = Some(offered);
        self.held = (checked.len() == clause.len())
            .then(|| self.shared_clause(clause))
            .flatten()
            .and_then(|clause| SharedLemma::new(clause, payload));
        if self.held.is_none() {
            self.counts.withheld += 1;
        }
    }

    /// Sends the held lemma: its checker accepted it. A full outbox drops the lemma.
    pub(crate) fn accept(&mut self) {
        let (Some(lemma), Some(outbox)) = (self.held.take(), &self.outbox) else {
            return;
        };
        match outbox.try_send(lemma) {
            Ok(()) => self.counts.sent += 1,
            Err(TrySendError::Full(_)) => self.counts.full += 1,
            Err(TrySendError::Disconnected(_)) => self.outbox = None,
        }
    }

    /// Hands the inbox to the worker's search, which takes the peer's lemmas until it ends.
    pub(crate) fn take_inbox(&mut self) -> Option<Receiver<SharedLemma>> {
        self.inbox.take()
    }

    /// The clause of a peer's lemma over the worker's own literals. A lemma over an atom the
    /// worker registered no literal for is counted foreign and has no such clause.
    pub(crate) fn own_clause(&mut self, clause: &[SharedLiteral]) -> Option<Vec<Lit>> {
        let own: Option<Vec<Lit>> = clause
            .iter()
            .map(|literal| {
                let bound = (*self.shareable.get(&literal.atom)?)?;
                Some(if literal.negated { !bound } else { bound })
            })
            .collect();
        if own.is_none() {
            self.imports.foreign += 1;
        }
        own
    }

    /// Marks the worker's next submission as a lemma of its peer, which is not sent back.
    pub(crate) fn begin_import(&mut self) {
        self.importing = true;
    }

    /// Counts a peer's lemma as imported when admitted, or refused when it was not admitted.
    pub(crate) fn end_import(&mut self, imported: bool) {
        self.importing = false;
        if imported {
            self.imports.imported += 1;
        } else {
            self.imports.refused += 1;
        }
    }

    pub(crate) fn counts(&self) -> ExchangeCounts {
        self.counts
    }

    pub(crate) fn imports(&self) -> ImportCounts {
        self.imports
    }

    pub(crate) fn member_order(&self) -> MemberOrder {
        self.member_order
    }

    pub(crate) fn decides_true_first(&self) -> bool {
        self.decides_true_first
    }

    /// The clause over base atoms, or `None` when a variable carries no shareable atom.
    fn shared_clause(&self, clause: &[SatLiteral]) -> Option<Box<[SharedLiteral]>> {
        clause
            .iter()
            .map(|literal| {
                let (atom, bound) = (*self.bindings.get(literal.variable as usize)?)?;
                Some(SharedLiteral {
                    atom,
                    negated: literal.positive == bound.is_negated(),
                })
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc::{sync_channel, Receiver, TryRecvError};
    use std::sync::Arc;

    use super::super::base::tests::captures;
    use super::*;
    use crate::certify::{AtomRef, CertificateBuilder, Literal, ScopeId};
    use crate::engine::encode::build_worker_base;
    use crate::engine::lit::Var;
    use crate::query::QuerySnapshot;
    use crate::term::Operator;

    const SCRIPT: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const c U)(declare-fun f (U) U)\
        (assert (or (= a b) (= a c)))(assert (not (= (f a) (f b))))(check-sat)";

    fn base(script: &str) -> (Arc<QuerySnapshot>, Arc<WorkerBase>) {
        let (snapshot, control) = captures(script).remove(0);
        let base = build_worker_base(snapshot.clone(), &control).unwrap();
        (snapshot, base)
    }

    /// An exporting exchange over the base whose worker numbered the base atom `i` as the
    /// variable `10 + i`, binding odd atoms to the negative literal.
    fn exporting(
        base: &WorkerBase,
        capacity: usize,
    ) -> (LemmaExchange, Receiver<SharedLemma>, Vec<AtomId>) {
        let (outbox, inbox) = sync_channel(capacity);
        let mut exchange = LemmaExchange::exporting(base, outbox);
        let atoms: Vec<_> = base.atoms().iter().map(|binding| binding.atom).collect();
        assert!(atoms.len() >= 3);
        for (index, &atom) in atoms.iter().enumerate() {
            exchange.register_atom(atom, Var(10 + index as u32).lit(index % 2 == 1));
        }
        (exchange, inbox, atoms)
    }

    fn raw(variable: u32, positive: bool) -> SatLiteral {
        SatLiteral { variable, positive }
    }

    fn witness(literals: &[QfUfNode], steps: Vec<QfUfOrderedStep>) -> TheoryPayload {
        TheoryPayload::QfUfOrderedConflict {
            literals: literals.into(),
            steps: steps.into(),
        }
    }

    fn plain_witness() -> TheoryPayload {
        witness(&[QfUfNode::Bool(true)], Vec::new())
    }

    /// A theory-lemma rule whose checked clause has `literals` literals.
    fn rule(literals: usize, payload: TheoryPayload) -> CertificateRule {
        let literal = Literal {
            atom: AtomRef::SatVariable(0),
            positive: true,
        };
        CertificateRule::TheoryLemma {
            clause: vec![literal; literals].into(),
            payload,
            scope: ScopeId::FULL,
        }
    }

    fn submit(exchange: &mut LemmaExchange, clause: &[SatLiteral], payload: TheoryPayload) {
        exchange.offer(clause, &rule(clause.len(), payload));
        exchange.accept();
    }

    fn counts(sent: u64, full: u64, withheld: u64, repeated: u64) -> ExchangeCounts {
        ExchangeCounts {
            sent,
            full,
            withheld,
            repeated,
        }
    }

    #[test]
    fn clause_crosses_as_base_atoms_with_the_polarity_of_each_literal() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, atoms) = exporting(&base, 4);
        let payload = witness(
            &[QfUfNode::Bool(true), QfUfNode::Bool(false)],
            vec![QfUfOrderedStep::EqualityTrue {
                node: QfUfNode::Bool(true),
            }],
        );
        let clause = [raw(10, true), raw(11, true), raw(10, false), raw(11, false)];
        submit(&mut exchange, &clause, payload.clone());
        let lemma = inbox.try_recv().unwrap();
        let shared = |atom, negated| SharedLiteral { atom, negated };
        assert_eq!(
            lemma.clause(),
            [
                shared(atoms[0], false),
                shared(atoms[1], true),
                shared(atoms[0], true),
                shared(atoms[1], false),
            ]
        );
        assert_eq!(lemma.witness(), &payload);
        assert_eq!(exchange.counts(), counts(1, 0, 0, 0));
        assert_eq!(inbox.try_recv(), Err(TryRecvError::Empty));
    }

    #[test]
    fn lemma_leaves_only_when_its_own_rule_is_accepted() {
        let (snapshot, base) = base(SCRIPT);
        let (mut exchange, inbox, _) = exporting(&base, 4);
        exchange.offer(&[raw(10, true)], &rule(1, plain_witness()));
        assert_eq!(inbox.try_recv(), Err(TryRecvError::Empty));
        let learned = CertificateBuilder::new(&snapshot)
            .unwrap()
            .trusted_learned_clause(Box::new([]), ScopeId::FULL);
        exchange.offer(&[raw(11, true)], &learned.rule);
        exchange.accept();
        assert_eq!(inbox.try_recv(), Err(TryRecvError::Empty));
        assert_eq!(exchange.counts(), counts(0, 0, 0, 0));
    }

    #[test]
    fn lemma_outside_the_shareable_class_is_withheld() {
        let (snapshot, base) = base(SCRIPT);
        let (_, other) = self::base(SCRIPT);
        let (mut exchange, inbox, _) = exporting(&base, 64);
        exchange.register_atom(other.atoms()[0].atom, Var(40).pos());
        let fresh = TermRef::Fresh(
            CertificateBuilder::new(&snapshot)
                .unwrap()
                .fresh_term(
                    snapshot.bool_sort(),
                    Operator::BoolConst(true),
                    Box::new([]),
                )
                .0,
        );
        let named = QfUfNode::Term(fresh);
        let plain = QfUfNode::Bool(true);
        let step = |step| witness(&[plain], vec![step]);
        let true_step = QfUfOrderedStep::EqualityTrue { node: plain };
        let withheld = [
            (vec![raw(99, true)], plain_witness()),
            (vec![raw(40, true)], plain_witness()),
            (Vec::new(), plain_witness()),
            (vec![raw(10, true); 9], plain_witness()),
            (
                vec![raw(11, true)],
                witness(&[plain], vec![true_step.clone(); MAX_SHARED_STEPS + 1]),
            ),
            (vec![raw(12, true)], witness(&[named], Vec::new())),
            (
                vec![raw(10, false)],
                witness(
                    &[QfUfNode::Equality([
                        QfUfTerm::Bool(true),
                        QfUfTerm::Term(fresh),
                    ])],
                    Vec::new(),
                ),
            ),
            (
                vec![raw(11, false)],
                step(QfUfOrderedStep::Congruence {
                    left: named,
                    right: plain,
                    swapped: false,
                }),
            ),
            (
                vec![raw(12, false)],
                step(QfUfOrderedStep::Congruence {
                    left: plain,
                    right: named,
                    swapped: false,
                }),
            ),
            (
                vec![raw(10, true), raw(11, true)],
                step(QfUfOrderedStep::EqualityTrue { node: named }),
            ),
            (
                vec![raw(10, true), raw(12, true)],
                step(QfUfOrderedStep::EqualityFalse { node: named }),
            ),
            (
                vec![raw(11, true), raw(12, true)],
                step(QfUfOrderedStep::EqualityArguments { node: named }),
            ),
        ];
        for (index, (clause, payload)) in withheld.into_iter().enumerate() {
            submit(&mut exchange, &clause, payload);
            assert_eq!(
                exchange.counts(),
                counts(0, 0, index as u64 + 1, 0),
                "{index}"
            );
        }
        // The projection dropped a literal: the witness slots no longer follow the raw clause.
        exchange.offer(&[raw(10, true), raw(11, false)], &rule(1, plain_witness()));
        exchange.accept();
        assert_eq!(exchange.counts(), counts(0, 0, 13, 0));
        assert_eq!(inbox.try_recv(), Err(TryRecvError::Empty));
        // The bounds are inclusive.
        submit(
            &mut exchange,
            &[raw(10, true); MAX_SHARED_LITERALS],
            witness(&[plain], vec![true_step; MAX_SHARED_STEPS]),
        );
        assert_eq!(exchange.counts(), counts(1, 0, 13, 0));
        assert_eq!(
            inbox.try_recv().unwrap().clause().len(),
            MAX_SHARED_LITERALS
        );
    }

    #[test]
    fn second_submission_of_a_conflict_is_not_exported_again() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, _) = exporting(&base, 8);
        submit(
            &mut exchange,
            &[raw(10, true), raw(11, false)],
            plain_witness(),
        );
        submit(
            &mut exchange,
            &[raw(11, false), raw(10, true), raw(11, false)],
            plain_witness(),
        );
        assert_eq!(exchange.counts(), counts(1, 0, 0, 1));
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        submit(
            &mut exchange,
            &[raw(10, true), raw(11, false)],
            plain_witness(),
        );
        assert_eq!(exchange.counts(), counts(3, 0, 0, 1));
        assert_eq!(inbox.try_iter().count(), 3);
    }

    #[test]
    fn full_outbox_drops_the_lemma_without_blocking() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, atoms) = exporting(&base, 1);
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        submit(&mut exchange, &[raw(11, true)], plain_witness());
        assert_eq!(exchange.counts(), counts(1, 1, 0, 0));
        assert_eq!(inbox.try_recv().unwrap().clause()[0].atom, atoms[0]);
        assert_eq!(inbox.try_recv(), Err(TryRecvError::Empty));
        submit(&mut exchange, &[raw(12, true)], plain_witness());
        assert_eq!(exchange.counts(), counts(2, 1, 0, 0));
    }

    #[test]
    fn closed_inbox_ends_the_export() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, _) = exporting(&base, 1);
        drop(inbox);
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        submit(&mut exchange, &[raw(99, true)], plain_witness());
        submit(&mut exchange, &[raw(99, true)], plain_witness());
        assert_eq!(exchange.counts(), counts(0, 0, 0, 0));
    }

    #[test]
    fn default_exchange_shares_nothing() {
        let (_, base) = base(SCRIPT);
        let mut exchange = LemmaExchange::default();
        exchange.register_atom(base.atoms()[0].atom, Var(10).pos());
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        assert_eq!(exchange.counts(), counts(0, 0, 0, 0));
    }

    #[test]
    fn first_atom_registered_on_a_variable_names_it() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, atoms) = exporting(&base, 1);
        exchange.register_atom(atoms[2], Var(10).lit(true));
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        assert_eq!(
            inbox.try_recv().unwrap().clause(),
            [SharedLiteral {
                atom: atoms[0],
                negated: false,
            }]
        );
    }

    #[test]
    fn atom_of_a_constant_variable_is_not_shareable() {
        let (_, base) = base(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)\
            (declare-const p Bool)\
            (assert (or (= a a) p))(assert (not (= (f a) (f b))))(check-sat)",
        );
        let (mut exchange, inbox, atoms) = exporting(&base, 4);
        let constant = base
            .atoms()
            .iter()
            .position(|binding| {
                base.variables()[binding.literal.variable.index()] == BaseVariable::Constant
            })
            .unwrap();
        let semantic = (constant + 1) % atoms.len();
        submit(
            &mut exchange,
            &[raw(10 + constant as u32, true)],
            plain_witness(),
        );
        submit(
            &mut exchange,
            &[raw(10 + semantic as u32, true)],
            plain_witness(),
        );
        assert_eq!(exchange.counts(), counts(1, 0, 1, 0));
        assert_eq!(inbox.try_recv().unwrap().clause()[0].atom, atoms[semantic]);
    }

    fn shared(atom: AtomId, negated: bool) -> SharedLiteral {
        SharedLiteral { atom, negated }
    }

    fn imports(imported: u64, refused: u64, foreign: u64) -> ImportCounts {
        ImportCounts {
            imported,
            refused,
            foreign,
        }
    }

    #[test]
    fn peers_clause_maps_to_the_workers_own_literals() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, _inbox, atoms) = exporting(&base, 4);
        let clause = [
            shared(atoms[0], false),
            shared(atoms[0], true),
            shared(atoms[1], false),
            shared(atoms[1], true),
        ];
        let own = [
            Var(10).lit(false),
            Var(10).lit(true),
            Var(11).lit(true),
            Var(11).lit(false),
        ];
        assert_eq!(exchange.own_clause(&clause), Some(own.to_vec()));
        assert_eq!(exchange.imports(), ImportCounts::default());
    }

    #[test]
    fn exported_clause_maps_back_in_a_worker_with_another_numbering() {
        let (_, base) = base(SCRIPT);
        let (mut sender, inbox, atoms) = exporting(&base, 4);
        let clause = [raw(10, false), raw(11, false), raw(12, true)];
        submit(&mut sender, &clause, plain_witness());
        let lemma = inbox.try_recv().unwrap();
        let mut receiver = LemmaExchange::over(&base);
        for (index, &atom) in atoms.iter().enumerate() {
            receiver.register_atom(atom, Var(40 - index as u32).lit(index % 2 == 0));
        }
        // The sender's clause says: not atom 0, atom 1, atom 2.
        let own = [Var(40).lit(false), Var(39).lit(false), Var(38).lit(true)];
        assert_eq!(receiver.own_clause(lemma.clause()), Some(own.to_vec()));
    }

    #[test]
    fn clause_over_an_atom_the_worker_registered_no_literal_for_is_foreign() {
        let (_, base) = base(SCRIPT);
        let atoms: Vec<_> = base.atoms().iter().map(|binding| binding.atom).collect();
        let mut exchange = LemmaExchange::over(&base);
        exchange.register_atom(atoms[0], Var(10).lit(false));
        let clause = [shared(atoms[0], false), shared(atoms[1], false)];
        assert_eq!(exchange.own_clause(&clause), None);
        assert_eq!(exchange.imports(), imports(0, 0, 1));
        assert_eq!(
            exchange.own_clause(&clause[..1]),
            Some(vec![Var(10).lit(false)])
        );
        assert_eq!(exchange.imports(), imports(0, 0, 1));
    }

    #[test]
    fn atom_of_a_constant_variable_has_no_literal_of_the_worker() {
        let (_, base) = base(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)\
            (declare-const p Bool)\
            (assert (or (= a a) p))(assert (not (= (f a) (f b))))(check-sat)",
        );
        let (mut exchange, _inbox, atoms) = exporting(&base, 4);
        let constant = base
            .atoms()
            .iter()
            .position(|binding| {
                base.variables()[binding.literal.variable.index()] == BaseVariable::Constant
            })
            .unwrap();
        assert_eq!(exchange.own_clause(&[shared(atoms[constant], false)]), None);
        assert_eq!(exchange.imports(), imports(0, 0, 1));
    }

    #[test]
    fn atom_keeps_the_first_literal_it_is_registered_on() {
        let (_, base) = base(SCRIPT);
        let atom = base.atoms()[0].atom;
        let mut exchange = LemmaExchange::over(&base);
        exchange.register_atom(atom, Var(10).lit(false));
        exchange.register_atom(atom, Var(20).lit(true));
        assert_eq!(
            exchange.own_clause(&[shared(atom, true)]),
            Some(vec![Var(10).lit(true)])
        );
    }

    #[test]
    fn lemma_under_import_is_not_sent_back() {
        let (_, base) = base(SCRIPT);
        let (mut exchange, inbox, _) = exporting(&base, 4);
        exchange.begin_import();
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        assert_eq!(exchange.counts(), ExchangeCounts::default());
        assert_eq!(inbox.try_recv().unwrap_err(), TryRecvError::Empty);
        exchange.end_import(true);
        assert_eq!(exchange.imports(), imports(1, 0, 0));
        // The worker's own lemma with the same literals is sent: the import left the export alone.
        submit(&mut exchange, &[raw(10, true)], plain_witness());
        assert_eq!(exchange.counts(), counts(1, 0, 0, 0));
        exchange.end_import(false);
        assert_eq!(exchange.imports(), imports(1, 1, 0));
    }

    #[test]
    fn inbox_is_handed_to_one_search() {
        let (_, base) = base(SCRIPT);
        let (mut sender, sent, _) = exporting(&base, 4);
        submit(&mut sender, &[raw(10, true)], plain_witness());
        let (outbox, inbox) = sync_channel(1);
        outbox.try_send(sent.try_recv().unwrap()).unwrap();
        let mut exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let taken = exchange.take_inbox().unwrap();
        assert_eq!(taken.try_recv().unwrap().into_parts().1, plain_witness());
        assert!(exchange.take_inbox().is_none());
        assert!(LemmaExchange::default().take_inbox().is_none());
    }

    #[test]
    fn exchange_with_its_inbox_moves_to_a_worker_thread() {
        let (_, base) = base(SCRIPT);
        let (_outbox, inbox) = sync_channel(1);
        let mut exchange = LemmaExchange::over(&base).with_inbox(inbox);
        let taken = std::thread::scope(|scope| {
            scope
                .spawn(move || exchange.take_inbox().is_some())
                .join()
                .unwrap()
        });
        assert!(taken);
    }
}
