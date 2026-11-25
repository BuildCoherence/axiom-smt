use super::*;
use crate::certify::QfUfOrderedStep;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum LiteralAtomKey {
    Original((u64, u64, u64, u32)),
    FreshTerm(u32),
    SatVariable(u32),
    FreshAtom(u32),
}

type LiteralKey = (LiteralAtomKey, bool);
type LiteralNodes = Vec<(LiteralKey, QfUfNode)>;

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum EventNodeKey {
    Term(TermKey),
    Bool(bool),
    Equality([TermKey; 2]),
}

fn event_node_key(node: QfUfNode) -> EventNodeKey {
    match node {
        QfUfNode::Term(term) => EventNodeKey::Term(QfUfTerm::Term(term).into()),
        QfUfNode::Bool(value) => EventNodeKey::Bool(value),
        QfUfNode::Equality(terms) => EventNodeKey::Equality(terms.map(TermKey::from)),
    }
}

fn literal_key(literal: &Literal) -> LiteralKey {
    let atom = match literal.atom {
        AtomRef::Term(TermRef::Original(term)) => LiteralAtomKey::Original(term.identity_key()),
        AtomRef::Term(TermRef::Fresh(term)) => LiteralAtomKey::FreshTerm(term.index()),
        AtomRef::SatVariable(variable) => LiteralAtomKey::SatVariable(variable),
        AtomRef::Fresh(atom) => LiteralAtomKey::FreshAtom(atom.index()),
    };
    (atom, literal.positive)
}

fn canonical_nodes(clause: &Clause, literals: &[QfUfNode]) -> Option<LiteralNodes> {
    if clause.len() != literals.len() {
        return None;
    }
    let mut nodes: LiteralNodes = clause
        .iter()
        .map(literal_key)
        .zip(literals.iter().copied())
        .collect();
    nodes.sort_unstable_by_key(|pair| (pair.0, event_node_key(pair.1)));
    nodes.dedup();
    Some(nodes)
}

pub(super) struct EventProof {
    nodes: LiteralNodes,
    steps: Box<[QfUfOrderedStep]>,
    scope: ScopeId,
}

impl EventProof {
    pub(super) fn new(
        clause: &Clause,
        literals: &[QfUfNode],
        steps: &[QfUfOrderedStep],
        scope: ScopeId,
    ) -> Option<Self> {
        Some(Self {
            nodes: canonical_nodes(clause, literals)?,
            steps: steps.into(),
            scope,
        })
    }

    #[cfg(test)]
    pub(super) fn payload_for_clause(&self, clause: &Clause) -> Option<TheoryPayload> {
        let literals = clause
            .iter()
            .map(|literal| {
                let key = literal_key(literal);
                self.nodes
                    .iter()
                    .find(|pair| pair.0 == key)
                    .map(|pair| pair.1)
            })
            .collect::<Option<Box<[_]>>>()?;
        if canonical_nodes(clause, &literals)? != self.nodes {
            return None;
        }
        Some(TheoryPayload::QfUfOrderedConflict {
            literals,
            steps: self.steps.clone(),
        })
    }

    pub(super) fn matches(
        &self,
        clause: &Clause,
        literals: &[QfUfNode],
        steps: &[QfUfOrderedStep],
        scope: ScopeId,
    ) -> bool {
        self.scope == scope
            && self.steps.as_ref() == steps
            && canonical_nodes(clause, literals).is_some_and(|nodes| nodes == self.nodes)
    }
}

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum TermKey {
    Original((u64, u64, u64, u32)),
    Fresh(u32),
    Bool(bool),
    Semantic(usize),
}

impl From<QfUfTerm> for TermKey {
    fn from(term: QfUfTerm) -> Self {
        match term {
            QfUfTerm::Term(TermRef::Original(term)) => Self::Original(term.identity_key()),
            QfUfTerm::Term(TermRef::Fresh(term)) => Self::Fresh(term.index()),
            QfUfTerm::Bool(value) => Self::Bool(value),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum NodeKey {
    Original(u32),
    Fresh(u32),
    Bool(bool),
    Semantic(usize),
    Equality([EqualityTermKey; 2]),
    /// An equality term that carries a checked literal: one node under both identities.
    AliasedEquality([EqualityTermKey; 2], usize),
}

#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum EqualityTermKey {
    Original(u32),
    Fresh(u32),
    Bool(bool),
    Semantic(usize),
}

#[derive(Clone, Copy, Default)]
struct Slot {
    epoch: u64,
    index: usize,
}

#[derive(Default)]
pub(super) struct Closure {
    originals: Vec<Slot>,
    semantic: Vec<Slot>,
    fresh: Vec<Slot>,
    booleans: [Slot; 2],
    equalities: HashMap<[EqualityTermKey; 2], Slot>,
    parents: Vec<usize>,
    sizes: Vec<usize>,
    disequalities: Vec<(QfUfNode, QfUfNode)>,
    epoch: u64,
}

impl Closure {
    fn begin(&mut self) {
        self.parents.clear();
        self.sizes.clear();
        self.disequalities.clear();
        self.equalities.clear();
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.originals.fill(Slot::default());
            self.semantic.fill(Slot::default());
            self.fresh.fill(Slot::default());
            self.booleans.fill(Slot::default());
            self.epoch = 1;
        }
    }

    fn index(
        &mut self,
        checker: &CertificateChecker<'_>,
        node: QfUfNode,
    ) -> Result<usize, CertificateError> {
        let term_index = match node {
            QfUfNode::Term(TermRef::Original(term)) => {
                let id = checker
                    .snapshot
                    .term_table()
                    .find(term)
                    .ok_or(CertificateError::InvalidQfUfWitness)? as usize;
                if let Some(slot) = self.originals.get(id).filter(|s| s.epoch == self.epoch) {
                    return Ok(slot.index);
                }
                Some((true, id))
            }
            QfUfNode::Term(TermRef::Fresh(term)) => {
                let id = term.index() as usize;
                if checker
                    .fresh_terms
                    .get(id)
                    .and_then(Option::as_ref)
                    .is_none()
                {
                    return Err(CertificateError::InvalidQfUfWitness);
                }
                if let Some(slot) = self.fresh.get(id).filter(|s| s.epoch == self.epoch) {
                    return Ok(slot.index);
                }
                Some((false, id))
            }
            _ => None,
        };
        let index = self.node(checker.ordered_node_key(node, term_index)?);
        if let Some((original, id)) = term_index {
            let slots = if original {
                &mut self.originals
            } else {
                &mut self.fresh
            };
            if slots.len() <= id {
                slots.resize(id + 1, Slot::default());
            }
            slots[id] = Slot {
                epoch: self.epoch,
                index,
            };
        }
        Ok(index)
    }

    fn node(&mut self, key: NodeKey) -> usize {
        let slot = match key {
            NodeKey::AliasedEquality(arguments, literal) => {
                let equality = self.node(NodeKey::Equality(arguments));
                let literal = self.node(NodeKey::Semantic(literal));
                self.union(equality, literal);
                return equality;
            }
            NodeKey::Equality(key) => self.equalities.entry(key).or_default(),
            NodeKey::Semantic(id) => {
                if self.semantic.len() <= id {
                    self.semantic.resize(id + 1, Slot::default());
                }
                &mut self.semantic[id]
            }
            NodeKey::Original(id) => {
                let id = id as usize;
                if self.originals.len() <= id {
                    self.originals.resize(id + 1, Slot::default());
                }
                &mut self.originals[id]
            }
            NodeKey::Fresh(id) => {
                let id = id as usize;
                if self.fresh.len() <= id {
                    self.fresh.resize(id + 1, Slot::default());
                }
                &mut self.fresh[id]
            }
            NodeKey::Bool(value) => &mut self.booleans[usize::from(value)],
        };
        if slot.epoch != self.epoch {
            slot.epoch = self.epoch;
            slot.index = self.parents.len();
            self.parents.push(slot.index);
            self.sizes.push(1);
        }
        slot.index
    }

    fn root(&mut self, mut index: usize) -> usize {
        while self.parents[index] != index {
            self.parents[index] = self.parents[self.parents[index]];
            index = self.parents[index];
        }
        index
    }

    fn equal(
        &mut self,
        checker: &CertificateChecker<'_>,
        a: QfUfNode,
        b: QfUfNode,
    ) -> Result<bool, CertificateError> {
        let a = self.index(checker, a)?;
        let b = self.index(checker, b)?;
        Ok(self.root(a) == self.root(b))
    }

    fn merge(
        &mut self,
        checker: &CertificateChecker<'_>,
        a: QfUfNode,
        b: QfUfNode,
    ) -> Result<(), CertificateError> {
        let a = self.index(checker, a)?;
        let b = self.index(checker, b)?;
        self.union(a, b);
        Ok(())
    }

    fn union(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        if self.sizes[a] < self.sizes[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.parents[b] = a;
        self.sizes[a] += self.sizes[b];
    }
}

impl TermArguments<'_> {
    fn qf_uf_node(&self, checker: &CertificateChecker<'_>, index: usize) -> Option<QfUfNode> {
        match self {
            Self::Original(table, arguments) => {
                let data = table.node(*arguments.get(index)?);
                Some(match data.operator {
                    Operator::BoolConst(value) => QfUfNode::Bool(value),
                    _ => QfUfNode::Term(TermRef::Original(data.term)),
                })
            }
            Self::Fresh(_) | Self::Scratch(_) => checker.qf_uf_node(self.get(index)?),
        }
    }
}

impl CertificateChecker<'_> {
    #[cfg(test)]
    pub(super) fn recheck_qf_uf_ordered(
        &mut self,
        clause: &Clause,
        literals: &[QfUfNode],
        steps: &[QfUfOrderedStep],
    ) {
        let mut closure = Closure::default();
        closure.begin();
        assert_eq!(
            self.check_qf_uf_ordered_with(clause, literals, steps, &mut closure),
            Ok(())
        );
        self.ordered_rechecks += 1;
    }

    fn ordered_node_key(
        &self,
        node: QfUfNode,
        term_index: Option<(bool, usize)>,
    ) -> Result<NodeKey, CertificateError> {
        if matches!(node, QfUfNode::Term(_)) {
            let semantic = self.semantic_terms.borrow();
            let (original, id) = term_index.ok_or(CertificateError::InvalidQfUfWitness)?;
            if let Some((epoch, key)) = semantic.ordered_nodes.get_index(original, id) {
                if epoch == semantic.normalization_epoch {
                    return Ok(key);
                }
            }
        }
        let key = self.classify_ordered_node(node)?;
        if matches!(node, QfUfNode::Term(_)) {
            let mut semantic = self.semantic_terms.borrow_mut();
            let epoch = semantic.normalization_epoch;
            let (original, id) = term_index.ok_or(CertificateError::InvalidQfUfWitness)?;
            semantic
                .ordered_nodes
                .insert_index(original, id, (epoch, key));
        }
        Ok(key)
    }

    fn classify_ordered_node(&self, node: QfUfNode) -> Result<NodeKey, CertificateError> {
        let node = match node {
            QfUfNode::Term(term) => self.normalized_qf_uf_node(term)?,
            _ => node,
        };
        let mut literal = None;
        let arguments = match node {
            QfUfNode::Equality(args) => Some([args[0].into(), args[1].into()]),
            QfUfNode::Term(term) => {
                let data = self
                    .term_data(term)
                    .ok_or(CertificateError::InvalidQfUfWitness)?;
                if data.operator == Operator::Equal && data.arguments.len() == 2 {
                    if let TermKey::Semantic(id) = self.ordered_term_key(term)? {
                        literal = Some(id);
                    }
                    Some([
                        self.qf_uf_node(data.arguments.get(0).unwrap())
                            .ok_or(CertificateError::InvalidQfUfWitness)?,
                        self.qf_uf_node(data.arguments.get(1).unwrap())
                            .ok_or(CertificateError::InvalidQfUfWitness)?,
                    ])
                } else {
                    None
                }
            }
            QfUfNode::Bool(_) => None,
        };
        if let Some(arguments) = arguments {
            let key = arguments.map(|node| {
                if let QfUfNode::Term(term) = node {
                    return self.ordered_term_key(term).map(|key| match key {
                        // ordered_term_key authenticates the original against this snapshot.
                        TermKey::Original(identity) => EqualityTermKey::Original(identity.3),
                        TermKey::Fresh(id) => EqualityTermKey::Fresh(id),
                        TermKey::Bool(value) => EqualityTermKey::Bool(value),
                        TermKey::Semantic(id) => EqualityTermKey::Semantic(id),
                    });
                }
                QfUfTerm::try_from(node)
                    .map(|term| match term {
                        QfUfTerm::Bool(value) => EqualityTermKey::Bool(value),
                        QfUfTerm::Term(_) => unreachable!(),
                    })
                    .map_err(|_| CertificateError::InvalidQfUfWitness)
            });
            let [left, right] = key;
            let mut key = [left?, right?];
            key.sort_unstable();
            return Ok(match literal {
                Some(literal) => NodeKey::AliasedEquality(key, literal),
                None => NodeKey::Equality(key),
            });
        }
        match node {
            QfUfNode::Term(term)
                if self.term_data(term).unwrap().sort != self.snapshot.bool_sort()
                    || self
                        .sat_variables
                        .get(&term)
                        .is_some_and(|lit| lit.variable != 0) =>
            {
                let TermKey::Semantic(id) = self.ordered_term_key(term)? else {
                    return Err(CertificateError::InvalidQfUfWitness);
                };
                Ok(NodeKey::Semantic(id))
            }
            QfUfNode::Term(TermRef::Original(term)) => self
                .snapshot
                .term_table()
                .find(term)
                .map(NodeKey::Original)
                .ok_or(CertificateError::InvalidQfUfWitness),
            QfUfNode::Term(TermRef::Fresh(term)) => {
                if self
                    .fresh_terms
                    .get(term.index() as usize)
                    .and_then(Option::as_ref)
                    .is_none()
                {
                    return Err(CertificateError::InvalidQfUfWitness);
                }
                Ok(NodeKey::Fresh(term.index()))
            }
            QfUfNode::Bool(value) => Ok(NodeKey::Bool(value)),
            QfUfNode::Equality(_) => unreachable!(),
        }
    }

    #[cfg(any(test, all(feature = "certify", feature = "test-panic-injection")))]
    pub(crate) fn inconsistent_ordered_congruence(&self) -> Option<QfUfOrderedStep> {
        let table = self.snapshot.term_table();
        let mut applications = Vec::new();
        for id in 0..table.query_len() as u32 {
            let data = table.node(id);
            let Operator::Apply(declaration) = data.operator else {
                continue;
            };
            let [argument] = table.args(id) else {
                continue;
            };
            let Operator::BoolConst(value) = table.node(*argument).operator else {
                continue;
            };
            for &(prior_declaration, prior_value, prior_term) in &applications {
                if declaration == prior_declaration && value != prior_value {
                    return Some(QfUfOrderedStep::Congruence {
                        left: QfUfNode::Term(TermRef::Original(prior_term)),
                        right: QfUfNode::Term(TermRef::Original(data.term)),
                        swapped: false,
                    });
                }
            }
            applications.push((declaration, value, data.term));
        }
        None
    }

    fn ordered_equality_arguments(
        &self,
        node: QfUfNode,
    ) -> Result<[QfUfNode; 2], CertificateError> {
        let args = match node {
            QfUfNode::Equality(args) => [args[0].into(), args[1].into()],
            QfUfNode::Term(term) => {
                let data = self
                    .term_data(term)
                    .ok_or(CertificateError::InvalidQfUfWitness)?;
                if data.operator != Operator::Equal || data.arguments.len() != 2 {
                    return Err(CertificateError::InvalidQfUfWitness);
                }
                [
                    self.qf_uf_node(data.arguments.get(0).unwrap())
                        .ok_or(CertificateError::InvalidQfUfWitness)?,
                    self.qf_uf_node(data.arguments.get(1).unwrap())
                        .ok_or(CertificateError::InvalidQfUfWitness)?,
                ]
            }
            _ => return Err(CertificateError::InvalidQfUfWitness),
        };
        if !self.valid_qf_uf_target((args[0], args[1])) {
            return Err(CertificateError::InvalidQfUfWitness);
        }
        Ok(args)
    }

    pub(super) fn check_qf_uf_ordered(
        &mut self,
        clause: &Clause,
        literals: &[QfUfNode],
        steps: &[QfUfOrderedStep],
    ) -> Result<(), CertificateError> {
        #[cfg(test)]
        {
            self.ordered_checks += 1;
        }
        let mut closure = std::mem::take(&mut self.ordered_closure);
        closure.begin();
        let result = self.check_qf_uf_ordered_with(clause, literals, steps, &mut closure);
        self.ordered_closure = closure;
        result
    }

    fn ordered_congruence_arguments(
        &self,
        left: QfUfNode,
        right: QfUfNode,
        swapped: bool,
    ) -> Result<Option<(TermArguments<'_>, TermArguments<'_>)>, CertificateError> {
        let (QfUfNode::Term(left), QfUfNode::Term(right)) = (left, right) else {
            return Ok(None);
        };
        if swapped {
            return Ok(None);
        }
        let left = self
            .term_data(left)
            .ok_or(CertificateError::InvalidQfUfWitness)?;
        let left = if left.operator == Operator::Equal {
            match self.congruence_application(left) {
                Ok(application) => application,
                Err(_) => return Ok(None),
            }
        } else {
            left
        };
        let right = self
            .term_data(right)
            .ok_or(CertificateError::InvalidQfUfWitness)?;
        self.congruence_arguments(left, right).map(Some)
    }

    fn check_qf_uf_ordered_with(
        &self,
        clause: &Clause,
        literals: &[QfUfNode],
        steps: &[QfUfOrderedStep],
        closure: &mut Closure,
    ) -> Result<(), CertificateError> {
        if literals.len() != clause.len() {
            return Err(CertificateError::InvalidQfUfWitness);
        }
        for (slot, &node) in literals.iter().enumerate() {
            let (left, right) = self.qf_uf_literal_value(clause, slot as u32, node)?;
            if !self.valid_qf_uf_target((left, right)) {
                return Err(CertificateError::InvalidQfUfWitness);
            }
            closure.merge(self, left, right)?;
            if let Ok([a, b]) = self.ordered_equality_arguments(node) {
                if right == QfUfNode::Bool(true) {
                    closure.merge(self, a, b)?;
                } else {
                    closure.disequalities.push((a, b));
                }
            }
        }
        for step in steps {
            let (a, b) = match *step {
                QfUfOrderedStep::Congruence {
                    left,
                    right,
                    swapped,
                } => {
                    if let Some((xs, ys)) =
                        self.ordered_congruence_arguments(left, right, swapped)?
                    {
                        for i in 0..xs.len() {
                            let x = xs
                                .qf_uf_node(self, i)
                                .ok_or(CertificateError::InvalidQfUfWitness)?;
                            let y = ys
                                .qf_uf_node(self, i)
                                .ok_or(CertificateError::InvalidQfUfWitness)?;
                            if !closure.equal(self, x, y)? {
                                return Err(CertificateError::InvalidQfUfWitness);
                            }
                        }
                    } else {
                        let xs = self.ordered_equality_arguments(left)?;
                        let ys = self.ordered_equality_arguments(right)?;
                        for i in 0..2 {
                            if !closure.equal(self, xs[i], ys[if swapped { 1 - i } else { i }])? {
                                return Err(CertificateError::InvalidQfUfWitness);
                            }
                        }
                    }
                    (left, right)
                }
                QfUfOrderedStep::EqualityTrue { node } => {
                    let [a, b] = self.ordered_equality_arguments(node)?;
                    if !closure.equal(self, a, b)? {
                        return Err(CertificateError::InvalidQfUfWitness);
                    }
                    (node, QfUfNode::Bool(true))
                }
                QfUfOrderedStep::EqualityFalse { node } => {
                    let [a, b] = self.ordered_equality_arguments(node)?;
                    if !(closure.equal(self, a, QfUfNode::Bool(true))?
                        && closure.equal(self, b, QfUfNode::Bool(false))?
                        || closure.equal(self, b, QfUfNode::Bool(true))?
                            && closure.equal(self, a, QfUfNode::Bool(false))?)
                    {
                        return Err(CertificateError::InvalidQfUfWitness);
                    }
                    (node, QfUfNode::Bool(false))
                }
                QfUfOrderedStep::EqualityArguments { node } => {
                    if !closure.equal(self, node, QfUfNode::Bool(true))? {
                        return Err(CertificateError::InvalidQfUfWitness);
                    }
                    let [a, b] = self.ordered_equality_arguments(node)?;
                    (a, b)
                }
            };
            if !self.valid_qf_uf_target((a, b)) {
                return Err(CertificateError::InvalidQfUfWitness);
            }
            closure.merge(self, a, b)?;
        }
        if closure.equal(self, QfUfNode::Bool(true), QfUfNode::Bool(false))? {
            return Ok(());
        }
        for i in 0..closure.disequalities.len() {
            let (a, b) = closure.disequalities[i];
            if closure.equal(self, a, b)? {
                return Ok(());
            }
        }
        Err(CertificateError::InvalidQfUfWitness)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;

    #[test]
    fn ordered_public_fresh_equality_endpoint_namespace() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let pd = session.declare("p", &[], bool_sort).unwrap();
        let qd = session.declare("q", &[], bool_sort).unwrap();
        let rd = session.declare("r", &[], bool_sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        let r = session.apply(rd, &[]).unwrap();
        let pr = session.construct(Operator::Equal, &[p, r]).unwrap();
        let qr = session.construct(Operator::Equal, &[q, r]).unwrap();
        for equality in [pr, qr] {
            let negated = session.construct(Operator::Not, &[equality]).unwrap();
            let tautology = session
                .construct(Operator::Or, &[equality, negated])
                .unwrap();
            session.assert(tautology, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = crate::certify::handoff::CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Lemma,
        )
        .unwrap();
        let (fresh_q, step) = builder.fresh_term(bool_sort, Operator::Apply(qd), Box::new([]));
        assert!(matches!(
            checker.submit(step),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(snapshot.term_table().find(p), Some(0));
        assert_eq!(fresh_q.index(), 0);
        let (fresh_qr, step) = builder.fresh_term(
            bool_sort,
            Operator::Equal,
            vec![TermRef::Fresh(fresh_q), TermRef::Original(r)].into_boxed_slice(),
        );
        assert!(matches!(
            checker.submit(step),
            CertificateOutcome::Accepted(_)
        ));
        let clause = vec![
            Literal::negative(AtomRef::Term(TermRef::Original(pr))),
            Literal::positive(AtomRef::Term(TermRef::Fresh(fresh_qr))),
        ]
        .into_boxed_slice();
        let payload = TheoryPayload::QfUfOrderedConflict {
            literals: vec![
                QfUfNode::Term(TermRef::Original(pr)),
                QfUfNode::Term(TermRef::Fresh(fresh_qr)),
            ]
            .into_boxed_slice(),
            steps: Box::new([]),
        };
        assert_eq!(
            checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL)),
            CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
        );
    }

    #[test]
    fn ordered_equality_keys_preserve_unbound_boolean_identity() {
        let mut session = Session::new();
        let [p, q] = ["key-p", "key-q"].map(|name| {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let pp = session.construct(Operator::Equal, &[p, p]).unwrap();
        let pq = session.construct(Operator::Equal, &[p, q]).unwrap();
        let qp = session.construct(Operator::Equal, &[q, p]).unwrap();
        let sort = session.declare_sort("KeyU").unwrap();
        let f = session
            .declare("key-f", &[session.bool_sort()], sort)
            .unwrap();
        let fpp = session.apply(f, &[pp]).unwrap();
        let fpq = session.apply(f, &[pq]).unwrap();
        let fqp = session.apply(f, &[qp]).unwrap();
        let good = session.construct(Operator::Equal, &[fpq, fqp]).unwrap();
        let bad = session.construct(Operator::Equal, &[fpq, fpp]).unwrap();
        for root in [pp, pq, qp, good, bad] {
            session.assert(root, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new(&snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
        let node = |term| QfUfNode::Term(TermRef::Original(term));
        let clause = |left, right| {
            vec![
                Literal::negative(AtomRef::Term(TermRef::Original(left))),
                Literal::positive(AtomRef::Term(TermRef::Original(right))),
            ]
            .into_boxed_slice()
        };
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause(pp, pq), &[node(pp), node(pq)], &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
            assert_eq!(
                checker.check_qf_uf_ordered(&clause(pq, qp), &[node(pq), node(qp)], &[]),
                Ok(())
            );
            for (root, target, valid) in [(good, fqp, true), (bad, fpp, false)] {
                let clause = vec![Literal::positive(AtomRef::Term(TermRef::Original(root)))]
                    .into_boxed_slice();
                let step = QfUfOrderedStep::Congruence {
                    left: node(fpq),
                    right: node(target),
                    swapped: false,
                };
                assert_eq!(
                    checker
                        .check_qf_uf_ordered(&clause, &[node(root)], &[step])
                        .is_ok(),
                    valid
                );
            }
        }
    }

    #[test]
    fn ordered_equality_keys_match_checked_constants_without_losing_polarity() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("ConstantKeyU").unwrap();
        let declaration = session.declare("constant-key-p", &[], bool_sort).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let alias = session.construct(Operator::Not, &[falsity]).unwrap();
        let f = session
            .declare("constant-key-f", &[bool_sort], sort)
            .unwrap();
        let applications = [truth, alias, falsity].map(|value| {
            let equality = session.construct(Operator::Equal, &[p, value]).unwrap();
            session.apply(f, &[equality]).unwrap()
        });
        let [left, good, bad] = applications;
        let roots = [good, bad].map(|right| {
            let root = session.construct(Operator::Equal, &[left, right]).unwrap();
            session.assert(root, None).unwrap();
            root
        });
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p]);
        for (term, positive) in [(falsity, false), (alias, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral {
                        variable: 0,
                        positive
                    },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        let node = |term| QfUfNode::Term(TermRef::Original(term));
        for _ in 0..2 {
            for (root, right, valid) in [(roots[0], good, true), (roots[1], bad, false)] {
                let clause = vec![Literal::positive(AtomRef::Term(TermRef::Original(root)))]
                    .into_boxed_slice();
                let step = QfUfOrderedStep::Congruence {
                    left: node(left),
                    right: node(right),
                    swapped: false,
                };
                assert_eq!(
                    checker
                        .check_qf_uf_ordered(&clause, &[node(root)], &[step])
                        .is_ok(),
                    valid
                );
            }
        }
    }

    #[test]
    fn ordered_application_view_requires_checked_truth() {
        let mut session = Session::new();
        let sort = session.declare_sort("TruthViewU").unwrap();
        let declaration = session.declare("truth-view-a", &[], sort).unwrap();
        let a = session.apply(declaration, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let ite = session.construct(Operator::Ite, &[truth, a, a]).unwrap();
        let root = session.construct(Operator::Equal, &[ite, a]).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = crate::certify::handoff::CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Full,
        )
        .unwrap();
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(truth)
            })),
            CertificateOutcome::Accepted(_)
        ));
        let data = checker.term_data(TermRef::Original(ite)).unwrap();
        assert!(matches!(
            checker.congruence_application(data),
            Err(CertificateError::InvalidDefinition)
        ));
    }

    #[test]
    fn ordered_application_replay_checks_every_argument_and_swapped_flag() {
        let mut session = Session::new();
        let sort = session.declare_sort("ReplayU").unwrap();
        let mut terms = Vec::new();
        for name in ["a", "b", "c", "d"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
        }
        let [a, b, c, d] = terms.try_into().unwrap();
        let f = session
            .declare("replay-f", &[sort, sort, sort], sort)
            .unwrap();
        let g = session
            .declare("replay-g", &[sort, sort, sort], sort)
            .unwrap();
        let left = session.apply(f, &[a, c, a]).unwrap();
        let right = session.apply(f, &[b, d, b]).unwrap();
        let other = session.apply(g, &[b, d, b]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let cd = session.construct(Operator::Equal, &[c, d]).unwrap();
        let target = session.construct(Operator::Equal, &[left, right]).unwrap();
        session.assert(ab, None).unwrap();
        session.assert(cd, None).unwrap();
        session.assert(target, None).unwrap();
        let other_target = session.construct(Operator::Equal, &[left, other]).unwrap();
        session.assert(other_target, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new(&snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
        let node = |term| QfUfNode::Term(TermRef::Original(term));
        let atom = |term| AtomRef::Term(TermRef::Original(term));
        let clause = vec![
            Literal::negative(atom(ab)),
            Literal::negative(atom(cd)),
            Literal::positive(atom(target)),
        ]
        .into_boxed_slice();
        let literals = [node(ab), node(cd), node(target)];
        let step = |right, swapped| QfUfOrderedStep::Congruence {
            left: node(left),
            right: node(right),
            swapped,
        };
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause, &literals, &[step(right, false)]),
                Ok(())
            );
            for mutation in [step(right, true), step(other, false)] {
                assert_eq!(
                    checker.check_qf_uf_ordered(&clause, &literals, &[mutation]),
                    Err(CertificateError::InvalidQfUfWitness)
                );
            }
            for omitted in 0..2 {
                let reduced: Clause = clause
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &literal)| (i != omitted).then_some(literal))
                    .collect();
                let reduced_nodes: Vec<_> = literals
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &node)| (i != omitted).then_some(node))
                    .collect();
                assert_eq!(
                    checker.check_qf_uf_ordered(&reduced, &reduced_nodes, &[step(right, false)]),
                    Err(CertificateError::InvalidQfUfWitness)
                );
            }
        }
    }

    #[test]
    fn ordered_argument_views_check_constants_and_deleted_fresh_children() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("ViewU").unwrap();
        let pd = session.declare("view-p", &[], bool_sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let f = session
            .declare("view-f", &[bool_sort, bool_sort], sort)
            .unwrap();
        let original = session.apply(f, &[p, truth]).unwrap();
        let wrong = session.apply(f, &[p, falsity]).unwrap();
        session.assert(p, None).unwrap();
        let target = session
            .construct(Operator::Equal, &[original, wrong])
            .unwrap();
        session.assert(target, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new(&snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
        let mut builder = crate::certify::handoff::CertificateBuilder::new(&snapshot).unwrap();
        let (child, step) = builder.fresh_term(bool_sort, Operator::Apply(pd), Box::new([]));
        let CertificateOutcome::Accepted(child_handle) = checker.submit(step) else {
            panic!("child rejected")
        };
        let (parent, step) = builder.fresh_term(
            sort,
            Operator::Apply(f),
            vec![TermRef::Fresh(child), TermRef::Original(truth)].into_boxed_slice(),
        );
        assert!(matches!(
            checker.submit(step),
            CertificateOutcome::Accepted(_)
        ));
        let scratch = RefCell::new(vec![TermRef::Fresh(child), TermRef::Original(truth)]);
        {
            let original_data = checker.term_data(TermRef::Original(original)).unwrap();
            let wrong_data = checker.term_data(TermRef::Original(wrong)).unwrap();
            let fresh_data = checker.term_data(TermRef::Fresh(parent)).unwrap();
            assert_eq!(
                original_data.arguments.qf_uf_node(&checker, 0),
                Some(QfUfNode::Term(TermRef::Original(p)))
            );
            assert_eq!(
                original_data.arguments.qf_uf_node(&checker, 1),
                Some(QfUfNode::Bool(true))
            );
            assert_eq!(
                wrong_data.arguments.qf_uf_node(&checker, 1),
                Some(QfUfNode::Bool(false))
            );
            assert_eq!(
                fresh_data.arguments.qf_uf_node(&checker, 0),
                Some(QfUfNode::Term(TermRef::Fresh(child)))
            );
            assert_eq!(
                fresh_data.arguments.qf_uf_node(&checker, 1),
                Some(QfUfNode::Bool(true))
            );
            assert_eq!(fresh_data.arguments.qf_uf_node(&checker, 2), None);
            let arguments = TermArguments::Scratch(scratch.borrow_mut());
            assert_eq!(
                arguments.qf_uf_node(&checker, 0),
                Some(QfUfNode::Term(TermRef::Fresh(child)))
            );
            assert_eq!(
                arguments.qf_uf_node(&checker, 1),
                Some(QfUfNode::Bool(true))
            );
            assert_eq!(arguments.qf_uf_node(&checker, 2), None);
        }
        let node = |term| QfUfNode::Term(term);
        let clause = vec![
            Literal::negative(AtomRef::Term(TermRef::Original(p))),
            Literal::positive(AtomRef::Term(TermRef::Original(truth))),
        ]
        .into_boxed_slice();
        let literals = [node(TermRef::Original(p)), QfUfNode::Bool(true)];
        let steps = [
            QfUfOrderedStep::Congruence {
                left: node(TermRef::Original(p)),
                right: node(TermRef::Fresh(child)),
                swapped: false,
            },
            QfUfOrderedStep::Congruence {
                left: node(TermRef::Original(original)),
                right: node(TermRef::Fresh(parent)),
                swapped: false,
            },
        ];
        assert_eq!(
            checker.check_qf_uf_ordered(&clause, &literals, &steps),
            Ok(())
        );
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::Delete {
                steps: vec![child_handle].into_boxed_slice()
            })),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            checker
                .term_data(TermRef::Fresh(parent))
                .unwrap()
                .arguments
                .qf_uf_node(&checker, 0),
            None
        );
        {
            let arguments = TermArguments::Scratch(scratch.borrow_mut());
            assert_eq!(arguments.qf_uf_node(&checker, 0), None);
            assert_eq!(
                arguments.qf_uf_node(&checker, 1),
                Some(QfUfNode::Bool(true))
            );
        }
        assert_eq!(
            checker.check_qf_uf_ordered(&clause, &literals, &steps[1..]),
            Err(CertificateError::InvalidQfUfWitness)
        );
        let left = checker.term_data(TermRef::Original(original)).unwrap();
        let truncated = TermData {
            term: left.term,
            operator: left.operator,
            sort: left.sort,
            arguments: TermArguments::Fresh(&[]),
        };
        assert!(matches!(
            checker.congruence_arguments(left, truncated),
            Err(CertificateError::InvalidQfUfWitness)
        ));
    }

    #[test]
    fn ordered_cached_indices_reset_after_late_boolean_alias() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("CachedU").unwrap();
        let pd = session.declare("cached-p", &[], bool_sort).unwrap();
        let qd = session.declare("cached-q", &[], bool_sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let alias = session.construct(Operator::Equal, &[truth, p]).unwrap();
        let f = session.declare("cached-f", &[bool_sort], sort).unwrap();
        let fp = session.apply(f, &[p]).unwrap();
        let fa = session.apply(f, &[alias]).unwrap();
        let fq = session.apply(f, &[q]).unwrap();
        let folded = session.construct(Operator::Ite, &[q, fp, fa]).unwrap();
        let good = session.construct(Operator::Equal, &[fp, folded]).unwrap();
        let bad = session.construct(Operator::Equal, &[fp, fq]).unwrap();
        session.assert(good, None).unwrap();
        session.assert(bad, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q]);
        let clause = |root| {
            vec![Literal::positive(AtomRef::Term(TermRef::Original(root)))].into_boxed_slice()
        };
        let node = |root| [QfUfNode::Term(TermRef::Original(root))];
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause(good), &node(good), &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
        }
        for (term, variable) in [(truth, 0), (alias, 1)] {
            let step = builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(term),
                literal: SatLiteral {
                    variable,
                    positive: true,
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: Box::new([]),
                scope: ScopeId::FULL,
            });
            assert!(matches!(
                checker.submit(step),
                CertificateOutcome::Accepted(_)
            ));
        }
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause(good), &node(good), &[]),
                Ok(())
            );
            assert_eq!(
                checker.check_qf_uf_ordered(&clause(bad), &node(bad), &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
        }
    }

    #[test]
    fn ordered_cached_boolean_alias_requires_current_checked_binding() {
        for wrap in [false, true] {
            let mut session = Session::new();
            let falsity = session.bool_const(false).unwrap();
            let alias = session.construct(Operator::Not, &[falsity]).unwrap();
            session.assert(alias, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) =
                crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[]);
            let step = builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(falsity),
                literal: SatLiteral {
                    variable: 0,
                    positive: false,
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: Box::new([]),
                scope: ScopeId::FULL,
            });
            assert!(matches!(
                checker.submit(step),
                CertificateOutcome::Accepted(_)
            ));
            if wrap {
                checker.semantic_terms.get_mut().normalization_epoch = 0;
            }
            let node = [QfUfNode::Term(TermRef::Original(alias))];
            let positive =
                vec![Literal::positive(AtomRef::Term(TermRef::Original(alias)))].into_boxed_slice();
            assert_eq!(
                checker.check_qf_uf_ordered(&positive, &node, &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
            if wrap {
                checker.semantic_terms.get_mut().normalization_epoch = u64::MAX;
            }
            let step = builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(alias),
                literal: SatLiteral {
                    variable: 0,
                    positive: true,
                },
            });
            assert!(matches!(
                checker.submit(step),
                CertificateOutcome::Accepted(_)
            ));
            let negative =
                vec![Literal::negative(AtomRef::Term(TermRef::Original(alias)))].into_boxed_slice();
            for _ in 0..2 {
                assert_eq!(checker.check_qf_uf_ordered(&positive, &node, &[]), Ok(()));
                assert_eq!(
                    checker.check_qf_uf_ordered(&negative, &node, &[]),
                    Err(CertificateError::InvalidQfUfWitness)
                );
            }
        }
    }

    #[test]
    fn ordered_normalization_cache_rejects_foreign_and_deleted_nodes() {
        let mut session = Session::new();
        let pd = session
            .declare("cached-p", &[], session.bool_sort())
            .unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let qd = session
            .declare("cached-q", &[], session.bool_sort())
            .unwrap();
        let q = session.apply(qd, &[]).unwrap();
        session.assert(q, None).unwrap();
        session.assert(p, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[]);
        assert_ne!(snapshot.term_table().find(p).unwrap(), p.identity_key().3);
        for _ in 0..2 {
            for original in [p, q] {
                assert_eq!(
                    checker.normalized_qf_uf_node(TermRef::Original(original)),
                    Ok(QfUfNode::Term(TermRef::Original(original)))
                );
            }
        }
        let mut alien = Session::new();
        let ad = alien.declare("alien", &[], alien.bool_sort()).unwrap();
        let ap = alien.apply(ad, &[]).unwrap();
        assert_eq!(p.identity_key().3, ap.identity_key().3);
        assert_eq!(
            checker.normalized_qf_uf_node(TermRef::Original(ap)),
            Err(CertificateError::InvalidQfUfWitness)
        );
        let (fresh, step) = builder.fresh_term(
            snapshot.bool_sort(),
            Operator::BoolConst(true),
            Box::new([]),
        );
        let CertificateOutcome::Accepted(handle) = checker.submit(step) else {
            panic!("fresh term rejected");
        };
        for _ in 0..2 {
            assert_eq!(
                checker.normalized_qf_uf_node(TermRef::Fresh(fresh)),
                Ok(QfUfNode::Bool(true))
            );
        }
        let step = builder.step(CertificateRule::Delete {
            steps: vec![handle].into_boxed_slice(),
        });
        assert!(matches!(
            checker.submit(step),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            checker.normalized_qf_uf_node(TermRef::Fresh(fresh)),
            Err(CertificateError::InvalidQfUfWitness)
        );

        let (fresh, step) = builder.fresh_term(
            snapshot.bool_sort(),
            Operator::Not,
            Box::new([TermRef::Original(p)]),
        );
        let CertificateOutcome::Accepted(handle) = checker.submit(step) else {
            panic!("fresh negation rejected");
        };
        for _ in 0..2 {
            assert_eq!(
                checker.normalized_qf_uf_node(TermRef::Fresh(fresh)),
                Ok(QfUfNode::Term(TermRef::Fresh(fresh)))
            );
        }
        assert!(matches!(
            checker.submit(builder.step(CertificateRule::Delete {
                steps: Box::new([handle]),
            })),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            checker.normalized_qf_uf_node(TermRef::Fresh(fresh)),
            Err(CertificateError::InvalidQfUfWitness)
        );
    }

    #[test]
    fn ordered_euf_captured_equality_congruence_checks_both_arguments() {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let mut terms = Vec::new();
        for name in ["p", "q", "r", "s"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
        }
        let [p, q, r, s] = terms.try_into().unwrap();
        let eq = |session: &mut Session, a, b| session.construct(Operator::Equal, &[a, b]).unwrap();
        let pq = eq(&mut session, p, q);
        let pr = eq(&mut session, p, r);
        let qr = eq(&mut session, q, r);
        let rq = eq(&mut session, r, q);
        let qs = eq(&mut session, q, s);
        let output_sort = session.declare_sort("U").unwrap();
        let fd = session.declare("f", &[sort], output_sort).unwrap();
        let fpr = session.apply(fd, &[pr]).unwrap();
        let mut targets = Vec::new();
        for term in [qr, rq, qs] {
            let app = session.apply(fd, &[term]).unwrap();
            let target = eq(&mut session, fpr, app);
            session.assert(target, None).unwrap();
            targets.push((app, target));
        }
        session.assert(pq, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new(&snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
        let node = |t| QfUfNode::Term(TermRef::Original(t));
        let equality = |a, b| {
            QfUfNode::Equality([
                QfUfTerm::Term(TermRef::Original(a)),
                QfUfTerm::Term(TermRef::Original(b)),
            ])
        };
        let literal = |t, positive| Literal {
            atom: AtomRef::Term(TermRef::Original(t)),
            positive,
        };
        for (target, target_node, swapped, accepted) in [
            (qr, node(qr), false, true),
            (rq, node(rq), true, true),
            (qr, equality(q, r), false, true),
            (rq, equality(r, q), true, true),
            (qs, node(qs), false, false),
            (qs, equality(q, s), false, false),
            (rq, node(rq), false, false),
            (qr, node(qr), true, false),
        ] {
            let (app, outer) = targets[if target == qr {
                0
            } else if target == rq {
                1
            } else {
                2
            }];
            let clause = vec![literal(pq, false), literal(outer, true)].into_boxed_slice();
            let literals = [node(pq), node(outer)];
            let mut steps = vec![QfUfOrderedStep::Congruence {
                left: node(pr),
                right: target_node,
                swapped,
            }];
            if target_node != node(target) {
                steps.push(QfUfOrderedStep::Congruence {
                    left: target_node,
                    right: node(target),
                    swapped: false,
                });
            }
            steps.push(QfUfOrderedStep::Congruence {
                left: node(fpr),
                right: node(app),
                swapped: false,
            });
            let want = if accepted {
                Ok(())
            } else {
                Err(CertificateError::InvalidQfUfWitness)
            };
            assert_eq!(
                checker.check_qf_uf_ordered(&clause, &literals, &steps),
                want,
                "target={target:?} swapped={swapped}"
            );
            if accepted {
                let mut wrong_polarity = clause.clone();
                wrong_polarity[0].positive = true;
                assert_eq!(
                    checker.check_qf_uf_ordered(&wrong_polarity, &literals, &steps),
                    Err(CertificateError::InvalidQfUfWitness)
                );
                assert_eq!(
                    checker.check_qf_uf_ordered(&clause[1..].into(), &literals[1..], &steps),
                    Err(CertificateError::InvalidQfUfWitness)
                );
            }
        }
    }

    #[test]
    fn ordered_euf_scratch_resets_after_rejection_and_epoch_wrap() {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let pd = session.declare("p", &[], sort).unwrap();
        let qd = session.declare("q", &[], sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        let eq = session.construct(Operator::Equal, &[p, q]).unwrap();
        session.assert(eq, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let binding = CheckBinding::for_snapshot(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new(&snapshot, binding, UnsatEvidenceLevel::Lemma).unwrap();
        let node = |t| QfUfNode::Term(TermRef::Original(t));
        let atom = |t| AtomRef::Term(TermRef::Original(t));
        let good = vec![
            Literal::negative(atom(eq)),
            Literal::negative(atom(p)),
            Literal::positive(atom(q)),
        ]
        .into_boxed_slice();
        let bad = vec![Literal::negative(atom(p)), Literal::positive(atom(q))].into_boxed_slice();
        assert_eq!(
            checker.check_qf_uf_ordered(&good, &[node(eq), node(p), node(q)], &[]),
            Ok(())
        );
        for wrap in [true, false] {
            if wrap {
                checker.ordered_closure.epoch = u64::MAX;
            }
            assert_eq!(
                checker.check_qf_uf_ordered(&bad, &[node(p), node(q)], &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
            assert_eq!(
                checker.check_qf_uf_ordered(&good, &[node(eq), node(p), node(q)], &[]),
                Ok(())
            );
        }
        let mut alien = Session::new();
        let ad = alien.declare("alien", &[], alien.bool_sort()).unwrap();
        let ap = alien.apply(ad, &[]).unwrap();
        assert_eq!(p.identity_key().3, ap.identity_key().3);
        let mut closure = Closure::default();
        closure.begin();
        assert!(closure.index(&checker, node(p)).is_ok());
        assert_eq!(
            closure.index(&checker, node(ap)),
            Err(CertificateError::InvalidQfUfWitness)
        );
        let step = QfUfOrderedStep::Congruence {
            left: node(ap),
            right: node(p),
            swapped: false,
        };
        assert_eq!(
            checker.check_qf_uf_ordered(&good, &[node(eq), node(p), node(q)], &[step]),
            Err(CertificateError::InvalidQfUfWitness)
        );
        for term in [
            TermRef::Original(ap),
            TermRef::Fresh(FreshTermId::new(u32::MAX)),
        ] {
            let step = QfUfOrderedStep::EqualityArguments {
                node: QfUfNode::Equality([
                    QfUfTerm::Term(term),
                    QfUfTerm::Term(TermRef::Original(p)),
                ]),
            };
            assert_eq!(
                checker.check_qf_uf_ordered(&good, &[node(eq), node(p), node(q)], &[step]),
                Err(CertificateError::InvalidQfUfWitness)
            );
        }
        assert_eq!(
            checker.check_qf_uf_ordered(&good, &[node(eq), node(p), node(q)], &[]),
            Ok(())
        );
    }

    #[test]
    fn ordered_euf_dense_indices_separate_fresh_and_original_terms() {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let pd = session.declare("p", &[], sort).unwrap();
        let qd = session.declare("q", &[], sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        session.assert(p, None).unwrap();
        session.assert(q, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = super::super::super::handoff::CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = CertificateChecker::new(
            &snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Lemma,
        )
        .unwrap();
        let (fresh, step) = builder.fresh_term(sort, Operator::Apply(qd), Box::new([]));
        assert!(matches!(
            checker.submit(step),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(snapshot.term_table().find(p), Some(fresh.index()));
        let f = TermRef::Fresh(fresh);
        let node = |t| QfUfNode::Term(t);
        let clause = |t| {
            vec![
                Literal::negative(AtomRef::Term(TermRef::Original(t))),
                Literal::positive(AtomRef::Term(f)),
            ]
            .into_boxed_slice()
        };
        assert_eq!(
            checker.check_qf_uf_ordered(&clause(p), &[node(TermRef::Original(p)), node(f)], &[]),
            Err(CertificateError::InvalidQfUfWitness)
        );
        let step = QfUfOrderedStep::Congruence {
            left: node(TermRef::Original(q)),
            right: node(f),
            swapped: false,
        };
        assert_eq!(
            checker.check_qf_uf_ordered(
                &clause(q),
                &[node(TermRef::Original(q)), node(f)],
                &[step]
            ),
            Ok(())
        );
    }
    #[test]
    fn ordered_structural_alias_endpoints_require_checked_admission() {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("AdmissionU").unwrap();
        let declaration = session.declare("admission-p", &[], bool_sort).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let alias = session.construct(Operator::Or, &[falsity, p]).unwrap();
        let f = session.declare("admission-f", &[bool_sort], sort).unwrap();
        let fp = session.apply(f, &[p]).unwrap();
        let fa = session.apply(f, &[alias]).unwrap();
        let equality = session.construct(Operator::Equal, &[fp, fa]).unwrap();
        session.assert(equality, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) =
            crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p]);
        let node = |term| QfUfNode::Term(TermRef::Original(term));
        let clause = vec![Literal::positive(AtomRef::Term(TermRef::Original(
            equality,
        )))]
        .into_boxed_slice();
        let congruence = QfUfOrderedStep::Congruence {
            left: node(fp),
            right: node(fa),
            swapped: false,
        };
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause, &[node(equality)], &[]),
                Err(CertificateError::InvalidQfUfWitness)
            );
            assert_eq!(
                checker.check_qf_uf_ordered(
                    &clause,
                    &[node(equality)],
                    std::slice::from_ref(&congruence)
                ),
                Err(CertificateError::InvalidQfUfWitness)
            );
        }
        for (term, variable, positive) in [(falsity, 0, false), (alias, 1, true)] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        for _ in 0..2 {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause, &[node(equality)], &[]),
                Ok(())
            );
            assert_eq!(
                checker.check_qf_uf_ordered(
                    &clause,
                    &[node(equality)],
                    std::slice::from_ref(&congruence)
                ),
                Ok(())
            );
        }
    }

    #[test]
    fn ordered_boolean_aliases_require_checked_variable_and_sign() {
        for mapped in [false, true] {
            let mut s = Session::new();
            let [p, q] = ["p", "q"].map(|n| {
                let d = s.declare(n, &[], s.bool_sort()).unwrap();
                s.apply(d, &[]).unwrap()
            });
            let falsity = s.bool_const(false).unwrap();
            let alias = s.construct(Operator::Or, &[falsity, p]).unwrap();
            let np = s.construct(Operator::Not, &[p]).unwrap();
            let nnp = s.construct(Operator::Not, &[np]).unwrap();
            for root in [p, q, alias, np, nnp] {
                s.assert(root, None).unwrap();
            }
            let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) =
                crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[p, q]);
            if mapped {
                for (term, variable) in [(falsity, 0), (alias, 1)] {
                    assert!(matches!(
                        checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                            term: TermRef::Original(term),
                            literal: SatLiteral {
                                variable,
                                positive: variable != 0
                            },
                            direction: DefinitionDirection::Both,
                            auxiliaries: Box::new([]),
                            clauses: Box::new([]),
                            scope: ScopeId::FULL
                        })),
                        CertificateOutcome::Accepted(_)
                    ));
                }
                for (term, positive) in [(np, false), (nnp, true)] {
                    assert!(matches!(
                        checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                            term: TermRef::Original(term),
                            literal: SatLiteral {
                                variable: 1,
                                positive
                            }
                        })),
                        CertificateOutcome::Accepted(_)
                    ));
                }
            }
            for (target, expected) in [(alias, mapped), (nnp, mapped), (np, false), (q, false)] {
                let clause = vec![
                    Literal::negative(AtomRef::Term(TermRef::Original(p))),
                    Literal::positive(AtomRef::Term(TermRef::Original(target))),
                ]
                .into_boxed_slice();
                let nodes = [
                    QfUfNode::Term(TermRef::Original(p)),
                    QfUfNode::Term(TermRef::Original(target)),
                ];
                for _ in 0..2 {
                    assert_eq!(
                        checker.check_qf_uf_ordered(&clause, &nodes, &[]).is_ok(),
                        expected,
                        "mapped={mapped}, target={target:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn equal_application_congruence_requires_checked_positive_alias_and_equal_arguments() {
        for constant in [true, false] {
            for reversed in [false, true] {
                let mut s = Session::new();
                let u = s.declare_sort("U").unwrap();
                let [a, b] = ["a", "b"].map(|name| {
                    let d = s.declare(name, &[], u).unwrap();
                    s.apply(d, &[]).unwrap()
                });
                let f = s.declare("f", &[u], s.bool_sort()).unwrap();
                let g = s.declare("g", &[u], s.bool_sort()).unwrap();
                let fa = s.apply(f, &[a]).unwrap();
                let fb = s.apply(f, &[b]).unwrap();
                let ga = s.apply(g, &[a]).unwrap();
                let p = s.declare("p", &[], s.bool_sort()).unwrap();
                let p = s.apply(p, &[]).unwrap();
                let gate = s.construct(Operator::And, &[fa, p]).unwrap();
                let value = s.bool_const(constant).unwrap();
                let mut sides = [value, fa];
                if reversed {
                    sides.reverse();
                }
                let alias = s.construct(Operator::Equal, &sides).unwrap();
                let truth = s.bool_const(true).unwrap();
                let gate_alias = s.construct(Operator::Equal, &[truth, gate]).unwrap();
                let ab = s.construct(Operator::Equal, &[a, b]).unwrap();
                for root in [fa, fb, ga, p, gate, alias, gate_alias, ab, truth] {
                    s.assert(root, None).unwrap();
                }
                let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
                for checked in [false, true] {
                    let (mut builder, mut checker) =
                        crate::certify::unsat_tests::default_encoding_prefix(
                            &snapshot,
                            &[fa, fb, ga, p, gate],
                        );
                    let term = TermRef::Original;
                    let node = |t| QfUfNode::Term(term(t));
                    let mut constants = vec![(value, 0, constant), (truth, 0, true)];
                    constants.dedup();
                    for (t, variable, positive) in constants {
                        assert!(matches!(
                            checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                                term: term(t),
                                literal: SatLiteral { variable, positive },
                                direction: DefinitionDirection::Both,
                                auxiliaries: Box::new([]),
                                clauses: Box::new([]),
                                scope: ScopeId::FULL,
                            })),
                            CertificateOutcome::Accepted(_)
                        ));
                    }
                    if checked {
                        for (t, variable, positive) in [(alias, 1, constant), (gate_alias, 5, true)]
                        {
                            assert!(matches!(
                                checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                                    term: term(t),
                                    literal: SatLiteral { variable, positive },
                                    direction: DefinitionDirection::Both,
                                    auxiliaries: Box::new([]),
                                    clauses: Box::new([]),
                                    scope: ScopeId::FULL,
                                })),
                                CertificateOutcome::Accepted(_)
                            ));
                        }
                    }
                    for target in [fa, fb, ga, p] {
                        for swapped in [false, true] {
                            let step = QfUfOrderedStep::Congruence {
                                left: node(alias),
                                right: node(target),
                                swapped,
                            };
                            let clause = vec![
                                Literal::negative(AtomRef::Term(term(ab))),
                                Literal::negative(AtomRef::Term(term(alias))),
                                Literal::positive(AtomRef::Term(term(target))),
                            ]
                            .into_boxed_slice();
                            let result = checker.check_qf_uf_ordered(
                                &clause,
                                &[node(ab), node(alias), node(target)],
                                &[step],
                            );
                            let expected =
                                checked && constant && !swapped && [fa, fb].contains(&target);
                            assert_eq!(
                                result.is_ok(),
                                expected,
                                "{constant} {reversed} {checked} {target:?} {swapped}: {result:?}"
                            );
                        }
                    }
                    let clause = vec![
                        Literal::negative(AtomRef::Term(term(alias))),
                        Literal::positive(AtomRef::Term(term(fb))),
                    ]
                    .into_boxed_slice();
                    let step = QfUfOrderedStep::Congruence {
                        left: node(alias),
                        right: node(fb),
                        swapped: false,
                    };
                    assert_eq!(
                        checker.check_qf_uf_ordered(&clause, &[node(alias), node(fb)], &[step]),
                        Err(CertificateError::InvalidQfUfWitness)
                    );
                    assert!(checker
                        .ordered_congruence_arguments(node(gate_alias), node(gate), false)
                        .unwrap()
                        .is_none());
                    for unknown in [
                        TermRef::Fresh(FreshTermId::new(u32::MAX)),
                        TermRef::Fresh(FreshTermId::new(19)),
                    ] {
                        assert!(checker
                            .ordered_congruence_arguments(QfUfNode::Term(unknown), node(fa), false)
                            .is_err());
                    }
                    if checked && constant {
                        let (fresh, step) = builder.fresh_term(
                            s.bool_sort(),
                            Operator::Equal,
                            vec![term(truth), term(fa)].into_boxed_slice(),
                        );
                        let CertificateOutcome::Accepted(handle) = checker.submit(step) else {
                            panic!("fresh alias rejected")
                        };
                        assert!(matches!(
                            checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                                term: TermRef::Fresh(fresh),
                                literal: SatLiteral {
                                    variable: 1,
                                    positive: true
                                },
                                direction: DefinitionDirection::Both,
                                auxiliaries: Box::new([]),
                                clauses: Box::new([]),
                                scope: ScopeId::FULL,
                            })),
                            CertificateOutcome::Accepted(_)
                        ));
                        assert!(checker
                            .ordered_congruence_arguments(
                                QfUfNode::Term(TermRef::Fresh(fresh)),
                                node(fa),
                                false
                            )
                            .unwrap()
                            .is_some());
                        assert!(matches!(
                            checker.submit(builder.step(CertificateRule::Delete {
                                steps: vec![handle].into_boxed_slice()
                            })),
                            CertificateOutcome::Accepted(_)
                        ));
                        assert!(checker
                            .ordered_congruence_arguments(
                                QfUfNode::Term(TermRef::Fresh(fresh)),
                                node(fa),
                                false
                            )
                            .is_err());
                    }
                }
            }
        }
    }

    #[test]
    fn structural_equalities_still_replay_both_orientations_without_an_alias() {
        let mut s = Session::new();
        let u = s.declare_sort("U").unwrap();
        let [a, b] = ["a", "b"].map(|n| {
            let d = s.declare(n, &[], u).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let ab = s.construct(Operator::Equal, &[a, b]).unwrap();
        let ba = s.construct(Operator::Equal, &[b, a]).unwrap();
        for root in [ab, ba] {
            s.assert(root, None).unwrap();
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let (_, mut checker) = crate::certify::unsat_tests::default_encoding_prefix(&snapshot, &[]);
        let node = |t| QfUfNode::Term(TermRef::Original(t));
        let clause = vec![
            Literal::negative(AtomRef::Term(TermRef::Original(ab))),
            Literal::positive(AtomRef::Term(TermRef::Original(ba))),
        ]
        .into_boxed_slice();
        for (target, swapped) in [(ab, false), (ba, true)] {
            assert_eq!(
                checker.check_qf_uf_ordered(
                    &clause,
                    &[node(ab), node(ba)],
                    &[QfUfOrderedStep::Congruence {
                        left: node(ab),
                        right: node(target),
                        swapped
                    }]
                ),
                Ok(())
            );
        }
    }

    #[test]
    fn checked_equality_aliases_share_their_literal_in_congruence() {
        for mapped in [false, true] {
            let mut s = Session::new();
            let bool_sort = s.bool_sort();
            let [p, q] = ["p", "q"].map(|n| {
                let d = s.declare(n, &[], bool_sort).unwrap();
                s.apply(d, &[]).unwrap()
            });
            let g = s.declare("g", &[bool_sort], bool_sort).unwrap();
            let truth = s.bool_const(true).unwrap();
            let falsity = s.bool_const(false).unwrap();
            let gate = s.construct(Operator::And, &[p, q]).unwrap();
            let folded = s.construct(Operator::Equal, &[gate, truth]).unwrap();
            let mirrored = s.construct(Operator::Equal, &[truth, gate]).unwrap();
            let negated = s.construct(Operator::Equal, &[gate, falsity]).unwrap();
            let [g_false, g_true, g_gate, g_folded, g_mirrored, g_negated] =
                [falsity, truth, gate, folded, mirrored, negated]
                    .map(|argument| s.apply(g, &[argument]).unwrap());
            for root in [g_false, g_true, g_gate, g_folded, g_mirrored, g_negated] {
                s.assert(root, None).unwrap();
            }
            let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) = crate::certify::unsat_tests::default_encoding_prefix(
                &snapshot,
                &[
                    p, q, gate, g_false, g_true, g_gate, g_folded, g_mirrored, g_negated,
                ],
            );
            let mut aliases = vec![(truth, 0, true), (falsity, 0, false)];
            if mapped {
                aliases.extend([(folded, 3, true), (mirrored, 3, true), (negated, 3, false)]);
            }
            for (term, variable, positive) in aliases {
                assert!(matches!(
                    checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                        term: TermRef::Original(term),
                        literal: SatLiteral { variable, positive },
                        direction: DefinitionDirection::Both,
                        auxiliaries: Box::new([]),
                        clauses: Box::new([]),
                        scope: ScopeId::FULL
                    })),
                    CertificateOutcome::Accepted(_)
                ));
            }
            let node = |term| QfUfNode::Term(TermRef::Original(term));
            let literal = |term, positive| Literal {
                atom: AtomRef::Term(TermRef::Original(term)),
                positive,
            };
            let congruence = |left, right| QfUfOrderedStep::Congruence {
                left: node(left),
                right: node(right),
                swapped: false,
            };
            // Each clause reads "the last literal's negation gives g at one argument the value of
            // g at the other"; `gate` false makes `folded` false and `negated` true.
            let cases = [
                (
                    "the label of a false literal is its equality alias",
                    vec![
                        literal(g_false, false),
                        literal(g_gate, true),
                        literal(gate, true),
                    ],
                    vec![node(g_false), node(g_gate), node(folded)],
                    vec![congruence(g_gate, g_false)],
                    mapped,
                ),
                (
                    "the label is the mirrored equality alias",
                    vec![
                        literal(g_false, false),
                        literal(g_gate, true),
                        literal(gate, true),
                    ],
                    vec![node(g_false), node(g_gate), node(mirrored)],
                    vec![congruence(g_gate, g_false)],
                    mapped,
                ),
                (
                    "the argument is the equality alias of a false literal",
                    vec![
                        literal(g_false, false),
                        literal(g_folded, true),
                        literal(gate, true),
                    ],
                    vec![node(g_false), node(g_folded), node(gate)],
                    vec![congruence(g_folded, g_false)],
                    mapped,
                ),
                (
                    "a true alias does not make its literal false",
                    vec![
                        literal(g_false, false),
                        literal(g_gate, true),
                        literal(gate, false),
                    ],
                    vec![node(g_false), node(g_gate), node(folded)],
                    vec![congruence(g_gate, g_false)],
                    false,
                ),
                (
                    "an alias of the opposite sign is not the literal",
                    vec![
                        literal(g_false, false),
                        literal(g_negated, true),
                        literal(gate, true),
                    ],
                    vec![node(g_false), node(g_negated), node(gate)],
                    vec![congruence(g_negated, g_false)],
                    false,
                ),
                (
                    "an aliased equality is still the equality of its arguments",
                    vec![
                        literal(g_true, false),
                        literal(g_negated, true),
                        literal(gate, true),
                    ],
                    vec![node(g_true), node(g_negated), node(gate)],
                    vec![
                        QfUfOrderedStep::EqualityTrue {
                            node: QfUfNode::Equality([
                                QfUfTerm::Term(TermRef::Original(gate)),
                                QfUfTerm::Bool(false),
                            ]),
                        },
                        congruence(g_negated, g_true),
                    ],
                    true,
                ),
                (
                    "a false alias alone is no conflict",
                    vec![literal(gate, true)],
                    vec![node(folded)],
                    vec![],
                    false,
                ),
                (
                    "a true alias alone is no conflict",
                    vec![literal(gate, false)],
                    vec![node(folded)],
                    vec![],
                    false,
                ),
                (
                    "an alias of the opposite sign alone is no conflict",
                    vec![literal(gate, true)],
                    vec![node(negated)],
                    vec![],
                    false,
                ),
            ];
            for (name, clause, nodes, steps, expected) in cases {
                for _ in 0..2 {
                    assert_eq!(
                        checker.check_qf_uf_ordered(
                            &clause.clone().into_boxed_slice(),
                            &nodes,
                            &steps
                        ),
                        if expected {
                            Ok(())
                        } else {
                            Err(CertificateError::InvalidQfUfWitness)
                        },
                        "mapped={mapped}: {name}"
                    );
                }
            }
        }
    }

    #[test]
    fn equality_aliases_of_applications_and_of_non_constant_sides_are_structure_and_literal() {
        let mut s = Session::new();
        let bool_sort = s.bool_sort();
        let [p, q] = ["p", "q"].map(|n| {
            let d = s.declare(n, &[], bool_sort).unwrap();
            s.apply(d, &[]).unwrap()
        });
        let g = s.declare("g", &[bool_sort], bool_sort).unwrap();
        let truth = s.bool_const(true).unwrap();
        let falsity = s.bool_const(false).unwrap();
        let app = s.apply(g, &[p]).unwrap();
        let folded = s.construct(Operator::Equal, &[app, truth]).unwrap();
        let mirrored = s.construct(Operator::Equal, &[truth, app]).unwrap();
        let negated = s.construct(Operator::Equal, &[falsity, app]).unwrap();
        let pair = s.construct(Operator::Equal, &[p, q]).unwrap();
        let twice = s.construct(Operator::And, &[pair, pair]).unwrap();
        let not_pair = s.construct(Operator::Not, &[pair]).unwrap();
        let [g_app, g_mirrored, g_negated, g_pair, g_twice, g_not_pair] =
            [app, mirrored, negated, pair, twice, not_pair].map(|x| s.apply(g, &[x]).unwrap());
        for root in [
            g_app, g_mirrored, g_negated, g_pair, g_twice, g_not_pair, folded,
        ] {
            s.assert(root, None).unwrap();
        }
        let snapshot = s.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = crate::certify::unsat_tests::default_encoding_prefix(
            &snapshot,
            &[
                p, q, app, pair, g_app, g_mirrored, g_negated, g_pair, g_twice, g_not_pair,
            ],
        );
        // `mirrored` and `negated` stay without an alias: they are structural nodes only.
        for (term, variable, positive) in [
            (truth, 0, true),
            (falsity, 0, false),
            (folded, 3, true),
            (twice, 4, true),
            (not_pair, 4, false),
        ] {
            assert!(matches!(
                checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL
                })),
                CertificateOutcome::Accepted(_)
            ));
        }
        let node = |term| QfUfNode::Term(TermRef::Original(term));
        let literal = |term, positive| Literal {
            atom: AtomRef::Term(TermRef::Original(term)),
            positive,
        };
        let congruence = |left, right| QfUfOrderedStep::Congruence {
            left: node(left),
            right: node(right),
            swapped: false,
        };
        let cases = [
            (
                "an alias bound to an application is still the equality of its arguments",
                vec![
                    literal(g_app, false),
                    literal(g_mirrored, true),
                    literal(folded, false),
                ],
                vec![node(g_app), node(g_mirrored), node(folded)],
                congruence(g_mirrored, g_app),
                true,
            ),
            (
                "the equality with the other constant is not the application",
                vec![
                    literal(g_app, false),
                    literal(g_negated, true),
                    literal(folded, false),
                ],
                vec![node(g_app), node(g_negated), node(folded)],
                congruence(g_negated, g_app),
                false,
            ),
            (
                "an equality between two non-constant terms is its literal",
                vec![literal(g_pair, false), literal(g_twice, true)],
                vec![node(g_pair), node(g_twice)],
                congruence(g_twice, g_pair),
                true,
            ),
            (
                "an equality between two non-constant terms is not its complement",
                vec![literal(g_pair, false), literal(g_not_pair, true)],
                vec![node(g_pair), node(g_not_pair)],
                congruence(g_not_pair, g_pair),
                false,
            ),
        ];
        for (name, clause, nodes, step, expected) in cases {
            assert_eq!(
                checker.check_qf_uf_ordered(&clause.into_boxed_slice(), &nodes, &[step]),
                if expected {
                    Ok(())
                } else {
                    Err(CertificateError::InvalidQfUfWitness)
                },
                "{name}"
            );
        }
    }
}

#[cfg(test)]
mod event_identity_tests {
    use super::*;
    use crate::session::Session;

    fn clause(atom: AtomRef) -> Clause {
        vec![Literal {
            atom,
            positive: true,
        }]
        .into_boxed_slice()
    }

    #[test]
    fn theory_event_event_key_preserves_identity_namespace_and_scope() {
        let mut session = Session::new();
        let sort = session.declare_sort("EventU").unwrap();
        let p = session.declare("event_p", &[], sort).unwrap();
        let q = session.declare("event_q", &[], sort).unwrap();
        let p = session.apply(p, &[]).unwrap();
        let q = session.apply(q, &[]).unwrap();
        let pairs = [
            (
                AtomRef::Term(TermRef::Original(p)),
                AtomRef::Term(TermRef::Original(q)),
            ),
            (
                AtomRef::Term(TermRef::Fresh(FreshTermId::new(1))),
                AtomRef::Term(TermRef::Fresh(FreshTermId::new(2))),
            ),
            (AtomRef::SatVariable(1), AtomRef::SatVariable(2)),
            (
                AtomRef::Fresh(FreshAtomId::new(1)),
                AtomRef::Fresh(FreshAtomId::new(2)),
            ),
        ];
        let nodes = [QfUfNode::Bool(false)];
        for (atom, different) in pairs {
            let original = clause(atom);
            let proof = EventProof::new(&original, &nodes, &[], ScopeId::FULL).unwrap();
            assert!(proof.matches(&original, &nodes, &[], ScopeId::FULL));
            assert!(!proof.matches(&clause(different), &nodes, &[], ScopeId::FULL));
            assert!(!proof.matches(&original, &nodes, &[], ScopeId::new(1)));
            for (other, _) in pairs {
                if other != atom {
                    assert!(!proof.matches(&clause(other), &nodes, &[], ScopeId::FULL));
                }
            }
        }
    }
    #[test]
    fn theory_event_equal_literal_keys_have_canonical_node_order() {
        let original = clause(AtomRef::SatVariable(1));
        let duplicated = vec![original[0], original[0]].into_boxed_slice();
        let cases = [
            [QfUfNode::Bool(false), QfUfNode::Bool(true)],
            [
                QfUfNode::Term(TermRef::Fresh(FreshTermId::new(1))),
                QfUfNode::Term(TermRef::Fresh(FreshTermId::new(2))),
            ],
            [
                QfUfNode::Equality([QfUfTerm::Bool(false), QfUfTerm::Bool(false)]),
                QfUfNode::Equality([QfUfTerm::Bool(true), QfUfTerm::Bool(true)]),
            ],
        ];
        for nodes in cases {
            let proof = EventProof::new(&duplicated, &nodes, &[], ScopeId::FULL).unwrap();
            assert!(proof.matches(&duplicated, &[nodes[1], nodes[0]], &[], ScopeId::FULL));
        }
    }
}
