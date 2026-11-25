use super::{Euf, Just, Merge, EQ_FUNC, FALSE, NONE, TRUE};
use crate::certify::{QfUfNode, QfUfOrderedStep, QfUfTerm, TheoryPayload};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::Lit;

impl Euf {
    pub(crate) fn certificate_payload(&self, clause: &[Lit]) -> Option<TheoryPayload> {
        let literals = clause
            .iter()
            .map(|lit| {
                let node = *self.var_node.get(lit.var().index())?;
                self.witness_node(node)
            })
            .collect::<Option<Box<[_]>>>()?;
        let mut kernel = Kernel::new(self, clause)?;
        #[cfg(any(test, feature = "certify"))]
        let mut pending = std::mem::take(&mut kernel.pending);
        #[cfg(not(any(test, feature = "certify")))]
        let mut pending = Vec::new();
        pending.clear();
        pending.extend(
            self.explainer
                .relations
                .as_deref()
                .unwrap_or_default()
                .iter()
                .rev()
                .copied()
                .filter(|merge| !matches!(merge.just, Just::Lit(_))),
        );
        for &node in &kernel.atoms {
            if self.terms.is_eq(node) {
                pending.push(Merge {
                    a: node,
                    b: TRUE,
                    just: Just::EqArgs(node),
                });
            }
        }
        loop {
            let mut progress = false;
            pending.retain(|merge| match kernel.apply(*merge) {
                Some(changed) => {
                    progress |= changed;
                    false
                }
                None => true,
            });
            if let Some(conflict) = kernel.conflict() {
                #[cfg(any(test, feature = "certify"))]
                {
                    kernel.pending = pending;
                }
                return Some(TheoryPayload::QfUfOrderedConflict {
                    literals,
                    steps: kernel.prune(conflict),
                });
            }
            if !progress {
                break;
            }
        }
        #[cfg(any(test, feature = "certify"))]
        {
            kernel.pending = pending;
        }
        kernel.begin(clause)?;
        let mut nodes = kernel.atoms.clone();
        let mut seen = crate::engine::hash::FxHashSet::default();
        let mut index = 0;
        while index < nodes.len() {
            let node = nodes[index];
            index += 1;
            if !seen.insert(node) {
                continue;
            }
            nodes.extend_from_slice(self.terms.args(node));
        }
        nodes.retain(|node| seen.remove(node));
        let mut signatures: FxHashMap<Vec<u32>, u32> = FxHashMap::default();
        let mut key = Vec::new();
        loop {
            if let Some(conflict) = kernel.conflict() {
                return Some(TheoryPayload::QfUfOrderedConflict {
                    literals,
                    steps: kernel.prune(conflict),
                });
            }
            let mut progress = false;
            signatures.clear();
            for &node in &nodes {
                if node <= FALSE {
                    continue;
                }
                let args = self.terms.args(node);
                if self.terms.is_eq(node) {
                    if kernel.equal(args[0], args[1]) {
                        progress |= kernel
                            .apply(Merge {
                                a: node,
                                b: TRUE,
                                just: Just::EqArgs(node),
                            })
                            .unwrap_or(false);
                    }
                    if kernel.equal(node, TRUE) && !kernel.equal(args[0], args[1]) {
                        let step = QfUfOrderedStep::EqualityArguments {
                            node: self.witness_node(node)?,
                        };
                        progress |= kernel.derive(args[0], args[1], step, [(node, TRUE)]);
                    }
                    let (a, b) = (kernel.root(args[0]), kernel.root(args[1]));
                    let (t, f) = (kernel.root(TRUE), kernel.root(FALSE));
                    if ((a == t && b == f) || (a == f && b == t)) && !kernel.equal(node, FALSE) {
                        let dependencies = if a == t {
                            [(args[0], TRUE), (args[1], FALSE)]
                        } else {
                            [(args[0], FALSE), (args[1], TRUE)]
                        };
                        let step = QfUfOrderedStep::EqualityFalse {
                            node: self.witness_node(node)?,
                        };
                        progress |= kernel.derive(node, FALSE, step, dependencies);
                    }
                }
                key.clear();
                key.push(self.terms.nodes[node as usize].func);
                key.extend(args.iter().map(|&arg| kernel.root(arg)));
                if self.terms.is_eq(node) {
                    key[1..].sort_unstable();
                }
                if let Some(&other) = signatures.get(&key) {
                    let swapped =
                        self.terms.is_eq(node) && !kernel.equal(args[0], self.terms.args(other)[0]);
                    progress |= kernel
                        .apply(Merge {
                            a: node,
                            b: other,
                            just: if swapped {
                                Just::CongruenceSwapped
                            } else {
                                Just::Congruence
                            },
                        })
                        .unwrap_or(false);
                } else {
                    signatures.insert(key.clone(), node);
                }
            }
            if !progress {
                return None;
            }
        }
    }

    pub(crate) fn certificate_payload_bound(
        &self,
        raw: &[Lit],
        positions: &[Option<u32>],
    ) -> Option<TheoryPayload> {
        #[cfg(test)]
        if let Some(requests) = &self.bound_certificate_requests {
            requests
                .lock()
                .unwrap()
                .push((raw.to_vec(), positions.to_vec()));
        }
        if raw.len() != positions.len() {
            return None;
        }
        let mut semantic = Vec::new();
        for (&lit, &position) in raw.iter().zip(positions) {
            if let Some(position) = position {
                if usize::try_from(position).ok()? != semantic.len() {
                    return None;
                }
                semantic.push(lit);
            } else if !lit.is_negated()
                || self
                    .var_node
                    .get(lit.var().index())
                    .is_some_and(|&node| node != NONE)
            {
                return None;
            }
        }
        self.certificate_payload(&semantic)
    }

    fn witness_node(&self, node: u32) -> Option<QfUfNode> {
        if node <= FALSE {
            return Some(QfUfNode::Bool(node == TRUE));
        }
        if self.terms.is_eq(node) {
            let args = self.terms.args(node);
            let term = |node| {
                let bound = self.certificate_nodes.get(node as usize).copied().flatten();
                let argument = if node <= FALSE {
                    self.witness_node(node)
                } else {
                    bound.or_else(|| self.witness_node(node))
                };
                QfUfTerm::try_from(argument?).ok()
            };
            return Some(QfUfNode::Equality([term(args[0])?, term(args[1])?]));
        }
        self.certificate_nodes.get(node as usize).copied().flatten()
    }
}

struct Kernel<'a> {
    euf: &'a Euf,
    scratch: std::cell::RefMut<'a, Scratch>,
}

impl std::ops::Deref for Kernel<'_> {
    type Target = Scratch;

    fn deref(&self) -> &Self::Target {
        &self.scratch
    }
}

impl std::ops::DerefMut for Kernel<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.scratch
    }
}

#[derive(Default)]
pub(super) struct Scratch {
    atoms: Vec<u32>,
    disequalities: Vec<(u32, u32)>,
    indices: FxHashMap<u32, usize>,
    nodes: Vec<u32>,
    roots: Vec<usize>,
    sizes: Vec<usize>,
    parent: Vec<Option<usize>>,
    reason: Vec<Option<usize>>,
    steps: Vec<QfUfOrderedStep>,
    dependencies: Vec<std::ops::Range<usize>>,
    dependency_pairs: Vec<(u32, u32)>,
    #[cfg(any(test, feature = "certify"))]
    pending: Vec<Merge>,
    #[cfg(any(test, feature = "certify"))]
    pruning: Pruning,
}

#[cfg(any(test, feature = "certify"))]
#[derive(Default)]
struct Pruning {
    keep: Vec<bool>,
    todo: Vec<(u32, u32)>,
    seen: Vec<u32>,
    walk: u32,
}

#[cfg(any(test, feature = "certify"))]
impl Pruning {
    fn highest(up: &mut [usize], mut node: usize) -> usize {
        while up[node] != node {
            up[node] = up[up[node]];
            node = up[node];
        }
        node
    }

    fn meet(&mut self, parent: &[Option<usize>], up: &mut [usize], a: usize, b: usize) -> usize {
        self.walk += 1;
        if self.walk >= u32::MAX / 2 {
            self.seen.fill(0);
            self.walk = 1;
        }
        let (mark_a, mark_b) = (2 * self.walk, 2 * self.walk + 1);
        let (mut a, mut b) = (a, b);
        self.seen[a] = mark_a;
        self.seen[b] = mark_b;
        loop {
            let (pa, pb) = (parent[a], parent[b]);
            assert!(pa.is_some() || pb.is_some(), "equal proof classes");
            if let Some(pa) = pa {
                a = Self::highest(up, pa);
                if self.seen[a] == mark_b {
                    return a;
                }
                self.seen[a] = mark_a;
            }
            if let Some(pb) = pb {
                b = Self::highest(up, pb);
                if self.seen[b] == mark_a {
                    return b;
                }
                self.seen[b] = mark_b;
            }
        }
    }
}

impl<'a> Kernel<'a> {
    fn new(euf: &'a Euf, clause: &[Lit]) -> Option<Self> {
        let mut kernel = Self {
            euf,
            scratch: euf.witness_scratch.borrow_mut(),
        };
        kernel.begin(clause)?;
        Some(kernel)
    }

    fn begin(&mut self, clause: &[Lit]) -> Option<()> {
        self.atoms.clear();
        self.disequalities.clear();
        self.indices.clear();
        #[cfg(any(test, feature = "certify"))]
        for i in 0..self.nodes.len() {
            let node = self.nodes[i] as usize;
            self.roots[node] = usize::MAX;
        }
        self.nodes.clear();
        #[cfg(not(any(test, feature = "certify")))]
        {
            self.roots.clear();
            self.sizes.clear();
            self.parent.clear();
            self.reason.clear();
        }
        self.steps.clear();
        self.dependencies.clear();
        self.dependency_pairs.clear();
        let euf = self.euf;
        for &lit in clause {
            let node = *euf.var_node.get(lit.var().index())?;
            if node == NONE {
                return None;
            }
            self.atoms.push(node);
            self.merge(node, if lit.is_negated() { TRUE } else { FALSE }, None);
            if euf.terms.is_eq(node) {
                let args = euf.terms.args(node);
                if lit.is_negated() {
                    self.merge(args[0], args[1], None);
                } else {
                    self.disequalities.push((args[0], args[1]));
                }
            }
        }
        Some(())
    }

    #[cfg(not(any(test, feature = "certify")))]
    fn index(&mut self, node: u32) -> usize {
        if let Some(&index) = self.indices.get(&node) {
            return index;
        }
        let index = self.nodes.len();
        self.indices.insert(node, index);
        self.nodes.push(node);
        self.roots.push(index);
        self.sizes.push(1);
        self.parent.push(None);
        self.reason.push(None);
        index
    }

    #[cfg(any(test, feature = "certify"))]
    fn index(&mut self, node: u32) -> usize {
        let index = node as usize;
        if self.roots.len() <= index {
            self.roots.resize(index + 1, usize::MAX);
            self.sizes.resize(index + 1, 0);
            self.parent.resize(index + 1, None);
            self.reason.resize(index + 1, None);
        }
        if self.roots[index] == usize::MAX {
            self.nodes.push(node);
            self.roots[index] = index;
            self.sizes[index] = 1;
            self.parent[index] = None;
            self.reason[index] = None;
        }
        index
    }

    fn find(&mut self, mut index: usize) -> usize {
        while self.roots[index] != index {
            self.roots[index] = self.roots[self.roots[index]];
            index = self.roots[index];
        }
        index
    }

    fn root(&mut self, node: u32) -> u32 {
        let index = self.index(node);
        let root = self.find(index);
        #[cfg(any(test, feature = "certify"))]
        {
            root as u32
        }
        #[cfg(not(any(test, feature = "certify")))]
        {
            self.nodes[root]
        }
    }

    fn equal(&mut self, a: u32, b: u32) -> bool {
        self.root(a) == self.root(b)
    }

    fn merge(&mut self, a: u32, b: u32, reason: Option<usize>) -> bool {
        let (a, b) = (self.index(a), self.index(b));
        let (mut ra, mut rb) = (self.find(a), self.find(b));
        if ra == rb {
            return false;
        }
        if self.sizes[ra] > self.sizes[rb] {
            std::mem::swap(&mut ra, &mut rb);
        }
        self.roots[ra] = rb;
        self.sizes[rb] += self.sizes[ra];
        let mut at = a;
        let mut previous = None;
        let mut edge = None;
        loop {
            let next = self.parent[at];
            let next_edge = self.reason[at];
            self.parent[at] = previous;
            self.reason[at] = edge;
            let Some(next) = next else {
                break;
            };
            previous = Some(at);
            edge = next_edge;
            at = next;
        }
        self.parent[a] = Some(b);
        self.reason[a] = reason;
        true
    }

    fn derive(
        &mut self,
        a: u32,
        b: u32,
        step: QfUfOrderedStep,
        dependencies: impl IntoIterator<Item = (u32, u32)>,
    ) -> bool {
        if self.equal(a, b) {
            return false;
        }
        let reason = self.steps.len();
        self.steps.push(step);
        let start = self.dependency_pairs.len();
        self.dependency_pairs.extend(dependencies);
        let end = self.dependency_pairs.len();
        self.dependencies.push(start..end);
        self.merge(a, b, Some(reason))
    }

    fn apply(&mut self, merge: Merge) -> Option<bool> {
        let Merge { a, b, just } = merge;
        if self.equal(a, b) {
            return Some(false);
        }
        match just {
            Just::Lit(_) => None,
            Just::Congruence | Just::CongruenceSwapped => {
                if self.euf.terms.nodes[a as usize].func != self.euf.terms.nodes[b as usize].func {
                    return None;
                }
                let (xs, ys) = (self.euf.terms.args(a), self.euf.terms.args(b));
                if xs.len() != ys.len() {
                    return None;
                }
                let swapped = just == Just::CongruenceSwapped;
                if swapped && (self.euf.terms.nodes[a as usize].func != EQ_FUNC || xs.len() != 2) {
                    return None;
                }
                for (i, &x) in xs.iter().enumerate() {
                    let y = ys[if swapped { 1 - i } else { i }];
                    if !self.equal(x, y) {
                        return None;
                    }
                }
                let step = QfUfOrderedStep::Congruence {
                    left: self.euf.witness_node(a)?,
                    right: self.euf.witness_node(b)?,
                    swapped,
                };
                Some(
                    self.derive(
                        a,
                        b,
                        step,
                        xs.iter()
                            .enumerate()
                            .map(|(i, &x)| (x, ys[if swapped { 1 - i } else { i }])),
                    ),
                )
            }
            Just::EqArgs(node) => {
                let args = self.euf.terms.args(node);
                if !self.equal(args[0], args[1]) {
                    return None;
                }
                let step = QfUfOrderedStep::EqualityTrue {
                    node: self.euf.witness_node(node)?,
                };
                Some(self.derive(a, b, step, [(args[0], args[1])]))
            }
            Just::Axiom => {
                let node = if self.euf.terms.is_eq(a) {
                    a
                } else if self.euf.terms.is_eq(b) {
                    b
                } else {
                    return None;
                };
                let args = self.euf.terms.args(node);
                let step = if args[0] == args[1] {
                    QfUfOrderedStep::EqualityTrue {
                        node: self.euf.witness_node(node)?,
                    }
                } else if (args[0] == TRUE && args[1] == FALSE)
                    || (args[1] == TRUE && args[0] == FALSE)
                {
                    QfUfOrderedStep::EqualityFalse {
                        node: self.euf.witness_node(node)?,
                    }
                } else {
                    return None;
                };
                Some(self.derive(a, b, step, []))
            }
        }
    }

    fn conflict(&mut self) -> Option<(u32, u32)> {
        for i in 0..self.disequalities.len() {
            let (a, b) = self.disequalities[i];
            if self.equal(a, b) {
                return Some((a, b));
            }
        }
        if self.equal(TRUE, FALSE) {
            return Some((TRUE, FALSE));
        }
        None
    }

    #[cfg(any(test, feature = "certify"))]
    fn prune(&mut self, conflict: (u32, u32)) -> Box<[QfUfOrderedStep]> {
        let Scratch {
            nodes,
            sizes: up,
            parent,
            reason,
            steps,
            dependencies,
            dependency_pairs,
            pruning,
            ..
        } = &mut *self.scratch;
        pruning.keep.clear();
        pruning.keep.resize(steps.len(), false);
        pruning.todo.clear();
        pruning.todo.push(conflict);
        pruning.seen.resize(up.len(), 0);
        for &node in nodes.iter() {
            up[node as usize] = node as usize;
        }
        while let Some((a, b)) = pruning.todo.pop() {
            let (a, b) = (
                Pruning::highest(up, a as usize),
                Pruning::highest(up, b as usize),
            );
            if a == b {
                continue;
            }
            let top = pruning.meet(parent, up, a, b);
            for mut node in [a, b] {
                node = Pruning::highest(up, node);
                while node != top {
                    let next = Pruning::highest(up, parent[node].expect("proof edge"));
                    if let Some(step) = reason[node] {
                        if !pruning.keep[step] {
                            pruning.keep[step] = true;
                            pruning
                                .todo
                                .extend_from_slice(&dependency_pairs[dependencies[step].clone()]);
                        }
                    }
                    up[node] = next;
                    node = next;
                }
            }
        }
        steps
            .iter()
            .zip(&pruning.keep)
            .filter(|(_, keep)| **keep)
            .map(|(step, _)| step.clone())
            .collect()
    }

    #[cfg(not(any(test, feature = "certify")))]
    fn prune(&mut self, conflict: (u32, u32)) -> Box<[QfUfOrderedStep]> {
        let Scratch {
            nodes,
            parent,
            reason,
            steps,
            dependencies,
            dependency_pairs,
            indices,
            ..
        } = &mut *self.scratch;
        let mut keep = vec![false; steps.len()];
        let mut up: Vec<usize> = (0..nodes.len()).collect();
        let up = up.as_mut_slice();
        let mut ancestors = FxHashMap::default();
        let mut todo = vec![conflict];
        fn highest(up: &mut [usize], mut x: usize) -> usize {
            while up[x] != x {
                up[x] = up[up[x]];
                x = up[x];
            }
            x
        }
        let mut left = Vec::new();
        let mut right = Vec::new();
        while let Some((a, b)) = todo.pop() {
            let (mut a, mut b) = (highest(up, indices[&a]), highest(up, indices[&b]));
            if a == b {
                continue;
            }
            ancestors.clear();
            left.clear();
            loop {
                ancestors.insert(a, left.len());
                let Some(parent) = parent[a] else {
                    break;
                };
                left.push(a);
                a = highest(up, parent);
            }
            right.clear();
            let keep_left = loop {
                let index = ancestors.get(&b);
                if let Some(&index) = index {
                    break index;
                }
                right.push(b);
                b = highest(up, parent[b].expect("equal proof classes"));
            };
            left.truncate(keep_left);
            left.extend_from_slice(&right);
            for node in left.drain(..) {
                if let Some(step) = reason[node] {
                    if !keep[step] {
                        keep[step] = true;
                        todo.extend_from_slice(&dependency_pairs[dependencies[step].clone()]);
                    }
                }
                up[node] = highest(up, parent[node].expect("proof edge"));
            }
        }
        steps
            .iter()
            .zip(keep)
            .filter(|(_, keep)| *keep)
            .map(|(step, _)| step.clone())
            .collect()
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::TermRef;
    use crate::engine::euf::{FuncId, NoEvents, NodeId};
    use crate::engine::lit::Var;
    use crate::session::Session;

    fn fixture() -> (Euf, [NodeId; 7]) {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut euf = Euf::new();
        let mut nodes = Vec::new();
        let mut terms = Vec::new();
        for (symbol, name) in ["a", "b", "c", "d"].into_iter().enumerate() {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
            nodes.push(euf.app(FuncId(symbol as u32), &[]));
        }
        let function = session.declare("f", &[sort], sort).unwrap();
        for index in 0..3 {
            terms.push(session.apply(function, &[terms[index]]).unwrap());
            nodes.push(euf.app(FuncId(4), &[nodes[index]]));
        }
        euf.certificate_nodes.resize(euf.terms.len(), None);
        for (&node, term) in nodes.iter().zip(terms) {
            euf.certificate_nodes[node.0 as usize] = Some(QfUfNode::Term(TermRef::Original(term)));
        }
        (euf, nodes.try_into().unwrap())
    }

    fn assert_equality_argument_witness(uf_argument: bool, reversed: bool, value: bool) {
        use crate::certify::{
            AtomRef, CertificateBuilder, CertificateChecker, CertificateError, CertificateOutcome,
            CertificateSink, Literal, ScopeId, UnsatEvidenceLevel,
        };
        use crate::query::CheckLimits;
        use crate::term::Operator;

        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let pd = session.declare("p", &[], bool_sort).unwrap();
        let qd = session.declare("q", &[], bool_sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        let arguments = if reversed { [q, p] } else { [p, q] };
        let equality = session.construct(Operator::Equal, &arguments).unwrap();
        let truth = session.construct(Operator::BoolConst(value), &[]).unwrap();
        let mut euf = Euf::new();
        let pn = euf.app(FuncId(0), &[]);
        let qn = euf.app(FuncId(1), &[]);
        euf.register_bool(Var(0), pn);
        euf.register_bool(Var(1), qn);
        let en = NodeId(euf.eq_node(pn.0, qn.0));
        for (node, term) in [(pn, p), (qn, q), (en, equality)] {
            euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
        }
        let (left, right, target) = if uf_argument {
            let sort = session.declare_sort("U").unwrap();
            let fd = session.declare("f", &[bool_sort], sort).unwrap();
            let left = session.apply(fd, &[equality]).unwrap();
            let right = session.apply(fd, &[truth]).unwrap();
            let ln = euf.app(FuncId(2), &[en]);
            let rn = euf.app(
                FuncId(2),
                &[if value {
                    euf.true_node()
                } else {
                    euf.false_node()
                }],
            );
            for (node, term) in [(ln, left), (rn, right)] {
                euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
            }
            (
                ln,
                rn,
                session.construct(Operator::Equal, &[left, right]).unwrap(),
            )
        } else {
            (
                en,
                if value { pn } else { qn },
                session
                    .construct(Operator::Equal, &[equality, if value { p } else { q }])
                    .unwrap(),
            )
        };
        euf.register_eq(Var(2), left, right);
        session.assert(target, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let check = |clause, payload| {
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker = CertificateChecker::new(
                &snapshot,
                builder.binding().clone(),
                UnsatEvidenceLevel::Lemma,
            )
            .unwrap();
            checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL))
        };
        let literal = |term, positive| Literal {
            atom: AtomRef::Term(TermRef::Original(term)),
            positive,
        };
        let clause =
            vec![literal(p, false), literal(q, !value), literal(target, true)].into_boxed_slice();
        let payload = euf
            .certificate_payload(&[Var(0).neg(), Var(1).lit(value), Var(2).pos()])
            .expect("equality argument has a closed witness");
        assert!(matches!(
            check(clause.clone(), payload.clone()),
            CertificateOutcome::Accepted(_)
        ));
        let rejected = CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness);
        let mut wrong_polarity = clause.clone();
        wrong_polarity[1].positive = !wrong_polarity[1].positive;
        assert_eq!(check(wrong_polarity, payload.clone()), rejected);
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        let missing_argument = TheoryPayload::QfUfOrderedConflict {
            literals: literals.clone(),
            steps: steps
                .iter()
                .filter(|step| {
                    !matches!(
                        step,
                        QfUfOrderedStep::EqualityTrue { .. }
                            | QfUfOrderedStep::EqualityFalse { .. }
                    )
                })
                .cloned()
                .collect(),
        };
        assert_eq!(check(clause.clone(), missing_argument), rejected);
        let unproved = TheoryPayload::QfUfOrderedConflict {
            literals: vec![literals[0], literals[2]].into_boxed_slice(),
            steps,
        };
        assert_eq!(
            check(vec![clause[0], clause[2]].into_boxed_slice(), unproved),
            rejected
        );
    }

    #[test]
    fn ordered_export_checks_equality_as_equality_argument() {
        for reversed in [false, true] {
            assert_equality_argument_witness(false, reversed, true);
        }
    }

    #[test]
    fn ordered_export_checks_uf_over_boolean_equality() {
        for reversed in [false, true] {
            assert_equality_argument_witness(true, reversed, true);
        }
    }

    #[test]
    fn ordered_export_checks_false_boolean_equality_arguments() {
        for uf_argument in [false, true] {
            for reversed in [false, true] {
                assert_equality_argument_witness(uf_argument, reversed, false);
            }
        }
    }

    #[test]
    fn ordered_fallback_unwraps_true_equality_from_boolean_alias() {
        use crate::certify::{
            AtomRef, CertificateBuilder, CertificateChecker, CertificateError, CertificateOutcome,
            CertificateSink, Literal, ScopeId, UnsatEvidenceLevel,
        };
        use crate::query::CheckLimits;
        use crate::term::Operator;

        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let sort = session.declare_sort("U").unwrap();
        let mut euf = Euf::new();
        let mut terms = Vec::new();
        let mut nodes = Vec::new();
        for (symbol, name) in ["p", "q", "r"].into_iter().enumerate() {
            let declaration = session.declare(name, &[], bool_sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
            nodes.push(euf.app(FuncId(symbol as u32), &[]));
        }
        let equality = session.construct(Operator::Equal, &terms[..2]).unwrap();
        let equality_node = NodeId(euf.eq_node(nodes[0].0, nodes[1].0));
        euf.bind_certificate_node(equality_node, QfUfNode::Term(TermRef::Original(equality)));
        let alias = session
            .construct(Operator::Equal, &[equality, terms[2]])
            .unwrap();
        let function = session.declare("f", &[bool_sort], sort).unwrap();
        for i in 0..2 {
            terms.push(session.apply(function, &[terms[i]]).unwrap());
            nodes.push(euf.app(FuncId(3), &[nodes[i]]));
        }
        for (&node, &term) in nodes.iter().zip(&terms) {
            euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
        }
        let conclusion = session.construct(Operator::Equal, &terms[3..]).unwrap();
        euf.register_eq(Var(0), equality_node, nodes[2]);
        euf.register_bool(Var(1), nodes[2]);
        euf.register_eq(Var(2), nodes[3], nodes[4]);
        let clause: Box<[_]> = [alias, terms[2], conclusion]
            .into_iter()
            .enumerate()
            .map(|(i, term)| {
                session.assert(term, None).unwrap();
                Literal {
                    atom: AtomRef::Term(TermRef::Original(term)),
                    positive: i == 2,
                }
            })
            .collect();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let check = |clause, payload| {
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker = CertificateChecker::new(
                &snapshot,
                builder.binding().clone(),
                UnsatEvidenceLevel::Lemma,
            )
            .unwrap();
            checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL))
        };
        let lits = [Var(0).neg(), Var(1).neg(), Var(2).pos()];
        let payload = euf.certificate_payload(&lits).unwrap();
        assert!(matches!(
            check(clause.clone(), payload.clone()),
            CertificateOutcome::Accepted(_)
        ));
        let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
        assert!(matches!(
            steps[0],
            QfUfOrderedStep::EqualityArguments { .. }
        ));
        let missing = TheoryPayload::QfUfOrderedConflict {
            literals,
            steps: steps[1..].to_vec().into_boxed_slice(),
        };
        assert_eq!(
            check(clause.clone(), missing),
            CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
        );
        assert!(euf.certificate_payload(&[lits[0], lits[2]]).is_none());
        assert!(euf.certificate_payload(&[lits[1], lits[2]]).is_none());
    }

    #[test]
    fn ordered_pruning_wrap_resets_marks_on_long_premise_path() {
        let (mut euf, [a, b, c, d, ..]) = fixture();
        for (var, (left, right)) in [(a, b), (b, c), (c, d), (a, d)].into_iter().enumerate() {
            euf.register_eq(Var(var as u32), left, right);
        }
        let lits = [Var(0).neg(), Var(1).neg(), Var(2).neg(), Var(3).pos()];
        for wrap in [false, true, false] {
            if wrap {
                let mut scratch = euf.witness_scratch.borrow_mut();
                scratch.pruning.walk = u32::MAX / 2 - 1;
                scratch.pruning.seen.fill(3);
            }
            let TheoryPayload::QfUfOrderedConflict { literals, steps } =
                euf.certificate_payload(&lits).unwrap();
            assert_eq!(literals.len(), lits.len());
            assert!(steps.is_empty());
        }
        assert!(euf
            .certificate_payload(&[lits[0], lits[2], lits[3]])
            .is_none());
    }

    #[test]
    fn ordered_fallback_uses_clause_subterms_without_live_merges() {
        let (mut euf, [a, b, c, d, fa, fb, _]) = fixture();
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), fa, fb);
        euf.register_eq(Var(2), c, d);
        let payload = euf
            .certificate_payload(&[Var(0).neg(), Var(1).pos()])
            .unwrap();
        let TheoryPayload::QfUfOrderedConflict { steps, .. } = payload;
        assert_eq!(steps.len(), 1);
        assert!(matches!(steps[0], QfUfOrderedStep::Congruence { .. }));
        assert!(euf
            .certificate_payload(&[Var(2).neg(), Var(1).pos()])
            .is_none());
    }

    #[test]
    fn ordered_export_checks_all_nested_congruence_dependencies() {
        use crate::certify::{
            AtomRef, CertificateBuilder, CertificateChecker, CertificateError, CertificateOutcome,
            CertificateSink, Literal, ScopeId, UnsatEvidenceLevel,
        };
        use crate::query::CheckLimits;
        use crate::term::Operator;

        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut euf = Euf::new();
        let mut terms = Vec::new();
        let mut nodes = Vec::new();
        for (symbol, name) in ["a", "b", "c", "d"].into_iter().enumerate() {
            let declaration = session.declare(name, &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
            nodes.push(euf.app(FuncId(symbol as u32), &[]));
        }
        let g = session.declare("g", &[sort], sort).unwrap();
        let f = session.declare("f", &[sort, sort], sort).unwrap();
        for i in 0..2 {
            let gt = session.apply(g, &[terms[i]]).unwrap();
            let gn = euf.app(FuncId(4), &[nodes[i]]);
            terms.push(session.apply(f, &[gt, terms[i + 2]]).unwrap());
            nodes.push(euf.app(FuncId(5), &[gn, nodes[i + 2]]));
            euf.bind_certificate_node(gn, QfUfNode::Term(TermRef::Original(gt)));
        }
        for (&node, &term) in nodes.iter().zip(&terms) {
            euf.bind_certificate_node(node, QfUfNode::Term(TermRef::Original(term)));
        }
        let mut equalities = Vec::new();
        for (var, (a, b)) in [(0, 1), (2, 3), (4, 5)].into_iter().enumerate() {
            euf.register_eq(Var(var as u32), nodes[a], nodes[b]);
            let equality = session
                .construct(Operator::Equal, &[terms[a], terms[b]])
                .unwrap();
            session.assert(equality, None).unwrap();
            equalities.push(equality);
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let check = |clause, payload| {
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker = CertificateChecker::new(
                &snapshot,
                builder.binding().clone(),
                UnsatEvidenceLevel::Lemma,
            )
            .unwrap();
            checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL))
        };
        let clause: Box<[_]> = equalities
            .iter()
            .enumerate()
            .map(|(i, &term)| Literal {
                atom: AtomRef::Term(TermRef::Original(term)),
                positive: i == 2,
            })
            .collect();
        let lits = [Var(0).neg(), Var(1).neg(), Var(2).pos()];
        let rejected = CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness);
        for wrap in [false, true, false] {
            if wrap {
                let mut scratch = euf.witness_scratch.borrow_mut();
                scratch.pruning.walk = u32::MAX / 2 - 1;
                scratch.pruning.seen.fill(3);
            }
            let payload = euf.certificate_payload(&lits).unwrap();
            assert!(matches!(
                check(clause.clone(), payload.clone()),
                CertificateOutcome::Accepted(_)
            ));
            let TheoryPayload::QfUfOrderedConflict { literals, steps } = payload;
            assert_eq!(steps.len(), 2);
            for missing in 0..steps.len() {
                let mut corrupted = steps.to_vec();
                corrupted.remove(missing);
                assert_eq!(
                    check(
                        clause.clone(),
                        TheoryPayload::QfUfOrderedConflict {
                            literals: literals.clone(),
                            steps: corrupted.into_boxed_slice(),
                        }
                    ),
                    rejected
                );
            }
            let mut corrupted = steps.to_vec();
            if let QfUfOrderedStep::Congruence { swapped, .. } = &mut corrupted[1] {
                *swapped = true;
            } else {
                panic!("nested application needs congruence");
            }
            assert_eq!(
                check(
                    clause.clone(),
                    TheoryPayload::QfUfOrderedConflict {
                        literals: literals.clone(),
                        steps: corrupted.into_boxed_slice(),
                    }
                ),
                rejected
            );
            let mut wrong_polarity = clause.clone();
            wrong_polarity[1].positive = true;
            assert_eq!(
                check(
                    wrong_polarity,
                    TheoryPayload::QfUfOrderedConflict { literals, steps }
                ),
                rejected
            );
            assert!(euf.certificate_payload(&[lits[0], lits[2]]).is_none());
            assert!(euf.certificate_payload(&[lits[1], lits[2]]).is_none());
        }
    }

    #[test]
    fn ordered_export_resets_sparse_nodes_after_pruning_and_growth() {
        let (mut euf, [a, b, ..]) = fixture();
        euf.register_eq(Var(0), a, b);
        let tautology = [Var(0).pos(), Var(0).neg()];
        assert!(euf.certificate_payload(&tautology).is_some());
        for symbol in 5..128 {
            euf.app(FuncId(symbol), &[]);
        }
        let c = euf.app(FuncId(128), &[]);
        let d = euf.app(FuncId(129), &[]);
        euf.register_eq(Var(1), c, d);
        let mut kernel = Kernel::new(&euf, &[Var(1).neg()]).unwrap();
        assert!(kernel.equal(c.0, d.0));
        assert!(!kernel.equal(a.0, b.0));
        kernel.begin(&[Var(0).neg()]).unwrap();
        assert!(kernel.equal(a.0, b.0));
        assert!(!kernel.equal(c.0, d.0));
        assert!(kernel.begin(&[Var(1000).neg()]).is_none());
        kernel.begin(&[Var(1).pos()]).unwrap();
        assert!(!kernel.equal(c.0, d.0));
        assert!(!kernel.equal(a.0, b.0));
        assert!(kernel.conflict().is_none());
    }

    #[test]
    fn ordered_export_resets_reused_disequalities_between_clauses() {
        let (mut euf, [a, b, ..]) = fixture();
        euf.register_eq(Var(0), a, b);
        let tautology = [Var(0).pos(), Var(0).neg()];
        assert!(euf.certificate_payload(&tautology).is_some());
        assert!(euf.certificate_payload(&[Var(0).neg()]).is_none());
        assert!(euf.certificate_payload(&tautology).is_some());
    }

    #[test]
    fn witness_recording_preserves_explainer_literals() {
        let (mut disabled, [a, b, c, _, fa, _, fc]) = fixture();
        let (mut checked, _) = fixture();
        checked.explainer.relations = Some(Vec::new());
        for euf in [&mut disabled, &mut checked] {
            euf.register_eq(Var(0), a, b);
            euf.register_eq(Var(1), b, c);
            euf.register_eq(Var(2), fa, fc);
            assert!(euf.merge(a.0, b.0, Just::Lit(Var(0).pos()), &mut NoEvents));
            assert!(euf.process_pending(&mut NoEvents));
            assert!(euf.merge(b.0, c.0, Just::Lit(Var(1).pos()), &mut NoEvents));
            assert!(euf.process_pending(&mut NoEvents));
        }
        let (mut left, mut right) = (Vec::new(), Vec::new());
        disabled.explain_lit(Var(2).pos(), 0, &mut left);
        checked.explain_lit(Var(2).pos(), 0, &mut right);
        assert_eq!(left, right);
        assert!(disabled.explainer.relations.is_none());
        assert!(!checked.explainer.relations.as_ref().unwrap().is_empty());
    }

    #[test]
    fn witness_recording_resets_relations_between_explanation_requests() {
        let (mut euf, [a, b, c, d, fa, fb, _]) = fixture();
        euf.explainer.relations = Some(Vec::new());
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), c, d);
        euf.register_eq(Var(2), fa, fb);
        assert!(euf.merge(a.0, b.0, Just::Lit(Var(0).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        assert!(euf.merge(c.0, d.0, Just::Lit(Var(1).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));

        let mut reason = Vec::new();
        euf.explain_lit(Var(2).pos(), 0, &mut reason);
        assert_eq!(reason, vec![Var(0).pos()]);
        assert!(euf
            .explainer
            .relations
            .as_ref()
            .unwrap()
            .iter()
            .any(|relation| relation.just == Just::Congruence));

        for _ in 0..32 {
            reason.clear();
            euf.explain_lit(Var(1).pos(), 0, &mut reason);
            assert_eq!(reason, vec![Var(1).pos()]);
            let relations = euf.explainer.relations.as_ref().unwrap();
            assert_eq!(relations.len(), 1);
            let relation = relations[0];
            assert_eq!(relation.just, Just::Lit(Var(1).pos()));
            assert!(
                (relation.a == c.0 && relation.b == d.0)
                    || (relation.a == d.0 && relation.b == c.0)
            );
        }
    }

    #[test]
    fn bound_ordered_export_preserves_raw_positions_and_current_nodes() {
        let (mut euf, [a, b, _, _, fa, fb, _]) = fixture();
        euf.register_eq(Var(17), a, b);
        euf.register_eq(Var(18), fa, fb);
        let semantic = [Var(17).neg(), Var(18).pos(), Var(17).neg()];
        let expected = euf.certificate_payload(&semantic).unwrap();
        for position in 0..=semantic.len() {
            let mut raw = semantic.to_vec();
            raw.insert(position, Var(3).neg());
            let mut positions = vec![Some(0), Some(1), Some(2)];
            positions.insert(position, None);
            assert_eq!(
                euf.certificate_payload_bound(&raw, &positions),
                Some(expected.clone())
            );
            let mut swapped = positions.clone();
            swapped.swap((position + 1) % 4, (position + 2) % 4);
            assert!(euf.certificate_payload_bound(&raw, &swapped).is_none());
        }
        assert!(euf
            .certificate_payload_bound(&semantic, &[Some(0)])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&semantic, &[Some(0), Some(2), Some(1)])
            .is_none());
        assert!(euf
            .certificate_payload_bound(&semantic, &[None, Some(0), None])
            .is_none());
        assert!(euf
            .certificate_payload_bound(
                &[Var(3).pos(), Var(17).neg(), Var(17).pos()],
                &[None, Some(0), Some(1)],
            )
            .is_none());
        assert!(euf
            .certificate_payload_bound(
                &[Var(17).neg(), Var(17).neg(), Var(17).pos()],
                &[None, Some(0), Some(1)],
            )
            .is_none());
        euf.clear_certificate_nodes();
        assert!(euf
            .certificate_payload_bound(&semantic, &[Some(0), Some(1), Some(2)])
            .is_none());
    }

    #[test]
    fn retained_euf_binding_reset_clears_absent_next_query_nodes() {
        let (mut euf, [a, b, _, _, fa, fb, _]) = fixture();
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), fa, fb);
        let clause = [Var(0).neg(), Var(1).pos()];
        assert!(euf.certificate_payload(&clause).is_some());
        let bindings = euf.certificate_nodes.clone();
        euf.clear_certificate_nodes();
        euf.bind_certificate_node(a, bindings[a.0 as usize].unwrap());
        euf.bind_certificate_node(fa, bindings[fa.0 as usize].unwrap());
        assert!(euf.certificate_payload(&clause).is_none());
        euf.bind_certificate_node(b, bindings[b.0 as usize].unwrap());
        euf.bind_certificate_node(fb, bindings[fb.0 as usize].unwrap());
        assert!(euf.certificate_payload(&clause).is_some());
    }

    #[test]
    fn compressed_congruence_export_uses_only_clause_premises() {
        let (mut euf, [a, b, c, d, fa, fb, fc]) = fixture();
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), b, c);
        euf.register_eq(Var(2), a, c);
        euf.register_eq(Var(3), fa, fc);
        euf.register_eq(Var(4), a, d);
        assert!(euf.merge(a.0, b.0, Just::Lit(Var(0).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        assert!(euf.merge(b.0, c.0, Just::Lit(Var(1).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        assert_eq!(euf.root(fa), euf.root(fb));
        assert_eq!(euf.root(fb), euf.root(fc));
        assert!(euf
            .certificate_payload(&[Var(2).neg(), Var(3).pos()])
            .is_some());
        assert!(euf
            .certificate_payload(&[Var(4).neg(), Var(3).pos()])
            .is_none());
    }

    #[test]
    fn positive_equality_export_uses_arguments_after_boolean_node_history_changes() {
        let (mut euf, [a, b, c, _, fa, fb, fc]) = fixture();
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), b, c);
        euf.register_eq(Var(2), a, c);
        euf.register_eq(Var(3), fa, fb);
        euf.register_eq(Var(4), fa, fc);
        assert!(euf.merge(a.0, b.0, Just::Lit(Var(0).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        assert!(euf.merge(b.0, c.0, Just::Lit(Var(1).pos()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        let node = euf.var_node[4];
        assert_eq!(euf.terms.root(node), TRUE);
        let clause = [Var(2).neg(), Var(4).pos()];
        assert!(euf.certificate_payload(&clause).is_some());
        assert!(crate::engine::theory::Theory::certificate_payload(&euf, &clause).is_some());
    }

    #[test]
    fn failed_merge_export_retains_uninstalled_conflict_edge() {
        let (mut euf, [a, b, _, _, fa, fb, _]) = fixture();
        euf.register_eq(Var(0), a, b);
        euf.register_eq(Var(1), fa, fb);
        let equality = euf.var_node[1];
        assert!(euf.merge(equality, FALSE, Just::Lit(Var(1).neg()), &mut NoEvents));
        assert!(euf.process_pending(&mut NoEvents));
        assert!(euf.merge(a.0, b.0, Just::Lit(Var(0).pos()), &mut NoEvents));
        assert!(!euf.process_pending(&mut NoEvents));
        assert!(euf.failed_merge.is_some());
        assert!(euf
            .certificate_payload(&[Var(0).neg(), Var(1).pos()])
            .is_some());
        assert!(euf.certificate_payload(&[Var(1).pos()]).is_none());
    }
}
