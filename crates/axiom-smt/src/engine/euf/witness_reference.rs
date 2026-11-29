//! The kernel the default and proofs builds compiled before every build shared one, kept as the
//! reference each test payload is compared with.
use super::super::{Euf, Just, Merge, EQ_FUNC, FALSE, NONE, TRUE};
use crate::certify::{QfUfOrderedStep, TheoryPayload};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::Lit;

thread_local! {
    static ENTERED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A `certificate_payload` call in progress on this thread, so the call it makes for its result
/// runs the kernel instead of comparing again.
pub(super) struct Entered(());

impl Entered {
    pub(super) fn enter() -> Option<Self> {
        (!ENTERED.replace(true)).then_some(Self(()))
    }
}

impl Drop for Entered {
    fn drop(&mut self) {
        ENTERED.set(false);
    }
}

impl Euf {
    pub(super) fn certificate_payload_reference(&self, clause: &[Lit]) -> Option<TheoryPayload> {
        let literals = clause
            .iter()
            .map(|lit| {
                let node = *self.var_node.get(lit.var().index())?;
                self.witness_node(node)
            })
            .collect::<Option<Box<[_]>>>()?;
        let mut kernel = Kernel::new(self, clause)?;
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
                return Some(TheoryPayload::QfUfOrderedConflict {
                    literals,
                    steps: kernel.prune(conflict),
                });
            }
            if !progress {
                break;
            }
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
pub(in crate::engine::euf) struct Scratch {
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
}

impl<'a> Kernel<'a> {
    fn new(euf: &'a Euf, clause: &[Lit]) -> Option<Self> {
        let mut kernel = Self {
            euf,
            scratch: euf.witness_reference_scratch.borrow_mut(),
        };
        kernel.begin(clause)?;
        Some(kernel)
    }

    fn begin(&mut self, clause: &[Lit]) -> Option<()> {
        self.atoms.clear();
        self.disequalities.clear();
        self.indices.clear();
        self.nodes.clear();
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
