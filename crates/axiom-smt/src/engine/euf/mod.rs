//! Backtrackable congruence closure over uninterpreted functions and Boolean terms.
//!
//! An equality atom is an internal Boolean `eq` node. It joins the `true` class when its
//! arguments merge and the `false` class by congruence with a false `eq` node over the same
//! classes, so disequalities, their propagation and their conflicts all reduce to keeping
//! `true` and `false` apart.

mod explain;
#[cfg(test)]
mod explain_prop_tests;
mod table;
#[cfg(test)]
mod tests;
mod uses;
mod witness;

use std::convert::Infallible;
use std::hash::Hasher;
use std::mem;

#[cfg(any(test, feature = "certify"))]
use super::hash::FxHashSet;
use super::hash::{FxHashMap, FxHasher};
use super::lit::{Lit, Var};
use super::theory::{
    DisequalityEvent, EufEvent, FinalCheck, MergeEvent, MergeReason, Theory, TheoryCtx,
};
use explain::{Explainer, Forest, Shortcuts};
use table::SigTable;
use uses::UseLists;

/// Dense e-graph node index.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Uninterpreted function symbol chosen by the caller; constants are nullary applications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncId(pub u32);

impl FuncId {
    /// Symbols from this value up are reserved for built-in nodes.
    pub const RESERVED: u32 = EQ_FUNC;
}

#[cfg(test)]
pub(crate) type BoundCertificateRequests =
    std::sync::Arc<std::sync::Mutex<Vec<(Vec<Lit>, Vec<Option<u32>>)>>>;

const NONE: u32 = u32::MAX;
const TRUE: u32 = 0;
const FALSE: u32 = 1;
const EQ_FUNC: u32 = u32::MAX - 1;
const BOOL_FUNC: u32 = u32::MAX;

/// Why two nodes are equal: the label of a proof-forest edge or of a pending merge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Just {
    Axiom,
    Lit(Lit),
    /// Applications whose arguments are pairwise equal.
    Congruence,
    /// `eq` nodes whose arguments are equal crosswise.
    CongruenceSwapped,
    /// The `eq` node's arguments are equal; links the node with `true`.
    EqArgs(u32),
}

#[derive(Clone, Copy, Debug)]
struct Merge {
    a: u32,
    b: u32,
    just: Just,
}

trait EventSink {
    fn merge(&mut self, _event: MergeEvent) {}
    fn disequality(&mut self, _event: DisequalityEvent) {}
}

struct NoEvents;

impl EventSink for NoEvents {}

struct CollectEvents<'a>(&'a mut Vec<EufEvent>);

impl EventSink for CollectEvents<'_> {
    fn merge(&mut self, event: MergeEvent) {
        self.0.push(EufEvent::Merge(event));
    }

    fn disequality(&mut self, event: DisequalityEvent) {
        self.0.push(EufEvent::Disequality(event));
    }
}

impl Just {
    fn event_reason(self) -> MergeReason {
        match self {
            Self::Axiom | Self::EqArgs(_) => MergeReason::Axiom,
            Self::Lit(lit) => MergeReason::Literal(lit),
            Self::Congruence | Self::CongruenceSwapped => MergeReason::Congruence,
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Undo {
    Merge(MergeUndo),
    /// An application entered the table above level 0; it leaves and re-enters on undo.
    Activate(u32),
}

/// Undo record of one merge above level 0.
#[derive(Clone, Copy, Debug)]
struct MergeUndo {
    absorbed: u32,
    survivor: u32,
    /// Endpoints of the proof-forest edge the merge added; later re-rooting may flip it.
    edge: (u32, u32),
    /// Parents re-entered under the survivor, the tail of its use list.
    reinserted: u32,
    collided_len: u32,
}

/// Undo-trail and delivery lengths when a level opened.
#[derive(Clone, Copy, Debug)]
struct LevelMark {
    trail: u32,
    delivered: u32,
}

/// Search counters for diagnostics and tuning.
#[derive(Clone, Debug, Default)]
pub struct EufStats {
    pub merges: u64,
    pub congruences: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub explanations: u64,
}

/// An application's signature under the current roots, as the table keys it: the symbol and
/// the first two argument roots in argument order, `NONE` past the arity. With more arguments,
/// `first` is `NONE` and `second` hashes all argument roots, so matching compares the
/// arguments themselves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sig {
    func: u32,
    first: u32,
    second: u32,
}

impl Sig {
    #[inline]
    fn is_wide(self) -> bool {
        self.first == NONE
    }

    /// Equal for signatures that agree.
    #[inline]
    fn hash(self) -> u32 {
        if self.is_wide() {
            return self.second;
        }
        let (low, high) = if self.func == EQ_FUNC {
            (self.first.min(self.second), self.first.max(self.second))
        } else {
            (self.first, self.second)
        };
        let mut hasher = FxHasher::default();
        hasher.write_u32(self.func);
        hasher.write_u32(low);
        hasher.write_u32(high);
        // The multiplicative mix leaves the high half best distributed.
        (hasher.finish() >> 32) as u32
    }

    /// Whether the recorded parts agree; `eq` nodes agree crosswise too.
    #[inline]
    fn agrees(self, other: Sig) -> bool {
        self.func == other.func
            && ((self.first == other.first && self.second == other.second)
                || (self.func == EQ_FUNC
                    && self.first == other.second
                    && self.second == other.first))
    }

    /// Justifies merging applications whose current signatures agree.
    #[inline]
    fn congruence_just(self, other: Sig) -> Just {
        if self.func == EQ_FUNC && self.first != other.first {
            Just::CongruenceSwapped
        } else {
            Just::Congruence
        }
    }
}

/// A node's symbol and arguments. Arguments past the second live in `Terms::wide_args`, from
/// index `args[0]` on.
#[derive(Clone, Copy, Debug)]
struct Node {
    func: u32,
    arity: u32,
    args: [u32; 2],
}

/// Term structure and class roots: everything a signature depends on.
#[derive(Default)]
struct Terms {
    nodes: Vec<Node>,
    wide_args: Vec<u32>,
    root: Vec<u32>,
}

impl Terms {
    #[inline]
    fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    fn args(&self, n: u32) -> &[u32] {
        let node = &self.nodes[n as usize];
        let arity = node.arity as usize;
        if arity <= 2 {
            &node.args[..arity]
        } else {
            let start = node.args[0] as usize;
            &self.wide_args[start..start + arity]
        }
    }

    fn push(&mut self, func: u32, args: &[u32]) {
        let mut inline = [0; 2];
        if args.len() <= 2 {
            inline[..args.len()].copy_from_slice(args);
        } else {
            inline[0] = self.wide_args.len() as u32;
            self.wide_args.extend_from_slice(args);
        }
        self.root.push(self.nodes.len() as u32);
        self.nodes.push(Node {
            func,
            arity: args.len() as u32,
            args: inline,
        });
    }

    #[inline]
    fn root(&self, n: u32) -> u32 {
        self.root[n as usize]
    }

    #[inline]
    fn is_eq(&self, n: u32) -> bool {
        self.nodes[n as usize].func == EQ_FUNC
    }

    /// Argument roots of an `eq` node in ascending order.
    #[inline]
    fn eq_roots(&self, n: u32) -> (u32, u32) {
        let args = self.args(n);
        let (x, y) = (self.root(args[0]), self.root(args[1]));
        (x.min(y), x.max(y))
    }

    fn sig(&self, n: u32) -> Sig {
        let Node { func, arity, args } = self.nodes[n as usize];
        let (first, second) = match arity {
            1 => (self.root(args[0]), NONE),
            2 => (self.root(args[0]), self.root(args[1])),
            _ => {
                let mut hasher = FxHasher::default();
                hasher.write_u32(func);
                for &arg in self.args(n) {
                    hasher.write_u32(self.root(arg));
                }
                (NONE, (hasher.finish() >> 32) as u32)
            }
        };
        Sig {
            func,
            first,
            second,
        }
    }

    fn same_sig(&self, p: u32, q: u32) -> bool {
        if self.nodes[p as usize].func != self.nodes[q as usize].func {
            return false;
        }
        if self.is_eq(p) {
            return self.eq_roots(p) == self.eq_roots(q);
        }
        let (ps, qs) = (self.args(p), self.args(q));
        ps.len() == qs.len()
            && ps
                .iter()
                .zip(qs)
                .all(|(&x, &y)| self.root(x) == self.root(y))
    }
}

/// Backtrackable congruence closure over uninterpreted functions and Boolean terms.
pub struct Euf {
    terms: Terms,
    /// Circular list of each class's members.
    next: Vec<u32>,
    /// Class size, valid at roots.
    size: Vec<u32>,
    /// Applications with an argument in the class, valid at roots.
    parents: UseLists,
    /// Whether the node's table entry is live, making it its signature's representative.
    in_table: Vec<bool>,
    proof_parent: Vec<u32>,
    proof_just: Vec<Just>,
    /// First atom variable the node defines; further ones chain through `var_next`.
    atom_head: Vec<u32>,
    var_node: Vec<u32>,
    var_next: Vec<u32>,
    /// Atom literals in delivery order, which is the core's trail order.
    delivered: Vec<Lit>,
    /// Position of each atom variable's literal in `delivered`, or `NONE`.
    delivered_at: Vec<u32>,
    /// Length of `delivered` when the variable was last propagated.
    propagated_at: Vec<u32>,
    apps: FxHashMap<Box<[u32]>, u32>,
    key: Vec<u32>,
    table: SigTable,
    pending: Vec<Merge>,
    moved: Vec<u32>,
    /// Parents that met a congruent representative above level 0; their dead table entries
    /// revive on undo.
    collided: Vec<u32>,
    trail: Vec<Undo>,
    level_marks: Vec<LevelMark>,
    /// Nodes with atoms that joined the `true` or `false` class since the last flush.
    joined: Vec<u32>,
    /// Atoms whose node was already `true` or `false` when registered.
    decided_atoms: Vec<u32>,
    /// Applications taken out of the table by a pop, re-entered once it completes.
    reactivate: Vec<u32>,
    conflict: Vec<Lit>,
    certificate_nodes: Vec<Option<crate::certify::QfUfNode>>,
    witness_scratch: std::cell::RefCell<witness::Scratch>,
    #[cfg(test)]
    witness_reference_scratch: std::cell::RefCell<witness::reference::Scratch>,
    #[cfg(test)]
    bound_certificate_requests: Option<BoundCertificateRequests>,
    failed_merge: Option<Merge>,
    lemma: Vec<Lit>,
    explainer: Explainer,
    model_root: Vec<u32>,
    stats: EufStats,
}

impl Default for Euf {
    fn default() -> Self {
        Self::new()
    }
}

impl Euf {
    pub fn new() -> Self {
        let mut euf = Self {
            terms: Terms::default(),
            next: Vec::new(),
            size: Vec::new(),
            parents: UseLists::default(),
            in_table: Vec::new(),
            proof_parent: Vec::new(),
            proof_just: Vec::new(),
            atom_head: Vec::new(),
            var_node: Vec::new(),
            var_next: Vec::new(),
            delivered: Vec::new(),
            delivered_at: Vec::new(),
            propagated_at: Vec::new(),
            apps: FxHashMap::default(),
            key: Vec::new(),
            table: SigTable::default(),
            pending: Vec::new(),
            moved: Vec::new(),
            collided: Vec::new(),
            trail: Vec::new(),
            level_marks: Vec::new(),
            joined: Vec::new(),
            decided_atoms: Vec::new(),
            reactivate: Vec::new(),
            conflict: Vec::new(),
            certificate_nodes: Vec::new(),
            witness_scratch: std::cell::RefCell::new(witness::Scratch::default()),
            #[cfg(test)]
            witness_reference_scratch: std::cell::RefCell::new(
                witness::reference::Scratch::default(),
            ),
            #[cfg(test)]
            bound_certificate_requests: None,
            failed_merge: None,
            lemma: Vec::new(),
            explainer: Explainer::default(),
            model_root: Vec::new(),
            stats: EufStats::default(),
        };
        euf.push_node(BOOL_FUNC, &[]);
        euf.push_node(BOOL_FUNC, &[]);
        // `eq(true, false)` is false by axiom, so equalities between Boolean terms of
        // opposite value are false by congruence.
        let distinct = euf.eq_node(TRUE, FALSE);
        euf.pending.push(Merge {
            a: distinct,
            b: FALSE,
            just: Just::Axiom,
        });
        euf.process_pending(&mut NoEvents);
        euf
    }

    /// The Boolean constant `true`; distinct from `false_node` by construction.
    pub fn true_node(&self) -> NodeId {
        NodeId(TRUE)
    }

    pub fn false_node(&self) -> NodeId {
        NodeId(FALSE)
    }

    /// Hash-consed application node; `func.0` must be below `FuncId::RESERVED`.
    pub fn app(&mut self, func: FuncId, args: &[NodeId]) -> NodeId {
        assert!(
            func.0 < FuncId::RESERVED,
            "function symbol {} is reserved",
            func.0
        );
        let count = self.terms.len() as u32;
        assert!(
            args.iter().all(|arg| arg.0 < count),
            "argument is not a node"
        );
        self.key.clear();
        self.key.push(func.0);
        self.key.extend(args.iter().map(|arg| arg.0));
        NodeId(self.intern())
    }

    /// `var` is true exactly when `a` and `b` are equal.
    pub fn register_eq(&mut self, var: Var, a: NodeId, b: NodeId) {
        let count = self.terms.len() as u32;
        assert!(a.0 < count && b.0 < count, "equality side is not a node");
        let eq = self.eq_node(a.0, b.0);
        self.attach_atom(var, eq);
    }

    /// `var` is true exactly when the Boolean-sorted `node` equals `true_node`.
    pub fn register_bool(&mut self, var: Var, node: NodeId) {
        assert!(node.0 < self.terms.len() as u32, "atom is not a node");
        self.attach_atom(var, node.0);
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn can_retire_atom(&self, variable: Var) -> bool {
        self.atom_membership(variable)
            && self.delivered_at.get(variable.index()) == Some(&NONE)
            && !self
                .delivered
                .iter()
                .any(|literal| literal.var() == variable)
            && !self
                .pending
                .iter()
                .any(|merge| matches!(merge.just, Just::Lit(literal) if literal.var() == variable))
            && !self
                .proof_parent
                .iter()
                .zip(&self.proof_just)
                .any(|(&parent, &just)| {
                    parent != NONE
                        && matches!(just, Just::Lit(literal) if literal.var() == variable)
                })
    }

    /// Answer `can_retire_atom` for every candidate after one scan of `delivered`, `pending` and
    /// the proof forest: `named` holds the variables a delivered literal, a pending merge or a
    /// live proof edge still names, so each candidate's answer is its `atom_membership`, its
    /// `delivered_at` position and a named lookup.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn can_retire_atoms(&self, variables: &[Var]) -> Vec<bool> {
        let mut named = FxHashSet::default();
        for &literal in &self.delivered {
            named.insert(literal.var());
        }
        for merge in &self.pending {
            if let Just::Lit(literal) = merge.just {
                named.insert(literal.var());
            }
        }
        for (&parent, &just) in self.proof_parent.iter().zip(&self.proof_just) {
            if parent != NONE {
                if let Just::Lit(literal) = just {
                    named.insert(literal.var());
                }
            }
        }
        let answers: Vec<bool> = variables
            .iter()
            .map(|&variable| {
                self.atom_membership(variable)
                    && self.delivered_at.get(variable.index()) == Some(&NONE)
                    && !named.contains(&variable)
            })
            .collect();
        #[cfg(debug_assertions)]
        for (variable, &answer) in variables.iter().zip(&answers) {
            assert_eq!(
                answer,
                self.can_retire_atom(*variable),
                "one-scan can_retire_atoms diverges from can_retire_atom",
            );
        }
        answers
    }

    #[cfg(any(test, feature = "certify"))]
    fn atom_membership(&self, variable: Var) -> bool {
        let Some(&node) = self.var_node.get(variable.index()) else {
            return false;
        };
        let Some(&head) = self.atom_head.get(node as usize) else {
            return false;
        };
        let mut current = head;
        while current != NONE {
            if current == variable.0 {
                return true;
            }
            let Some(&next) = self.var_next.get(current as usize) else {
                return false;
            };
            current = next;
        }
        false
    }

    /// Retire every candidate that `can_retire_atoms` answered, all-or-nothing: if any candidate
    /// is refused, return without changing anything; otherwise unlink each from its node's atom
    /// list (bounded by that node's list) and prune `decided_atoms` once for the whole batch.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn retire_atoms(&mut self, variables: &[Var]) -> bool {
        let answers = self.can_retire_atoms(variables);
        if answers.iter().any(|&retire| !retire) {
            return false;
        }
        for &variable in variables {
            let index = variable.index();
            let node = self.var_node[index] as usize;
            let mut previous = NONE;
            let mut current = self.atom_head[node];
            while current != NONE && current != variable.0 {
                previous = current;
                current = self.var_next[current as usize];
            }
            assert_eq!(current, variable.0);
            if previous == NONE {
                self.atom_head[node] = self.var_next[index];
            } else {
                self.var_next[previous as usize] = self.var_next[index];
            }
            self.var_node[index] = NONE;
            self.var_next[index] = NONE;
            self.propagated_at[index] = 0;
        }
        let retiring: FxHashSet<u32> = variables.iter().map(|&variable| variable.0).collect();
        self.decided_atoms.retain(|&held| !retiring.contains(&held));
        true
    }

    #[cfg(test)]
    pub(crate) fn inject_atom_retirement_state_for_test(&mut self, variable: Var, field: u8) {
        let node = self.var_node[variable.index()];
        match field {
            9 => {
                self.delivered_at[variable.index()] = self.delivered.len() as u32;
                self.delivered.push(variable.pos());
            }
            10 => self.pending.push(Merge {
                a: node,
                b: TRUE,
                just: Just::Lit(variable.pos()),
            }),
            11 => {
                self.proof_parent[node as usize] = TRUE;
                self.proof_just[node as usize] = Just::Lit(variable.pos());
            }
            18 => self.delivered_at[variable.index()] = 0,
            19 => self.delivered.push(variable.pos()),
            20 => self.var_node[variable.index()] = NONE,
            22 => self.atom_head[node as usize] = NONE,
            _ => unreachable!(),
        }
    }

    /// Current class representative; nodes with equal roots are equal under the current
    /// assignment.
    pub fn root(&self, node: NodeId) -> NodeId {
        NodeId(self.terms.root(node.0))
    }

    /// Appends the delivered literals whose conjunction makes the equal nodes `left` and `right` equal.
    pub(crate) fn explain_equal_nodes(&mut self, left: NodeId, right: NodeId, out: &mut Vec<Lit>) {
        assert_eq!(
            self.root(left),
            self.root(right),
            "equality explanation requires equal nodes"
        );
        self.explainer.begin();
        self.explainer.add_pair(left.0, right.0);
        let limit = u32::try_from(self.delivered.len()).expect("delivered literal capacity");
        self.run_explainer(limit, out);
    }

    /// Class representative in the assignment last accepted by `final_check`, which stays
    /// valid after the core backtracks.
    pub fn model_root(&self, node: NodeId) -> NodeId {
        NodeId(
            self.model_root
                .get(node.0 as usize)
                .copied()
                .unwrap_or(node.0),
        )
    }

    /// Explicit disequalities from the saved satisfying assignment, never live roots.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn saved_disequalities(
        &self,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<(u32, u32)>, crate::check_control::StopReason> {
        let mut pairs = Vec::new();
        let Some(&false_root) = self.model_root.get(FALSE as usize) else {
            return Ok(pairs);
        };
        for n in 0..self.model_root.len() as u32 {
            control.poll()?;
            if self.terms.is_eq(n) && self.model_root[n as usize] == false_root {
                let args = self.terms.args(n);
                let a = self.model_root[args[0] as usize];
                let b = self.model_root[args[1] as usize];
                pairs.try_reserve(1).map_err(|_| {
                    control
                        .exhaust(crate::check_control::ResourceKind::Memory)
                        .unwrap_err()
                })?;
                pairs.push((a.min(b), a.max(b)));
            }
        }
        pairs.sort_unstable();
        pairs.dedup();
        Ok(pairs)
    }

    pub fn num_nodes(&self) -> u32 {
        self.terms.len() as u32
    }

    pub fn stats(&self) -> &EufStats {
        &self.stats
    }

    fn eq_node(&mut self, a: u32, b: u32) -> u32 {
        self.key.clear();
        self.key.extend([EQ_FUNC, a.min(b), a.max(b)]);
        self.intern()
    }

    /// The node for `self.key` (`[func, args..]`), created and activated if new.
    fn intern(&mut self) -> u32 {
        if let Some(&node) = self.apps.get(self.key.as_slice()) {
            return node;
        }
        let key = mem::take(&mut self.key);
        let node = self.push_node(key[0], &key[1..]);
        self.apps.insert(key.as_slice().into(), node);
        self.key = key;
        self.activate_recorded(node);
        node
    }

    fn push_node(&mut self, func: u32, args: &[u32]) -> u32 {
        let node = self.terms.len() as u32;
        assert!(node < NONE, "node space exhausted");
        self.terms.push(func, args);
        self.next.push(node);
        self.size.push(1);
        self.parents.add_list();
        self.in_table.push(false);
        self.proof_parent.push(NONE);
        self.proof_just.push(Just::Axiom);
        self.atom_head.push(NONE);
        self.explainer.grow_nodes(node as usize + 1);
        node
    }

    fn activate_recorded(&mut self, node: u32) {
        if !self.level_marks.is_empty() {
            self.trail.push(Undo::Activate(node));
        }
        self.activate(node);
    }

    /// Enters an application into the signature table and its arguments' use lists. Its
    /// parents are not active yet, so any merge this triggers cannot cascade.
    fn activate(&mut self, node: u32) {
        let arity = self.terms.args(node).len();
        if arity > 0 {
            self.table.reserve(self.terms.len());
            let sig = self.terms.sig(node);
            let (found, stored) = self.find_or_insert(node, sig);
            if found == node {
                self.in_table[node as usize] = true;
                for i in 0..arity {
                    let args = self.terms.args(node);
                    let root = self.terms.root(args[i]);
                    if args[..i].iter().all(|&arg| self.terms.root(arg) != root) {
                        self.parents.push(root, node);
                    }
                }
                self.check_eq_args(node, sig);
            } else {
                let just = sig.congruence_just(stored);
                self.pending.push(Merge {
                    a: node,
                    b: found,
                    just,
                });
            }
            self.process_pending(&mut NoEvents);
            self.joined.clear();
        }
        if self.terms.root(node) <= FALSE {
            let mut var = self.atom_head[node as usize];
            while var != NONE {
                self.decided_atoms.push(var);
                var = self.var_next[var as usize];
            }
        }
    }

    fn attach_atom(&mut self, var: Var, node: u32) {
        let v = var.index();
        if self.var_node.len() <= v {
            self.var_node.resize(v + 1, NONE);
            self.var_next.resize(v + 1, NONE);
            self.delivered_at.resize(v + 1, NONE);
            self.propagated_at.resize(v + 1, 0);
            self.explainer.grow_vars(v + 1);
        }
        assert_eq!(self.var_node[v], NONE, "{var:?} already defines an atom");
        self.var_node[v] = node;
        self.var_next[v] = self.atom_head[node as usize];
        self.atom_head[node as usize] = var.0;
        if self.terms.root(node) <= FALSE {
            self.decided_atoms.push(var.0);
        }
    }

    /// The live representative of `node`'s current signature `sig` and the signature it is
    /// stored under, or `node` itself, stored as one.
    fn find_or_insert(&mut self, node: u32, sig: Sig) -> (u32, Sig) {
        let (terms, in_table) = (&self.terms, &self.in_table);
        // A dead entry keeps a root its class has lost since, so its signature cannot agree,
        // except where it records too little.
        self.table.find_or_insert(node, sig, |other| {
            in_table[other as usize] && terms.same_sig(node, other)
        })
    }

    /// Queues joining `eq` with `true` if its current signature `sig` has equal sides.
    fn check_eq_args(&mut self, eq: u32, sig: Sig) {
        if sig.func == EQ_FUNC && sig.first == sig.second && self.terms.root(eq) != TRUE {
            self.pending.push(Merge {
                a: eq,
                b: TRUE,
                just: Just::EqArgs(eq),
            });
        }
    }

    /// Runs queued merges to a fixpoint; false on conflict, explained in `self.conflict`.
    fn process_pending(&mut self, events: &mut impl EventSink) -> bool {
        let mut i = 0;
        while i < self.pending.len() {
            let Merge { a, b, just } = self.pending[i];
            i += 1;
            if !self.merge(a, b, just, events) {
                self.pending.clear();
                return false;
            }
        }
        self.pending.clear();
        true
    }

    fn merge(&mut self, a: u32, b: u32, just: Just, events: &mut impl EventSink) -> bool {
        let (ra, rb) = (self.terms.root(a), self.terms.root(b));
        if ra == rb {
            return true;
        }
        if ra <= FALSE && rb <= FALSE {
            self.set_conflict(a, b, just);
            return false;
        }
        self.stats.merges += 1;
        events.merge(MergeEvent {
            left: NodeId(a),
            right: NodeId(b),
            reason: just.event_reason(),
        });
        // `true` and `false` stay roots so a class's truth value is its root. Otherwise the
        // class with less to relabel and re-hash is absorbed.
        let weight = |r: u32| self.size[r as usize] as usize + self.parents.len(r);
        let absorb_a = rb <= FALSE || (ra > FALSE && weight(ra) <= weight(rb));
        let (n1, n2, r1, r2) = if absorb_a {
            (a, b, ra, rb)
        } else {
            (b, a, rb, ra)
        };

        // Above level 0 the parents' entries go dead in place, as their signatures name `r1`;
        // undo revives them.
        let recording = !self.level_marks.is_empty();
        self.moved.clear();
        for &p in self.parents.get(r1) {
            let stored = &mut self.in_table[p as usize];
            if *stored {
                *stored = false;
                self.moved.push(p);
                if !recording {
                    self.table.remove(p, self.terms.sig(p));
                }
            }
        }

        let edge = if self.size[r1 as usize] <= self.size[r2 as usize] {
            (n1, n2)
        } else {
            (n2, n1)
        };
        self.link(edge.0, edge.1, just);

        let to_constant = r2 <= FALSE;
        let (root, next) = (&mut self.terms.root[..], &self.next[..]);
        let mut member = r1;
        loop {
            root[member as usize] = r2;
            if to_constant && self.atom_head[member as usize] != NONE {
                self.joined.push(member);
            }
            member = next[member as usize];
            if member == r1 {
                break;
            }
        }
        self.next.swap(r1 as usize, r2 as usize);
        self.size[r2 as usize] += self.size[r1 as usize];

        let collided_len = self.collided.len() as u32;
        let mut reinserted = 0;
        for i in 0..self.moved.len() {
            let p = self.moved[i];
            let sig = self.terms.sig(p);
            let (q, stored) = self.find_or_insert(p, sig);
            if q == p {
                self.in_table[p as usize] = true;
                self.parents.push(r2, p);
                reinserted += 1;
                self.check_eq_args(p, sig);
            } else {
                if recording {
                    self.collided.push(p);
                }
                if self.terms.root(p) != self.terms.root(q) {
                    self.stats.congruences += 1;
                    let just = sig.congruence_just(stored);
                    self.pending.push(Merge { a: p, b: q, just });
                }
            }
        }
        if recording {
            self.trail.push(Undo::Merge(MergeUndo {
                absorbed: r1,
                survivor: r2,
                edge,
                reinserted,
                collided_len,
            }));
        }
        true
    }

    /// Re-roots `from`'s proof tree at `from` and hangs it below `to`.
    fn link(&mut self, from: u32, to: u32, just: Just) {
        let (mut prev, mut prev_just, mut cur) = (to, just, from);
        while cur != NONE {
            let i = cur as usize;
            let (up, up_just) = (self.proof_parent[i], self.proof_just[i]);
            self.proof_parent[i] = prev;
            self.proof_just[i] = prev_just;
            (prev, prev_just, cur) = (cur, up_just, up);
        }
    }

    /// Reverses `merge` given that every later merge is already undone. Edge orientations
    /// changed by re-rooting stay: any orientation of a proof tree explains the same paths.
    fn undo_merge(&mut self, undo: MergeUndo) {
        let MergeUndo {
            absorbed: r1,
            survivor: r2,
            edge,
            reinserted,
            collided_len,
        } = undo;
        if reinserted > 0 {
            // Their earlier entries revive with the roots below.
            let kept = self.parents.len(r2) - reinserted as usize;
            for &p in &self.parents.get(r2)[kept..] {
                self.table.remove(p, self.terms.sig(p));
            }
            self.parents.truncate(r2, kept);
        }
        self.next.swap(r1 as usize, r2 as usize);
        self.size[r2 as usize] -= self.size[r1 as usize];
        let (root, next) = (&mut self.terms.root[..], &self.next[..]);
        let mut member = r1;
        loop {
            root[member as usize] = r1;
            member = next[member as usize];
            if member == r1 {
                break;
            }
        }
        for &p in &self.collided[collided_len as usize..] {
            self.in_table[p as usize] = true;
        }
        self.collided.truncate(collided_len as usize);
        let (from, to) = edge;
        if self.proof_parent[from as usize] == to {
            self.proof_parent[from as usize] = NONE;
        } else {
            debug_assert_eq!(self.proof_parent[to as usize], from, "merge edge vanished");
            self.proof_parent[to as usize] = NONE;
        }
    }

    /// Reverses `activate` given that every later change is already undone, so the node is
    /// the last entry of its argument classes' use lists.
    fn deactivate(&mut self, node: u32) {
        if !mem::replace(&mut self.in_table[node as usize], false) {
            return;
        }
        self.table.remove(node, self.terms.sig(node));
        let args = self.terms.args(node);
        for i in 0..args.len() {
            let root = self.terms.root(args[i]);
            if args[..i].iter().all(|&arg| self.terms.root(arg) != root) {
                let last = self.parents.pop(root);
                debug_assert_eq!(last, Some(node), "use list out of order");
            }
        }
    }

    /// Explains why merging `a` and `b` for `just` would equate `true` with `false`.
    fn set_conflict(&mut self, a: u32, b: u32, just: Just) {
        self.stats.conflicts += 1;
        self.failed_merge = Some(Merge { a, b, just });
        let mut out = mem::take(&mut self.conflict);
        out.clear();
        self.explainer.begin();
        self.explainer.add_just(&self.terms, a, b, just, &mut out);
        self.explainer.add_pair(a, self.terms.root(a));
        self.explainer.add_pair(b, self.terms.root(b));
        self.run_explainer(self.delivered.len() as u32, &mut out);
        self.conflict = out;
    }

    /// Explains the queued pairs; atom literals delivered before position `limit` may state an
    /// equality outright.
    fn run_explainer(&mut self, limit: u32, out: &mut Vec<Lit>) {
        let forest = Forest {
            parent: &self.proof_parent,
            just: &self.proof_just,
            terms: &self.terms,
            shortcuts: Shortcuts {
                apps: &self.apps,
                atom_head: &self.atom_head,
                var_next: &self.var_next,
                delivered: &self.delivered,
                delivered_at: &self.delivered_at,
                limit,
            },
        };
        self.explainer.run(&forest, out);
    }

    fn flush_propagations(&mut self, ctx: &mut TheoryCtx<'_>) -> bool {
        let mut progress = false;
        for i in 0..self.joined.len() {
            let node = self.joined[i];
            let root = self.terms.root(node);
            if root > FALSE {
                continue;
            }
            let mut var = self.atom_head[node as usize];
            while var != NONE {
                let lit = Var(var).lit(root == FALSE);
                if ctx.value(lit).is_undef() {
                    self.propagate(lit, ctx);
                    progress = true;
                }
                var = self.var_next[var as usize];
            }
        }
        self.joined.clear();
        let decided = mem::take(&mut self.decided_atoms);
        for &var in &decided {
            let Some(lit) = self.implied_lit(var) else {
                continue;
            };
            if ctx.level() == 0 {
                if ctx.value(lit).is_undef() {
                    self.propagate(lit, ctx);
                    progress = true;
                }
            } else {
                // Implied below the current level, where the literal may be unassigned or
                // decided: only a lemma keeps it once the core backtracks.
                let changes_candidate = !ctx.value(lit).is_true();
                let mut clause = mem::take(&mut self.lemma);
                clause.clear();
                self.explain_lit(lit, 0, &mut clause);
                for reason in clause.iter_mut() {
                    *reason = !*reason;
                }
                clause.push(lit);
                ctx.add_lemma(&clause);
                self.lemma = clause;
                progress |= changes_candidate;
            }
        }
        self.decided_atoms = decided;
        self.decided_atoms.clear();
        progress
    }

    fn propagate(&mut self, lit: Lit, ctx: &mut TheoryCtx<'_>) {
        self.stats.propagations += 1;
        self.propagated_at[lit.var().index()] = self.delivered.len() as u32;
        ctx.propagate(lit);
    }

    /// The literal of `var` that the classes imply, if any.
    fn implied_lit(&self, var: u32) -> Option<Lit> {
        let root = self.terms.root(self.var_node[var as usize]);
        (root <= FALSE).then(|| Var(var).lit(root == FALSE))
    }

    /// Explains `lit` by literals assigned before it; atom literals delivered before position
    /// `limit` may serve as short-cuts.
    fn explain_lit(&mut self, lit: Lit, limit: u32, out: &mut Vec<Lit>) {
        self.stats.explanations += 1;
        let node = self.var_node[lit.var().index()];
        debug_assert!(node != NONE, "{lit:?} is not an EUF atom");
        let target = if lit.is_negated() { FALSE } else { TRUE };
        self.explainer.begin();
        let args = self.terms.args(node);
        if !lit.is_negated()
            && self.terms.is_eq(node)
            && self.terms.root(args[0]) == self.terms.root(args[1])
        {
            self.explainer.add_pair(args[0], args[1]);
        } else {
            debug_assert_eq!(self.terms.root(node), target, "{lit:?} does not hold");
            self.explainer.add_pair(node, target);
        }
        self.run_explainer(limit, out);
    }

    fn assert_lits_with_events(
        &mut self,
        lits: &[Lit],
        ctx: &mut TheoryCtx<'_>,
        events: &mut impl EventSink,
    ) {
        for &lit in lits {
            let var = lit.var().index();
            let Some(&node) = self.var_node.get(var) else {
                continue;
            };
            if node == NONE {
                continue;
            }
            if self.delivered_at[var] == NONE {
                self.delivered_at[var] = self.delivered.len() as u32;
                self.delivered.push(lit);
            }
            let target = if lit.is_negated() { FALSE } else { TRUE };
            if self.terms.root(node) == target {
                continue;
            }
            if self.terms.is_eq(node) {
                let args = self.terms.args(node);
                if lit.is_negated() {
                    events.disequality(DisequalityEvent {
                        left: NodeId(args[0]),
                        right: NodeId(args[1]),
                        literal: lit,
                    });
                } else {
                    self.pending.push(Merge {
                        a: args[0],
                        b: args[1],
                        just: Just::Lit(lit),
                    });
                }
            }
            self.pending.push(Merge {
                a: node,
                b: target,
                just: Just::Lit(lit),
            });
            if !self.process_pending(events) {
                ctx.conflict(&self.conflict);
                self.joined.clear();
                return;
            }
        }
        let _ = self.flush_propagations(ctx);
    }

    /// The e-graph node an atom variable is bound to.
    pub(crate) fn var_atom_node(&self, var: Var) -> NodeId {
        NodeId(self.var_node[var.index()])
    }

    #[cfg(test)]
    pub(crate) fn certificate_node_count_for_test(&self) -> usize {
        self.certificate_nodes.iter().flatten().count()
    }

    #[cfg(test)]
    pub(crate) fn observe_bound_certificate_requests(&mut self) -> BoundCertificateRequests {
        let requests = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        self.bound_certificate_requests = Some(requests.clone());
        requests
    }

    pub(crate) fn clear_certificate_nodes(&mut self) {
        self.certificate_nodes.clear();
    }

    pub(crate) fn bind_certificate_node(&mut self, node: NodeId, term: crate::certify::QfUfNode) {
        self.explainer.relations.get_or_insert_with(Vec::new);
        self.certificate_nodes.resize(self.terms.len(), None);
        self.certificate_nodes[node.0 as usize] = Some(term);
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn certificate_node(&self, node: NodeId) -> Option<&crate::certify::QfUfNode> {
        self.certificate_nodes.get(node.0 as usize)?.as_ref()
    }

    pub(crate) fn assert_lits_observed(
        &mut self,
        lits: &[Lit],
        ctx: &mut TheoryCtx<'_>,
        events: &mut Vec<EufEvent>,
    ) {
        self.assert_lits_with_events(lits, ctx, &mut CollectEvents(events));
    }
}

impl Theory for Euf {
    #[allow(private_interfaces)]
    fn certificate_payload(&self, clause: &[Lit]) -> Option<crate::certify::TheoryPayload> {
        Euf::certificate_payload(self, clause)
    }

    #[allow(private_interfaces)]
    fn certificate_payload_bound(
        &self,
        clause: &[Lit],
        positions: &[Option<u32>],
    ) -> Option<crate::certify::TheoryPayload> {
        Euf::certificate_payload_bound(self, clause, positions)
    }

    type IncompleteReason = Infallible;

    fn push_level(&mut self) {
        self.level_marks.push(LevelMark {
            trail: self.trail.len() as u32,
            delivered: self.delivered.len() as u32,
        });
    }

    fn pop_levels(&mut self, levels: u32) {
        assert!(
            levels as usize <= self.level_marks.len(),
            "popping {levels} levels above level {}",
            self.level_marks.len()
        );
        if levels == 0 {
            return;
        }
        let keep = self.level_marks.len() - levels as usize;
        let mark = self.level_marks[keep];
        self.level_marks.truncate(keep);
        for lit in self.delivered.drain(mark.delivered as usize..) {
            self.delivered_at[lit.var().index()] = NONE;
        }
        while self.trail.len() > mark.trail as usize {
            match self.trail.pop().expect("trail above the level mark") {
                Undo::Merge(undo) => self.undo_merge(undo),
                Undo::Activate(node) => {
                    self.deactivate(node);
                    self.reactivate.push(node);
                }
            }
        }
        self.pending.clear();
        self.joined.clear();
        // Atoms whose node left `true`/`false` are reported through `joined` if it returns.
        let (terms, var_node) = (&self.terms, &self.var_node);
        self.decided_atoms
            .retain(|&var| terms.root(var_node[var as usize]) <= FALSE);
        let mut nodes = mem::take(&mut self.reactivate);
        for &node in nodes.iter().rev() {
            self.activate_recorded(node);
        }
        nodes.clear();
        self.reactivate = nodes;
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.assert_lits_with_events(lits, ctx, &mut NoEvents);
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        if self.flush_propagations(ctx) {
            return FinalCheck::Progress;
        }
        self.model_root.clone_from(&self.terms.root);
        FinalCheck::Done
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        let limit = self.propagated_at[lit.var().index()];
        self.explain_lit(lit, limit, out);
    }
}
