//! Hash-consed normal forms of a query DAG, canonical up to argument order of commutative
//! operators, equality orientation, and nesting of associative ones.

use std::hash::{Hash, Hasher};

use crate::term::{Declaration, Operator};

use super::artifact::{ArtifactError, ArtifactMeta, DeclaredPass, PassDiscipline, ValidityContext};
use super::dag::Dag;
use super::hash::{FxHashMap, FxHashSet, FxHasher};

const NONE: u32 = u32::MAX;

/// A normal form; ids follow creation order, so arguments precede their parents.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct NId(u32);

impl NId {
    pub(crate) const TRUE: NId = NId(0);
    pub(crate) const FALSE: NId = NId(1);

    #[inline]
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// Normal-form operators; `UConst` and `App` carry a dense declaration index.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum NOp {
    True,
    False,
    /// A nullary symbol of an uninterpreted sort.
    UConst(u32),
    App(u32),
    Eq,
    Distinct,
    Not,
    And,
    Or,
    Xor,
    Ite,
}

/// The arena outgrew the limit given to [`Normal::subst`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Exhausted;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RewriteIdentity {
    DoubleNegation { result: u32 },
    ReflexiveEquality,
    EqualitySymmetry { left: u32, right: u32 },
}

pub(crate) fn certified_rewrite(dag: &Dag, id: u32) -> Option<RewriteIdentity> {
    let args = dag.args(id);
    match dag.node(id).operator {
        Operator::Not if args.len() == 1 => {
            let inner = args[0];
            let inner_args = dag.args(inner);
            (dag.node(inner).operator == Operator::Not && inner_args.len() == 1).then(|| {
                RewriteIdentity::DoubleNegation {
                    result: inner_args[0],
                }
            })
        }
        Operator::Equal if args.len() == 2 && args[0] == args[1] => {
            Some(RewriteIdentity::ReflexiveEquality)
        }
        Operator::Equal if args.len() == 2 && args[0] > args[1] => {
            Some(RewriteIdentity::EqualitySymmetry {
                left: args[0],
                right: args[1],
            })
        }
        _ => None,
    }
}

struct NNode {
    op: NOp,
    boolean: bool,
    hash: u32,
    start: u32,
    len: u32,
}

/// Every constructor is equivalence-preserving and uses argument ids only for identity and
/// sorting, so renaming constants commutes with normalization.
pub(crate) struct Normal {
    nodes: Vec<NNode>,
    args: Vec<NId>,
    slots: Vec<u32>,
    /// The dense index of each declaration, by [`Declaration::index`]; `NONE` when unseen.
    declarations: Vec<u32>,
    decl_boolean: Vec<bool>,
    of: Vec<u32>,
    rep: Vec<u32>,
    junction: Vec<NId>,
}

impl DeclaredPass for Normal {
    const DISCIPLINE: PassDiscipline = PassDiscipline::Local;
}

fn key_hash(op: NOp, args: &[NId]) -> u32 {
    let mut hasher = FxHasher::default();
    op.hash(&mut hasher);
    for arg in args {
        hasher.write_u32(arg.0);
    }
    let hash = hasher.finish();
    (hash ^ (hash >> 32)) as u32
}

impl Normal {
    /// One slot per hash-consed form. Every DAG node conses one form; `equal`,
    /// `distinct`, `implies`, `xor` and `ite` normalizations cons one or two
    /// auxiliary negations on top, so an unfilled DAG can need up to three forms
    /// per node, which `grow` covers by doubling. The table's first fill is the
    /// dominant cost and most DAGs fold far below one form per node, so the
    /// table starts at the node count instead of twice it.
    fn slot_capacity(dag: &Dag) -> usize {
        (dag.len() + 16).next_power_of_two()
    }

    /// Final slot table length; equal to the creation size unless `grow` doubled it.
    #[cfg(test)]
    pub(crate) fn slots_len(&self) -> usize {
        self.slots.len()
    }

    /// Normalizes every DAG node except `and`/`or` operands inlined into their parent.
    pub(crate) fn build(dag: &Dag) -> Self {
        let mut normal = Normal {
            nodes: Vec::with_capacity(dag.len() + 2),
            args: Vec::with_capacity(2 * dag.len()),
            slots: vec![NONE; Self::slot_capacity(dag)],
            declarations: Vec::new(),
            decl_boolean: Vec::new(),
            of: Vec::with_capacity(dag.len()),
            rep: Vec::with_capacity(dag.len() + 2),
            junction: Vec::new(),
        };
        normal.hc(NOp::True, &[]);
        normal.hc(NOp::False, &[]);
        let mut mapped = Vec::new();
        for id in 0..dag.len() as u32 {
            let node = dag.node(id);
            let operands = match node.operator {
                Operator::And | Operator::Or => {
                    if dag.flattened(id) {
                        normal.of.push(NONE);
                        continue;
                    }
                    dag.leaves(id)
                }
                _ => dag.args(id),
            };
            mapped.clear();
            mapped.extend(
                operands
                    .iter()
                    .map(|&operand| NId(normal.of[operand as usize])),
            );
            let form = match node.operator {
                Operator::BitVector(_) => {
                    unreachable!("bit-vector checks do not enter QF_UF normalization")
                }
                Operator::BoolConst(true) => NId::TRUE,
                Operator::BoolConst(false) => NId::FALSE,
                Operator::Apply(declaration) => {
                    let declaration = normal.declaration(declaration, dag.boolean(id));
                    if mapped.is_empty() && !dag.boolean(id) {
                        normal.hc(NOp::UConst(declaration), &[])
                    } else {
                        normal.hc(NOp::App(declaration), &mapped)
                    }
                }
                Operator::Equal => normal.mk(NOp::Eq, &mapped),
                Operator::Distinct => normal.mk(NOp::Distinct, &mapped),
                Operator::Not => normal.mk_not(mapped[0]),
                Operator::And => normal.mk(NOp::And, &mapped),
                Operator::Or => normal.mk(NOp::Or, &mapped),
                Operator::Implies => {
                    let antecedent = normal.mk_not(mapped[0]);
                    normal.mk(NOp::Or, &[antecedent, mapped[1]])
                }
                Operator::Xor => normal.mk(NOp::Xor, &mapped),
                Operator::Ite => normal.mk(NOp::Ite, &mapped),
            };
            normal.of.push(form.0);
            if normal.rep[form.index()] == NONE {
                normal.rep[form.index()] = id;
            }
        }
        normal
    }

    /// Numbers declarations in order of first occurrence; one DAG's declarations share a
    /// context generation, so [`Declaration::index`] tells them apart.
    fn declaration(&mut self, declaration: Declaration, boolean: bool) -> u32 {
        let slot = declaration.index();
        if slot >= self.declarations.len() {
            self.declarations.resize(slot + 1, NONE);
        }
        if self.declarations[slot] == NONE {
            self.declarations[slot] = self.decl_boolean.len() as u32;
            self.decl_boolean.push(boolean);
        }
        self.declarations[slot]
    }

    /// The dense index [`Self::build`] gave `declaration`.
    #[cfg(test)]
    pub(crate) fn declaration_index(&self, declaration: Declaration) -> Option<u32> {
        let index = *self.declarations.get(declaration.index())?;
        (index != NONE).then_some(index)
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub(crate) fn op(&self, x: NId) -> NOp {
        self.nodes[x.index()].op
    }

    #[inline]
    pub(crate) fn args(&self, x: NId) -> &[NId] {
        let node = &self.nodes[x.index()];
        &self.args[node.start as usize..(node.start + node.len) as usize]
    }

    #[inline]
    pub(crate) fn boolean(&self, x: NId) -> bool {
        self.nodes[x.index()].boolean
    }

    #[inline]
    pub(crate) fn is_uconst(&self, x: NId) -> bool {
        matches!(self.op(x), NOp::UConst(_))
    }

    /// The normal form of a DAG node; `None` for `and`/`or` operands inlined into their parent.
    pub(crate) fn of(&self, dag_node: u32) -> Option<NId> {
        let form = self.of[dag_node as usize];
        (form != NONE).then_some(NId(form))
    }

    /// The first DAG node whose normal form is `x`.
    pub(crate) fn rep(&self, x: NId) -> Option<u32> {
        let node = self.rep[x.index()];
        (node != NONE).then_some(node)
    }

    /// The node with exactly this operator and argument list, without normalizing.
    pub(crate) fn find(&self, op: NOp, args: &[NId]) -> Option<NId> {
        let hash = key_hash(op, args);
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let id = self.slots[slot];
            if id == NONE {
                return None;
            }
            if self.matches(id, hash, op, args) {
                return Some(NId(id));
            }
            slot = (slot + 1) & mask;
        }
    }

    fn matches(&self, id: u32, hash: u32, op: NOp, args: &[NId]) -> bool {
        let node = &self.nodes[id as usize];
        node.hash == hash
            && node.op == op
            && &self.args[node.start as usize..(node.start + node.len) as usize] == args
    }

    fn hc(&mut self, op: NOp, args: &[NId]) -> NId {
        let hash = key_hash(op, args);
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let id = self.slots[slot];
            if id == NONE {
                break;
            }
            if self.matches(id, hash, op, args) {
                return NId(id);
            }
            slot = (slot + 1) & mask;
        }
        let boolean = match op {
            NOp::UConst(_) => false,
            NOp::App(declaration) => self.decl_boolean[declaration as usize],
            NOp::Ite => self.boolean(args[1]),
            _ => true,
        };
        let id = self.nodes.len() as u32;
        self.nodes.push(NNode {
            op,
            boolean,
            hash,
            start: self.args.len() as u32,
            len: args.len() as u32,
        });
        self.args.extend_from_slice(args);
        self.rep.push(NONE);
        self.slots[slot] = id;
        if 2 * self.nodes.len() > self.slots.len() {
            self.grow();
        }
        NId(id)
    }

    fn grow(&mut self) {
        let mut slots = vec![NONE; 2 * self.slots.len()];
        let mask = slots.len() - 1;
        for (id, node) in self.nodes.iter().enumerate() {
            let mut slot = node.hash as usize & mask;
            while slots[slot] != NONE {
                slot = (slot + 1) & mask;
            }
            slots[slot] = id as u32;
        }
        self.slots = slots;
    }

    fn negated(&self, x: NId) -> Option<NId> {
        (self.op(x) == NOp::Not).then(|| self.args(x)[0])
    }

    fn strip(&self, x: NId) -> (NId, bool) {
        match self.negated(x) {
            Some(inner) => (inner, true),
            None => (x, false),
        }
    }

    /// Hash-conses the normal form of `op(args)`; `args` must be normal forms.
    pub(crate) fn mk(&mut self, op: NOp, args: &[NId]) -> NId {
        match op {
            NOp::True => NId::TRUE,
            NOp::False => NId::FALSE,
            NOp::UConst(_) | NOp::App(_) => self.hc(op, args),
            NOp::Eq => self.mk_eq(args),
            NOp::Distinct => self.mk_distinct(args),
            NOp::Not => self.mk_not(args[0]),
            NOp::And | NOp::Or => self.mk_junction(op, args),
            NOp::Xor => self.mk_xor(args),
            NOp::Ite => self.mk_ite(args[0], args[1], args[2]),
        }
    }

    pub(crate) fn mk_not(&mut self, x: NId) -> NId {
        match self.op(x) {
            NOp::True => NId::FALSE,
            NOp::False => NId::TRUE,
            NOp::Not => self.args(x)[0],
            _ => self.hc(NOp::Not, &[x]),
        }
    }

    fn mk_eq(&mut self, args: &[NId]) -> NId {
        if let [left, right] = *args {
            if self.boolean(left) {
                return self.mk_iff(left, right);
            }
            return match left.cmp(&right) {
                std::cmp::Ordering::Equal => NId::TRUE,
                std::cmp::Ordering::Less => self.hc(NOp::Eq, &[left, right]),
                std::cmp::Ordering::Greater => self.hc(NOp::Eq, &[right, left]),
            };
        }
        let mut sorted = args.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.len() == 1 {
            NId::TRUE
        } else {
            self.hc(NOp::Eq, &sorted)
        }
    }

    fn mk_iff(&mut self, left: NId, right: NId) -> NId {
        let (left, left_negated) = self.strip(left);
        let (right, right_negated) = self.strip(right);
        let iff = if left == right {
            NId::TRUE
        } else if left == NId::TRUE {
            right
        } else if right == NId::TRUE {
            left
        } else if left == NId::FALSE {
            self.mk_not(right)
        } else if right == NId::FALSE {
            self.mk_not(left)
        } else {
            self.hc(NOp::Eq, &[left.min(right), left.max(right)])
        };
        if left_negated != right_negated {
            self.mk_not(iff)
        } else {
            iff
        }
    }

    fn mk_distinct(&mut self, args: &[NId]) -> NId {
        if self.boolean(args[0]) {
            // Two truth values cannot be pairwise distinct across three arguments.
            if args.len() > 2 {
                return NId::FALSE;
            }
            let iff = self.mk_iff(args[0], args[1]);
            return self.mk_not(iff);
        }
        let mut sorted = args.to_vec();
        sorted.sort_unstable();
        if sorted.windows(2).any(|pair| pair[0] == pair[1]) {
            return NId::FALSE;
        }
        if sorted.len() == 2 {
            let eq = self.hc(NOp::Eq, &sorted);
            self.mk_not(eq)
        } else {
            self.hc(NOp::Distinct, &sorted)
        }
    }

    fn mk_junction(&mut self, op: NOp, args: &[NId]) -> NId {
        let (unit, zero) = if op == NOp::And {
            (NId::TRUE, NId::FALSE)
        } else {
            (NId::FALSE, NId::TRUE)
        };
        if args.contains(&zero) {
            return zero;
        }
        let mut operands = std::mem::take(&mut self.junction);
        operands.clear();
        for &arg in args {
            if arg == unit {
                continue;
            }
            if self.op(arg) == op {
                operands.extend_from_slice(self.args(arg));
            } else {
                operands.push(arg);
            }
        }
        operands.sort_unstable();
        operands.dedup();
        let complementary = operands.iter().any(|&operand| {
            self.negated(operand)
                .is_some_and(|inner| operands.binary_search(&inner).is_ok())
        });
        let form = if complementary {
            zero
        } else {
            match operands.len() {
                0 => unit,
                1 => operands[0],
                _ => self.hc(op, &operands),
            }
        };
        self.junction = operands;
        form
    }

    fn mk_xor(&mut self, args: &[NId]) -> NId {
        let mut negated = false;
        let mut operands = Vec::with_capacity(args.len());
        for &arg in args {
            let (arg, flipped) = self.strip(arg);
            negated ^= flipped;
            match self.op(arg) {
                NOp::True => negated = !negated,
                NOp::False => {}
                NOp::Xor => operands.extend_from_slice(self.args(arg)),
                _ => operands.push(arg),
            }
        }
        operands.sort_unstable();
        // `x xor x` is false, so equal operands cancel in pairs.
        let mut kept = Vec::with_capacity(operands.len());
        let mut index = 0;
        while index < operands.len() {
            if index + 1 < operands.len() && operands[index] == operands[index + 1] {
                index += 2;
            } else {
                kept.push(operands[index]);
                index += 1;
            }
        }
        let xor = match kept.len() {
            0 => NId::FALSE,
            1 => kept[0],
            _ => self.hc(NOp::Xor, &kept),
        };
        if negated {
            self.mk_not(xor)
        } else {
            xor
        }
    }

    fn mk_ite(&mut self, condition: NId, then: NId, otherwise: NId) -> NId {
        if condition == NId::TRUE || then == otherwise {
            return then;
        }
        if condition == NId::FALSE {
            return otherwise;
        }
        let (condition, negated) = self.strip(condition);
        let (then, otherwise) = if negated {
            (otherwise, then)
        } else {
            (then, otherwise)
        };
        if self.boolean(then) {
            match (then, otherwise) {
                (NId::TRUE, NId::FALSE) => return condition,
                (NId::FALSE, NId::TRUE) => return self.mk_not(condition),
                (NId::TRUE, _) => return self.mk_junction(NOp::Or, &[condition, otherwise]),
                (NId::FALSE, _) => {
                    let negation = self.mk_not(condition);
                    return self.mk_junction(NOp::And, &[negation, otherwise]);
                }
                (_, NId::TRUE) => {
                    let negation = self.mk_not(condition);
                    return self.mk_junction(NOp::Or, &[negation, then]);
                }
                (_, NId::FALSE) => return self.mk_junction(NOp::And, &[condition, then]),
                _ => {}
            }
        }
        self.hc(NOp::Ite, &[condition, then, otherwise])
    }

    /// Adds the top-level conjuncts of `x` to `out`, splitting `and` and negated `or`.
    #[cfg(test)]
    pub(crate) fn conj(&mut self, x: NId, out: &mut Conjuncts) {
        let mut pending = vec![x];
        while let Some(x) = pending.pop() {
            match self.op(x) {
                NOp::True => {}
                NOp::And => pending.extend(self.args(x).iter().rev()),
                NOp::Not if self.op(self.args(x)[0]) == NOp::Or => {
                    let disjunction = self.args(x)[0];
                    for index in (0..self.args(disjunction).len()).rev() {
                        let negation = self.mk_not(self.args(disjunction)[index]);
                        pending.push(negation);
                    }
                }
                _ => {
                    out.insert(x);
                }
            }
        }
    }

    /// The conjuncts of the DAG's assertions followed by its assumption literals.
    pub(crate) fn conjuncts(&mut self, dag: &Dag) -> Conjuncts {
        self.artifact_conjuncts(dag)
            .expect("captured normalization inputs have compatible metadata")
    }

    fn artifact_conj(&mut self, x: NId, metadata: &ArtifactMeta, out: &mut Conjuncts) {
        let mut registered = false;
        let mut pending = vec![x];
        while let Some(x) = pending.pop() {
            match self.op(x) {
                NOp::True => {}
                NOp::And => pending.extend(self.args(x).iter().rev()),
                NOp::Not if self.op(self.args(x)[0]) == NOp::Or => {
                    let disjunction = self.args(x)[0];
                    for index in (0..self.args(disjunction).len()).rev() {
                        let negation = self.mk_not(self.args(disjunction)[index]);
                        pending.push(negation);
                    }
                }
                _ => {
                    if !registered {
                        out.register_source(metadata);
                        registered = true;
                    }
                    out.insert(x);
                }
            }
        }
    }

    pub(crate) fn artifact_conjuncts(&mut self, dag: &Dag) -> Result<Conjuncts, ArtifactError> {
        let mut out = Conjuncts::default();
        for (index, &assertion) in dag.assertions.iter().enumerate() {
            let form = self
                .of(assertion)
                .expect("assertion roots are never inlined");
            let metadata = ArtifactMeta::new(
                Self::DISCIPLINE,
                dag.assertion_provenance(index).clone(),
                ValidityContext::Local,
            )?;
            self.artifact_conj(form, &metadata, &mut out);
        }
        for (index, &(atom, negated)) in dag.assumptions.iter().enumerate() {
            let form = self.of(atom).expect("assumption atoms are never inlined");
            let literal = if negated { self.mk_not(form) } else { form };
            let metadata = dag.assumption_metadata(index).clone();
            self.artifact_conj(literal, &metadata, &mut out);
        }
        Ok(out)
    }

    /// The normal form of `x` with each constant of the renaming's set replaced by its image;
    /// fails once the arena holds more than `limit` nodes.
    pub(crate) fn subst(
        &mut self,
        root: NId,
        renaming: &mut Renaming,
        masks: &mut ConeMasks,
        limit: usize,
    ) -> Result<NId, Exhausted> {
        if masks.mask(self, root) == 0 {
            return Ok(root);
        }
        renaming.reserve(self.len());
        let mut pending = std::mem::take(&mut renaming.pending);
        let mut mapped = std::mem::take(&mut renaming.mapped);
        pending.clear();
        pending.push((root, false));
        let mut result = Ok(());
        while let Some((x, expanded)) = pending.pop() {
            if renaming.image(x).is_some() {
                continue;
            }
            if !expanded {
                if self.is_uconst(x) {
                    let position = masks.cached(x).trailing_zeros() as usize;
                    renaming.record(x, renaming.images[position]);
                    continue;
                }
                pending.push((x, true));
                for &arg in self.args(x) {
                    if masks.cached(arg) != 0 && renaming.image(arg).is_none() {
                        pending.push((arg, false));
                    }
                }
            } else {
                mapped.clear();
                for &arg in self.args(x) {
                    mapped.push(renaming.image(arg).unwrap_or(arg));
                }
                let image = self.mk(self.op(x), &mapped);
                if self.len() > limit {
                    result = Err(Exhausted);
                    break;
                }
                renaming.record(x, image);
            }
        }
        renaming.pending = pending;
        renaming.mapped = mapped;
        result.map(|()| renaming.image(root).expect("root image recorded"))
    }
}

/// Top-level conjuncts in first-insertion order, with one metadata record per source that
/// supplied a conjunct. No record is kept per conjunct: the only reader composes them all.
#[derive(Default)]
pub(crate) struct Conjuncts {
    order: Vec<NId>,
    members: FxHashSet<NId>,
    sources: Vec<ArtifactMeta>,
}

impl Conjuncts {
    pub(crate) fn insert(&mut self, x: NId) -> bool {
        let fresh = self.members.insert(x);
        if fresh {
            self.order.push(x);
        }
        fresh
    }

    /// Record the metadata of one source that supplies conjuncts.
    pub(crate) fn register_source(&mut self, metadata: &ArtifactMeta) {
        self.sources.push(metadata.clone());
    }

    pub(crate) fn contains(&self, x: NId) -> bool {
        self.members.contains(&x)
    }

    pub(crate) fn as_slice(&self) -> &[NId] {
        &self.order
    }

    pub(crate) fn len(&self) -> usize {
        self.order.len()
    }

    /// The composition of every supplying source's metadata, `None` when no source supplied a
    /// conjunct.
    pub(crate) fn composed_metadata(&self) -> Result<Option<ArtifactMeta>, ArtifactError> {
        ArtifactMeta::compose_all(self.sources.iter())
    }
}

/// For a set `C` of at most 64 constants, the members of `C` below each node, as bitsets
/// indexed by position in `C`, computed on demand.
pub(crate) struct ConeMasks {
    positions: FxHashMap<NId, u32>,
    epoch: u32,
    stamp: Vec<u32>,
    mask: Vec<u64>,
    pending: Vec<(NId, bool)>,
}

impl ConeMasks {
    pub(crate) const CAPACITY: usize = 64;

    pub(crate) fn new() -> Self {
        ConeMasks {
            positions: FxHashMap::default(),
            epoch: 0,
            stamp: Vec::new(),
            mask: Vec::new(),
            pending: Vec::new(),
        }
    }

    pub(crate) fn reset(&mut self, constants: &[NId]) {
        assert!(constants.len() <= Self::CAPACITY);
        self.positions.clear();
        for (position, &constant) in constants.iter().enumerate() {
            self.positions.insert(constant, position as u32);
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
    }

    /// Requires `mask` to have been computed for `x` since the last reset.
    #[inline]
    pub(crate) fn cached(&self, x: NId) -> u64 {
        debug_assert_eq!(self.stamp[x.index()], self.epoch);
        self.mask[x.index()]
    }

    #[inline]
    fn known(&self, x: NId) -> bool {
        self.stamp[x.index()] == self.epoch
    }

    #[inline]
    fn store(&mut self, x: NId, mask: u64) {
        self.stamp[x.index()] = self.epoch;
        self.mask[x.index()] = mask;
    }

    pub(crate) fn mask(&mut self, normal: &Normal, root: NId) -> u64 {
        if self.stamp.len() < normal.len() {
            self.stamp.resize(normal.len(), 0);
            self.mask.resize(normal.len(), 0);
        }
        let mut pending = std::mem::take(&mut self.pending);
        pending.clear();
        pending.push((root, false));
        while let Some((x, expanded)) = pending.pop() {
            if self.known(x) {
                continue;
            }
            if expanded {
                let mask = normal
                    .args(x)
                    .iter()
                    .fold(0, |mask, &arg| mask | self.mask[arg.index()]);
                self.store(x, mask);
            } else if normal.is_uconst(x) {
                let mask = self.positions.get(&x).map_or(0, |&position| 1 << position);
                self.store(x, mask);
            } else {
                pending.push((x, true));
                pending.extend(
                    normal
                        .args(x)
                        .iter()
                        .filter(|&&arg| !self.known(arg))
                        .map(|&arg| (arg, false)),
                );
            }
        }
        self.pending = pending;
        self.mask[root.index()]
    }
}

/// A permutation of the constants of a [`ConeMasks`] set, with memoized images of terms.
pub(crate) struct Renaming {
    images: Vec<NId>,
    epoch: u32,
    stamp: Vec<u32>,
    memo: Vec<NId>,
    pending: Vec<(NId, bool)>,
    mapped: Vec<NId>,
}

impl Renaming {
    pub(crate) fn new() -> Self {
        Renaming {
            images: Vec::new(),
            epoch: 1,
            stamp: Vec::new(),
            memo: Vec::new(),
            pending: Vec::new(),
            mapped: Vec::new(),
        }
    }

    /// `images[p]` replaces the constant at position `p` of the masks' set.
    pub(crate) fn reset(&mut self, images: &[NId]) {
        self.images.clear();
        self.images.extend_from_slice(images);
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
    }

    fn reserve(&mut self, len: usize) {
        if self.stamp.len() < len {
            self.stamp.resize(len, 0);
            self.memo.resize(len, NId::TRUE);
        }
    }

    #[inline]
    fn image(&self, x: NId) -> Option<NId> {
        (self.stamp[x.index()] == self.epoch).then(|| self.memo[x.index()])
    }

    #[inline]
    fn record(&mut self, x: NId, image: NId) {
        self.stamp[x.index()] = self.epoch;
        self.memo[x.index()] = image;
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::engine::artifact::{PhysicalGuards, ProvenanceSet, ScopeToken, SingleQueryKey};
    use crate::engine::lit::Var;
    use crate::query::CheckLimits;
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    fn describe(error: impl std::fmt::Debug) -> String {
        format!("{error:?}")
    }

    fn ready_dag(prepared: crate::session::PreparedCheck) -> Result<Dag, String> {
        let (snapshot, control) = prepared.into_ready().map_err(describe)?;
        Dag::build(&snapshot, &control).map_err(describe)
    }

    /// One DAG per check command (only the first when `first_only`), or one of the
    /// assertions when the script has no check.
    pub(crate) fn session_dags(
        script: &[u8],
        first_only: bool,
    ) -> Result<(Session, Vec<Dag>), String> {
        let mut session = Session::new();
        let mut reader = SExprReader::new("normal.smt2");
        reader.feed(script).map_err(describe)?;
        reader.finish();
        let mut dags = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().map_err(describe)? {
            let outcome = execute(&mut session, form, CheckLimits::default()).map_err(describe)?;
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                dags.push(ready_dag(prepared)?);
                if first_only {
                    break;
                }
            }
        }
        if dags.is_empty() {
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .map_err(describe)?;
            dags.push(ready_dag(prepared)?);
        }
        Ok((session, dags))
    }

    pub(crate) fn dag_of(script: &str) -> Dag {
        session_dags(script.as_bytes(), true).unwrap().1.remove(0)
    }

    pub(crate) struct Rng(u64);

    impl Rng {
        pub(crate) fn new(seed: u64) -> Self {
            Rng(seed)
        }

        /// SplitMix64.
        pub(crate) fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }

        pub(crate) fn below(&mut self, bound: usize) -> usize {
            (self.next() % bound as u64) as usize
        }

        pub(crate) fn chance(&mut self, percent: u64) -> bool {
            self.next() % 100 < percent
        }

        pub(crate) fn shuffle<T>(&mut self, items: &mut [T]) {
            for index in (1..items.len()).rev() {
                items.swap(index, self.below(index + 1));
            }
        }
    }

    /// Terms over constants `c0..`, a constant `x` that no permutation moves, `f: U U -> U`
    /// and `g: U -> U`.
    #[derive(Clone, Debug)]
    pub(crate) enum UTerm {
        Constant(usize),
        Extra,
        F(Box<UTerm>, Box<UTerm>),
        G(Box<UTerm>),
        Ite(Box<Formula>, Box<UTerm>, Box<UTerm>),
    }

    /// Formulas over `P: U -> Bool` and `q: Bool`; `Q: U -> Bool` is left to callers.
    #[derive(Clone, Debug)]
    pub(crate) enum Formula {
        Bool(bool),
        Q,
        P(UTerm),
        Eq(UTerm, UTerm),
        Distinct(Vec<UTerm>),
        Not(Box<Formula>),
        And(Vec<Formula>),
        Or(Vec<Formula>),
        Implies(Box<Formula>, Box<Formula>),
        Xor(Box<Formula>, Box<Formula>),
        Iff(Box<Formula>, Box<Formula>),
        Ite(Box<Formula>, Box<Formula>, Box<Formula>),
    }

    pub(crate) fn prelude(constants: usize) -> String {
        let mut out = String::from("(declare-sort U 0)(declare-fun x () U)");
        for index in 0..constants {
            out.push_str(&format!("(declare-fun c{index} () U)"));
        }
        out.push_str(
            "(declare-fun f (U U) U)(declare-fun g (U) U)(declare-fun P (U) Bool)\
             (declare-fun Q (U) Bool)(declare-fun q () Bool)\n",
        );
        out
    }

    pub(crate) fn names(constants: usize) -> Vec<String> {
        (0..constants).map(|index| format!("c{index}")).collect()
    }

    pub(crate) fn random_term(rng: &mut Rng, constants: usize, depth: usize) -> UTerm {
        if depth == 0 || rng.chance(35) {
            return if rng.chance(15) {
                UTerm::Extra
            } else {
                UTerm::Constant(rng.below(constants))
            };
        }
        match rng.below(4) {
            0 | 1 => UTerm::F(
                Box::new(random_term(rng, constants, depth - 1)),
                Box::new(random_term(rng, constants, depth - 1)),
            ),
            2 => UTerm::G(Box::new(random_term(rng, constants, depth - 1))),
            _ => UTerm::Ite(
                Box::new(random_formula(rng, constants, depth - 1)),
                Box::new(random_term(rng, constants, depth - 1)),
                Box::new(random_term(rng, constants, depth - 1)),
            ),
        }
    }

    pub(crate) fn random_formula(rng: &mut Rng, constants: usize, depth: usize) -> Formula {
        if depth == 0 || rng.chance(25) {
            let shallow = depth.min(1);
            return match rng.below(8) {
                0 => Formula::Bool(rng.chance(50)),
                1 => Formula::Q,
                2 => Formula::P(random_term(rng, constants, shallow)),
                3 => Formula::Distinct(
                    (0..2 + rng.below(2))
                        .map(|_| random_term(rng, constants, shallow))
                        .collect(),
                ),
                _ => Formula::Eq(
                    random_term(rng, constants, shallow),
                    random_term(rng, constants, shallow),
                ),
            };
        }
        let sub = |rng: &mut Rng| Box::new(random_formula(rng, constants, depth - 1));
        match rng.below(8) {
            0 => Formula::Not(sub(rng)),
            1 | 2 => Formula::And((0..2 + rng.below(3)).map(|_| *sub(rng)).collect()),
            3 | 4 => Formula::Or((0..2 + rng.below(3)).map(|_| *sub(rng)).collect()),
            5 => Formula::Implies(sub(rng), sub(rng)),
            6 if rng.chance(50) => Formula::Xor(sub(rng), sub(rng)),
            6 => Formula::Iff(sub(rng), sub(rng)),
            _ => Formula::Ite(sub(rng), sub(rng), sub(rng)),
        }
    }

    /// Prints with constant `ci` renamed to `names[i]`; a scrambler shuffles the arguments of
    /// commutative operators and regroups `and`/`or` operands.
    pub(crate) struct Printer<'a> {
        pub(crate) names: &'a [String],
        pub(crate) scramble: Option<&'a mut Rng>,
    }

    impl Printer<'_> {
        pub(crate) fn term(&mut self, term: &UTerm) -> String {
            match term {
                UTerm::Constant(index) => self.names[*index].clone(),
                UTerm::Extra => "x".to_string(),
                UTerm::F(left, right) => format!("(f {} {})", self.term(left), self.term(right)),
                UTerm::G(arg) => format!("(g {})", self.term(arg)),
                UTerm::Ite(condition, then, otherwise) => format!(
                    "(ite {} {} {})",
                    self.formula(condition),
                    self.term(then),
                    self.term(otherwise)
                ),
            }
        }

        pub(crate) fn commutative(&mut self, head: &str, mut args: Vec<String>) -> String {
            if let Some(rng) = self.scramble.as_deref_mut() {
                rng.shuffle(&mut args);
            }
            format!("({head} {})", args.join(" "))
        }

        pub(crate) fn junction(&mut self, head: &str, mut args: Vec<String>) -> String {
            if let Some(rng) = self.scramble.as_deref_mut() {
                rng.shuffle(&mut args);
                while args.len() > 2 && rng.chance(60) {
                    let start = rng.below(args.len() - 1);
                    let width = 2 + rng.below(args.len() - start - 1);
                    if width == args.len() {
                        break;
                    }
                    let group: Vec<String> = args.drain(start..start + width).collect();
                    args.insert(start, format!("({head} {})", group.join(" ")));
                }
            }
            format!("({head} {})", args.join(" "))
        }

        pub(crate) fn formula(&mut self, formula: &Formula) -> String {
            match formula {
                Formula::Bool(value) => value.to_string(),
                Formula::Q => "q".to_string(),
                Formula::P(term) => format!("(P {})", self.term(term)),
                Formula::Eq(left, right) => {
                    let args = vec![self.term(left), self.term(right)];
                    self.commutative("=", args)
                }
                Formula::Distinct(terms) => {
                    let args = terms.iter().map(|term| self.term(term)).collect();
                    self.commutative("distinct", args)
                }
                Formula::Not(arg) => format!("(not {})", self.formula(arg)),
                Formula::And(args) => {
                    let args = args.iter().map(|arg| self.formula(arg)).collect();
                    self.junction("and", args)
                }
                Formula::Or(args) => {
                    let args = args.iter().map(|arg| self.formula(arg)).collect();
                    self.junction("or", args)
                }
                Formula::Implies(left, right) => {
                    format!("(=> {} {})", self.formula(left), self.formula(right))
                }
                Formula::Xor(left, right) => {
                    let args = vec![self.formula(left), self.formula(right)];
                    self.commutative("xor", args)
                }
                Formula::Iff(left, right) => {
                    let args = vec![self.formula(left), self.formula(right)];
                    self.commutative("=", args)
                }
                Formula::Ite(condition, then, otherwise) => format!(
                    "(ite {} {} {})",
                    self.formula(condition),
                    self.formula(then),
                    self.formula(otherwise)
                ),
            }
        }
    }

    pub(crate) fn distinct(values: &[u32]) -> bool {
        let mut sorted = values.to_vec();
        sorted.sort_unstable();
        sorted.windows(2).all(|pair| pair[0] != pair[1])
    }

    /// Total functions for every declaration index, drawn from a hash of seed and arguments;
    /// `constants` overrides nullary symbols.
    struct Model {
        seed: u64,
        domain: u64,
        constants: FxHashMap<u32, u32>,
    }

    impl Model {
        fn value(&self, declaration: u32, boolean: bool, args: &[u32]) -> u32 {
            if let (true, Some(&value)) = (args.is_empty(), self.constants.get(&declaration)) {
                return value;
            }
            let mut hash = Rng::new(self.seed ^ (u64::from(declaration) << 40)).next();
            for &arg in args {
                hash = Rng::new(hash ^ u64::from(arg)).next();
            }
            (hash % if boolean { 2 } else { self.domain }) as u32
        }
    }

    fn eval_normal(normal: &Normal, model: &Model, x: NId, memo: &mut FxHashMap<NId, u32>) -> u32 {
        if let Some(&value) = memo.get(&x) {
            return value;
        }
        let values: Vec<u32> = normal
            .args(x)
            .iter()
            .map(|&arg| eval_normal(normal, model, arg, memo))
            .collect();
        let value = match normal.op(x) {
            NOp::True => 1,
            NOp::False => 0,
            NOp::UConst(declaration) => model.value(declaration, false, &[]),
            NOp::App(declaration) => model.value(
                declaration,
                normal.decl_boolean[declaration as usize],
                &values,
            ),
            NOp::Eq => u32::from(values.windows(2).all(|pair| pair[0] == pair[1])),
            NOp::Distinct => u32::from(distinct(&values)),
            NOp::Not => 1 - values[0],
            NOp::And => u32::from(values.iter().all(|&value| value == 1)),
            NOp::Or => u32::from(values.contains(&1)),
            NOp::Xor => values.iter().sum::<u32>() % 2,
            NOp::Ite if values[0] == 1 => values[1],
            NOp::Ite => values[2],
        };
        memo.insert(x, value);
        value
    }

    /// The value of a DAG node from its argument values; applications are the caller's.
    pub(crate) fn connective(operator: Operator, args: &[u32]) -> u32 {
        match operator {
            Operator::BitVector(_) => unreachable!("QF_UF fixture"),
            Operator::BoolConst(value) => u32::from(value),
            Operator::Equal => u32::from(args[0] == args[1]),
            Operator::Distinct => u32::from(distinct(args)),
            Operator::Not => 1 - args[0],
            Operator::And => u32::from(args.iter().all(|&value| value == 1)),
            Operator::Or => u32::from(args.contains(&1)),
            Operator::Implies => u32::from(args[0] == 0 || args[1] == 1),
            Operator::Xor => args.iter().sum::<u32>() % 2,
            Operator::Ite if args[0] == 1 => args[1],
            Operator::Ite => args[2],
            Operator::Apply(_) => unreachable!("applications are interpreted by the caller"),
        }
    }

    fn eval_dag(dag: &Dag, normal: &Normal, model: &Model) -> Vec<u32> {
        let mut values = vec![0u32; dag.len()];
        for id in 0..dag.len() as u32 {
            let args: Vec<u32> = dag
                .args(id)
                .iter()
                .map(|&arg| values[arg as usize])
                .collect();
            let node = dag.node(id);
            values[id as usize] = match node.operator {
                Operator::Apply(declaration) => model.value(
                    normal.declaration_index(declaration).unwrap(),
                    dag.boolean(id),
                    &args,
                ),
                operator => connective(operator, &args),
            };
        }
        values
    }

    fn form(normal: &Normal, dag: &Dag, assertion: usize) -> NId {
        normal.of(dag.assertions[assertion]).unwrap()
    }

    pub(crate) fn constant(normal: &Normal, session: &Session, name: &str) -> Option<NId> {
        let declaration = session.lookup_declaration(name).ok()?;
        let index = normal.declaration_index(declaration)?;
        normal.find(NOp::UConst(index), &[])
    }

    /// Normal forms of assertions `left` and `right` over `p q r: Bool` and `a b c: U`.
    fn pair(left: &str, right: &str) -> (NId, NId, Normal) {
        let dag = dag_of(&format!(
            "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)(declare-fun c () U)\
             (declare-fun p () Bool)(declare-fun q () Bool)(declare-fun r () Bool)\
             (assert {left})(assert {right})"
        ));
        let normal = Normal::build(&dag);
        (form(&normal, &dag, 0), form(&normal, &dag, 1), normal)
    }

    #[test]
    fn rewrites_reach_their_documented_forms() {
        for (left, right) in [
            ("(distinct a b)", "(not (= b a))"),
            ("(=> p q)", "(or q (not p))"),
            ("(xor p (xor q p))", "q"),
            ("(xor p (not q))", "(not (xor q p))"),
            ("(= p true)", "p"),
            ("(= false p)", "(not p)"),
            ("(= (not p) q)", "(not (= q p))"),
            ("(= (not p) (not q))", "(= q p)"),
            ("(ite (not p) q r)", "(ite p r q)"),
            ("(ite p true q)", "(or q p)"),
            ("(ite p q false)", "(and q p)"),
            ("(and (and p q) (and q r))", "(and r (and q p))"),
            ("(not (not (or p q)))", "(or q p)"),
            ("(= (ite (not p) a b) c)", "(= c (ite p b a))"),
        ] {
            let (left_form, right_form, _) = pair(left, right);
            assert_eq!(left_form, right_form, "{left} vs {right}");
        }
        for (formula, expected) in [
            ("(distinct a b a)", NId::FALSE),
            ("(and p (not p) q)", NId::FALSE),
            ("(or p q (not p))", NId::TRUE),
            ("(= a a)", NId::TRUE),
            ("(xor p p)", NId::FALSE),
            ("(xor p q p q)", NId::FALSE),
            ("(distinct p q r)", NId::FALSE),
        ] {
            let (form, _, _) = pair(formula, "true");
            assert_eq!(form, expected, "{formula}");
        }
        let (form, _, normal) = pair("(distinct c b a)", "true");
        assert_eq!(normal.op(form), NOp::Distinct);
        let (form, _, normal) = pair("(xor p q r p)", "true");
        assert_eq!((normal.op(form), normal.args(form).len()), (NOp::Xor, 2));
    }

    #[test]
    fn scrambled_variants_share_one_normal_form() {
        let mut rng = Rng::new(7);
        let names = names(3);
        for _ in 0..300 {
            let formula = random_formula(&mut rng, 3, 4);
            let mut script = prelude(3);
            for _ in 0..4 {
                let mut scramble = Rng::new(rng.next());
                let text = Printer {
                    names: &names,
                    scramble: Some(&mut scramble),
                }
                .formula(&formula);
                script.push_str(&format!("(assert {text})\n"));
            }
            let dag = dag_of(&script);
            let normal = Normal::build(&dag);
            let first = form(&normal, &dag, 0);
            for assertion in 1..dag.assertions.len() {
                assert_eq!(form(&normal, &dag, assertion), first, "{script}");
            }
        }
    }

    #[test]
    fn assertion_order_and_grouping_leave_conjuncts_unchanged() {
        let mut rng = Rng::new(11);
        let names = names(3);
        for _ in 0..100 {
            let formulas: Vec<Formula> = (0..5).map(|_| random_formula(&mut rng, 3, 3)).collect();
            let mut script = prelude(3);
            for _ in 0..2 {
                let mut order = formulas.clone();
                rng.shuffle(&mut order);
                let mut scramble = Rng::new(rng.next());
                let text = Printer {
                    names: &names,
                    scramble: Some(&mut scramble),
                }
                .formula(&Formula::And(order));
                script.push_str(&format!("(assert {text})\n"));
            }
            let dag = dag_of(&script);
            let mut normal = Normal::build(&dag);
            let mut sets = Vec::new();
            for assertion in 0..2 {
                let mut conjuncts = Conjuncts::default();
                let root = form(&normal, &dag, assertion);
                normal.conj(root, &mut conjuncts);
                sets.push(
                    conjuncts
                        .as_slice()
                        .iter()
                        .copied()
                        .collect::<FxHashSet<NId>>(),
                );
            }
            assert_eq!(sets[0], sets[1], "{script}");
        }
    }

    #[test]
    fn normalization_unions_distinct_assertion_identities_without_duplicate_support() {
        let dag = dag_of("(declare-const p Bool)(assert p)(assert p)(assert (and p p))");
        let expected = dag
            .assertion_provenance(0)
            .union(dag.assertion_provenance(1))
            .unwrap()
            .union(dag.assertion_provenance(2))
            .unwrap();
        let mut normal = Normal::build(&dag);
        let conjuncts = normal.artifact_conjuncts(&dag).unwrap();
        assert_eq!(conjuncts.as_slice().len(), 1);
        let meta = conjuncts.composed_metadata().unwrap().unwrap();
        let support = meta.provenance();
        assert_eq!(support, &expected);
        assert_eq!(support.as_slice().len(), 3);
        assert!(support.as_slice().windows(2).all(|pair| pair[0] < pair[1]));
    }

    #[test]
    fn normalization_keeps_exact_assumption_context_separate_from_assertion_support() {
        let dag = dag_of("(declare-const p Bool)(assert p)(check-sat-assuming (p))");
        let mut normal = Normal::build(&dag);
        let conjuncts = normal.conjuncts(&dag);
        assert_eq!(conjuncts.as_slice().len(), 1);
        let metadata = conjuncts.composed_metadata().unwrap().unwrap();
        assert_eq!(metadata.discipline(), PassDiscipline::SingleQuery);
        assert_eq!(metadata.provenance(), dag.assertion_provenance(0));
    }

    #[test]
    fn slot_table_starts_at_the_node_count_capacity() {
        let names = (0..29).map(|i| format!("c{i}"));
        let declares = names
            .clone()
            .map(|name| format!("(declare-const {name} Bool)"))
            .collect::<Vec<_>>()
            .join("");
        let conjunction = format!("(and {})", names.collect::<Vec<_>>().join(" "));
        let dag = dag_of(&format!("{declares}(assert {conjunction})(check-sat)"));
        let expected = (dag.len() + 16).next_power_of_two();
        let doubled = (2 * dag.len() + 16).next_power_of_two();
        assert_ne!(
            expected, doubled,
            "capacity formulas must differ on this DAG"
        );
        assert_eq!(Normal::slot_capacity(&dag), expected);
        let normal = Normal::build(&dag);
        assert_eq!(normal.slots_len(), expected);
    }

    /// Metadata sources under different scopes, guards, and single-query contexts, including
    /// dead scopes, foreign contexts, and an alien owner.
    fn metadata_pool(
        session: &mut Session,
        dag: &Dag,
        alien: &ProvenanceSet,
        alien_snapshot: &crate::query::QuerySnapshot,
    ) -> Vec<ArtifactMeta> {
        let limits = CheckLimits::default();
        let home = session.prepare_query(&[], limits.clone()).unwrap();
        session.push(1).unwrap();
        let pushed = session.prepare_query(&[], limits.clone()).unwrap();
        session.pop(1).unwrap();
        let local = |index: usize| {
            ArtifactMeta::new(
                PassDiscipline::Local,
                dag.assertion_provenance(index).clone(),
                ValidityContext::Local,
            )
            .unwrap()
        };
        vec![
            local(0),
            local(1 % dag.assertions.len())
                .with_guards(PhysicalGuards::new(vec![Var(0).neg()]).unwrap()),
            local(2 % dag.assertions.len())
                .with_guards(PhysicalGuards::new(vec![Var(1).neg()]).unwrap()),
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                dag.assertion_provenance(0).clone(),
                ValidityContext::Scoped(ScopeToken::for_snapshot(&home)),
            )
            .unwrap(),
            ArtifactMeta::new(
                PassDiscipline::Scoped,
                dag.assertion_provenance(1 % dag.assertions.len()).clone(),
                ValidityContext::Scoped(ScopeToken::for_snapshot(&pushed)),
            )
            .unwrap(),
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                dag.assertion_provenance(0).clone(),
                ValidityContext::SingleQuery(dag.single_query_key()),
            )
            .unwrap(),
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                dag.assertion_provenance(1 % dag.assertions.len()).clone(),
                ValidityContext::SingleQuery(SingleQueryKey::for_snapshot(alien_snapshot).unwrap()),
            )
            .unwrap(),
            ArtifactMeta::new(PassDiscipline::Local, alien.clone(), ValidityContext::Local)
                .unwrap(),
        ]
    }

    #[test]
    fn the_incompatible_source_is_rejected_when_composed() {
        let mut script = prelude(1);
        script.push_str("(declare-const p Bool)(assert p)\n(assert p)\n(check-sat)");
        let (mut session, mut dags) = session_dags(script.as_bytes(), true).unwrap();
        let dag = dags.remove(0);
        let mut normal = Normal::build(&dag);
        let mut alien = Session::new();
        let declaration = alien.declare("alien", &[], alien.bool_sort()).unwrap();
        let alien_term = alien.construct(Operator::Apply(declaration), &[]).unwrap();
        let alien_assertion = alien.assert(alien_term, None).unwrap();
        let alien_snapshot = alien.prepare_query(&[], CheckLimits::default()).unwrap();
        let alien_provenance =
            ProvenanceSet::for_snapshot([alien_assertion], &alien_snapshot).unwrap();
        let pool = metadata_pool(&mut session, &dag, &alien_provenance, &alien_snapshot);
        let mut out = Conjuncts::default();
        normal.artifact_conj(form(&normal, &dag, 0), &pool[3], &mut out);
        normal.artifact_conj(form(&normal, &dag, 1), &pool[4], &mut out);
        assert!(out.composed_metadata().is_err());
    }

    #[test]
    fn normal_forms_and_renamings_preserve_meaning() {
        let mut rng = Rng::new(3);
        for _ in 0..200 {
            let constants = 2 + rng.below(3);
            let names = names(constants);
            let mut script = prelude(constants);
            for _ in 0..4 {
                let text = Printer {
                    names: &names,
                    scramble: None,
                }
                .formula(&random_formula(&mut rng, constants, 3));
                script.push_str(&format!("(assert {text})\n"));
            }
            let (session, mut dags) = session_dags(script.as_bytes(), true).unwrap();
            let dag = dags.remove(0);
            let mut normal = Normal::build(&dag);
            let conjuncts = normal.conjuncts(&dag);
            let set: Vec<NId> = names
                .iter()
                .filter_map(|name| constant(&normal, &session, name))
                .collect();
            let mut images = set.clone();
            rng.shuffle(&mut images);
            let mut masks = ConeMasks::new();
            let mut renaming = Renaming::new();
            masks.reset(&set);
            renaming.reset(&images);
            let renamed: Vec<NId> = dag
                .assertions
                .iter()
                .map(|&root| {
                    let form = normal.of(root).unwrap();
                    normal
                        .subst(form, &mut renaming, &mut masks, usize::MAX)
                        .unwrap()
                })
                .collect();
            for _ in 0..8 {
                let model = Model {
                    seed: rng.next(),
                    domain: 1 + rng.below(3) as u64,
                    constants: FxHashMap::default(),
                };
                let values = eval_dag(&dag, &normal, &model);
                let mut memo = FxHashMap::default();
                for &root in &dag.assertions {
                    let form = normal.of(root).unwrap();
                    let value = eval_normal(&normal, &model, form, &mut memo);
                    assert_eq!(value, values[root as usize], "{script}");
                }
                let all = dag
                    .assertions
                    .iter()
                    .all(|&root| values[root as usize] == 1);
                let conjoined = conjuncts
                    .as_slice()
                    .iter()
                    .all(|&conjunct| eval_normal(&normal, &model, conjunct, &mut memo) == 1);
                assert_eq!(all, conjoined, "{script}");
                let declaration = |x: NId| match normal.op(x) {
                    NOp::UConst(declaration) => declaration,
                    _ => unreachable!("constants are nullary"),
                };
                let permuted = Model {
                    constants: set
                        .iter()
                        .zip(&images)
                        .map(|(&from, &to)| {
                            (declaration(from), model.value(declaration(to), false, &[]))
                        })
                        .collect(),
                    ..model
                };
                let mut permuted_memo = FxHashMap::default();
                for (&root, &image) in dag.assertions.iter().zip(&renamed) {
                    let form = normal.of(root).unwrap();
                    assert_eq!(
                        eval_normal(&normal, &model, image, &mut memo),
                        eval_normal(&normal, &permuted, form, &mut permuted_memo),
                        "{script}"
                    );
                }
            }
        }
    }
}
