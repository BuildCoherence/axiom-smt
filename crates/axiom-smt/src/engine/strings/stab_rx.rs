//! Hash-consed partial derivatives, with Boolean residuals and counted repetition.

use crate::engine::hash::FxHashMap;
use crate::engine::nfa::NfaError;
use crate::regular_language::{Nfa, NfaStateId, MAX_STRING_CODE_POINT};

use super::stab_lazy::Meter;
use super::RegExpr;

pub(super) type Id = usize;
pub(super) const EMPTY: Id = 0;
const EPSILON: Id = 1;
const ALL: Id = 2;

use super::stab_cert_format::Term as Node;

pub(super) struct Arena {
    nodes: Vec<Node>,
    nullable: Vec<bool>,
    index: FxHashMap<Node, Id>,
    derivatives: FxHashMap<(Id, u32), Vec<Id>>,
    nfas: Vec<Nfa>,
    words: Vec<Vec<crate::regular_language::CodePoint>>,
    word_index: FxHashMap<Vec<crate::regular_language::CodePoint>, usize>,
    closures: FxHashMap<(usize, u32), Vec<u32>>,
}

impl Arena {
    pub(super) fn new() -> Self {
        let nodes = vec![Node::Empty, Node::Epsilon, Node::All];
        Self {
            index: nodes
                .iter()
                .cloned()
                .enumerate()
                .map(|(i, n)| (n, i))
                .collect(),
            nodes,
            nullable: vec![false, true, true],
            derivatives: FxHashMap::default(),
            nfas: Vec::new(),
            words: Vec::new(),
            word_index: FxHashMap::default(),
            closures: FxHashMap::default(),
        }
    }

    /// Exports syntax only; the checker recomputes every semantic property.
    pub(super) fn evidence(
        &self,
        components: Vec<(Vec<Id>, bool)>,
        members: Vec<super::stab_cert_format::Tuple>,
        meter: &mut Meter<'_>,
    ) -> Result<super::stab_cert_format::Certificate, NfaError> {
        meter.charge_many(self.nodes.len() + self.words.iter().map(Vec::len).sum::<usize>())?;
        Ok(super::stab_cert_format::Certificate {
            terms: self.nodes.clone(),
            words: self.words.clone(),
            components,
            members,
        })
    }

    pub(super) fn nullable(&self, id: Id) -> bool {
        self.nullable[id]
    }

    /// Shares structurally identical residuals and computes nullability from their children.
    fn intern(&mut self, node: Node, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        meter.charge()?;
        match &node {
            Node::Union(ids) | Node::Inter(ids) | Node::Concat(ids) => {
                meter.charge_many(ids.len())?
            }
            _ => {}
        }
        if let Some(&id) = self.index.get(&node) {
            return Ok(id);
        }
        let nullable = match &node {
            Node::Empty | Node::Class(..) => false,
            Node::Epsilon | Node::All | Node::Star(_) => true,
            Node::Union(ids) => ids.iter().any(|&id| self.nullable(id)),
            Node::Inter(ids) | Node::Concat(ids) => ids.iter().all(|&id| self.nullable(id)),
            Node::Comp(id) => !self.nullable(*id),
            Node::Word(_, _) => false,
            Node::Repeat(id, lo, _) => *lo == 0 || self.nullable(*id),
            Node::State(nfa, state) => self.nfas[*nfa]
                .contents()
                .is_accepting(NfaStateId::from_index(*state)),
        };
        let id = self.nodes.len();
        self.index.insert(node.clone(), id);
        self.nodes.push(node);
        self.nullable.push(nullable);
        Ok(id)
    }

    /// Canonicalizes associative, commutative, idempotent Boolean nodes and their constants.
    fn boolean(
        &mut self,
        ids: Vec<Id>,
        union: bool,
        meter: &mut Meter<'_>,
    ) -> Result<Id, NfaError> {
        let (identity, zero) = if union { (EMPTY, ALL) } else { (ALL, EMPTY) };
        let mut out = Vec::new();
        for id in ids {
            meter.charge()?;
            if id == zero {
                return Ok(zero);
            }
            if id == identity {
                continue;
            }
            match &self.nodes[id] {
                Node::Union(parts) if union => {
                    meter.charge_many(parts.len())?;
                    out.extend_from_slice(parts);
                }
                Node::Inter(parts) if !union => {
                    meter.charge_many(parts.len())?;
                    out.extend_from_slice(parts);
                }
                _ => out.push(id),
            }
        }
        out.sort_unstable();
        out.dedup();
        match out.len() {
            0 => Ok(identity),
            1 => Ok(out[0]),
            _ => self.intern(
                if union {
                    Node::Union(out)
                } else {
                    Node::Inter(out)
                },
                meter,
            ),
        }
    }

    /// Flattens ordered concatenations, removing epsilon and propagating the empty language.
    fn concat(&mut self, ids: Vec<Id>, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        let mut out = Vec::new();
        for id in ids {
            meter.charge()?;
            match &self.nodes[id] {
                Node::Empty => return Ok(EMPTY),
                Node::Epsilon => {}
                Node::Concat(parts) => {
                    meter.charge_many(parts.len())?;
                    out.extend_from_slice(parts);
                }
                _ => out.push(id),
            }
        }
        match out.len() {
            0 => Ok(EPSILON),
            1 => Ok(out[0]),
            _ => self.intern(Node::Concat(out), meter),
        }
    }

    fn comp(&mut self, id: Id, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        match self.nodes[id] {
            Node::Empty => Ok(ALL),
            Node::All => Ok(EMPTY),
            Node::Comp(inner) => Ok(inner),
            _ => self.intern(Node::Comp(id), meter),
        }
    }

    fn star(&mut self, id: Id, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        match self.nodes[id] {
            Node::Empty | Node::Epsilon => Ok(EPSILON),
            Node::All => Ok(ALL),
            Node::Star(_) => Ok(id),
            _ => self.intern(Node::Star(id), meter),
        }
    }

    /// Keeps repetition counters symbolic; nullable bases pad shorter powers with epsilon.
    fn repeat(&mut self, id: Id, lo: u32, hi: u32, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        if lo > hi {
            return Ok(EMPTY);
        }
        if hi == 0 || id == EPSILON {
            return Ok(EPSILON);
        }
        if id == EMPTY {
            return Ok(if lo == 0 { EPSILON } else { EMPTY });
        }
        // An epsilon in the base pads every shorter power to the lower bound.
        let lo = if self.nullable(id) { 0 } else { lo };
        self.intern(Node::Repeat(id, lo, hi), meter)
    }

    /// Visits the original tree without recursion on its concatenation depth.
    pub(super) fn import(&mut self, expr: &RegExpr, meter: &mut Meter<'_>) -> Result<Id, NfaError> {
        let mut pending = vec![(expr, false)];
        let mut values = Vec::new();
        while let Some((expr, ready)) = pending.pop() {
            meter.charge()?;
            if !ready {
                pending.push((expr, true));
                match expr {
                    RegExpr::Comp(a)
                    | RegExpr::Star(a)
                    | RegExpr::Plus(a)
                    | RegExpr::Opt(a)
                    | RegExpr::Pow { base: a, .. }
                    | RegExpr::Loop { base: a, .. } => pending.push((a, false)),
                    RegExpr::Diff { e0, e1 }
                    | RegExpr::Union { e0, e1 }
                    | RegExpr::Inter { e0, e1 }
                    | RegExpr::Concat { e0, e1 } => {
                        pending.push((e1, false));
                        pending.push((e0, false));
                    }
                    _ => {}
                }
                continue;
            }
            let id = match expr {
                RegExpr::None => EMPTY,
                RegExpr::All => ALL,
                RegExpr::AllChar => self.intern(Node::Class(0, MAX_STRING_CODE_POINT), meter)?,
                RegExpr::ToRe { word } => {
                    meter.charge_many(word.len())?;
                    if word.is_empty() {
                        EPSILON
                    } else if word.len() == 1 {
                        self.intern(Node::Class(word[0].as_u32(), word[0].as_u32()), meter)?
                    } else {
                        let index = if let Some(&index) = self.word_index.get(word) {
                            index
                        } else {
                            let index = self.words.len();
                            self.words.push(word.clone());
                            self.word_index.insert(word.clone(), index);
                            index
                        };
                        self.intern(Node::Word(index, 0), meter)?
                    }
                }
                RegExpr::Range { lo, hi } if lo > hi => EMPTY,
                RegExpr::Range { lo, hi } => {
                    self.intern(Node::Class(lo.as_u32(), hi.as_u32()), meter)?
                }
                RegExpr::Comp(_)
                | RegExpr::Star(_)
                | RegExpr::Plus(_)
                | RegExpr::Opt(_)
                | RegExpr::Pow { .. }
                | RegExpr::Loop { .. } => {
                    let a = values.pop().expect("the unary child precedes its parent");
                    match expr {
                        RegExpr::Comp(_) => self.comp(a, meter)?,
                        RegExpr::Star(_) => self.star(a, meter)?,
                        RegExpr::Plus(_) => {
                            let star = self.star(a, meter)?;
                            self.concat(vec![a, star], meter)?
                        }
                        RegExpr::Opt(_) => self.boolean(vec![EPSILON, a], true, meter)?,
                        RegExpr::Pow { exponent, .. } => {
                            self.repeat(a, *exponent, *exponent, meter)?
                        }
                        RegExpr::Loop { lower, upper, .. } => {
                            self.repeat(a, *lower, *upper, meter)?
                        }
                        _ => unreachable!(),
                    }
                }
                RegExpr::Diff { .. }
                | RegExpr::Union { .. }
                | RegExpr::Inter { .. }
                | RegExpr::Concat { .. } => {
                    let b = values.pop().expect("the right child precedes its parent");
                    let a = values.pop().expect("the left child precedes its parent");
                    match expr {
                        RegExpr::Diff { .. } => {
                            let b = self.comp(b, meter)?;
                            self.boolean(vec![a, b], false, meter)?
                        }
                        RegExpr::Union { .. } => self.boolean(vec![a, b], true, meter)?,
                        RegExpr::Inter { .. } => self.boolean(vec![a, b], false, meter)?,
                        RegExpr::Concat { .. } => self.concat(vec![a, b], meter)?,
                        _ => unreachable!(),
                    }
                }
            };
            values.push(id);
        }
        Ok(values[0])
    }

    /// Traverses complete epsilon reachability, then omits nonaccepting states with no labelled edges.
    /// Their epsilon successors are already present, so these states add no direct residual language.
    fn closure(
        &mut self,
        nfa: usize,
        start: u32,
        meter: &mut Meter<'_>,
    ) -> Result<Vec<u32>, NfaError> {
        if let Some(states) = self.closures.get(&(nfa, start)) {
            meter.charge_many(states.len())?;
            return Ok(states.clone());
        }
        let mut seen = std::collections::BTreeSet::from([start]);
        let mut pending = vec![start];
        while let Some(state) = pending.pop() {
            for target in self.nfas[nfa]
                .contents()
                .epsilon(NfaStateId::from_index(state))
            {
                meter.charge()?;
                if seen.insert(target.index()) {
                    pending.push(target.index());
                }
            }
        }
        let states: Vec<_> = seen
            .into_iter()
            .filter(|&state| {
                let id = NfaStateId::from_index(state);
                self.nfas[nfa].contents().is_accepting(id)
                    || !self.nfas[nfa].contents().labelled(id).is_empty()
            })
            .collect();
        self.closures.insert((nfa, start), states.clone());
        Ok(states)
    }

    /// Imports observable states from epsilon-closed starts; labelled targets use the same projection.
    pub(super) fn nfa(&mut self, nfa: &Nfa, meter: &mut Meter<'_>) -> Result<Vec<Id>, NfaError> {
        let mut starts = Vec::new();
        for state in 0..nfa.contents().state_count() {
            meter.charge()?;
            let id = NfaStateId::from_index(state);
            meter.charge_many(
                nfa.contents().epsilon(id).len() + nfa.contents().labelled(id).len(),
            )?;
            if nfa.contents().is_start(id) {
                starts.push(state);
            }
        }
        let index = if let Some(index) = self
            .nfas
            .iter()
            .position(|old| old.structural() == nfa.structural())
        {
            index
        } else {
            let index = self.nfas.len();
            self.nfas.push(nfa.clone());
            index
        };
        let mut states = Vec::new();
        for state in starts {
            states.extend(self.closure(index, state, meter)?);
        }
        states.sort_unstable();
        states.dedup();
        states
            .into_iter()
            .map(|s| self.intern(Node::State(index, s), meter))
            .collect()
    }

    /// Only guards that can consume the next letter contribute local boundaries.
    pub(super) fn guards(
        &self,
        root: Id,
        bounds: &mut Vec<u32>,
        meter: &mut Meter<'_>,
    ) -> Result<(), NfaError> {
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            meter.charge()?;
            match &self.nodes[id] {
                Node::Class(lo, hi) => {
                    bounds.push(*lo);
                    bounds.push(hi + 1);
                }
                Node::Word(word, offset) => {
                    let c = self.words[*word][*offset].as_u32();
                    bounds.push(c);
                    bounds.push(c + 1);
                }
                Node::Union(ids) | Node::Inter(ids) => pending.extend(ids),
                Node::Concat(ids) => {
                    for &part in ids {
                        pending.push(part);
                        if !self.nullable(part) {
                            break;
                        }
                    }
                }
                Node::Comp(id) | Node::Star(id) | Node::Repeat(id, _, _) => pending.push(*id),
                Node::State(nfa, state) => {
                    for (label, _) in self.nfas[*nfa]
                        .contents()
                        .labelled(NfaStateId::from_index(*state))
                    {
                        meter.charge()?;
                        bounds.push(label.lo().as_u32());
                        bounds.push(label.hi().as_u32() + 1);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Exact leaf guards skip impossible minterms; compound residuals conservatively allow them.
    pub(super) fn can_step(&self, id: Id, c: u32, meter: &mut Meter<'_>) -> Result<bool, NfaError> {
        Ok(match self.nodes[id] {
            Node::Empty | Node::Epsilon => false,
            Node::Class(lo, hi) => lo <= c && c <= hi,
            Node::Word(word, offset) => self.words[word][offset].as_u32() == c,
            Node::State(nfa, state) => {
                let mut found = false;
                for (label, _) in self.nfas[nfa]
                    .contents()
                    .labelled(NfaStateId::from_index(state))
                {
                    meter.charge()?;
                    if label.lo().as_u32() <= c && c <= label.hi().as_u32() {
                        found = true;
                        break;
                    }
                }
                found
            }
            _ => true,
        })
    }

    /// Evaluates one derivative in postorder without using the operator nesting as stack depth.
    pub(super) fn derive(
        &mut self,
        root: Id,
        c: u32,
        meter: &mut Meter<'_>,
    ) -> Result<Vec<Id>, NfaError> {
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            if ready {
                self.derive_ready(id, c, meter)?;
                continue;
            }
            meter.charge()?;
            if self.derivatives.contains_key(&(id, c)) {
                continue;
            }
            pending.push((id, true));
            match &self.nodes[id] {
                Node::Union(ids) | Node::Inter(ids) => {
                    for &part in ids {
                        meter.charge()?;
                        pending.push((part, false));
                    }
                }
                Node::Concat(ids) => {
                    for &part in ids {
                        meter.charge()?;
                        pending.push((part, false));
                        if !self.nullable(part) {
                            break;
                        }
                    }
                }
                Node::Comp(part) | Node::Star(part) | Node::Repeat(part, _, _) => {
                    pending.push((*part, false))
                }
                _ => {}
            }
        }
        self.derived(root, c, meter)
    }

    fn derived(&self, id: Id, c: u32, meter: &mut Meter<'_>) -> Result<Vec<Id>, NfaError> {
        let ids = self
            .derivatives
            .get(&(id, c))
            .expect("the derivative child precedes its parent");
        meter.charge_many(ids.len())?;
        Ok(ids.clone())
    }

    /// Negative components union these residuals; positive components choose one.
    fn derive_ready(&mut self, id: Id, c: u32, meter: &mut Meter<'_>) -> Result<(), NfaError> {
        let out = match self.nodes[id].clone() {
            Node::Empty | Node::Epsilon => vec![],
            Node::All => vec![ALL],
            Node::Word(word, offset) => {
                if self.words[word][offset].as_u32() != c {
                    vec![]
                } else if offset + 1 == self.words[word].len() {
                    vec![EPSILON]
                } else {
                    vec![self.intern(Node::Word(word, offset + 1), meter)?]
                }
            }
            Node::Class(lo, hi) => {
                if lo <= c && c <= hi {
                    vec![EPSILON]
                } else {
                    vec![]
                }
            }
            Node::Union(ids) => {
                let mut out = Vec::new();
                for id in ids {
                    out.extend(self.derived(id, c, meter)?);
                }
                out
            }
            Node::Inter(ids) => {
                let mut products = vec![Vec::new()];
                for id in ids {
                    let derivatives = self.derived(id, c, meter)?;
                    let mut next = Vec::new();
                    for prefix in products {
                        for &d in &derivatives {
                            meter.charge()?;
                            meter.charge_many(prefix.len())?;
                            let mut pair = prefix.clone();
                            pair.push(d);
                            next.push(pair);
                        }
                    }
                    products = next;
                }
                let mut out = Vec::new();
                for ids in products {
                    out.push(self.boolean(ids, false, meter)?);
                }
                out
            }
            Node::Comp(inner) => {
                let ids = self.derived(inner, c, meter)?;
                let union = self.boolean(ids, true, meter)?;
                vec![self.comp(union, meter)?]
            }
            Node::Concat(ids) => {
                let mut out = Vec::new();
                for (i, &part) in ids.iter().enumerate() {
                    for d in self.derived(part, c, meter)? {
                        meter.charge_many(ids.len() - i)?;
                        let mut suffix = vec![d];
                        suffix.extend_from_slice(&ids[i + 1..]);
                        out.push(self.concat(suffix, meter)?);
                    }
                    if !self.nullable(part) {
                        break;
                    }
                }
                out
            }
            Node::Star(base) => {
                let mut out = Vec::new();
                for d in self.derived(base, c, meter)? {
                    out.push(self.concat(vec![d, id], meter)?);
                }
                out
            }
            Node::Repeat(base, lo, hi) => {
                let mut out = Vec::new();
                let suffix = self.repeat(base, lo.saturating_sub(1), hi - 1, meter)?;
                for d in self.derived(base, c, meter)? {
                    out.push(self.concat(vec![d, suffix], meter)?);
                }
                out
            }
            Node::State(nfa, state) => {
                let edges = self.nfas[nfa]
                    .contents()
                    .labelled(NfaStateId::from_index(state));
                meter.charge_many(edges.len())?;
                let edges = edges.to_vec();
                let mut targets = Vec::new();
                for (label, target) in edges {
                    meter.charge()?;
                    if label.lo().as_u32() <= c && c <= label.hi().as_u32() {
                        for state in self.closure(nfa, target.index(), meter)? {
                            targets.push(self.intern(Node::State(nfa, state), meter)?);
                        }
                    }
                }
                targets
            }
        };
        let mut out: Vec<_> = out.into_iter().filter(|&id| id != EMPTY).collect();
        out.sort_unstable();
        out.dedup();
        self.derivatives.insert((id, c), out.clone());
        Ok(())
    }
}
