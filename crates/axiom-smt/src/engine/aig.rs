//! Append-only AND-inverter graph with complemented edges and its deterministic
//! lowering to the owned SAT engine's dense literals.

use crate::certify::bitblast::Clauses;
use crate::certify::bitblast_work::Work;
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::{Lit, Var};

/// The largest variable index the packed `Lit` space (`2 * var + negated`) holds.
const MAX_LIT_VAR: u32 = u32::MAX >> 1;

/// Arithmetic graph representation chosen by the producer; both forms require the same checks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CircuitStyle {
    Compact,
    Expanded,
}

/// One AIG edge: a node and its complement polarity. Node zero is false; its
/// complement is true.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(C, packed)]
pub(crate) struct AigLit {
    node: u32,
    negated: bool,
}

impl AigLit {
    /// The constant false edge.
    pub(crate) const FALSE: AigLit = AigLit {
        node: 0,
        negated: false,
    };
    /// The constant true edge: false's complemented edge.
    pub(crate) const TRUE: AigLit = AigLit {
        node: 0,
        negated: true,
    };

    pub(crate) const fn of(node: u32, negated: bool) -> Self {
        AigLit { node, negated }
    }

    /// The same node's other polarity; a complemented edge allocates no NOT node.
    pub(crate) const fn negate(self) -> Self {
        AigLit {
            node: self.node,
            negated: !self.negated,
        }
    }

    pub(crate) const fn node(self) -> u32 {
        self.node
    }

    pub(crate) const fn negated(self) -> bool {
        self.negated
    }

    /// The constants, which take no SAT variable.
    pub(crate) const fn is_constant(self) -> bool {
        self.node == 0
    }
}

/// One node's kind in the append-only graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NodeKind {
    /// Node zero; the constants are its edges, never its children.
    False,
    /// A distinct input; each input is its own node.
    Input,
    /// An AND gate; fanins are non-constant signed edges in hashed order.
    And(AigLit, AigLit),
}

/// Append-only AIG: one false node, true as its complemented edge, distinct
/// inputs, and AND nodes shared by the sorted pair of their signed fanins.
pub(crate) struct Aig<'a> {
    nodes: Vec<NodeKind>,
    /// Sorted signed fanin pair to gate node.
    gates: FxHashMap<(AigLit, AigLit), u32>,
    control: Option<&'a CheckControl>,
    failure: Option<AigError>,
    work: usize,
    style: CircuitStyle,
}

impl<'a> Aig<'a> {
    pub(crate) fn new() -> Self {
        Aig {
            nodes: vec![NodeKind::False],
            gates: FxHashMap::default(),
            control: None,
            failure: None,
            work: 0,
            style: CircuitStyle::Compact,
        }
    }

    pub(crate) fn controlled(control: &'a CheckControl) -> Self {
        let mut aig = Self::new();
        aig.control = Some(control);
        aig
    }

    pub(crate) fn controlled_with_style(control: &'a CheckControl, style: CircuitStyle) -> Self {
        let mut aig = Self::controlled(control);
        aig.style = style;
        aig
    }

    pub(crate) fn circuit_style(&self) -> CircuitStyle {
        self.style
    }

    /// A failed construction cannot supply a lowering or a circuit artifact.
    pub(crate) fn check(&self) -> Result<(), AigError> {
        if let Some(error) = &self.failure {
            return Err(error.clone());
        }
        if let Some(control) = self.control {
            control.poll().map_err(AigError::Stopped)?;
        }
        Ok(())
    }

    fn construction_step(&mut self) -> bool {
        if self.failure.is_some() {
            return false;
        }
        if self.work.is_multiple_of(256) {
            if let Err(error) = self.check() {
                self.failure = Some(error);
                return false;
            }
        }
        self.work = self.work.wrapping_add(1);
        true
    }

    fn stop(&mut self, kind: ResourceKind) {
        let reason = self
            .control
            .and_then(|control| control.exhaust(kind).err())
            .unwrap_or(StopReason::ResourceExhausted(kind));
        self.failure = Some(AigError::Stopped(reason));
    }

    /// A fresh input node; each call yields a distinct node.
    pub(crate) fn new_input(&mut self) -> AigLit {
        if !self.construction_step() {
            return AigLit::FALSE;
        }
        self.push_node(NodeKind::Input)
            .map_or(AigLit::FALSE, |node| AigLit::of(node, false))
    }

    /// The AND of two edges, reduced without creating replacement gates.
    pub(crate) fn and(&mut self, a: AigLit, b: AigLit) -> AigLit {
        if !self.construction_step() {
            return AigLit::FALSE;
        }
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        if lo == AigLit::FALSE || hi == AigLit::FALSE {
            return AigLit::FALSE;
        }
        if lo.node == hi.node {
            // Identical edges share; complementary edges annihilate.
            return if lo.negated == hi.negated {
                lo
            } else {
                AigLit::FALSE
            };
        }
        if lo == AigLit::TRUE || hi == AigLit::TRUE {
            return if lo == AigLit::TRUE { hi } else { lo };
        }
        if self.style == CircuitStyle::Compact {
            for (gate, other) in [(lo, hi), (hi, lo)] {
                if let NodeKind::And(left, right) = self.node_kind(gate.node()) {
                    if other == left.negate() || other == right.negate() {
                        return if gate.negated() { other } else { AigLit::FALSE };
                    }
                    if !gate.negated() && (other == left || other == right) {
                        return gate;
                    }
                }
            }
        }
        if let Some(&node) = self.gates.get(&(lo, hi)) {
            return AigLit::of(node, false);
        }
        if self.gates.try_reserve(1).is_err() {
            self.stop(ResourceKind::Memory);
            return AigLit::FALSE;
        }
        let Some(node) = self.push_node(NodeKind::And(lo, hi)) else {
            return AigLit::FALSE;
        };
        self.gates.insert((lo, hi), node);
        AigLit::of(node, false)
    }

    /// Node count, false included.
    pub(crate) fn node_count(&self) -> u32 {
        self.nodes.len() as u32
    }

    /// One node's kind; `And` fanins are signed edges.
    pub(crate) fn node_kind(&self, node: u32) -> NodeKind {
        self.nodes[node as usize]
    }

    fn push_node(&mut self, kind: NodeKind) -> Option<u32> {
        let Ok(node) = literal_count(self.nodes.len()) else {
            self.stop(ResourceKind::IdentityCapacity);
            return None;
        };
        if self.nodes.try_reserve(1).is_err() {
            self.stop(ResourceKind::Memory);
            return None;
        }
        self.nodes.push(kind);
        Some(node)
    }

    /// Lowers the cone reachable from `roots`: one SAT variable per non-constant
    /// node, the three definition clauses per gate in node order, then one clause
    /// per requested root in request order. Budget exhaustion and cancellation
    /// refuse without partial output.
    pub(crate) fn lower(
        &self,
        roots: &[AigLit],
        budget: &AigBudget,
        control: &CheckControl,
    ) -> Result<LoweredAig, AigError> {
        self.check()?;
        control.poll().map_err(AigError::Stopped)?;
        let mut reachable = allocate(self.nodes.len(), control)?;
        reachable.resize(self.nodes.len(), false);
        let mut stack: Vec<u32> = Vec::new();
        for (index, root) in roots.iter().enumerate() {
            if index.is_multiple_of(256) {
                control.poll().map_err(AigError::Stopped)?;
            }
            if !root.is_constant() && !reachable[root.node() as usize] {
                reachable[root.node() as usize] = true;
                reserve(&mut stack, 1, control)?;
                stack.push(root.node());
            }
        }
        let mut work = 0usize;
        while let Some(node) = stack.pop() {
            self.step(control, budget, &mut work)?;
            if let NodeKind::And(a, b) = self.nodes[node as usize] {
                for child in [a, b] {
                    if !reachable[child.node() as usize] {
                        reachable[child.node() as usize] = true;
                        reserve(&mut stack, 1, control)?;
                        stack.push(child.node());
                    }
                }
            }
        }

        let mut var_of = allocate(self.nodes.len(), control)?;
        var_of.resize(self.nodes.len(), 0u32);
        let mut vars = 0usize;
        let mut gates = 0usize;
        for (index, kind) in self.nodes.iter().enumerate() {
            if index.is_multiple_of(256) {
                control.poll().map_err(AigError::Stopped)?;
            }
            if index == 0 || !reachable[index] {
                continue;
            }
            if matches!(kind, NodeKind::And(..)) {
                gates += 1;
            }
            vars += 1;
            var_of[index] = vars as u32;
        }
        if vars > budget.max_vars {
            return Err(AigError::Exhausted {
                kind: AigBudgetKind::Vars,
                needed: vars,
                allowed: budget.max_vars,
            });
        }
        literal_count(vars)?;
        let root_clauses = roots.iter().filter(|r| **r != AigLit::TRUE).count();
        let clause_count = 3 * gates + root_clauses;
        if clause_count > budget.max_clauses {
            return Err(AigError::Exhausted {
                kind: AigBudgetKind::Clauses,
                needed: clause_count,
                allowed: budget.max_clauses,
            });
        }

        let resource = |error: crate::certify::bitblast_work::WorkError| {
            AigError::Stopped(error.stop(control))
        };
        let mut clause_work = Work::new(control, usize::MAX).map_err(resource)?;
        let mut output =
            Clauses::with_capacity(clause_count, 7 * gates + root_clauses, &clause_work)
                .map_err(resource)?;
        let clauses = output.writer(&mut clause_work).map_err(resource)?;
        for node in 1..self.nodes.len() {
            if node.is_multiple_of(256) {
                control.poll().map_err(AigError::Stopped)?;
            }
            if !reachable[node] {
                continue;
            }
            if let NodeKind::And(a, b) = self.nodes[node] {
                self.step(control, budget, &mut work)?;
                let z = Var(var_of[node] - 1).pos();
                let la = Var(var_of[a.node() as usize] - 1).lit(a.negated());
                let lb = Var(var_of[b.node() as usize] - 1).lit(b.negated());
                clauses
                    .append(&[!z, la], &mut clause_work)
                    .map_err(resource)?;
                self.step(control, budget, &mut work)?;
                clauses
                    .append(&[!z, lb], &mut clause_work)
                    .map_err(resource)?;
                self.step(control, budget, &mut work)?;
                clauses
                    .append(&[z, !la, !lb], &mut clause_work)
                    .map_err(resource)?;
            }
        }
        let mut roots_out: Vec<RootValue> = allocate(roots.len(), control)?;
        for &root in roots {
            roots_out.push(match root {
                AigLit::TRUE => RootValue::True,
                AigLit::FALSE => {
                    self.step(control, budget, &mut work)?;
                    clauses.append(&[], &mut clause_work).map_err(resource)?;
                    RootValue::False
                }
                _ => {
                    self.step(control, budget, &mut work)?;
                    let lit = Var(var_of[root.node() as usize] - 1).lit(root.negated());
                    clauses.append(&[lit], &mut clause_work).map_err(resource)?;
                    RootValue::Lit(lit)
                }
            });
        }
        Ok(LoweredAig {
            num_vars: vars as u32,
            var_of,
            clauses: output,
            roots: roots_out,
        })
    }

    fn step(
        &self,
        control: &CheckControl,
        budget: &AigBudget,
        work: &mut usize,
    ) -> Result<(), AigError> {
        control.poll().map_err(AigError::Stopped)?;
        *work = work.saturating_add(1);
        if *work > budget.max_work {
            return Err(AigError::Exhausted {
                kind: AigBudgetKind::Work,
                needed: *work,
                allowed: budget.max_work,
            });
        }
        Ok(())
    }
}

fn literal_count(count: usize) -> Result<u32, AigError> {
    if count > MAX_LIT_VAR as usize {
        return Err(AigError::Exhausted {
            kind: AigBudgetKind::LitSpace,
            needed: count,
            allowed: MAX_LIT_VAR as usize,
        });
    }
    Ok(count as u32)
}

fn reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), AigError> {
    values.try_reserve(additional).map_err(|_| {
        AigError::Stopped(
            control
                .exhaust(ResourceKind::Memory)
                .expect_err("memory exhaustion stops the check"),
        )
    })
}

fn allocate<T>(count: usize, control: &CheckControl) -> Result<Vec<T>, AigError> {
    control.poll().map_err(AigError::Stopped)?;
    let mut values = Vec::new();
    reserve(&mut values, count, control)?;
    Ok(values)
}

impl Default for Aig<'_> {
    fn default() -> Self {
        Self::new()
    }
}

/// Caller allowances for one lowering; exhaustion refuses without partial output.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AigBudget {
    /// Non-constant nodes that may receive SAT variables.
    pub(crate) max_vars: usize,
    /// Gate definition and root clauses that may be emitted.
    pub(crate) max_clauses: usize,
    /// Traversal and emission steps; each visited node and emitted clause is one.
    pub(crate) max_work: usize,
}

impl AigBudget {
    /// Runtime control governs construction; packed literals retain their index bound.
    pub(crate) const CONTROLLED: Self = Self {
        max_vars: MAX_LIT_VAR as usize,
        max_clauses: usize::MAX,
        max_work: usize::MAX,
    };
}

/// One named allowance a lowering may exceed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AigBudgetKind {
    Vars,
    Clauses,
    Work,
    /// Beyond the packed literal's variable space.
    LitSpace,
}

/// A lowering refusal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AigError {
    /// The cone needs more of a named allowance than the caller or the packed
    /// literal space gives; no clause was emitted.
    Exhausted {
        kind: AigBudgetKind,
        needed: usize,
        allowed: usize,
    },
    /// The check control stopped the lowering.
    Stopped(StopReason),
}

/// One requested root's record, separate from gate definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RootValue {
    /// Constant true: imposes no clause.
    True,
    /// Constant false: emits the empty clause.
    False,
    /// Non-constant: emits a unit clause.
    Lit(Lit),
}
#[derive(Debug)]
/// The deterministic CNF of a reachable AIG cone: the node/SAT map, complete
/// gate definitions, and separately recorded requested roots.
pub(crate) struct LoweredAig {
    num_vars: u32,
    /// SAT variable per node, stored as variable + 1; zero where absent.
    var_of: Vec<u32>,
    clauses: Clauses<Lit>,
    roots: Vec<RootValue>,
}

impl LoweredAig {
    /// SAT variables allocated to the cone.
    pub(crate) fn num_vars(&self) -> u32 {
        self.num_vars
    }

    /// The SAT literal of a cone node; `None` for the constants, for nodes
    /// outside the lowered cone, and for node indices beyond the graph.
    pub(crate) fn lit_of(&self, lit: AigLit) -> Option<Lit> {
        if lit.is_constant() {
            return None;
        }
        let stored = *self.var_of.get(lit.node() as usize)?;
        stored.checked_sub(1).map(|var| Var(var).lit(lit.negated()))
    }

    /// Gate definitions in node order, then root clauses in request order.
    pub(crate) fn clauses(&self) -> &Clauses<Lit> {
        &self.clauses
    }

    /// Requested roots, one record per request even when their cones share.
    pub(crate) fn roots(&self) -> &[RootValue] {
        &self.roots
    }

    /// Retains assertion roots while keeping the definitions and mappings of every cone.
    /// Trailing requests supply projection wires without asserting their values.
    pub(crate) fn retain_root_prefix(&mut self, count: usize) -> Option<()> {
        let removed_units = self
            .roots
            .get(count..)?
            .iter()
            .filter(|root| **root != RootValue::True)
            .count();
        let clauses = self.clauses.len().checked_sub(removed_units)?;
        self.clauses.truncate(clauses);
        self.roots.truncate(count);
        Some(())
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod layout_tests;

#[cfg(test)]
mod census;

#[cfg(test)]
pub(crate) mod resource_tests;
