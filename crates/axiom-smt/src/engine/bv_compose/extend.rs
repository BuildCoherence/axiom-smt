//! One payload and one SAT search kept across a query's refinement rounds. Each round appends the
//! new problem nodes, their gates as payload wires, the wires' definition clauses and the new root
//! units; nothing earlier is renumbered or removed, and each round's additions stay recorded.

use std::ops::Range;

use super::*;
use crate::engine::sat::certificate::UnplacedSink;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::NoTheory;

fn complement(literal: SatLiteral) -> SatLiteral {
    SatLiteral {
        positive: !literal.positive,
        ..literal
    }
}

/// What one round appended, as positions in the projections and the payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Append {
    pub(crate) nodes: Range<usize>,
    pub(crate) wires: Range<u32>,
    pub(crate) clauses: Range<usize>,
    pub(crate) roots: Range<usize>,
}

/// A round's search answer over everything appended so far.
pub(crate) enum Searched {
    Satisfiable(Candidate),
    Unsatisfiable,
}

/// The appended payload of one query: an AIG, its node projections, the payload whose wires are the
/// encoded AIG nodes, and the SAT search fed with the payload's clauses.
pub(crate) struct ExtendingBv<'a> {
    aig: Aig<'a>,
    limits: ComposeLimits,
    nodes: Vec<NodeProjection>,
    node_index: FxHashMap<IrId, usize>,
    wire_of: FxHashMap<u32, u32>,
    asserted: FxHashMap<IrId, usize>,
    pub(crate) payload: BitBlast<u32>,
    pub(crate) appends: Vec<Append>,
    solver: Solver<NoTheory, UnplacedSink>,
    fed: usize,
    /// The payload clauses that assert a root, by position, with the root's node.
    root_units: FxHashMap<usize, IrId>,
}

impl<'a> ExtendingBv<'a> {
    pub(crate) fn new(limits: ComposeLimits, control: &'a CheckControl) -> Self {
        Self {
            aig: Aig::controlled_with_style(control, limits.circuit_style),
            limits,
            nodes: Vec::new(),
            node_index: FxHashMap::default(),
            wire_of: FxHashMap::default(),
            asserted: FxHashMap::default(),
            payload: BitBlast {
                wires: Vec::new(),
                identities: Vec::new(),
                var_of: Vec::new(),
                roots: Vec::new(),
                clauses: crate::certify::bitblast::Clauses::default(),
                num_vars: 0,
            },
            appends: Vec::new(),
            solver: Solver::new_with_certificate(NoTheory, UnplacedSink),
            fed: 0,
            root_units: FxHashMap::default(),
        }
    }

    /// AND gates the payload has encoded.
    pub(crate) fn gates(&self) -> usize {
        self.payload
            .wires
            .iter()
            .filter(|wire| matches!(wire, BitWire::And(..)))
            .count()
    }

    /// Appends the nodes and roots `problem` adds to the ones already appended. A problem that
    /// drops an appended root, or whose nodes exceed the compose limits, is refused.
    pub(crate) fn append(
        &mut self,
        problem: &BvProblem,
        control: &CheckControl,
    ) -> Result<&Append, ComposeError> {
        if problem.nodes().len() > self.limits.max_nodes {
            return Err(ComposeError::NodeBudget {
                limit: self.limits.max_nodes,
            });
        }
        resources::check_admitted_arities(problem, control)?;
        let mut work = Work::new(control, usize::MAX)
            .map_err(|error| ComposeError::Stopped(error.stop(control)))?;
        let start = Append {
            nodes: self.nodes.len()..self.nodes.len(),
            wires: self.payload.num_vars..self.payload.num_vars,
            clauses: self.payload.clauses.len()..self.payload.clauses.len(),
            roots: self.payload.roots.len()..self.payload.roots.len(),
        };
        for node in problem.nodes() {
            control.poll().map_err(ComposeError::Stopped)?;
            if self.node_index.contains_key(&node.id) {
                continue;
            }
            let edges = compile_node(
                &mut self.aig,
                ProjectionView::new(&self.nodes, &self.node_index),
                node.kind,
                node.id,
                &node.arguments,
                node.width.map(|width| width.get()),
                node.constant.as_deref(),
            );
            self.aig.check().map_err(ComposeError::Lower)?;
            let edges = edges?;
            let gates = usize::try_from(self.aig.node_count())
                .unwrap()
                .saturating_sub(1);
            if gates > self.limits.max_gates {
                return Err(ComposeError::Lower(AigError::Exhausted {
                    kind: crate::engine::aig::AigBudgetKind::Vars,
                    needed: gates,
                    allowed: self.limits.max_gates,
                }));
            }
            self.node_index.insert(node.id, self.nodes.len());
            self.nodes.push(NodeProjection {
                source: node.id,
                width: node.width.map(|width| width.get()),
                edges,
            });
        }
        for index in start.nodes.start..self.nodes.len() {
            for bit in 0..self.nodes[index].edges.len() {
                control.poll().map_err(ComposeError::Stopped)?;
                let edge = self.nodes[index].edges[bit];
                if !edge.is_constant() {
                    self.wire(edge, control, &mut work)?;
                }
            }
        }
        let mut present = FxHashMap::default();
        for root in problem.roots() {
            present.insert(root.node, ());
        }
        if self.asserted.keys().any(|node| !present.contains_key(node)) {
            return Err(ComposeError::SourceChanged);
        }
        for root in problem.roots() {
            control.poll().map_err(ComposeError::Stopped)?;
            if self.asserted.contains_key(&root.node) {
                continue;
            }
            let edge = boolean(
                ProjectionView::new(&self.nodes, &self.node_index),
                root.node,
            )?;
            let bit_root = match edge {
                AigLit::TRUE => BitRoot::True,
                AigLit::FALSE => BitRoot::False,
                edge => BitRoot::Wire(self.wire(edge, control, &mut work)?),
            };
            if !matches!(bit_root, BitRoot::True) {
                self.root_units
                    .insert(self.payload.clauses.len(), root.node);
            }
            match bit_root {
                BitRoot::True => {}
                BitRoot::False => self.append_clause(&[], control, &mut work)?,
                BitRoot::Wire(lit) => {
                    self.append_clause(&[self.literal(lit)], control, &mut work)?
                }
            }
            self.asserted.insert(root.node, self.payload.roots.len());
            self.payload.roots.push(bit_root);
        }
        let append = Append {
            nodes: start.nodes.start..self.nodes.len(),
            wires: start.wires.start..self.payload.num_vars,
            clauses: start.clauses.start..self.payload.clauses.len(),
            roots: start.roots.start..self.payload.roots.len(),
        };
        self.check_append(&append)?;
        self.appends.push(append);
        Ok(self.appends.last().expect("an append was just recorded"))
    }

    fn append_clause(
        &mut self,
        clause: &[SatLiteral],
        control: &CheckControl,
        work: &mut Work<'_>,
    ) -> Result<(), ComposeError> {
        self.payload
            .clauses
            .append(clause, work)
            .map_err(|error| ComposeError::Stopped(error.stop(control)))
    }

    /// The signed wire of a non-constant edge, encoding its node's cone first.
    fn wire(
        &mut self,
        edge: AigLit,
        control: &CheckControl,
        work: &mut Work<'_>,
    ) -> Result<WireLit, ComposeError> {
        if edge.is_constant() {
            return Err(ComposeError::MissingVariable(edge.node()));
        }
        let mut pending = vec![edge.node()];
        while let Some(&node) = pending.last() {
            if self.wire_of.contains_key(&node) {
                pending.pop();
                continue;
            }
            let wire = match self.aig.node_kind(node) {
                NodeKind::False => return Err(ComposeError::MissingVariable(node)),
                NodeKind::Input => BitWire::Input,
                NodeKind::And(left, right) => {
                    let unencoded: Vec<u32> = [left, right]
                        .into_iter()
                        .map(AigLit::node)
                        .filter(|child| !self.wire_of.contains_key(child))
                        .collect();
                    if !unencoded.is_empty() {
                        pending.extend(unencoded);
                        continue;
                    }
                    BitWire::And(self.encoded(left), self.encoded(right))
                }
            };
            pending.pop();
            let index = self.payload.num_vars;
            if let BitWire::And(left, right) = wire {
                let gate = SatLiteral {
                    variable: index,
                    positive: true,
                };
                let [left, right] = [self.literal(left), self.literal(right)];
                self.append_clause(&[complement(gate), left], control, work)?;
                self.append_clause(&[complement(gate), right], control, work)?;
                self.append_clause(&[gate, complement(left), complement(right)], control, work)?;
            }
            self.payload.wires.push(wire);
            self.payload.identities.push(node);
            self.payload.var_of.push(index);
            self.payload.num_vars += 1;
            self.wire_of.insert(node, index);
        }
        Ok(self.encoded(edge))
    }

    fn encoded(&self, edge: AigLit) -> WireLit {
        WireLit {
            wire: self.wire_of[&edge.node()],
            negated: edge.negated(),
        }
    }

    fn literal(&self, lit: WireLit) -> SatLiteral {
        SatLiteral {
            variable: self.payload.var_of[lit.wire as usize],
            positive: !lit.negated,
        }
    }

    /// Refuses an append that does not continue the previous one exactly: its ranges must start
    /// where the last ended, each new wire takes the next variable, and a gate reads only earlier
    /// wires.
    fn check_append(&self, append: &Append) -> Result<(), ComposeError> {
        let previous = self.appends.last();
        let continues = previous.is_none_or(|previous| {
            append.nodes.start == previous.nodes.end
                && append.wires.start == previous.wires.end
                && append.clauses.start == previous.clauses.end
                && append.roots.start == previous.roots.end
        });
        if !continues || self.payload.num_vars as usize != self.payload.wires.len() {
            return Err(ComposeError::PayloadChanged);
        }
        for wire in append.wires.clone() {
            let index = wire as usize;
            if self.payload.var_of[index] != wire {
                return Err(ComposeError::PayloadChanged);
            }
            if let BitWire::And(left, right) = self.payload.wires[index] {
                if left.wire >= wire || right.wire >= wire {
                    return Err(ComposeError::PayloadChanged);
                }
            }
        }
        Ok(())
    }

    /// Feeds the clauses appended since the last search and searches everything appended so far,
    /// without assumptions: learned clauses stay implied by every later round's clauses.
    pub(crate) fn search(&mut self, control: &CheckControl) -> Result<Searched, ComposeError> {
        let appended = self.appends.last().ok_or(ComposeError::PayloadChanged)?;
        if self.solver.num_vars() != appended.wires.start || self.fed != appended.clauses.start {
            return Err(ComposeError::PayloadChanged);
        }
        while self.solver.num_vars() < self.payload.num_vars {
            self.solver.new_var();
        }
        for index in self.fed..self.payload.clauses.len() {
            let clause = &self.payload.clauses[index];
            control.poll().map_err(ComposeError::Stopped)?;
            let literals: Vec<_> = clause
                .iter()
                .map(|literal| Var(literal.variable).lit(!literal.positive))
                .collect();
            self.solver.add_clause(&literals);
        }
        self.fed = self.payload.clauses.len();
        match self.solver.solve(&[], &mut || control.poll().is_err()) {
            SolveResult::Unsat => Ok(Searched::Unsatisfiable),
            SolveResult::Unknown => match control.poll() {
                Err(reason) => Err(ComposeError::Stopped(reason)),
                Ok(()) => Err(ComposeError::IncompleteSolver),
            },
            SolveResult::Sat => self.decode(control).map(Searched::Satisfiable),
        }
    }

    /// The asserted roots a refutation of everything appended needs, by node: a fresh search over
    /// the definition clauses, each root an assumption rather than a unit, and its failed
    /// assumptions. `None` when that search does not refute within `polls` polls of its control.
    /// Uncertified, the core only selects what a checked decision then refutes.
    pub(crate) fn core(
        &self,
        control: &CheckControl,
        polls: usize,
    ) -> Result<Option<Vec<IrId>>, ComposeError> {
        let mut solver: Solver<NoTheory, UnplacedSink> =
            Solver::new_with_certificate(NoTheory, UnplacedSink);
        while solver.num_vars() < self.payload.num_vars {
            solver.new_var();
        }
        let mut assumptions = Vec::new();
        let mut roots = FxHashMap::default();
        for (index, clause) in self.payload.clauses.iter().enumerate() {
            control.poll().map_err(ComposeError::Stopped)?;
            let literals: Vec<_> = clause
                .iter()
                .map(|literal| Var(literal.variable).lit(!literal.positive))
                .collect();
            match (self.root_units.get(&index), literals.as_slice()) {
                (Some(&node), []) => return Ok(Some(vec![node])),
                (Some(&node), &[literal]) => {
                    roots.insert(literal, node);
                    assumptions.push(literal);
                }
                (Some(_), _) => return Err(ComposeError::PayloadChanged),
                (None, _) => {
                    solver.add_clause(&literals);
                }
            }
        }
        let slice = control.within_work(polls);
        match solver.solve(&assumptions, &mut || slice.poll().is_err()) {
            SolveResult::Unsat => Ok(Some(
                solver
                    .failed_assumptions()
                    .iter()
                    .filter_map(|literal| roots.get(literal).copied())
                    .collect(),
            )),
            SolveResult::Sat => Ok(None),
            // A spent slice names no core; a stop of the check itself still stops.
            SolveResult::Unknown => control.poll().map(|()| None).map_err(ComposeError::Stopped),
        }
    }

    fn decode(&self, control: &CheckControl) -> Result<Candidate, ComposeError> {
        let mut nodes = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            control.poll().map_err(ComposeError::Stopped)?;
            let bits = node
                .edges
                .iter()
                .map(|&edge| match edge {
                    AigLit::TRUE => Ok(true),
                    AigLit::FALSE => Ok(false),
                    edge => {
                        let lit = self.literal(self.encoded(edge));
                        match self.solver.model_value(Var(lit.variable).pos()) {
                            LBool::True => Ok(lit.positive),
                            LBool::False => Ok(!lit.positive),
                            LBool::Undef => Err(ComposeError::UndefinedBit(lit.variable)),
                        }
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            nodes.push(DecodedNode {
                source: node.source,
                width: node.width,
                bits,
            });
        }
        Ok(Candidate { nodes })
    }
}

#[cfg(test)]
#[path = "extend_tests.rs"]
mod tests;
