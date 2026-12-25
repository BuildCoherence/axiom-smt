//! The state one engine check owns: its solver and the encoder's literal tables.

use super::euf::{FuncId, NodeId};
use super::hash::FxHashMap;
use super::lit::Lit;
use super::sat::certificate::ConsumptionSink;
use super::sat::Solver;
use super::theory::{TheoryHub, UfOnly};

#[derive(Clone, Copy)]
pub(super) struct EncodedEquality {
    pub(super) lit: Lit,
    /// The equality's DAG terms, the smaller first.
    pub(super) terms: (u32, u32),
}

pub(super) struct OwnedEngine<C: ConsumptionSink> {
    pub(super) solver: Solver<TheoryHub<UfOnly>, C>,
    pub(super) funcs: Vec<FuncId>,
    pub(super) next_func: u32,
    pub(super) equalities: FxHashMap<(NodeId, NodeId), EncodedEquality>,
    pub(super) bool_atoms: Vec<Lit>,
    pub(super) theory_atom: Vec<bool>,
    pub(super) true_lit: Lit,
}

impl<C: ConsumptionSink> OwnedEngine<C> {
    pub(super) fn from_solver(solver: Solver<TheoryHub<UfOnly>, C>, true_lit: Lit) -> Self {
        Self {
            solver,
            funcs: Vec::new(),
            next_func: 0,
            equalities: FxHashMap::default(),
            bool_atoms: Vec::new(),
            theory_atom: Vec::new(),
            true_lit,
        }
    }
}
