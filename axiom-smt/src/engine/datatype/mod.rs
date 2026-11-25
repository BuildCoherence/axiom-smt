use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{AtomId, AtomKind, IrId};
use crate::engine::lit::Lit;
use crate::term::{Context, Operator, Sort, Term};

mod binding;
pub(crate) mod bridge;

pub(crate) mod check;
mod colouring;
mod encode;
mod evaluate;
#[cfg(test)]
pub(crate) use encode::input_for_test;
pub(crate) use encode::{solve_script, solve_script_core, Accepted, CoreRun};
#[cfg(test)]
mod generator;
pub(crate) mod model;
pub(crate) mod plugin;
pub(crate) mod prepare;
pub(crate) mod print;
#[cfg(test)]
mod rules_tests;
pub(crate) mod signature;
pub(crate) mod slots;
#[cfg(test)]
mod suite;
#[cfg(test)]
mod tests;

use signature::Signature;

pub(crate) struct InputTerm {
    pub(crate) id: IrId,
    pub(crate) term: Term,
    pub(crate) sort: Sort,
    pub(crate) operator: Operator,
    pub(crate) arguments: Vec<IrId>,
}

pub(crate) struct InputConstructor {
    pub(crate) id: IrId,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
    pub(crate) arguments: Vec<IrId>,
}

pub(crate) struct InputTester {
    pub(crate) id: AtomId,
    pub(crate) argument: IrId,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
}

pub(crate) struct InputChoice {
    pub(crate) constructor_index: usize,
    pub(crate) tester: AtomId,
    pub(crate) equality: AtomId,
    pub(crate) reconstruction: IrId,
}

pub(crate) struct InputBase {
    pub(crate) id: IrId,
    pub(crate) sort_index: usize,
    pub(crate) choices: Vec<InputChoice>,
    pub(crate) original_demand: bool,
}

pub(crate) struct InputProjection {
    pub(crate) constructor: usize,
    pub(crate) field_index: usize,
    pub(crate) selector: IrId,
    pub(crate) argument: IrId,
    pub(crate) equality: AtomId,
}

pub(crate) struct BoundAtom {
    pub(crate) id: AtomId,
    pub(crate) kind: AtomKind,
    pub(crate) lit: Lit,
}

pub(crate) struct Input {
    source: Option<Rc<binding::Source>>,
    pub(crate) context: Rc<Context>,
    pub(crate) signature: Rc<Signature>,
    /// Each datatype sort's constructors as the script declares them, in the signature's sort
    /// order; the checker counts cases and cardinality lemmas from these.
    pub(crate) declared: Rc<Vec<signature::DeclaredSort>>,
    pub(crate) terms: Vec<InputTerm>,
    pub(crate) by_id: FxHashMap<IrId, usize>,
    pub(crate) by_term: FxHashMap<Term, IrId>,
    pub(crate) constructors: Vec<InputConstructor>,
    pub(crate) testers: Vec<InputTester>,
    pub(crate) bases: Vec<InputBase>,
    pub(crate) projections: Vec<InputProjection>,
    pub(crate) atoms: Vec<BoundAtom>,
    pub(crate) atoms_by_id: FxHashMap<AtomId, usize>,
    pub(crate) original_assertions: Vec<Term>,
    pub(crate) true_id: IrId,
    pub(crate) false_id: IrId,
    /// Whether the plugin draws cardinality lemmas. A run that names its core draws none: its
    /// core would be the bare clique, which validators decide slowly.
    pub(crate) cardinality: bool,
}

impl Input {
    pub(crate) fn atom(&self, id: AtomId) -> &BoundAtom {
        &self.atoms[self.atoms_by_id[&id]]
    }

    pub(crate) fn term(&self, id: IrId) -> &InputTerm {
        &self.terms[self.by_id[&id]]
    }
}

#[derive(Debug)]
pub(crate) struct Run {
    pub(crate) status: &'static str,
    pub(crate) model_evaluated: bool,
    pub(crate) checked_steps: usize,
    pub(crate) proof: check::Receipt,
    pub(crate) reason: Option<String>,
    pub(crate) conflicts: u64,
}

pub(crate) fn solve_str(source: &str) -> Result<Run, String> {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    solve_str_with_control(source, Rc::new(control), usize::MAX)
}

pub(crate) fn solve_str_with_control(
    source: &str,
    control: Rc<CheckControl>,
    budget: usize,
) -> Result<Run, String> {
    encode::solve(source, control, budget)
}
