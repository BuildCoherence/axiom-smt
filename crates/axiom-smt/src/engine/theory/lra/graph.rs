//! The Boolean structure of an original arena as one gate per Boolean node,
//! encoded in the certifier's gate shapes: each gate's clauses are the ones
//! the certifier expects for the original node's kind and arity. A
//! certifying route admits each step before its clauses enter the solver.

use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{AtomId, IrId};
use crate::engine::lit::Lit;
use crate::engine::lra::atoms::Relation;
use crate::engine::sat::certificate::ConsumptionSink;
use crate::engine::sat::Solver;

use super::super::hub::{Combined, TheoryHub};
use super::original::OriginalProblem;

/// The gate of one Boolean node; arguments are earlier graph positions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Gate {
    /// An arithmetic atom, by its position in the input's atoms.
    Atom(usize),
    /// A declared Boolean constant.
    Variable,
    Constant(bool),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    Implies(usize, usize),
    Xor(usize, usize),
    /// Boolean `=` of two Boolean operands.
    Equal(usize, usize),
    /// Boolean `distinct` of two Boolean operands.
    Distinct(usize, usize),
    Ite(usize, usize, usize),
}

/// The Boolean nodes in dependency order (every argument before its user)
/// and the assertions, as positions.
#[derive(Debug, Default)]
pub(crate) struct BooleanGraph {
    pub(crate) nodes: Vec<(IrId, Gate)>,
    pub(crate) assertions: Vec<usize>,
    pub(crate) definitions: Vec<Definition>,
}

/// One defining inequality of a real `ite` read as an opaque column: the
/// condition's graph position, the branch, `<=` or `>=` (`LessEqual` or
/// `GreaterEqual`), and its atom.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Definition {
    pub(crate) ite: IrId,
    pub(crate) condition: usize,
    pub(crate) branch: bool,
    pub(crate) relation: Relation,
    pub(crate) atom: AtomId,
}

/// One step of the encoding, given to the route's admission before its
/// clauses enter the solver: `source` is the original node's index. Only the
/// certified route reads the fields.
#[cfg_attr(not(feature = "certify"), allow(dead_code))]
pub(crate) enum Step<'a> {
    /// An arithmetic atom bound to its source; no clause. `lemma` marks an
    /// atom only lemma roots reach.
    Atom {
        source: u32,
        literal: Lit,
        lemma: bool,
    },
    Gate {
        source: u32,
        output: Lit,
        arguments: &'a [Lit],
        clauses: &'a [Vec<Lit>],
    },
    /// The defining clause `[first, bound]` of one `ite` column's branch.
    Definition {
        source: u32,
        definition: &'a Definition,
        condition: Lit,
        bound: Lit,
        clause: [Lit; 2],
    },
    /// The unit clause of the root at `position`.
    Assertion { position: usize, literal: Lit },
    /// The unit clause of the lemma root at `position`.
    Lemma { position: usize, literal: Lit },
}

const POLL_INTERVAL: usize = 256;

/// Why the encoding ended early: the caller's control, or a step the
/// route's admission refused.
#[derive(Debug)]
pub(super) enum EncodeFailure {
    Stopped(StopReason),
    Step(String),
}

/// The clauses of one gate over its output and argument literals, in the
/// order and shape the certifier's expected gate builds.
pub(super) fn clauses(gate: &Gate, output: Lit, arguments: &[Lit]) -> Vec<Vec<Lit>> {
    match gate {
        Gate::Atom(_) | Gate::Variable | Gate::Not(_) => Vec::new(),
        Gate::Constant(value) => vec![vec![if *value { output } else { !output }]],
        Gate::And(_) => {
            let mut clauses: Vec<_> = arguments
                .iter()
                .map(|&argument| vec![!output, argument])
                .collect();
            clauses.push(
                std::iter::once(output)
                    .chain(arguments.iter().map(|&argument| !argument))
                    .collect(),
            );
            clauses
        }
        Gate::Or(_) => {
            let mut clauses: Vec<_> = arguments
                .iter()
                .map(|&argument| vec![output, !argument])
                .collect();
            clauses.push(
                std::iter::once(!output)
                    .chain(arguments.iter().copied())
                    .collect(),
            );
            clauses
        }
        Gate::Implies(_, _) => {
            let (a, b) = (arguments[0], arguments[1]);
            vec![vec![output, a], vec![output, !b], vec![!output, !a, b]]
        }
        Gate::Xor(_, _) | Gate::Distinct(_, _) => {
            let (a, b) = (arguments[0], arguments[1]);
            vec![
                vec![!output, a, b],
                vec![!output, !a, !b],
                vec![output, !a, b],
                vec![output, a, !b],
            ]
        }
        Gate::Equal(_, _) => {
            let (a, b) = (arguments[0], arguments[1]);
            vec![
                vec![!output, a, !b],
                vec![!output, !a, b],
                vec![output, a, b],
                vec![output, !a, !b],
            ]
        }
        Gate::Ite(_, _, _) => {
            let (c, t, e) = (arguments[0], arguments[1], arguments[2]);
            vec![
                vec![!c, !output, t],
                vec![!c, output, !t],
                vec![c, !output, e],
                vec![c, output, !e],
            ]
        }
    }
}

pub(super) fn arguments(gate: &Gate) -> Vec<usize> {
    match gate {
        Gate::Atom(_) | Gate::Variable | Gate::Constant(_) => Vec::new(),
        Gate::Not(a) => vec![*a],
        Gate::And(arguments) | Gate::Or(arguments) => arguments.clone(),
        Gate::Implies(a, b) | Gate::Xor(a, b) | Gate::Equal(a, b) | Gate::Distinct(a, b) => {
            vec![*a, *b]
        }
        Gate::Ite(c, t, e) => vec![*c, *t, *e],
    }
}

/// Encode the graph: an atom is bound to its source, every other node is a
/// gate step admitted before its clauses are added, then one assertion step
/// per root. Returns the literal of every Boolean constant, for the model.
pub(super) fn encode<C: ConsumptionSink>(
    graph: &BooleanGraph,
    originals: &OriginalProblem,
    atoms: &[Lit],
    definitions: &[Lit],
    solver: &mut Solver<TheoryHub<Combined>, C>,
    control: &CheckControl,
    mut admit: impl FnMut(&mut Solver<TheoryHub<Combined>, C>, Step<'_>) -> Result<(), String>,
) -> Result<Vec<(IrId, Lit)>, EncodeFailure> {
    let mut literals: Vec<Lit> = Vec::with_capacity(graph.nodes.len());
    let mut booleans = Vec::new();
    for (position, (node, gate)) in graph.nodes.iter().enumerate() {
        if position.is_multiple_of(POLL_INTERVAL) {
            control.poll().map_err(EncodeFailure::Stopped)?;
        }
        let source = originals
            .node_index(*node)
            .ok_or_else(|| EncodeFailure::Step(format!("unknown source {node:?}")))?;
        let inputs: Vec<Lit> = arguments(gate)
            .into_iter()
            .map(|argument| literals[argument])
            .collect();
        let output = match gate {
            Gate::Atom(atom) => {
                let literal = atoms[*atom];
                let lemma = originals.lemma_only(source);
                admit(
                    solver,
                    Step::Atom {
                        source,
                        literal,
                        lemma,
                    },
                )
                .map_err(EncodeFailure::Step)?;
                literals.push(literal);
                continue;
            }
            Gate::Not(_) => !inputs[0],
            _ => solver.new_var().pos(),
        };
        if *gate == Gate::Variable {
            booleans.push((*node, output));
        }
        let gate_clauses = clauses(gate, output, &inputs);
        let step = Step::Gate {
            source,
            output,
            arguments: &inputs,
            clauses: &gate_clauses,
        };
        admit(solver, step).map_err(EncodeFailure::Step)?;
        for clause in gate_clauses {
            solver.add_clause(&clause);
        }
        literals.push(output);
    }
    for (definition, &bound) in graph.definitions.iter().zip(definitions) {
        control.poll().map_err(EncodeFailure::Stopped)?;
        let node = originals
            .node_index(definition.ite)
            .ok_or_else(|| EncodeFailure::Step(format!("unknown ite {:?}", definition.ite)))?;
        let condition = literals[definition.condition];
        let first = if definition.branch {
            !condition
        } else {
            condition
        };
        let step = Step::Definition {
            source: node,
            definition,
            condition,
            bound,
            clause: [first, bound],
        };
        admit(solver, step).map_err(EncodeFailure::Step)?;
        solver.add_clause(&[first, bound]);
    }
    // The graph's roots are the original assertions, then the lemma roots.
    let originals_count = originals.roots().assertions.len();
    if graph.assertions.len() != originals_count + originals.lemmas().len() {
        return Err(EncodeFailure::Step("root count".to_string()));
    }
    for (position, &assertion) in graph.assertions.iter().enumerate() {
        control.poll().map_err(EncodeFailure::Stopped)?;
        let literal = literals[assertion];
        let step = match position.checked_sub(originals_count) {
            None => Step::Assertion { position, literal },
            Some(position) => Step::Lemma { position, literal },
        };
        admit(solver, step).map_err(EncodeFailure::Step)?;
        solver.add_clause(&[literal]);
    }
    Ok(booleans)
}
