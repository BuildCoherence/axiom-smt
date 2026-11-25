//! The Boolean problem over linear atoms that the arithmetic path solves: input
//! atoms, binary gates over them and the asserted gates, and its encoding into
//! the owned SAT core with every gate and assertion reported to an observer.

use crate::engine::lit::Lit;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::Theory;

use crate::engine::lra::atoms::{Expression, Relation};

#[derive(Clone)]
pub(crate) struct InputAtom {
    pub(crate) left: Expression,
    pub(crate) relation: Relation,
    pub(crate) right: Expression,
}

#[derive(Clone)]
pub(crate) enum Node {
    Atom(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Implies(usize, usize),
    Xor(usize, usize),
}

pub(crate) struct Problem {
    pub(crate) identity: String,
    pub(crate) group: String,
    pub(crate) variables: u32,
    pub(crate) atoms: Vec<InputAtom>,
    pub(crate) nodes: Vec<Node>,
    pub(crate) assertions: Vec<usize>,
    pub(crate) expected: SolveResult,
}

/// One step of the Boolean encoding, for the route's admission; only the
/// certified route reads its fields.
#[cfg_attr(not(feature = "certify"), allow(dead_code))]
pub(crate) enum BooleanEncodingEvent {
    Node {
        index: usize,
        output: Lit,
        arguments: Vec<Lit>,
        clauses: Vec<Vec<Lit>>,
    },
    Assertion {
        position: usize,
        literal: Lit,
    },
}

pub(crate) fn encode_boolean_problem_checked<T, C, E>(
    problem: &Problem,
    atoms: &[Lit],
    solver: &mut Solver<T, C>,
    mut observe: impl FnMut(&mut Solver<T, C>, BooleanEncodingEvent) -> Result<(), E>,
) -> Result<(), E>
where
    T: Theory,
    C: crate::engine::sat::certificate::ConsumptionSink,
{
    let mut nodes: Vec<Lit> = Vec::new();
    for (index, node) in problem.nodes.iter().enumerate() {
        let mut arguments = Vec::new();
        let mut clauses = Vec::new();
        let literal = match *node {
            Node::Atom(atom) => atoms[atom],
            Node::Not(a) => {
                arguments.push(nodes[a]);
                !nodes[a]
            }
            Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) | Node::Xor(a, b) => {
                let output = solver.new_var().pos();
                let a = nodes[a];
                let b = nodes[b];
                arguments.extend([a, b]);
                clauses = match node {
                    Node::And(_, _) => {
                        vec![vec![!output, a], vec![!output, b], vec![output, !a, !b]]
                    }
                    Node::Or(_, _) => vec![vec![output, !a], vec![output, !b], vec![!output, a, b]],
                    Node::Implies(_, _) => {
                        vec![vec![output, a], vec![output, !b], vec![!output, !a, b]]
                    }
                    Node::Xor(_, _) => vec![
                        vec![!output, a, b],
                        vec![!output, !a, !b],
                        vec![output, !a, b],
                        vec![output, a, !b],
                    ],
                    Node::Atom(_) | Node::Not(_) => unreachable!(),
                };
                output
            }
        };
        observe(
            solver,
            BooleanEncodingEvent::Node {
                index,
                output: literal,
                arguments,
                clauses: clauses.clone(),
            },
        )?;
        for clause in clauses {
            solver.add_clause(&clause);
        }
        nodes.push(literal);
    }
    for (position, assertion) in problem.assertions.iter().enumerate() {
        let literal = nodes[*assertion];
        observe(
            solver,
            BooleanEncodingEvent::Assertion { position, literal },
        )?;
        solver.add_clause(&[literal]);
    }
    Ok(())
}
