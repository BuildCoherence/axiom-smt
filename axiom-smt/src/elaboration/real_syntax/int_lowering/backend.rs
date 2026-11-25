use super::{constant, q, Boolean, Failure, Lowered, Meter};
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::engine::theory::lra::problem::{InputAtom, Node, Problem};

pub(in crate::elaboration::real_syntax) fn sources(lowered: &Lowered) -> Vec<super::RowSource> {
    let mut sources = lowered.sources.clone();
    sources.extend(std::iter::repeat_n(
        super::RowSource::Definition,
        2 * lowered.input.boolean_variables as usize,
    ));
    sources
}

pub(super) fn problem(lowered: &Lowered, meter: &mut Meter<'_>) -> Result<Problem, Failure> {
    let input = &lowered.input;
    let variables = input
        .integer_variables
        .checked_add(input.boolean_variables)
        .ok_or_else(|| Failure::Defect("backend variable capacity".into()))?;
    let mut atoms = Vec::new();
    for (left, relation, right) in &input.atoms {
        meter.take(1)?;
        atoms.push(InputAtom {
            left: left.clone(),
            relation: *relation,
            right: right.clone(),
        });
    }
    let mut nodes = Vec::new();
    for node in &input.nodes {
        meter.take(1)?;
        let node = match node {
            Boolean::Atom(atom) => Node::Atom(*atom),
            Boolean::Not(a) => Node::Not(*a),
            Boolean::And(a, b) => Node::And(*a, *b),
            Boolean::Or(a, b) => Node::Or(*a, *b),
            Boolean::Xor(a, b) => Node::Xor(*a, *b),
            Boolean::Implies(a, b) => Node::Implies(*a, *b),
            Boolean::Constant(truth) => {
                let id = atoms.len();
                atoms.push(InputAtom {
                    left: constant(q(0)),
                    relation: Relation::Equal,
                    right: constant(if *truth { q(0) } else { q(1) }),
                });
                Node::Atom(id)
            }
            Boolean::Variable(variable) => {
                let id = atoms.len();
                atoms.push(InputAtom {
                    left: Expression {
                        terms: vec![(input.integer_variables + variable, q(1))],
                        constant: q(0),
                    },
                    relation: Relation::Equal,
                    right: constant(q(1)),
                });
                Node::Atom(id)
            }
        };
        nodes.push(node);
    }
    let mut assertions = input.assertions.clone();
    for variable in input.integer_variables..variables {
        for (relation, value) in [(Relation::GreaterEqual, q(0)), (Relation::LessEqual, q(1))] {
            meter.take(1)?;
            let id = atoms.len();
            atoms.push(InputAtom {
                left: Expression {
                    terms: vec![(variable, q(1))],
                    constant: q(0),
                },
                relation,
                right: constant(value),
            });
            assertions.push(nodes.len());
            nodes.push(Node::Atom(id));
        }
    }
    Ok(Problem {
        identity: "script".into(),
        group: "linear-arithmetic".into(),
        variables,
        atoms,
        nodes,
        assertions,
        expected: SolveResult::Unknown,
    })
}
