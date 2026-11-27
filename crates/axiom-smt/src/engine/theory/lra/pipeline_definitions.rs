//! The `ite` columns of a graph encoding: where the declared variables end
//! and the source of every defining inequality.

use crate::certify::real_arithmetic::{RealArithmeticRefusal, RealRelation, RealSource};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::AtomId;
use crate::engine::lra::atoms::Relation;

use super::super::original::OriginalProblem;
use super::super::Input;
use super::{Encoding, Failure};

/// The declared variables' count and the source of every defining
/// inequality. The variables past the declared constants are the `ite`
/// columns, in the node order the certifier numbers its columns in; any
/// other shape is the census refusal.
pub(super) fn definition_sources(
    encoding: &Encoding<'_>,
    input: &Input,
    originals: &OriginalProblem,
) -> Result<(usize, FxHashMap<AtomId, RealSource>), Failure> {
    let census = || Failure::Arithmetic(RealArithmeticRefusal::VariableCensus);
    let declared = input
        .variables
        .iter()
        .take_while(|&&node| originals.symbol_index(node).is_some())
        .count();
    let Encoding::Graph(graph) = encoding else {
        return if declared == input.variables.len() {
            Ok((declared, FxHashMap::default()))
        } else {
            Err(census())
        };
    };
    let mut previous = None;
    for &ite in &input.variables[declared..] {
        let index = originals.node_index(ite).ok_or_else(census)?;
        if previous.is_some_and(|previous| previous >= index) {
            return Err(census());
        }
        previous = Some(index);
    }
    let mut definitions = FxHashMap::default();
    for definition in &graph.definitions {
        let ite = originals.node_index(definition.ite).ok_or_else(census)?;
        definitions.insert(
            definition.atom,
            RealSource::Definition {
                ite,
                branch: definition.branch,
                relation: real_relation(definition.relation),
            },
        );
    }
    Ok((declared, definitions))
}

/// The certifier's spelling of an engine relation.
pub(super) fn real_relation(relation: Relation) -> RealRelation {
    match relation {
        Relation::LessEqual => RealRelation::LessEqual,
        Relation::Less => RealRelation::Less,
        Relation::GreaterEqual => RealRelation::GreaterEqual,
        Relation::Greater => RealRelation::Greater,
        Relation::Equal => RealRelation::Equal,
        Relation::Distinct => RealRelation::Distinct,
    }
}
