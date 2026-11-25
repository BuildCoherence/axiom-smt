use std::collections::hash_map::Entry;
use std::hash::Hash;

use super::*;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::bv_preprocess::Walk;

/// What a node is, independent of the capture that numbered it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum StableHead<K> {
    Variable(K),
    Constant(Arc<[bool]>),
    Operator(IrKind),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct StableKey<K> {
    head: StableHead<K>,
    width: Option<NonZeroU32>,
    arguments: Box<[IrId]>,
}

/// Node identities shared by the problems of one search, whose captures each number their nodes
/// anew: two nodes share an identity when their variables share the caller's identity and their
/// operators, constant bits, widths and arguments agree.
pub(crate) struct StableBvIds<K> {
    epoch: u64,
    keys: FxHashMap<StableKey<K>, IrId>,
}

impl<K: Clone + Eq + Hash> StableBvIds<K> {
    pub(crate) fn try_new() -> Result<Self, IrError> {
        Ok(Self {
            epoch: super::super::next_epoch()?,
            keys: FxHashMap::default(),
        })
    }

    /// `problem` in the stable identities, with the stable identity of each of its nodes; `None`
    /// when `variable` gives a variable no identity or a node's operator belongs to its capture.
    /// The renumbered problem carries no atoms.
    #[allow(
        clippy::type_complexity,
        reason = "The renumbered problem and its image are one result."
    )]
    pub(crate) fn renumber(
        &mut self,
        problem: &BvProblem,
        variable: impl Fn(Declaration) -> Option<K>,
        control: &CheckControl,
    ) -> Result<Option<(BvProblem, FxHashMap<IrId, IrId>)>, StopReason> {
        let mut walk = Walk::new(control);
        let mut image = FxHashMap::default();
        let mut nodes = Vec::with_capacity(problem.nodes.len());
        for node in problem.nodes() {
            walk.visit()?;
            let head = match node.kind {
                IrKind::Ground(Operator::Apply(declaration)) => match variable(declaration) {
                    Some(identity) => StableHead::Variable(identity),
                    None => return Ok(None),
                },
                IrKind::BitVector(BvKind::Constant(_)) => match &node.constant {
                    Some(bits) => StableHead::Constant(bits.clone()),
                    None => return Ok(None),
                },
                IrKind::BitVector(_)
                | IrKind::Ground(
                    Operator::BoolConst(_)
                    | Operator::Equal
                    | Operator::Distinct
                    | Operator::Not
                    | Operator::And
                    | Operator::Or
                    | Operator::Implies
                    | Operator::Xor
                    | Operator::Ite,
                ) => StableHead::Operator(node.kind),
                // A bit-vector operation handle names its capture's context.
                _ => return Ok(None),
            };
            let mut arguments = Vec::with_capacity(node.arguments.len());
            for argument in node.arguments.iter() {
                walk.visit()?;
                let Some(&stable) = image.get(argument) else {
                    return Ok(None);
                };
                arguments.push(stable);
            }
            let arguments: Box<[IrId]> = arguments.into();
            let next = self.keys.len();
            let id = match self.keys.entry(StableKey {
                head,
                width: node.width,
                arguments: arguments.clone(),
            }) {
                Entry::Occupied(entry) => *entry.get(),
                Entry::Vacant(entry) => {
                    let Ok(index) = u32::try_from(next) else {
                        return Ok(None);
                    };
                    *entry.insert(IrId {
                        epoch: self.epoch,
                        index,
                    })
                }
            };
            image.insert(node.id, id);
            nodes.push(BvSourceNode {
                id,
                kind: node.kind,
                sort: node.sort,
                width: node.width,
                arguments,
                constant: node.constant.clone(),
            });
        }
        let mut roots = Vec::with_capacity(problem.roots.len());
        for root in problem.roots() {
            walk.visit()?;
            let Some(&node) = image.get(&root.node) else {
                return Ok(None);
            };
            roots.push(BvRootOccurrence {
                ordinal: root.ordinal,
                node,
            });
        }
        let renumbered = BvProblem {
            epoch: self.epoch,
            boolean: problem.boolean,
            nodes: nodes.into(),
            widths: walk.copy(&problem.widths)?.into(),
            roots: roots.into(),
            atoms: Box::new([]),
        };
        Ok(Some((renumbered, image)))
    }
}

#[cfg(test)]
#[path = "stable_tests.rs"]
mod tests;
