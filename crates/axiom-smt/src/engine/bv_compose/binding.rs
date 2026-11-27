use crate::certify::bitblast::{BitBlast, BitRoot, BitWire, WireLit};
use crate::certify::bitblast_ops::BvParameter;
use crate::engine::aig::AigLit;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{AtomKind, BvComparison, BvKind, BvOverflow, BvProblem, IrId, IrKind};
use crate::term::Operator;

use super::{Manifest, OperationRecord};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BindingDefect {
    Epoch,
    TemplateVersion,
    Widths,
    DuplicateSource,
    DependencyOrder,
    MissingProjection,
    ExtraProjection,
    DuplicateProjection,
    ProjectionWidth,
    ProjectionLength,
    IdentityTable,
    MissingWire,
    Constant,
    VariableInput,
    SharedInput,
    InputIdentity,
    ExtraInput,
    UnsupportedKind,
    MissingOperation,
    ExtraOperation,
    DuplicateOperation,
    Operator,
    OperationWidth,
    Parameter,
    Operands,
    Result,
    RootCount,
    RootOccurrence,
    RootProjection,
    PayloadRoots,
    AtomCount,
    Atom,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BindingError {
    pub(super) source: Option<IrId>,
    pub(super) defect: BindingDefect,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct BindingCounts {
    pub(super) nodes: usize,
    pub(super) records: usize,
    pub(super) roots: usize,
}

#[derive(Clone, Copy)]
enum Rule {
    Constant,
    Variable,
    Operation(&'static str, Option<u32>),
}

fn rule(kind: IrKind) -> Option<Rule> {
    use BvComparison as C;
    use BvOverflow as O;
    let name = match kind {
        IrKind::Ground(Operator::BitVector(_)) => return None,
        IrKind::Ground(Operator::BoolConst(_)) | IrKind::BitVector(BvKind::Constant(_)) => {
            return Some(Rule::Constant);
        }
        IrKind::Ground(Operator::Apply(_)) => return Some(Rule::Variable),
        IrKind::BitVector(BvKind::Negate) => "bvneg",
        IrKind::BitVector(BvKind::Udiv) => "bvudiv",
        IrKind::BitVector(BvKind::Urem) => "bvurem",
        IrKind::BitVector(BvKind::Sdiv) => "bvsdiv",
        IrKind::BitVector(BvKind::Srem) => "bvsrem",
        IrKind::BitVector(BvKind::Smod) => "bvsmod",
        IrKind::BitVector(BvKind::Not) => "bvnot",
        IrKind::BitVector(BvKind::And) => "bvand",
        IrKind::BitVector(BvKind::Or) => "bvor",
        IrKind::BitVector(BvKind::Xor) => "bvxor",
        IrKind::BitVector(BvKind::Nand) => "bvnand",
        IrKind::BitVector(BvKind::Nor) => "bvnor",
        IrKind::BitVector(BvKind::Xnor) => "bvxnor",
        IrKind::BitVector(BvKind::Comp) => "bvcomp",
        IrKind::BitVector(BvKind::Concat) => "concat",
        IrKind::BitVector(BvKind::Extract(..)) => "extract",
        IrKind::BitVector(BvKind::Repeat(..)) => "repeat",
        IrKind::BitVector(BvKind::ZeroExtend(..)) => "zero_extend",
        IrKind::BitVector(BvKind::SignExtend(..)) => "sign_extend",
        IrKind::BitVector(BvKind::RotateLeft(..)) => "rotate_left",
        IrKind::BitVector(BvKind::RotateRight(..)) => "rotate_right",
        IrKind::BitVector(BvKind::Add) => "bvadd",
        IrKind::BitVector(BvKind::Subtract) => "bvsub",
        IrKind::BitVector(BvKind::Multiply) => "bvmul",
        IrKind::BitVector(BvKind::Shl) => "bvshl",
        IrKind::BitVector(BvKind::LShr) => "bvlshr",
        IrKind::BitVector(BvKind::AShr) => "bvashr",
        IrKind::BitVector(BvKind::Compare(comparison)) => match comparison {
            C::Ult => "bvult",
            C::Ule => "bvule",
            C::Ugt => "bvugt",
            C::Uge => "bvuge",
            C::Slt => "bvslt",
            C::Sle => "bvsle",
            C::Sgt => "bvsgt",
            C::Sge => "bvsge",
        },
        IrKind::BitVector(BvKind::Overflow(overflow)) => match overflow {
            O::Nego => "bvnego",
            O::Uaddo => "bvuaddo",
            O::Saddo => "bvsaddo",
            O::Usubo => "bvusubo",
            O::Ssubo => "bvssubo",
            O::Umulo => "bvumulo",
            O::Smulo => "bvsmulo",
            O::Sdivo => "bvsdivo",
        },
        IrKind::BitVector(BvKind::BitSelect(index)) => {
            return Some(Rule::Operation("bit", Some(index)));
        }
        IrKind::Ground(Operator::Equal) => "equal",
        IrKind::Ground(Operator::Distinct) => "distinct",
        IrKind::Ground(Operator::Not) => "not",
        IrKind::Ground(Operator::And) => "and",
        IrKind::Ground(Operator::Or) => "or",
        IrKind::Ground(Operator::Xor) => "xor",
        IrKind::Ground(Operator::Implies) => "implies",
        IrKind::Ground(Operator::Ite) => "ite",
        IrKind::Real(_) => return None,
        IrKind::StringRegLan(_) | IrKind::Bound(_) | IrKind::Forall | IrKind::Exists => {
            return None
        }
    };
    Some(Rule::Operation(name, None))
}

fn refusal(source: Option<IrId>, defect: BindingDefect) -> BindingError {
    BindingError { source, defect }
}

fn edge_value(
    source: IrId,
    edge: AigLit,
    identities: &FxHashMap<u32, u32>,
) -> Result<BitRoot, BindingError> {
    if edge.node() == 0 {
        return Ok(if edge.negated() {
            BitRoot::True
        } else {
            BitRoot::False
        });
    }
    let wire = *identities
        .get(&edge.node())
        .ok_or_else(|| refusal(Some(source), BindingDefect::MissingWire))?;
    Ok(BitRoot::Wire(WireLit {
        wire,
        negated: edge.negated(),
    }))
}

fn source_order<'a>(
    nodes: impl IntoIterator<Item = (IrId, &'a [IrId])>,
) -> Result<FxHashMap<IrId, usize>, BindingError> {
    let mut sources = FxHashMap::default();
    for (index, (source, arguments)) in nodes.into_iter().enumerate() {
        if arguments.iter().any(|id| !sources.contains_key(id)) {
            return Err(refusal(Some(source), BindingDefect::DependencyOrder));
        }
        if sources.insert(source, index).is_some() {
            return Err(refusal(Some(source), BindingDefect::DuplicateSource));
        }
    }
    Ok(sources)
}

fn node_rule(source: IrId, kind: IrKind) -> Result<Rule, BindingError> {
    rule(kind).ok_or_else(|| refusal(Some(source), BindingDefect::UnsupportedKind))
}

fn constant_values(
    source: IrId,
    kind: IrKind,
    constant: Option<&[bool]>,
) -> Result<Vec<BitRoot>, BindingError> {
    let values = match kind {
        IrKind::Ground(Operator::BoolConst(value)) => vec![value],
        IrKind::BitVector(BvKind::Constant(_)) => constant
            .ok_or_else(|| refusal(Some(source), BindingDefect::Constant))?
            .to_vec(),
        _ => return Err(refusal(Some(source), BindingDefect::UnsupportedKind)),
    };
    Ok(values
        .iter()
        .map(|&bit| if bit { BitRoot::True } else { BitRoot::False })
        .collect())
}

/// The manifest, records, atoms, and asserted roots match the frozen problem,
/// given its wires. Together with operation checking, each word carries its
/// source term's value. This does not check operation computation, graph-to-clause
/// lowering, or preprocessing before the frozen problem.
pub(super) fn check_binding(
    problem: &BvProblem,
    manifest: &Manifest,
    operations: &[OperationRecord],
    payload: &BitBlast<u32>,
) -> Result<BindingCounts, BindingError> {
    let first = problem.nodes().first().map(|node| node.id);
    if manifest.epoch != problem.epoch() {
        return Err(refusal(first, BindingDefect::Epoch));
    }
    if manifest.template_version != 1 {
        return Err(refusal(first, BindingDefect::TemplateVersion));
    }
    let widths: Vec<_> = problem
        .widths()
        .iter()
        .map(|&(sort, width)| (sort, width.get()))
        .collect();
    if manifest.widths != widths {
        return Err(refusal(first, BindingDefect::Widths));
    }
    let sources = source_order(
        problem
            .nodes()
            .iter()
            .map(|node| (node.id, node.arguments.as_ref())),
    )?;
    let mut projections = FxHashMap::default();
    for projection in &manifest.nodes {
        let source = Some(projection.source);
        let index = *sources
            .get(&projection.source)
            .ok_or_else(|| refusal(source, BindingDefect::ExtraProjection))?;
        let node = &problem.nodes()[index];
        if projections.insert(projection.source, projection).is_some() {
            return Err(refusal(source, BindingDefect::DuplicateProjection));
        }
        if projection.width != node.width.map(|width| width.get()) {
            return Err(refusal(source, BindingDefect::ProjectionWidth));
        }
        if projection.edges.len() != node.width.map_or(1, |width| width.get()) as usize {
            return Err(refusal(source, BindingDefect::ProjectionLength));
        }
    }
    let mut records = FxHashMap::default();
    for record in operations {
        let source = Some(record.source);
        if !sources.contains_key(&record.source) {
            return Err(refusal(source, BindingDefect::ExtraOperation));
        }
        if records.insert(record.source, record).is_some() {
            return Err(refusal(source, BindingDefect::DuplicateOperation));
        }
    }
    if payload.identities.len() != payload.wires.len() {
        return Err(refusal(first, BindingDefect::IdentityTable));
    }
    let mut identities = FxHashMap::default();
    for (wire, &identity) in payload.identities.iter().enumerate() {
        if identity == 0 || identities.insert(identity, wire as u32).is_some() {
            return Err(refusal(first, BindingDefect::IdentityTable));
        }
    }
    // Identities name AIG nodes. Input order binds source variables and their
    // least-significant-first bits independently of the producer's projections.
    let inputs: Vec<_> = payload
        .wires
        .iter()
        .enumerate()
        .filter_map(|(wire, kind)| (*kind == BitWire::Input).then_some(wire as u32))
        .collect();
    let mut next_input = 0;
    let mut owners = FxHashMap::default();
    let mut counts = BindingCounts::default();
    for node in problem.nodes() {
        let source = Some(node.id);
        let fail = |defect| refusal(source, defect);
        let projection = projections
            .get(&node.id)
            .ok_or_else(|| fail(BindingDefect::MissingProjection))?;
        let bits = projection
            .edges
            .iter()
            .map(|&edge| edge_value(node.id, edge, &identities))
            .collect::<Result<Vec<_>, _>>()?;
        let rule = node_rule(node.id, node.kind)?;
        match rule {
            Rule::Constant => {
                let expected = constant_values(node.id, node.kind, node.constant.as_deref())?;
                if bits != expected {
                    return Err(fail(BindingDefect::Constant));
                }
            }
            Rule::Variable => {
                for bit in &bits {
                    let BitRoot::Wire(lit) = bit else {
                        return Err(fail(BindingDefect::VariableInput));
                    };
                    if lit.negated || payload.wires[lit.wire as usize] != BitWire::Input {
                        return Err(fail(BindingDefect::VariableInput));
                    }
                    if owners.insert(lit.wire, node.id).is_some() {
                        return Err(fail(BindingDefect::SharedInput));
                    }
                    if inputs.get(next_input) != Some(&lit.wire) {
                        return Err(fail(BindingDefect::InputIdentity));
                    }
                    next_input += 1;
                }
            }
            Rule::Operation(operator, parameter) => {
                let record = records
                    .get(&node.id)
                    .ok_or_else(|| fail(BindingDefect::MissingOperation))?;
                if record.operator != operator {
                    return Err(fail(BindingDefect::Operator));
                }
                let width_operand = if node.kind == IrKind::Ground(Operator::Ite) {
                    1
                } else {
                    0
                };
                let width = node.arguments.get(width_operand).map_or(1, |id| {
                    problem.nodes()[sources[id]]
                        .width
                        .map_or(1, |width| width.get())
                });
                if record.width != width {
                    return Err(fail(BindingDefect::OperationWidth));
                }
                let shape_parameter = match node.kind {
                    IrKind::BitVector(BvKind::Extract(high, low)) => {
                        BvParameter::Extract { high, low }
                    }
                    IrKind::BitVector(
                        BvKind::Repeat(count)
                        | BvKind::ZeroExtend(count)
                        | BvKind::SignExtend(count)
                        | BvKind::RotateLeft(count)
                        | BvKind::RotateRight(count),
                    ) => BvParameter::Count(count),
                    _ => BvParameter::None,
                };
                if record.parameter != shape_parameter {
                    return Err(fail(BindingDefect::Parameter));
                }
                if record.bit_index != parameter {
                    return Err(fail(BindingDefect::Parameter));
                }
                let operands = node
                    .arguments
                    .iter()
                    .map(|id| {
                        let projection = projections
                            .get(id)
                            .ok_or_else(|| refusal(Some(*id), BindingDefect::MissingProjection))?;
                        projection
                            .edges
                            .iter()
                            .map(|&edge| edge_value(*id, edge, &identities))
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if record.operands != operands {
                    return Err(fail(BindingDefect::Operands));
                }
                if record.result != bits {
                    return Err(fail(BindingDefect::Result));
                }
                counts.records += 1;
            }
        }
        if !matches!(rule, Rule::Operation(_, _)) && records.contains_key(&node.id) {
            return Err(fail(BindingDefect::ExtraOperation));
        }
        counts.nodes += 1;
    }
    if next_input != inputs.len() {
        return Err(refusal(first, BindingDefect::ExtraInput));
    }
    if manifest.roots.len() != problem.roots().len() {
        let source = problem
            .roots()
            .get(manifest.roots.len())
            .map(|root| root.node)
            .or_else(|| manifest.roots.get(problem.roots().len()).map(|root| root.1));
        return Err(refusal(source, BindingDefect::RootCount));
    }
    let mut roots = Vec::new();
    for (root, &(ordinal, id, edge)) in problem.roots().iter().zip(&manifest.roots) {
        let source = Some(root.node);
        if (ordinal, id) != (root.ordinal, root.node) {
            return Err(refusal(source, BindingDefect::RootOccurrence));
        }
        let projection = projections[&root.node];
        if projection.width.is_some() || projection.edges.as_slice() != [edge] {
            return Err(refusal(source, BindingDefect::RootProjection));
        }
        roots.push(edge_value(root.node, edge, &identities)?);
        counts.roots += 1;
    }
    if payload.roots != roots {
        let source = problem
            .roots()
            .iter()
            .zip(&roots)
            .enumerate()
            .find(|(index, (_, expected))| payload.roots.get(*index) != Some(expected))
            .map(|(_, (root, _))| root.node)
            .or(first);
        return Err(refusal(source, BindingDefect::PayloadRoots));
    }
    if manifest.atoms.len() != problem.atoms().len() {
        return Err(refusal(first, BindingDefect::AtomCount));
    }
    let mut equality_index = FxHashMap::default();
    for node in problem.nodes() {
        if node.kind == IrKind::Ground(Operator::Equal) && node.arguments.len() == 2 {
            let left = node.arguments[0];
            let right = node.arguments[1];
            equality_index.entry((left, right)).or_insert(node.id);
            equality_index.entry((right, left)).or_insert(node.id);
        }
    }
    for (&(atom, kind), &(id, edge)) in problem.atoms().iter().zip(&manifest.atoms) {
        let source = match kind {
            AtomKind::Boolean(id) => id,
            AtomKind::Equality(left, right) => *equality_index
                .get(&(left, right))
                .ok_or_else(|| refusal(Some(left), BindingDefect::Atom))?,
        };
        let projection = projections[&source];
        if id != atom || projection.width.is_some() || projection.edges.as_slice() != [edge] {
            return Err(refusal(Some(source), BindingDefect::Atom));
        }
    }
    Ok(counts)
}

#[cfg(test)]
impl super::CompiledBv {
    /// Seals the operation records as they stand, as compiling does, so a test can plant a
    /// record fault that the binding check meets as compiled output rather than as a later change.
    pub(crate) fn seal_operations_for_test(&mut self) {
        self.sealed_operations = self.operations.clone();
    }
}

#[cfg(test)]
#[path = "binding_tests.rs"]
mod tests;
