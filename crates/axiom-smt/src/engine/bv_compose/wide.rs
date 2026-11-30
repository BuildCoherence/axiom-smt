use std::time::Instant;

use rug::Integer;

use super::*;
use crate::certify::bv_eval as independent;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ComposeLimits {
    pub(crate) max_nodes: usize,
    pub(crate) max_gates: usize,
    pub(crate) compare_work: usize,
    pub(crate) model_nodes: usize,
    pub(crate) elimination: Elimination,
    pub(crate) circuit_style: CircuitStyle,
    /// Whether elimination may take manifest node edges as pivots. Only a check whose model is
    /// read once sets it: a caller that refines over the model keeps edges frozen, because a
    /// reconstructed edge takes a default value that steers its next round (an Alive2 QF_AUFBV
    /// query: 19 s with edges frozen, over 400 s with them eliminated).
    pub(crate) edge_pivots: bool,
}

impl ComposeLimits {
    pub(crate) fn for_budget(budget: &AigBudget) -> Self {
        Self {
            max_nodes: usize::MAX,
            max_gates: budget.max_vars,
            compare_work: usize::MAX,
            model_nodes: budget.max_work.saturating_mul(3),
            elimination: Elimination::Run,
            circuit_style: CircuitStyle::Compact,
            edge_pivots: false,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Metrics {
    pub(crate) compile_ns: u128,
    pub(crate) root_check_ns: u128,
    pub(crate) gate_check_ns: u128,
    pub(crate) compare_ns: u128,
    pub(crate) search_ns: u128,
    pub(crate) certificate_ns: u128,
    #[cfg(feature = "certify")]
    pub(crate) preprocess_check_ns: u128,
    #[cfg(feature = "certify")]
    pub(crate) decision_ns: u128,
    pub(crate) model_ns: u128,
    pub(crate) operations_above_four: usize,
    pub(crate) compare_accepted: usize,
    pub(crate) gates: usize,
}

impl Metrics {
    pub(crate) fn json(self) -> String {
        #[cfg(feature = "certify")]
        {
            format!(
            "{{\"compile_ns\":{},\"compare_ns\":{},\"search_ns\":{},\"model_ns\":{},\"operations_above_four\":{},\"compare_accepted\":{},\"gates\":{},\"certificate_ns\":{},\"preprocess_check_ns\":{},\"decision_ns\":{}}}",
            self.compile_ns, self.compare_ns, self.search_ns, self.model_ns,
            self.operations_above_four, self.compare_accepted, self.gates, self.certificate_ns, self.preprocess_check_ns, self.decision_ns,
        )
        }
        #[cfg(not(feature = "certify"))]
        {
            format!(
            "{{\"compile_ns\":{},\"compare_ns\":{},\"search_ns\":{},\"model_ns\":{},\"operations_above_four\":{},\"compare_accepted\":{},\"gates\":{}}}",
            self.compile_ns, self.compare_ns, self.search_ns, self.model_ns,
            self.operations_above_four, self.compare_accepted, self.gates,
        )
        }
    }
}

#[cfg(test)]
pub(super) fn construction_work(
    kind: IrKind,
    operand_widths: &[usize],
    result_width: usize,
) -> usize {
    let width = operand_widths
        .iter()
        .copied()
        .chain([result_width])
        .max()
        .unwrap_or(1);
    let sum = operand_widths
        .iter()
        .copied()
        .fold(0usize, usize::saturating_add);
    construction_work_for_shape(kind, width, operand_widths.len(), sum, result_width)
}

#[cfg(test)]
pub(super) fn construction_work_for_shape(
    kind: IrKind,
    w: usize,
    k: usize,
    operand_width_sum: usize,
    result_width: usize,
) -> usize {
    let gates = construction_gates_for_shape(kind, w, k);
    let slots = operand_width_sum
        .saturating_mul(2)
        .saturating_add(result_width.saturating_mul(6));
    gates.saturating_add(slots)
}

pub(super) fn construction_gates_for_shape(kind: IrKind, w: usize, k: usize) -> usize {
    match kind {
        IrKind::Ground(Operator::Distinct) => {
            let pairs = (k / 2)
                .saturating_mul(k.saturating_sub(1))
                .saturating_add(if k % 2 == 1 { (k - 1) / 2 } else { 0 });
            pairs
                .saturating_mul(w.saturating_mul(4).saturating_add(1))
                .max(w.saturating_mul(k.max(1)).saturating_mul(16))
        }
        IrKind::BitVector(BvKind::Overflow(BvOverflow::Smulo)) => {
            w.saturating_mul(w).saturating_mul(96)
        }
        IrKind::BitVector(
            BvKind::Multiply
            | BvKind::Udiv
            | BvKind::Urem
            | BvKind::Sdiv
            | BvKind::Srem
            | BvKind::Smod
            | BvKind::Overflow(BvOverflow::Umulo),
        ) => w
            .saturating_mul(w)
            .saturating_mul(64)
            .max(w.saturating_mul(80)),
        IrKind::BitVector(BvKind::Shl | BvKind::LShr | BvKind::AShr) => {
            let stages = usize::BITS - w.leading_zeros();
            w.saturating_mul(
                usize::try_from(stages)
                    .unwrap()
                    .saturating_mul(4)
                    .saturating_add(4),
            )
        }
        IrKind::BitVector(BvKind::Constant(_)) | IrKind::Ground(Operator::Apply(_)) => w,
        _ => w.saturating_mul(k.max(1)).saturating_mul(16),
    }
}

fn count(value: usize) -> Result<u32, ComposeError> {
    u32::try_from(value).map_err(|_| ComposeError::NodeBudget { limit: value })
}

fn exact_word(width: u32, bits: &[bool]) -> independent::Word {
    let mut value = Integer::new();
    for (index, &bit) in bits.iter().enumerate() {
        value.set_bit(u32::try_from(index).unwrap(), bit);
    }
    independent::Word::from_int(width, value)
}

fn value(node: &DecodedNode) -> Result<independent::Value, ComposeError> {
    if node.bits.len() != usize::try_from(node.width.unwrap_or(1)).unwrap() {
        return Err(ComposeError::MissingBit(node.source));
    }
    Ok(match node.width {
        Some(width) => independent::Value::Word(exact_word(width, &node.bits)),
        None => independent::Value::Bool(node.bits[0]),
    })
}

pub(crate) fn kind(
    source_kind: IrKind,
    source_id: IrId,
) -> Result<(independent::BvKind, independent::BvPayload), ComposeError> {
    use independent::{BvKind as K, BvPayload as P};
    let payload = match source_kind {
        IrKind::BitVector(BvKind::BitSelect(index)) => P::SelectIndex(index),
        IrKind::BitVector(BvKind::Extract(high, low)) => P::Extract { high, low },
        IrKind::BitVector(BvKind::Repeat(count)) => P::RepeatCount(count),
        IrKind::BitVector(BvKind::ZeroExtend(count) | BvKind::SignExtend(count)) => {
            P::ExtendAmount(count)
        }
        IrKind::BitVector(BvKind::RotateLeft(count) | BvKind::RotateRight(count)) => {
            P::RotateAmount(count)
        }
        _ => P::None,
    };
    let kind = match source_kind {
        IrKind::BitVector(BvKind::Negate) => K::BvNeg,
        IrKind::BitVector(BvKind::Shl) => K::BvShl,
        IrKind::BitVector(BvKind::LShr) => K::Bvlshr,
        IrKind::BitVector(BvKind::AShr) => K::BvAshr,
        IrKind::BitVector(BvKind::Udiv) => K::BvUdiv,
        IrKind::BitVector(BvKind::Urem) => K::BvUrem,
        IrKind::BitVector(BvKind::Sdiv) => K::BvSdiv,
        IrKind::BitVector(BvKind::Srem) => K::BvSrem,
        IrKind::BitVector(BvKind::Smod) => K::BvSmod,
        IrKind::BitVector(BvKind::Not) => K::BvNot,
        IrKind::BitVector(BvKind::And) => K::BvAnd,
        IrKind::BitVector(BvKind::Or) => K::BvOr,
        IrKind::BitVector(BvKind::Xor) => K::BvXor,
        IrKind::BitVector(BvKind::Nand) => K::BvNand,
        IrKind::BitVector(BvKind::Nor) => K::BvNor,
        IrKind::BitVector(BvKind::Xnor) => K::BvXnor,
        IrKind::BitVector(BvKind::Comp) => K::BvComp,
        IrKind::BitVector(BvKind::Concat) => K::Concat,
        IrKind::BitVector(BvKind::Extract(..)) => K::Extract,
        IrKind::BitVector(BvKind::Repeat(..)) => K::Repeat,
        IrKind::BitVector(BvKind::ZeroExtend(..)) => K::ZeroExtend,
        IrKind::BitVector(BvKind::SignExtend(..)) => K::SignExtend,
        IrKind::BitVector(BvKind::RotateLeft(..)) => K::RotateLeft,
        IrKind::BitVector(BvKind::RotateRight(..)) => K::RotateRight,
        IrKind::BitVector(BvKind::Add) => K::BvAdd,
        IrKind::BitVector(BvKind::Subtract) => K::BvSub,
        IrKind::BitVector(BvKind::Multiply) => K::BvMul,
        IrKind::BitVector(BvKind::BitSelect(_)) => K::BvSelect,
        IrKind::BitVector(BvKind::Compare(comparison)) => match comparison {
            BvComparison::Ult => K::BvUlt,
            BvComparison::Ule => K::BvUle,
            BvComparison::Ugt => K::BvUgt,
            BvComparison::Uge => K::BvUge,
            BvComparison::Slt => K::BvSlt,
            BvComparison::Sle => K::BvSle,
            BvComparison::Sgt => K::BvSgt,
            BvComparison::Sge => K::BvSge,
        },
        IrKind::BitVector(BvKind::Overflow(overflow)) => match overflow {
            BvOverflow::Nego => K::BvNegO,
            BvOverflow::Uaddo => K::BvUAddO,
            BvOverflow::Saddo => K::BvSAddO,
            BvOverflow::Usubo => K::BvUSubO,
            BvOverflow::Ssubo => K::BvSSubO,
            BvOverflow::Umulo => K::BvUMulO,
            BvOverflow::Smulo => K::BvSMulO,
            BvOverflow::Sdivo => K::BvSDivO,
        },
        IrKind::Ground(operator) => match operator {
            Operator::Not => K::Not,
            Operator::And => K::And,
            Operator::Or => K::Or,
            Operator::Xor => K::Xor,
            Operator::Implies => K::Implies,
            Operator::Equal => K::Equal,
            Operator::Distinct => K::Distinct,
            Operator::Ite => K::Ite,
            _ => return Err(ComposeError::EvaluatorUnsupported(source_id, source_kind)),
        },
        _ => return Err(ComposeError::EvaluatorUnsupported(source_id, source_kind)),
    };
    Ok((kind, payload))
}

pub(super) fn validate_candidate_controlled(
    problem: &BvProblem,
    candidate: &Candidate,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(), ComposeError> {
    control.poll().map_err(ComposeError::Stopped)?;
    if candidate.nodes.len() != problem.nodes().len() {
        return Err(ComposeError::ManifestChanged);
    }
    let needed = problem.nodes().len().saturating_mul(3);
    if needed > node_budget {
        return Err(ComposeError::ModelNodeBudget { limit: node_budget });
    }
    let decoded_by_id: FxHashMap<_, _> = candidate
        .nodes
        .iter()
        .map(|node| (node.source, node))
        .collect();
    let mut indices = FxHashMap::default();
    let mut nodes = Vec::new();
    let mut values = Vec::new();
    for source in problem.nodes() {
        control.poll().map_err(ComposeError::Stopped)?;
        let decoded = decoded_by_id
            .get(&source.id)
            .ok_or(ComposeError::MissingNode(source.id))?;
        if decoded.width != source.width.map(|width| width.get()) {
            return Err(ComposeError::WidthMismatch(source.id));
        }
        let result_sort = match decoded.width {
            Some(width) => independent::BvSort::BitVec { width },
            None => independent::BvSort::Boolean,
        };
        let (node, input) = match source.kind {
            IrKind::Ground(Operator::Apply(_)) => (
                independent::BvNode::variable(result_sort),
                Some(value(decoded)?),
            ),
            IrKind::Ground(Operator::BoolConst(boolean)) => (
                independent::BvNode::variable(result_sort),
                Some(independent::Value::Bool(boolean)),
            ),
            IrKind::BitVector(BvKind::Constant(_)) => {
                let bits = source
                    .constant
                    .as_deref()
                    .ok_or(ComposeError::MissingBit(source.id))?;
                (
                    independent::BvNode::constant(
                        source.width.unwrap().get(),
                        &exact_word(source.width.unwrap().get(), bits),
                    ),
                    None,
                )
            }
            IrKind::BitVector(BvKind::BitSelect(index)) => {
                let operand = *indices
                    .get(&source.arguments[0])
                    .ok_or(ComposeError::MissingNode(source.arguments[0]))?;
                let selected = count(nodes.len())?;
                nodes.push(independent::BvNode::op(
                    independent::BvKind::BvSelect,
                    independent::BvSort::BitVec { width: 1 },
                    &[operand],
                    independent::BvPayload::SelectIndex(index),
                ));
                values.push(None);
                let one = count(nodes.len())?;
                nodes.push(independent::BvNode::constant(1, &exact_word(1, &[true])));
                values.push(None);
                (
                    independent::BvNode::op(
                        independent::BvKind::Equal,
                        independent::BvSort::Boolean,
                        &[selected, one],
                        independent::BvPayload::None,
                    ),
                    None,
                )
            }
            IrKind::Ground(Operator::Distinct)
                if decoded_by_id[&source.arguments[0]].width.is_none() =>
            {
                let zero = count(nodes.len())?;
                nodes.push(independent::BvNode::constant(1, &exact_word(1, &[false])));
                values.push(None);
                let one = count(nodes.len())?;
                nodes.push(independent::BvNode::constant(1, &exact_word(1, &[true])));
                values.push(None);
                let mut arguments = Vec::new();
                for argument in &source.arguments {
                    arguments.push(count(nodes.len())?);
                    nodes.push(independent::BvNode::op(
                        independent::BvKind::Ite,
                        independent::BvSort::BitVec { width: 1 },
                        &[indices[argument], one, zero],
                        independent::BvPayload::None,
                    ));
                    values.push(None);
                }
                (
                    independent::BvNode::op(
                        independent::BvKind::Distinct,
                        independent::BvSort::Boolean,
                        &arguments,
                        independent::BvPayload::None,
                    ),
                    None,
                )
            }
            IrKind::Ground(Operator::Implies) if source.arguments.len() > 2 => {
                let mut arguments = source
                    .arguments
                    .iter()
                    .map(|id| {
                        indices
                            .get(id)
                            .copied()
                            .ok_or(ComposeError::MissingNode(*id))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let mut last = arguments.pop().unwrap();
                while arguments.len() > 1 {
                    let next = count(nodes.len())?;
                    nodes.push(independent::BvNode::op(
                        independent::BvKind::Implies,
                        independent::BvSort::Boolean,
                        &[arguments.pop().unwrap(), last],
                        independent::BvPayload::None,
                    ));
                    values.push(None);
                    last = next;
                }
                (
                    independent::BvNode::op(
                        independent::BvKind::Implies,
                        independent::BvSort::Boolean,
                        &[arguments[0], last],
                        independent::BvPayload::None,
                    ),
                    None,
                )
            }
            _ => {
                let (kind, payload) = kind(source.kind, source.id)?;
                let arguments = source
                    .arguments
                    .iter()
                    .map(|id| {
                        indices
                            .get(id)
                            .copied()
                            .ok_or(ComposeError::MissingNode(*id))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                (
                    independent::BvNode::op(kind, result_sort, &arguments, payload),
                    None,
                )
            }
        };
        indices.insert(source.id, count(nodes.len())?);
        nodes.push(node);
        values.push(input);
    }
    let mut assertions = problem
        .roots()
        .iter()
        .map(|root| {
            Ok(independent::BvRoot::new(
                *indices
                    .get(&root.node)
                    .ok_or(ComposeError::MissingNode(root.node))?,
                root.ordinal,
            ))
        })
        .collect::<Result<Vec<_>, ComposeError>>()?;
    for (position, source) in problem.nodes().iter().enumerate() {
        control.poll().map_err(ComposeError::Stopped)?;
        let decoded = decoded_by_id[&source.id];
        let expected = count(nodes.len())?;
        match value(decoded)? {
            independent::Value::Word(word) => {
                nodes.push(independent::BvNode::constant(decoded.width.unwrap(), &word));
                values.push(None);
            }
            boolean => {
                nodes.push(independent::BvNode::variable(independent::BvSort::Boolean));
                values.push(Some(boolean));
            }
        }
        let equality = count(nodes.len())?;
        nodes.push(independent::BvNode::op(
            independent::BvKind::Equal,
            independent::BvSort::Boolean,
            &[indices[&source.id], expected],
            independent::BvPayload::None,
        ));
        values.push(None);
        assertions.push(independent::BvRoot::new(
            equality,
            count(problem.roots().len().saturating_add(position))?,
        ));
    }
    let table = independent::BvProblem::new(nodes, values, assertions, Vec::new());
    match independent::evaluate(&table, control, node_budget) {
        independent::BvEvalResult::Satisfied => Ok(()),
        independent::BvEvalResult::Stopped(reason) => Err(ComposeError::Stopped(reason)),
        independent::BvEvalResult::Artifact { node, reason } => {
            Err(ComposeError::EvaluatorArtifact { node, reason })
        }
        independent::BvEvalResult::Incomplete { node, reason } => {
            Err(ComposeError::ModelIncomplete { node, reason })
        }
        independent::BvEvalResult::False {
            occurrence: independent::BvOccurrence::Assertion(position),
        } => {
            let position = usize::try_from(position).unwrap();
            if position < problem.roots().len() {
                Err(ComposeError::RootFalse(problem.roots()[position].ordinal))
            } else {
                Err(ComposeError::ValueMismatch(
                    problem.nodes()[position - problem.roots().len()].id,
                ))
            }
        }
        independent::BvEvalResult::False {
            occurrence: independent::BvOccurrence::Assumption(position),
        } => Err(ComposeError::RootFalse(position)),
    }
}

#[allow(clippy::disallowed_methods, reason = "R B123")]
pub(super) fn timed_validate(
    compiled: &CompiledBv,
    candidate: &Candidate,
    control: &CheckControl,
) -> Result<(), ComposeError> {
    #[allow(clippy::disallowed_methods, reason = "R B122")]
    let started = Instant::now();
    let result = validate_candidate_controlled(
        &compiled.problem,
        candidate,
        control,
        compiled.limits.model_nodes,
    );
    compiled.metrics.borrow_mut().model_ns += started.elapsed().as_nanos();
    result
}
