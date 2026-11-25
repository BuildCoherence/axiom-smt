use super::*;
use crate::certify::bv_eval as eval;
use crate::engine::bv_compose::DecodedNode;
use crate::engine::ir::{BvComparison, BvKind, BvOverflow, IrKind};
use crate::term::Operator;
use rug::Integer;

pub(super) enum GuardOutcome {
    Accepted,
    Rejected,
    Stopped(StopReason),
}

pub(super) fn reconstruct(
    original: &BvProblem,
    transformed: &BvProblem,
    candidate: &Candidate,
    record: &SubstitutionRecord,
    control: &CheckControl,
) -> Result<Candidate, StopReason> {
    control.poll()?;
    let mut walk = Walk::new(control);
    let mut by_source = FxHashMap::default();
    for (index, node) in candidate.nodes.iter().enumerate() {
        walk.visit()?;
        by_source.insert(node.source, index);
    }
    let mut decoded = Vec::with_capacity(original.nodes().len());
    for (index, node) in original.nodes().iter().enumerate() {
        walk.visit()?;
        let transformed_position = record.value_source[index];
        let transformed_id = transformed.nodes()[transformed_position].id;
        let bits = walk.copy(&candidate.nodes[by_source[&transformed_id]].bits)?;
        decoded.push(DecodedNode {
            source: node.id,
            width: node.width.map(|width| width.get()),
            bits,
        });
    }
    control.poll()?;
    Ok(Candidate { nodes: decoded })
}

pub(super) fn guard(
    original: &BvProblem,
    reconstructed: &Candidate,
    control: &CheckControl,
) -> GuardOutcome {
    let problem = match build_eval_problem(original, reconstructed, control) {
        Ok(problem) => problem,
        Err(reason) => return GuardOutcome::Stopped(reason),
    };
    match eval::evaluate(&problem, control, usize::MAX) {
        eval::BvEvalResult::Satisfied => GuardOutcome::Accepted,
        eval::BvEvalResult::False { .. } | eval::BvEvalResult::Artifact { .. } => {
            GuardOutcome::Rejected
        }
        eval::BvEvalResult::Stopped(reason) => GuardOutcome::Stopped(reason),
        eval::BvEvalResult::Incomplete { .. } => unreachable!("unbounded guard node budget"),
    }
}

pub(super) fn build_eval_problem(
    original: &BvProblem,
    candidate: &Candidate,
    control: &CheckControl,
) -> Result<eval::BvProblem, StopReason> {
    control.poll()?;
    let mut walk = Walk::new(control);
    let nodes = original.nodes();
    let pos = positions(nodes, &mut walk)?;
    let mut eval_nodes = Vec::with_capacity(nodes.len());
    let mut values = Vec::with_capacity(nodes.len());
    for (index, node) in nodes.iter().enumerate() {
        walk.visit()?;
        let sort = match node.width {
            Some(width) => eval::BvSort::BitVec { width: width.get() },
            None => eval::BvSort::Boolean,
        };
        let (eval_node, value) = match &node.kind {
            IrKind::Ground(Operator::Apply(_)) => {
                let bits = &candidate.nodes[index].bits;
                let value = match node.width {
                    Some(width) => eval::Value::Word(bits_to_word(width.get(), bits, &mut walk)?),
                    None => eval::Value::Bool(bits[0]),
                };
                (eval::BvNode::variable(sort), Some(value))
            }
            IrKind::Ground(Operator::BoolConst(value)) => (
                eval::BvNode::variable(sort),
                Some(eval::Value::Bool(*value)),
            ),
            IrKind::BitVector(BvKind::Constant(_)) => {
                let width = node.width.map_or(1, |width| width.get());
                let word = bits_to_word(width, node.constant.as_ref().unwrap(), &mut walk)?;
                (eval::BvNode::constant(width, &word), None)
            }
            _ => {
                let (kind, payload) = map_kind(&node.kind);
                let mut args = Vec::with_capacity(node.arguments.len());
                for argument in &node.arguments {
                    walk.visit()?;
                    args.push(u32::try_from(pos[argument]).expect("node positions fit u32"));
                }
                (eval::BvNode::op(kind, sort, &args, payload), None)
            }
        };
        eval_nodes.push(eval_node);
        values.push(value);
    }
    let mut assertions = Vec::with_capacity(original.roots().len());
    for root in original.roots() {
        walk.visit()?;
        assertions.push(eval::BvRoot::new(
            u32::try_from(pos[&root.node]).expect("node positions fit u32"),
            root.ordinal,
        ));
    }
    control.poll()?;
    Ok(eval::BvProblem::new(
        eval_nodes,
        values,
        assertions,
        Vec::new(),
    ))
}

pub(super) fn bits_to_word(
    width: u32,
    bits: &[bool],
    walk: &mut Walk<'_>,
) -> Result<eval::Word, StopReason> {
    if width <= 63 {
        let mut value = 0u64;
        for (index, &bit) in bits
            .iter()
            .enumerate()
            .take(usize::try_from(width).unwrap())
        {
            walk.visit()?;
            if bit {
                value |= 1u64 << index;
            }
        }
        Ok(eval::Word::try_from_u64(width, value).expect("bits fit the width"))
    } else {
        let mut value = Integer::from(0i64);
        for &bit in bits.iter().rev() {
            walk.visit()?;
            value <<= 1;
            if bit {
                value += 1;
            }
        }
        Ok(eval::Word::try_from_int(width, value).expect("bits fit the width"))
    }
}

fn map_kind(kind: &IrKind) -> (eval::BvKind, eval::BvPayload) {
    match kind {
        IrKind::Ground(Operator::Equal) => (eval::BvKind::Equal, eval::BvPayload::None),
        IrKind::Ground(Operator::Distinct) => (eval::BvKind::Distinct, eval::BvPayload::None),
        IrKind::Ground(Operator::Not) => (eval::BvKind::Not, eval::BvPayload::None),
        IrKind::Ground(Operator::And) => (eval::BvKind::And, eval::BvPayload::None),
        IrKind::Ground(Operator::Or) => (eval::BvKind::Or, eval::BvPayload::None),
        IrKind::Ground(Operator::Xor) => (eval::BvKind::Xor, eval::BvPayload::None),
        IrKind::Ground(Operator::Implies) => (eval::BvKind::Implies, eval::BvPayload::None),
        IrKind::Ground(Operator::Ite) => (eval::BvKind::Ite, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Add) => (eval::BvKind::BvAdd, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Subtract) => (eval::BvKind::BvSub, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Multiply) => (eval::BvKind::BvMul, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Negate) => (eval::BvKind::BvNeg, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Not) => (eval::BvKind::BvNot, eval::BvPayload::None),
        IrKind::BitVector(BvKind::And) => (eval::BvKind::BvAnd, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Or) => (eval::BvKind::BvOr, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Xor) => (eval::BvKind::BvXor, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Nand) => (eval::BvKind::BvNand, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Nor) => (eval::BvKind::BvNor, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Xnor) => (eval::BvKind::BvXnor, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Comp) => (eval::BvKind::BvComp, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Concat) => (eval::BvKind::Concat, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Extract(high, low)) => (
            eval::BvKind::Extract,
            eval::BvPayload::Extract {
                high: *high,
                low: *low,
            },
        ),
        IrKind::BitVector(BvKind::Repeat(count)) => {
            (eval::BvKind::Repeat, eval::BvPayload::RepeatCount(*count))
        }
        IrKind::BitVector(BvKind::ZeroExtend(amount)) => (
            eval::BvKind::ZeroExtend,
            eval::BvPayload::ExtendAmount(*amount),
        ),
        IrKind::BitVector(BvKind::SignExtend(amount)) => (
            eval::BvKind::SignExtend,
            eval::BvPayload::ExtendAmount(*amount),
        ),
        IrKind::BitVector(BvKind::RotateLeft(amount)) => (
            eval::BvKind::RotateLeft,
            eval::BvPayload::RotateAmount(*amount),
        ),
        IrKind::BitVector(BvKind::RotateRight(amount)) => (
            eval::BvKind::RotateRight,
            eval::BvPayload::RotateAmount(*amount),
        ),
        IrKind::BitVector(BvKind::Shl) => (eval::BvKind::BvShl, eval::BvPayload::None),
        IrKind::BitVector(BvKind::LShr) => (eval::BvKind::Bvlshr, eval::BvPayload::None),
        IrKind::BitVector(BvKind::AShr) => (eval::BvKind::BvAshr, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Udiv) => (eval::BvKind::BvUdiv, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Urem) => (eval::BvKind::BvUrem, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Sdiv) => (eval::BvKind::BvSdiv, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Srem) => (eval::BvKind::BvSrem, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Smod) => (eval::BvKind::BvSmod, eval::BvPayload::None),
        IrKind::BitVector(BvKind::Compare(comparison)) => (
            match comparison {
                BvComparison::Ult => eval::BvKind::BvUlt,
                BvComparison::Ule => eval::BvKind::BvUle,
                BvComparison::Ugt => eval::BvKind::BvUgt,
                BvComparison::Uge => eval::BvKind::BvUge,
                BvComparison::Slt => eval::BvKind::BvSlt,
                BvComparison::Sle => eval::BvKind::BvSle,
                BvComparison::Sgt => eval::BvKind::BvSgt,
                BvComparison::Sge => eval::BvKind::BvSge,
            },
            eval::BvPayload::None,
        ),
        IrKind::BitVector(BvKind::Overflow(overflow)) => (
            match overflow {
                BvOverflow::Nego => eval::BvKind::BvNegO,
                BvOverflow::Uaddo => eval::BvKind::BvUAddO,
                BvOverflow::Saddo => eval::BvKind::BvSAddO,
                BvOverflow::Usubo => eval::BvKind::BvUSubO,
                BvOverflow::Ssubo => eval::BvKind::BvSSubO,
                BvOverflow::Umulo => eval::BvKind::BvUMulO,
                BvOverflow::Smulo => eval::BvKind::BvSMulO,
                BvOverflow::Sdivo => eval::BvKind::BvSDivO,
            },
            eval::BvPayload::None,
        ),
        IrKind::BitVector(BvKind::BitSelect(index)) => {
            (eval::BvKind::BvSelect, eval::BvPayload::SelectIndex(*index))
        }
        _ => unreachable!("an operator node carries a mapped kind"),
    }
}
