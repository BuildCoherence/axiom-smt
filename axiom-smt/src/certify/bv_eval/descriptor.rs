use super::{BvKind, BvNode, BvPayload, BvSort, Word};
use crate::term::{BitVectorDescriptor, BitVectorOperator};
use rug::Integer;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct DescriptorError;

pub(crate) fn descriptor_node(
    descriptor: &BitVectorDescriptor,
    sort: BvSort,
    arguments: &[u32],
) -> Result<BvNode, DescriptorError> {
    let invalid = || DescriptorError;
    if let Some(literal) = &descriptor.literal {
        let BvSort::BitVec { width } = sort else {
            return Err(invalid());
        };
        let integer = Integer::from_str_radix(literal, 10).map_err(|_| invalid())?;
        let word = Word::try_from_int(width, integer).map_err(|_| invalid())?;
        return Ok(BvNode::constant(width, &word));
    }
    use BitVectorOperator as O;
    let mut payload = BvPayload::None;
    let kind = match descriptor.operator.ok_or_else(invalid)? {
        O::Not => BvKind::Not,
        O::And => BvKind::And,
        O::Or => BvKind::Or,
        O::Xor => BvKind::Xor,
        O::Implies => BvKind::Implies,
        O::Equal => BvKind::Equal,
        O::Distinct => BvKind::Distinct,
        O::Ite => BvKind::Ite,
        O::Concat => BvKind::Concat,
        O::Extract(high, low) => {
            payload = BvPayload::Extract { high, low };
            BvKind::Extract
        }
        O::NotBits => BvKind::BvNot,
        O::Negate => BvKind::BvNeg,
        O::AndBits => BvKind::BvAnd,
        O::OrBits => BvKind::BvOr,
        O::XorBits => BvKind::BvXor,
        O::Nand => BvKind::BvNand,
        O::Nor => BvKind::BvNor,
        O::Xnor => BvKind::BvXnor,
        O::Add => BvKind::BvAdd,
        O::Subtract => BvKind::BvSub,
        O::Multiply => BvKind::BvMul,
        O::Udiv => BvKind::BvUdiv,
        O::Urem => BvKind::BvUrem,
        O::Sdiv => BvKind::BvSdiv,
        O::Srem => BvKind::BvSrem,
        O::Smod => BvKind::BvSmod,
        O::Shl => BvKind::BvShl,
        O::Lshr => BvKind::Bvlshr,
        O::Ashr => BvKind::BvAshr,
        O::Comp => BvKind::BvComp,
        O::Repeat(count) => {
            payload = BvPayload::RepeatCount(count);
            BvKind::Repeat
        }
        O::ZeroExtend(amount) => {
            payload = BvPayload::ExtendAmount(amount);
            BvKind::ZeroExtend
        }
        O::SignExtend(amount) => {
            payload = BvPayload::ExtendAmount(amount);
            BvKind::SignExtend
        }
        O::RotateLeft(amount) => {
            payload = BvPayload::RotateAmount(amount);
            BvKind::RotateLeft
        }
        O::RotateRight(amount) => {
            payload = BvPayload::RotateAmount(amount);
            BvKind::RotateRight
        }
        O::Ult => BvKind::BvUlt,
        O::Ule => BvKind::BvUle,
        O::Ugt => BvKind::BvUgt,
        O::Uge => BvKind::BvUge,
        O::Slt => BvKind::BvSlt,
        O::Sle => BvKind::BvSle,
        O::Sgt => BvKind::BvSgt,
        O::Sge => BvKind::BvSge,
        O::Nego => BvKind::BvNegO,
        O::Uaddo => BvKind::BvUAddO,
        O::Saddo => BvKind::BvSAddO,
        O::Usubo => BvKind::BvUSubO,
        O::Ssubo => BvKind::BvSSubO,
        O::Umulo => BvKind::BvUMulO,
        O::Smulo => BvKind::BvSMulO,
        O::Sdivo => BvKind::BvSDivO,
    };
    Ok(BvNode::op(kind, sort, arguments, payload))
}
