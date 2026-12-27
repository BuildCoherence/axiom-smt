use crate::certify::uf_bv::{NodeKind, NodeView, ReductionView};

use super::{BvError, BvKind, IrArena, IrError, IrId, IrKind};

impl ReductionView for IrArena {
    type Id = IrId;
    type BvTag = BvKind;
    type NodeError = IrError;
    type WidthError = BvError;

    fn node(&self, id: IrId) -> Result<NodeView<IrId, BvKind>, IrError> {
        let view = self.view(id)?;
        let kind = match view.kind {
            IrKind::Ground(operator) => NodeKind::Ground(operator),
            IrKind::BitVector(kind) => NodeKind::BitVector(kind),
            _ => NodeKind::Unsupported,
        };
        Ok(NodeView {
            kind,
            sort: view.sort,
            arguments: view.arguments().collect(),
        })
    }

    fn bv_width(&self, id: IrId) -> Result<std::num::NonZeroU32, BvError> {
        IrArena::bv_width(self, id)
    }

    fn arena_epoch(&self) -> u64 {
        self.epoch()
    }

    fn arithmetic_shape(
        &self,
        id: IrId,
    ) -> Result<
        Option<(
            crate::certify::bv_eval::BvKind,
            crate::certify::bv_eval::BvPayload,
        )>,
        BvError,
    > {
        use crate::certify::bv_eval::{BvKind as K, BvPayload as P, Word};
        let shape = match self.view(id)?.kind {
            IrKind::BitVector(kind) => match kind {
                BvKind::Compare(super::BvComparison::Ult) => (K::BvUlt, P::None),
                BvKind::Compare(super::BvComparison::Ule) => (K::BvUle, P::None),
                BvKind::Subtract => (K::BvSub, P::None),
                BvKind::Multiply => (K::BvMul, P::None),
                BvKind::Udiv => (K::BvUdiv, P::None),
                BvKind::Urem => (K::BvUrem, P::None),
                BvKind::Sdiv => (K::BvSdiv, P::None),
                BvKind::Srem => (K::BvSrem, P::None),
                BvKind::Extract(high, low) => (K::Extract, P::Extract { high, low }),
                BvKind::ZeroExtend(amount) => (K::ZeroExtend, P::ExtendAmount(amount)),
                BvKind::BitSelect(index) => (K::BvSelect, P::SelectIndex(index)),
                BvKind::Constant(_) => {
                    let width = self.bv_width(id)?.get();
                    let mut value = rug::Integer::new();
                    for (index, &set) in self.bv_constant_bits(id)?.iter().enumerate() {
                        value.set_bit(index as u32, set);
                    }
                    // A word the constructor refuses has no arithmetic shape, so no lemma matches it.
                    let Ok(word) = Word::try_from_int(width, value) else {
                        return Ok(None);
                    };
                    (K::Constant, P::Constant(word))
                }
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(shape))
    }
}
