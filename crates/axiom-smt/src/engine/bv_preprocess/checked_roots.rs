use crate::certify::bv_roots::{NodeKind, NodeView, ProblemView, Root};
use crate::engine::ir::{AtomId, AtomKind, BvProblem, IrId, IrKind};
use crate::term::{Operator, Sort};

#[derive(Clone, Copy)]
pub(super) struct View<'a>(pub(super) &'a BvProblem);

impl ProblemView for View<'_> {
    type Id = IrId;
    type Kind = IrKind;
    type Sort = Sort;
    type Atom = (AtomId, AtomKind);

    fn bool_sort(&self) -> Self::Sort {
        self.0.bool_sort()
    }

    fn epoch(&self) -> u64 {
        self.0.epoch()
    }

    fn node_count(&self) -> usize {
        self.0.nodes().len()
    }

    fn node(&self, index: usize) -> Option<NodeView<'_, IrId, IrKind, Sort>> {
        let node = self.0.nodes().get(index)?;
        Some(NodeView {
            id: node.id,
            kind: match node.kind {
                IrKind::Ground(Operator::And) => NodeKind::And,
                IrKind::Ground(Operator::BoolConst(value)) => NodeKind::BoolConst(value),
                other => NodeKind::Other(other),
            },
            sort: node.sort,
            width: node.width.map(|width| width.get()),
            arguments: &node.arguments,
            constant: node.constant.as_deref(),
        })
    }

    fn width_count(&self) -> usize {
        self.0.widths().len()
    }

    fn width(&self, index: usize) -> Option<(Sort, u32)> {
        self.0
            .widths()
            .get(index)
            .map(|&(sort, width)| (sort, width.get()))
    }

    fn root_count(&self) -> usize {
        self.0.roots().len()
    }

    fn root(&self, index: usize) -> Option<Root<IrId>> {
        self.0.roots().get(index).map(|root| Root {
            ordinal: root.ordinal,
            node: root.node,
        })
    }

    fn atom_count(&self) -> usize {
        self.0.atoms().len()
    }

    fn atom(&self, index: usize) -> Option<(AtomId, AtomKind)> {
        self.0.atoms().get(index).copied()
    }
}

impl crate::certify::bv_algebra::AlgebraView for View<'_> {
    fn opcode(&self, index: usize) -> crate::certify::bv_algebra::Opcode {
        use crate::certify::bv_algebra::Opcode;
        use crate::engine::ir::BvKind;
        match self.0.nodes().get(index).map(|node| node.kind) {
            Some(IrKind::Ground(Operator::Equal)) => Opcode::Equal,
            Some(IrKind::BitVector(BvKind::Multiply)) => Opcode::Multiply,
            Some(IrKind::BitVector(BvKind::Negate)) => Opcode::Negate,
            Some(IrKind::BitVector(BvKind::Shl)) => Opcode::Shl,
            Some(IrKind::BitVector(BvKind::Subtract)) => Opcode::Subtract,
            Some(IrKind::BitVector(BvKind::Urem)) => Opcode::Urem,
            Some(IrKind::BitVector(BvKind::Constant(_))) => Opcode::Constant,
            Some(IrKind::BitVector(BvKind::And)) => Opcode::AndBits,
            Some(IrKind::BitVector(BvKind::Or)) => Opcode::OrBits,
            Some(IrKind::BitVector(BvKind::Xor)) => Opcode::XorBits,
            Some(
                IrKind::Ground(Operator::Apply(_) | Operator::Distinct) | IrKind::BitVector(_),
            ) => Opcode::Atom,
            _ => Opcode::Other,
        }
    }

    fn node_epoch(&self, index: usize) -> Option<u64> {
        self.0.node_epoch(index)
    }

    fn algebra_atom(
        &self,
        index: usize,
    ) -> Option<(u64, u32, crate::certify::bv_algebra::Atom<IrId>)> {
        use crate::certify::bv_algebra::Atom;
        let &(id, kind) = self.0.atoms().get(index)?;
        id.local_kind(kind)?;
        let atom = match kind {
            AtomKind::Equality(a, b) => Atom::Equality(a, b),
            AtomKind::Boolean(id) => Atom::Boolean(id),
        };
        Some((self.0.epoch(), id.index(), atom))
    }
}

impl crate::certify::bv_rewrite::RewriteView for View<'_> {
    fn word_opcode(&self, index: usize) -> crate::certify::bv_rewrite::WordOpcode {
        use crate::certify::bv_rewrite::WordOpcode;
        use crate::engine::ir::BvKind;
        match self.0.nodes().get(index).map(|node| node.kind) {
            Some(IrKind::BitVector(BvKind::Add)) => WordOpcode::Add,
            Some(IrKind::BitVector(BvKind::Negate)) => WordOpcode::Negate,
            Some(IrKind::BitVector(BvKind::Multiply)) => WordOpcode::Multiply,
            Some(IrKind::BitVector(BvKind::Constant(_))) => WordOpcode::Constant,
            Some(IrKind::BitVector(BvKind::Shl)) => WordOpcode::Shl,
            Some(IrKind::BitVector(BvKind::Concat)) => WordOpcode::Concat,
            Some(IrKind::BitVector(BvKind::Extract(h, l))) => WordOpcode::Extract(h, l),
            _ => WordOpcode::Other,
        }
    }
    fn node_epoch(&self, index: usize) -> Option<u64> {
        self.0.node_epoch(index)
    }

    fn shape(&self, index: usize) -> crate::certify::bv_rewrite::Shape {
        use crate::certify::bv_rewrite::Shape;
        match self.0.nodes().get(index).map(|node| node.kind) {
            Some(IrKind::Ground(Operator::Apply(_))) => Shape::Variable,
            Some(IrKind::Ground(Operator::Equal)) => Shape::Equal,
            Some(IrKind::Ground(Operator::Not)) => Shape::Not,
            Some(IrKind::Ground(Operator::Distinct) | IrKind::BitVector(_)) => Shape::Atom,
            _ => Shape::Other,
        }
    }

    fn atom_entry(
        &self,
        index: usize,
    ) -> Option<(u64, u32, crate::certify::bv_rewrite::Atom<IrId>)> {
        use crate::certify::bv_rewrite::Atom;
        let &(id, kind) = self.0.atoms().get(index)?;
        let atom = match kind {
            AtomKind::Equality(left, right) => Atom::Equality(left, right),
            AtomKind::Boolean(node) => Atom::Boolean(node),
        };
        id.local_kind(kind)?;
        Some((self.0.epoch(), id.index(), atom))
    }
}
