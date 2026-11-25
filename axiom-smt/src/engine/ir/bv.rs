use std::num::NonZeroU32;
use std::sync::Arc;

use crate::term::{Arity, Context, Declaration, Operator, Sort, SortDescriptor, TermError};

use super::{AtomId, AtomKind, FxHashMap, FxHashSet, IrArena, IrError, IrId, IrKind};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvComparison {
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvOverflow {
    Nego,
    Uaddo,
    Saddo,
    Usubo,
    Ssubo,
    Umulo,
    Smulo,
    Sdivo,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct BvValueId(u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvKind {
    Constant(BvValueId),
    Add,
    Subtract,
    Multiply,
    Not,
    And,
    Or,
    Xor,
    Nand,
    Nor,
    Xnor,
    Comp,
    Concat,
    Extract(u32, u32),
    Repeat(u32),
    ZeroExtend(u32),
    SignExtend(u32),
    RotateLeft(u32),
    RotateRight(u32),
    Shl,
    LShr,
    AShr,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    Smod,
    Negate,
    Compare(BvComparison),
    Overflow(BvOverflow),
    BitSelect(u32),
}

#[derive(Default)]
pub(super) struct BvStore {
    sorts: FxHashMap<Sort, NonZeroU32>,
    values: Vec<Arc<[bool]>>,
    value_ids: FxHashMap<Arc<[bool]>, BvValueId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BvError {
    Ir(IrError),
    Term(TermError),
    ZeroWidth,
    NotBitVector(Sort),
    WidthMismatch { expected: u32, actual: u32 },
    ValueDoesNotFit { width: u32, bits: usize },
    BitOutOfRange { width: u32, index: u32 },
    ExtractBounds { width: u32, upper: u32, lower: u32 },
    WidthOverflow(u64),
    UnsupportedWidth(u32),
    UnsupportedNode(IrId),
}

impl From<IrError> for BvError {
    fn from(error: IrError) -> Self {
        Self::Ir(error)
    }
}

impl From<TermError> for BvError {
    fn from(error: TermError) -> Self {
        Self::Term(error)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BvSourceNode {
    pub(crate) id: IrId,
    pub(crate) kind: IrKind,
    pub(crate) sort: Sort,
    pub(crate) width: Option<NonZeroU32>,
    pub(crate) arguments: Box<[IrId]>,
    pub(crate) constant: Option<Arc<[bool]>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BvRootOccurrence {
    pub(crate) ordinal: u32,
    pub(crate) node: IrId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BvProblem {
    epoch: u64,
    boolean: Sort,
    nodes: Box<[BvSourceNode]>,
    widths: Box<[(Sort, NonZeroU32)]>,
    roots: Box<[BvRootOccurrence]>,
    atoms: Box<[(AtomId, AtomKind)]>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct CanonicalKey {
    kind: IrKind,
    sort: Sort,
    width: Option<NonZeroU32>,
    arguments: Vec<usize>,
    constant_id: Option<u32>,
}

impl BvProblem {
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }
    pub(crate) fn bool_sort(&self) -> Sort {
        self.boolean
    }
    pub(crate) fn nodes(&self) -> &[BvSourceNode] {
        &self.nodes
    }
    pub(crate) fn widths(&self) -> &[(Sort, NonZeroU32)] {
        &self.widths
    }
    pub(crate) fn roots(&self) -> &[BvRootOccurrence] {
        &self.roots
    }
    pub(crate) fn atoms(&self) -> &[(AtomId, AtomKind)] {
        &self.atoms
    }

    pub(crate) fn check_arena(&self, arena: &IrArena) -> Result<(), BvError> {
        if self.epoch != arena.epoch() {
            return Err(IrError::ForeignEpoch.into());
        }
        Ok(())
    }
}

#[path = "bv/preprocess.rs"]
mod preprocess;

#[path = "bv/stable.rs"]
mod stable;
pub(crate) use stable::StableBvIds;

impl IrArena {
    pub(crate) fn register_bv_sort(
        &mut self,
        context: &Context,
        sort: Sort,
    ) -> Result<(), BvError> {
        let SortDescriptor::BitVector(width) = context.sort_descriptor(sort)? else {
            return Err(BvError::NotBitVector(sort));
        };
        self.register_captured_bv_sort(sort, *width)?;
        Ok(())
    }

    pub(crate) fn register_captured_bv_sort(
        &mut self,
        sort: Sort,
        width: NonZeroU32,
    ) -> Result<(), BvError> {
        let sorts = &mut self.bit_vectors.get_or_insert_with(Box::default).sorts;
        if let Some(existing) = sorts.get(&sort) {
            if *existing != width {
                return Err(BvError::WidthMismatch {
                    expected: existing.get(),
                    actual: width.get(),
                });
            }
        } else {
            sorts.insert(sort, width);
        }
        Ok(())
    }

    pub(crate) fn intern_bv_captured_shape(
        &mut self,
        kind: BvKind,
        sort: Sort,
        arguments: &[IrId],
    ) -> Result<IrId, BvError> {
        let node = self.intern(IrKind::BitVector(kind), sort, arguments, &[])?;
        self.check_bv_source(node)?;
        Ok(node)
    }

    pub(crate) fn intern_bv_sort(
        &mut self,
        context: &mut Context,
        width: u32,
    ) -> Result<Sort, BvError> {
        let width = NonZeroU32::new(width).ok_or(BvError::ZeroWidth)?;
        let plan = context.plan_bit_vector_sort(width)?;
        context.reserve_bit_vector_sort(plan)?;
        let sort = context.commit_bit_vector_sort(plan);
        self.register_bv_sort(context, sort)?;
        Ok(sort)
    }

    pub(crate) fn bv_width(&self, node: IrId) -> Result<NonZeroU32, BvError> {
        self.bv_sort_width(self.view(node)?.sort)
    }

    fn bv_sort_width(&self, sort: Sort) -> Result<NonZeroU32, BvError> {
        self.bit_vectors
            .as_ref()
            .and_then(|store| store.sorts.get(&sort))
            .copied()
            .ok_or(BvError::NotBitVector(sort))
    }

    fn bv_operands(&self, arguments: &[IrId]) -> Result<(Sort, NonZeroU32), BvError> {
        let first = *arguments.first().ok_or(IrError::Arity {
            expected: Arity::AtLeast(1),
            actual: 0,
        })?;
        let sort = self.view(first)?.sort;
        let width = self.bv_sort_width(sort)?;
        for &argument in &arguments[1..] {
            let actual = self.bv_width(argument)?;
            if actual != width {
                return Err(BvError::WidthMismatch {
                    expected: width.get(),
                    actual: actual.get(),
                });
            }
            self.check_sort(argument, sort)?;
        }
        Ok((sort, width))
    }

    pub(crate) fn intern_bv_constant(
        &mut self,
        sort: Sort,
        value: &[bool],
    ) -> Result<IrId, BvError> {
        let width = self.bv_sort_width(sort)?.get();
        if value.len() > width as usize {
            return Err(BvError::ValueDoesNotFit {
                width,
                bits: value.len(),
            });
        }
        let mut bits = Vec::new();
        bits.try_reserve_exact(width as usize)
            .map_err(|_| IrError::IdExhausted)?;
        bits.extend_from_slice(value);
        bits.resize(width as usize, false);
        let store = self
            .bit_vectors
            .as_mut()
            .ok_or(BvError::NotBitVector(sort))?;
        let existing = store.value_ids.get(bits.as_slice()).copied();
        let value_id = existing.unwrap_or(BvValueId(
            u32::try_from(store.values.len()).map_err(|_| IrError::IdExhausted)?,
        ));
        store
            .values
            .try_reserve(1)
            .map_err(|_| IrError::IdExhausted)?;
        store
            .value_ids
            .try_reserve(1)
            .map_err(|_| IrError::IdExhausted)?;
        let node = self.intern(
            IrKind::BitVector(BvKind::Constant(value_id)),
            sort,
            &[],
            &[],
        )?;
        if existing.is_none() {
            let bits: Arc<[bool]> = bits.into();
            let store = self
                .bit_vectors
                .as_mut()
                .ok_or(BvError::NotBitVector(sort))?;
            store.values.push(Arc::clone(&bits));
            store.value_ids.insert(bits, value_id);
        }
        Ok(node)
    }

    pub(crate) fn bv_constant_bits(&self, node: IrId) -> Result<&[bool], BvError> {
        let IrKind::BitVector(BvKind::Constant(value)) = self.view(node)?.kind else {
            return Err(BvError::UnsupportedNode(node));
        };
        self.bit_vectors
            .as_ref()
            .and_then(|store| store.values.get(value.0 as usize))
            .map(AsRef::as_ref)
            .ok_or(BvError::UnsupportedNode(node))
    }

    pub(crate) fn intern_bv_variable(
        &mut self,
        context: &Context,
        declaration: Declaration,
    ) -> Result<IrId, BvError> {
        let view = context.declaration(declaration)?;
        self.check_arity(Arity::Exact(0), view.arguments.len())?;
        self.register_bv_sort(context, view.result)?;
        Ok(self.intern_application(declaration, view.arguments, view.result, &[])?)
    }

    fn intern_bv_word(&mut self, kind: BvKind, left: IrId, right: IrId) -> Result<IrId, BvError> {
        let arguments = [left, right];
        let (sort, _) = self.bv_operands(&arguments)?;
        Ok(self.intern(IrKind::BitVector(kind), sort, &arguments, &[])?)
    }

    pub(crate) fn intern_bv_add(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Add, left, right)
    }

    pub(crate) fn intern_bv_subtract(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Subtract, left, right)
    }

    pub(crate) fn intern_bv_multiply(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Multiply, left, right)
    }

    pub(crate) fn intern_bv_compare(
        &mut self,
        comparison: BvComparison,
        left: IrId,
        right: IrId,
    ) -> Result<IrId, BvError> {
        let arguments = [left, right];
        self.bv_operands(&arguments)?;
        let node = self.intern(
            IrKind::BitVector(BvKind::Compare(comparison)),
            self.boolean,
            &arguments,
            &[],
        )?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }

    pub(crate) fn intern_bv_overflow(
        &mut self,
        overflow: BvOverflow,
        arguments: &[IrId],
    ) -> Result<IrId, BvError> {
        let arity = match overflow {
            BvOverflow::Nego => 1,
            _ => 2,
        };
        self.check_arity(Arity::Exact(arity), arguments.len())?;
        self.bv_operands(arguments)?;
        let node = self.intern(
            IrKind::BitVector(BvKind::Overflow(overflow)),
            self.boolean,
            arguments,
            &[],
        )?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }

    pub(crate) fn intern_bv_bit_select(&mut self, word: IrId, index: u32) -> Result<IrId, BvError> {
        let width = self.bv_width(word)?.get();
        if index >= width {
            return Err(BvError::BitOutOfRange { width, index });
        }
        let node = self.intern(
            IrKind::BitVector(BvKind::BitSelect(index)),
            self.boolean,
            &[word],
            &[],
        )?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }

    pub(crate) fn intern_bv_not(&mut self, word: IrId) -> Result<IrId, BvError> {
        let (sort, _) = self.bv_operands(&[word])?;
        Ok(self.intern(IrKind::BitVector(BvKind::Not), sort, &[word], &[])?)
    }

    pub(crate) fn intern_bv_and(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::And, left, right)
    }

    pub(crate) fn intern_bv_or(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Or, left, right)
    }

    pub(crate) fn intern_bv_xor(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Xor, left, right)
    }

    pub(crate) fn intern_bv_nand(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Nand, left, right)
    }

    pub(crate) fn intern_bv_nor(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Nor, left, right)
    }

    pub(crate) fn intern_bv_xnor(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Xnor, left, right)
    }

    pub(crate) fn intern_bv_comp(
        &mut self,
        context: &mut Context,
        left: IrId,
        right: IrId,
    ) -> Result<IrId, BvError> {
        self.bv_operands(&[left, right])?;
        let sort = self.intern_bv_sort(context, 1)?;
        self.intern_bv_captured_shape(BvKind::Comp, sort, &[left, right])
    }

    pub(crate) fn intern_bv_concat(
        &mut self,
        context: &mut Context,
        high: IrId,
        low: IrId,
    ) -> Result<IrId, BvError> {
        let high_width = self.bv_width(high)?;
        let low_width = self.bv_width(low)?;
        if high_width == low_width {
            self.check_sort(low, self.view(high)?.sort)?;
        }
        let total = u64::from(high_width.get()) + u64::from(low_width.get());
        let width = u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?;
        let sort = self.intern_bv_sort(context, width)?;
        self.intern_bv_captured_shape(BvKind::Concat, sort, &[high, low])
    }

    pub(crate) fn intern_bv_extract(
        &mut self,
        context: &mut Context,
        word: IrId,
        upper: u32,
        lower: u32,
    ) -> Result<IrId, BvError> {
        let width = self.bv_width(word)?.get();
        if upper >= width {
            return Err(BvError::BitOutOfRange {
                width,
                index: upper,
            });
        }
        if upper < lower {
            return Err(BvError::ExtractBounds {
                width,
                upper,
                lower,
            });
        }
        let sort = self.intern_bv_sort(context, upper - lower + 1)?;
        self.intern_bv_captured_shape(BvKind::Extract(upper, lower), sort, &[word])
    }

    pub(crate) fn intern_bv_repeat(
        &mut self,
        context: &mut Context,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        if count == 0 {
            return Err(BvError::ZeroWidth);
        }
        let width = self.bv_width(word)?.get();
        let total = u64::from(count) * u64::from(width);
        let result = u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?;
        let sort = self.intern_bv_sort(context, result)?;
        self.intern_bv_captured_shape(BvKind::Repeat(count), sort, &[word])
    }

    fn intern_bv_extend(
        &mut self,
        context: &mut Context,
        kind: BvKind,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        let width = self.bv_width(word)?.get();
        let total = u64::from(width) + u64::from(count);
        let result = u32::try_from(total).map_err(|_| BvError::WidthOverflow(total))?;
        let sort = self.intern_bv_sort(context, result)?;
        self.intern_bv_captured_shape(kind, sort, &[word])
    }

    pub(crate) fn intern_bv_zero_extend(
        &mut self,
        context: &mut Context,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        self.intern_bv_extend(context, BvKind::ZeroExtend(count), word, count)
    }

    pub(crate) fn intern_bv_sign_extend(
        &mut self,
        context: &mut Context,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        self.intern_bv_extend(context, BvKind::SignExtend(count), word, count)
    }

    pub(crate) fn intern_bv_rotate_left(
        &mut self,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        let (sort, _) = self.bv_operands(&[word])?;
        Ok(self.intern(
            IrKind::BitVector(BvKind::RotateLeft(count)),
            sort,
            &[word],
            &[],
        )?)
    }

    pub(crate) fn intern_bv_rotate_right(
        &mut self,
        word: IrId,
        count: u32,
    ) -> Result<IrId, BvError> {
        let (sort, _) = self.bv_operands(&[word])?;
        Ok(self.intern(
            IrKind::BitVector(BvKind::RotateRight(count)),
            sort,
            &[word],
            &[],
        )?)
    }

    pub(crate) fn intern_bv_shl(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Shl, left, right)
    }

    pub(crate) fn intern_bv_lshr(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::LShr, left, right)
    }

    pub(crate) fn intern_bv_ashr(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::AShr, left, right)
    }

    pub(crate) fn intern_bv_udiv(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Udiv, left, right)
    }

    pub(crate) fn intern_bv_urem(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Urem, left, right)
    }

    pub(crate) fn intern_bv_sdiv(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Sdiv, left, right)
    }

    pub(crate) fn intern_bv_srem(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Srem, left, right)
    }

    pub(crate) fn intern_bv_smod(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.intern_bv_word(BvKind::Smod, left, right)
    }

    pub(crate) fn intern_bv_negate(&mut self, word: IrId) -> Result<IrId, BvError> {
        let (sort, _) = self.bv_operands(&[word])?;
        Ok(self.intern(IrKind::BitVector(BvKind::Negate), sort, &[word], &[])?)
    }

    pub(crate) fn intern_bv_equal(&mut self, left: IrId, right: IrId) -> Result<IrId, BvError> {
        self.bv_operands(&[left, right])?;
        let node = self.intern_ground(Operator::Equal, self.boolean, &[left, right])?;
        self.intern_equality_atom(left, right)?;
        Ok(node)
    }

    pub(crate) fn intern_bv_distinct(&mut self, arguments: &[IrId]) -> Result<IrId, BvError> {
        self.bv_operands(arguments)?;
        let node = self.intern_ground(Operator::Distinct, self.boolean, arguments)?;
        self.intern_boolean_atom(node)?;
        Ok(node)
    }
}

#[cfg(test)]
#[path = "bv_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "bv_shape_tests.rs"]
mod shape_tests;

#[cfg(test)]
#[path = "bv_shift_tests.rs"]
mod shift_tests;

#[cfg(test)]
#[path = "bv_division_tests.rs"]
mod division_tests;

#[cfg(test)]
#[path = "bv_negate_tests.rs"]
mod negate_tests;

include!("bv_freeze_tests.rs");
