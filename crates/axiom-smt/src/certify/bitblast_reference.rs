//! Operand-only reference circuits with deterministic, width-generic cells.

#[cfg(test)]
use super::bitblast_ops::BvOperation;
use super::bitblast_ops::{BvOp, BvOpKind, BvParameter, BvParameterizedOperation};
use super::bitblast_work::{Work, WorkError};
use super::hash::IdentityHashMap;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct RefLit {
    pub(super) node: usize,
    pub(super) negated: bool,
}

impl RefLit {
    pub(super) const fn negate(self) -> Self {
        Self {
            node: self.node,
            negated: !self.negated,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Node {
    Operand { operand: usize, bit: usize },
    Constant(bool),
    And(RefLit, RefLit),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Reference {
    pub(super) nodes: Vec<Node>,
    pub(super) results: Vec<RefLit>,
}

impl Reference {
    #[cfg(test)]
    pub(super) fn build(
        operation: BvOperation,
        width: usize,
        operand_lengths: &[usize],
    ) -> Result<Self, WorkError> {
        Self::build_parameterized(operation.into(), width, operand_lengths)
    }

    #[cfg(test)]
    pub(super) fn build_parameterized(
        operation: BvParameterizedOperation,
        width: usize,
        operand_lengths: &[usize],
    ) -> Result<Self, WorkError> {
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        let mut work = Work::new(&control, 16_000_000)?;
        Self::build_controlled(operation, width, operand_lengths, &mut work)
    }

    pub(super) fn build_controlled(
        operation: BvParameterizedOperation,
        width: usize,
        operand_lengths: &[usize],
        work: &mut Work<'_>,
    ) -> Result<Self, WorkError> {
        let mut arena = Arena::new(work)?;
        let mut operands = arena.work.vector(operand_lengths.len())?;
        for (operand, &length) in operand_lengths.iter().enumerate() {
            let mut word = arena.work.vector(length)?;
            for bit in 0..length {
                word.push(arena.push(Node::Operand { operand, bit })?);
            }
            operands.push(word);
        }
        let results = match operation.kind {
            BvOpKind::Bv(kind) if kind.shape_or_bitwise() => {
                arena.shape_operation(operation, width, &operands)?
            }
            BvOpKind::Bv(kind) => arena.word_operation(kind, width, &operands)?,
            BvOpKind::Not => arena.work.filled(1, operands[0][0].negate())?,
            BvOpKind::And | BvOpKind::Or => {
                let conjunction = operation.kind == BvOpKind::And;
                let mut result = if conjunction {
                    arena.truth()
                } else {
                    arena.falsity()
                };
                for operand in &operands {
                    result = if conjunction {
                        arena.and(result, operand[0])?
                    } else {
                        arena.or(result, operand[0])?
                    };
                }
                arena.work.filled(1, result)?
            }
            BvOpKind::Xor => arena.add(&operands[0], &operands[1])?.0,
            BvOpKind::Implies => {
                let result = arena.or(operands[0][0].negate(), operands[1][0])?;
                arena.work.filled(1, result)?
            }
            BvOpKind::Ite => {
                let mut results = arena.work.vector(width)?;
                for bit in 0..width {
                    results.push(arena.choice(
                        operands[0][0],
                        operands[1][bit],
                        operands[2][bit],
                    )?);
                }
                results
            }
            BvOpKind::Bit => {
                let bit =
                    usize::try_from(operation.selected_bit()).expect("validated width fits usize");
                arena.work.filled(1, operands[0][bit])?
            }
        };
        arena.finish(results)
    }

    /// The product of operand 0 and the constant `factor`, least significant bit first and as
    /// wide as the operand, negated by subtraction from zero: a multiplier's recipe for a
    /// constant operand whose negation, `factor`, is the sparser. `factor_first` makes the
    /// constant the first factor, as the operand it stands for was.
    pub(super) fn negated_constant_product(
        factor: &[bool],
        factor_first: bool,
        work: &mut Work<'_>,
    ) -> Result<Self, WorkError> {
        let width = factor.len();
        let mut arena = Arena::new(work)?;
        let mut operand = arena.work.vector(width)?;
        for bit in 0..width {
            operand.push(arena.push(Node::Operand { operand: 0, bit })?);
        }
        let mut constant = arena.work.vector(width)?;
        for &bit in factor {
            constant.push(if bit { arena.truth() } else { arena.falsity() });
        }
        let product = if factor_first {
            arena.multiply_columns(&constant, &operand, width)?
        } else {
            arena.multiply_columns(&operand, &constant, width)?
        };
        let negated = arena.negate(&product)?;
        arena.finish(negated)
    }

    /// The product of operand 0, `width` bits wide, and the constant whose signed digits are
    /// given as (subtracted, position): the operand shifted to each digit's position, added or
    /// subtracted, starting from the lowest added copy and taking the others from the least
    /// significant. A multiplier's recipe for a constant operand with few signed digits.
    pub(super) fn signed_digit_product(
        width: usize,
        digits: &[(bool, usize)],
        work: &mut Work<'_>,
    ) -> Result<Self, WorkError> {
        let mut arena = Arena::new(work)?;
        let mut operand = arena.work.vector(width)?;
        for bit in 0..width {
            operand.push(arena.push(Node::Operand { operand: 0, bit })?);
        }
        let shifted = |arena: &mut Arena<'_, '_>, position: usize| {
            let mut copy = arena.work.filled(position, arena.falsity())?;
            arena.work.grow(&mut copy, width - position)?;
            copy.extend_from_slice(&operand[..width - position]);
            Ok::<_, WorkError>(copy)
        };
        let first = digits.iter().position(|&(subtract, _)| !subtract);
        let mut product = match first {
            Some(index) => shifted(&mut arena, digits[index].1)?,
            None => arena.work.filled(width, arena.falsity())?,
        };
        for (index, &(subtract, position)) in digits.iter().enumerate() {
            arena.work.step()?;
            if Some(index) == first {
                continue;
            }
            let copy = shifted(&mut arena, position)?;
            product = if subtract {
                arena.subtract(&product, &copy)?.0
            } else {
                arena.add(&product, &copy)?.0
            };
        }
        arena.finish(product)
    }
}

struct Arena<'a, 'b> {
    nodes: Vec<Node>,
    // Keyed by arena node indices, which the arena itself assigns.
    pairs: IdentityHashMap<(RefLit, RefLit), RefLit>,
    work: &'a mut Work<'b>,
}

impl<'a, 'b> Arena<'a, 'b> {
    fn new(work: &'a mut Work<'b>) -> Result<Self, WorkError> {
        let mut nodes = Vec::new();
        work.grow(&mut nodes, 1)?;
        nodes.push(Node::Constant(false));
        Ok(Self {
            nodes,
            pairs: IdentityHashMap::default(),
            work,
        })
    }

    const fn falsity(&self) -> RefLit {
        RefLit {
            node: 0,
            negated: false,
        }
    }

    const fn truth(&self) -> RefLit {
        self.falsity().negate()
    }

    fn push(&mut self, node: Node) -> Result<RefLit, WorkError> {
        self.work.step()?;
        let lit = RefLit {
            node: self.nodes.len(),
            negated: false,
        };
        self.work.grow(&mut self.nodes, 1)?;
        self.nodes.push(node);
        Ok(lit)
    }

    fn and(&mut self, left: RefLit, right: RefLit) -> Result<RefLit, WorkError> {
        self.work.step()?;
        if left == self.falsity() || right == self.falsity() {
            return Ok(self.falsity());
        }
        if left == self.truth() {
            return Ok(right);
        }
        if right == self.truth() || left == right {
            return Ok(left);
        }
        if left == right.negate() {
            return Ok(self.falsity());
        }
        let pair = if left < right {
            (left, right)
        } else {
            (right, left)
        };
        if let Some(&existing) = self.pairs.get(&pair) {
            return Ok(existing);
        }
        self.work.map(&mut self.pairs, 1)?;
        let lit = self.push(Node::And(pair.0, pair.1))?;
        self.pairs.insert(pair, lit);
        Ok(lit)
    }

    fn or(&mut self, left: RefLit, right: RefLit) -> Result<RefLit, WorkError> {
        Ok(self.and(left.negate(), right.negate())?.negate())
    }

    fn xor(&mut self, left: RefLit, right: RefLit) -> Result<RefLit, WorkError> {
        let with_right = self.and(left, right.negate())?;
        let without_right = self.and(left.negate(), right)?;
        self.or(with_right, without_right)
    }

    fn choice(&mut self, condition: RefLit, yes: RefLit, no: RefLit) -> Result<RefLit, WorkError> {
        let with_condition = self.and(condition, yes)?;
        let without_condition = self.and(condition.negate(), no)?;
        self.or(with_condition, without_condition)
    }

    fn add(
        &mut self,
        left: &[RefLit],
        right: &[RefLit],
    ) -> Result<(Vec<RefLit>, RefLit), WorkError> {
        let mut carry = self.falsity();
        let mut result = self.work.vector(left.len())?;
        for (&a, &b) in left.iter().zip(right) {
            let different = self.xor(a, b)?;
            result.push(self.xor(different, carry)?);
            let either = self.or(a, b)?;
            let both = self.and(a, b)?;
            carry = self.choice(carry, either, both)?;
        }
        Ok((result, carry))
    }

    fn subtract(
        &mut self,
        left: &[RefLit],
        right: &[RefLit],
    ) -> Result<(Vec<RefLit>, RefLit), WorkError> {
        let mut borrow = self.falsity();
        let mut result = self.work.vector(left.len())?;
        for (&a, &b) in left.iter().zip(right) {
            let b_with_borrow = self.xor(b, borrow)?;
            result.push(self.xor(a, b_with_borrow)?);
            let both = self.and(b, borrow)?;
            let either = self.or(b, borrow)?;
            borrow = self.choice(a, both, either)?;
        }
        Ok((result, borrow))
    }

    fn equal(&mut self, left: &[RefLit], right: &[RefLit]) -> Result<RefLit, WorkError> {
        let mut different = self.falsity();
        for (&a, &b) in left.iter().zip(right) {
            let bit_differs = self.xor(a, b)?;
            different = self.or(different, bit_differs)?;
        }
        Ok(different.negate())
    }

    fn signed_less(&mut self, left: &[RefLit], right: &[RefLit]) -> Result<RefLit, WorkError> {
        let a = left[left.len() - 1];
        let b = right[right.len() - 1];
        let signs_differ = self.xor(a, b)?;
        let unsigned_less = self.subtract(left, right)?.1;
        self.choice(signs_differ, a, unsigned_less)
    }

    fn full_multiply(
        &mut self,
        left: &[RefLit],
        right: &[RefLit],
    ) -> Result<Vec<RefLit>, WorkError> {
        let doubled = left
            .len()
            .checked_mul(2)
            .ok_or_else(|| self.work.memory_error())?;
        self.multiply_columns(left, right, doubled)
    }

    fn multiply_columns(
        &mut self,
        left: &[RefLit],
        right: &[RefLit],
        columns: usize,
    ) -> Result<Vec<RefLit>, WorkError> {
        let mut acc = self.work.filled(columns, self.falsity())?;
        for (i, &bit) in right.iter().enumerate() {
            let mut partial = self.work.filled(columns, self.falsity())?;
            for (k, &a) in left.iter().take(columns.saturating_sub(i)).enumerate() {
                partial[i + k] = self.and(bit, a)?;
            }
            acc = self.add(&acc, &partial)?.0;
        }
        Ok(acc)
    }

    fn shift(
        &mut self,
        kind: BvOp,
        left: &[RefLit],
        amount: &[RefLit],
    ) -> Result<Vec<RefLit>, WorkError> {
        let width = left.len();
        let fill = if kind == BvOp::Ashr {
            left[width - 1]
        } else {
            self.falsity()
        };
        let mut current = self.work.copy(left)?;
        let mut offset = 1usize;
        let mut stage = 0usize;
        while offset < width {
            let mut next = self.work.vector(width)?;
            for i in 0..width {
                let moved = if kind == BvOp::Shl {
                    i.checked_sub(offset).map_or(fill, |j| current[j])
                } else {
                    i.checked_add(offset)
                        .filter(|&j| j < width)
                        .map_or(fill, |j| current[j])
                };
                next.push(self.choice(amount[stage], moved, current[i])?);
            }
            current = next;
            stage += 1;
            offset = offset.checked_mul(2).unwrap_or(width);
        }
        let mut big = amount[stage];
        for &bit in &amount[stage + 1..] {
            big = self.or(big, bit)?;
        }
        for bit in &mut current {
            *bit = self.choice(big, fill, *bit)?;
        }
        Ok(current)
    }

    fn negate(&mut self, word: &[RefLit]) -> Result<Vec<RefLit>, WorkError> {
        let zero = self.work.filled(word.len(), self.falsity())?;
        self.subtract(&zero, word).map(|pair| pair.0)
    }

    fn division_core(
        &mut self,
        a: &[RefLit],
        b: &[RefLit],
    ) -> Result<(Vec<RefLit>, Vec<RefLit>), WorkError> {
        let width = a.len();
        let mut remainder = self.work.filled(width, self.falsity())?;
        let mut quotient = self.work.filled(width, self.falsity())?;
        for i in (0..width).rev() {
            let top = remainder[width - 1];
            let mut shifted = self.work.vector(width)?;
            shifted.push(a[i]);
            shifted.extend_from_slice(&remainder[..width - 1]);
            let (difference, borrow) = self.subtract(&shifted, b)?;
            quotient[i] = self.or(top, borrow.negate())?;
            for j in 0..width {
                remainder[j] = self.choice(quotient[i], difference[j], shifted[j])?;
            }
        }
        Ok((quotient, remainder))
    }

    fn division(
        &mut self,
        kind: BvOp,
        a: &[RefLit],
        b: &[RefLit],
    ) -> Result<Vec<RefLit>, WorkError> {
        if matches!(kind, BvOp::Udiv | BvOp::Urem) {
            let (quotient, remainder) = self.division_core(a, b)?;
            return Ok(if kind == BvOp::Udiv {
                quotient
            } else {
                remainder
            });
        }
        let sign_a = a[a.len() - 1];
        let sign_b = b[b.len() - 1];
        let neg_a = self.negate(a)?;
        let neg_b = self.negate(b)?;
        let mut abs_a = self.work.vector(a.len())?;
        let mut abs_b = self.work.vector(b.len())?;
        for j in 0..a.len() {
            abs_a.push(self.choice(sign_a, neg_a[j], a[j])?);
            abs_b.push(self.choice(sign_b, neg_b[j], b[j])?);
        }
        let (quotient, remainder) = self.division_core(&abs_a, &abs_b)?;
        let (sign, word) = if kind == BvOp::Sdiv {
            (self.xor(sign_a, sign_b)?, &quotient)
        } else {
            (sign_a, &remainder)
        };
        let negated = self.negate(word)?;
        let mut base = self.work.vector(word.len())?;
        for j in 0..word.len() {
            base.push(self.choice(sign, negated[j], word[j])?);
        }
        if kind != BvOp::Smod {
            return Ok(base);
        }
        let mut nonzero = remainder[0];
        for &bit in &remainder[1..] {
            nonzero = self.or(nonzero, bit)?;
        }
        let signs_differ = self.xor(sign_a, sign_b)?;
        let adjust = self.and(signs_differ, nonzero)?;
        let sum = self.add(&base, b)?.0;
        for j in 0..base.len() {
            base[j] = self.choice(adjust, sum[j], base[j])?;
        }
        Ok(base)
    }

    fn word_operation(
        &mut self,
        kind: BvOp,
        width: usize,
        words: &[Vec<RefLit>],
    ) -> Result<Vec<RefLit>, WorkError> {
        let a = &words[0];
        Ok(match kind {
            BvOp::Not
            | BvOp::And
            | BvOp::Or
            | BvOp::Xor
            | BvOp::Nand
            | BvOp::Nor
            | BvOp::Xnor
            | BvOp::Comp
            | BvOp::Concat
            | BvOp::Extract
            | BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => unreachable!("dispatched with parameters"),
            BvOp::Neg => {
                let zero = self.work.filled(width, self.falsity())?;
                self.subtract(&zero, a)?.0
            }
            BvOp::Add => self.add(a, &words[1])?.0,
            BvOp::Sub => self.subtract(a, &words[1])?.0,
            BvOp::Mul => self.multiply_columns(a, &words[1], width)?,
            BvOp::MulUOv => {
                let product = self.full_multiply(a, &words[1])?;
                let mut over = self.falsity();
                for &bit in &product[width..2 * width] {
                    over = self.or(over, bit)?;
                }
                {
                    let result = over;
                    self.work.filled(1, result)?
                }
            }
            BvOp::MulSOv => {
                let doubled = width
                    .checked_mul(2)
                    .ok_or_else(|| self.work.memory_error())?;
                self.work.reserve(doubled)?;
                let mut ax = self.work.copy(a)?;
                let mut by = self.work.copy(&words[1])?;
                self.work.grow(&mut ax, width)?;
                self.work.grow(&mut by, width)?;
                ax.resize(doubled, a[width - 1]);
                by.resize(doubled, words[1][width - 1]);
                let product = self.full_multiply(&ax, &by)?;
                let sign = product[width - 1];
                let mut over = self.falsity();
                for &bit in &product[width..2 * width] {
                    let differs = self.xor(bit, sign)?;
                    over = self.or(over, differs)?;
                }
                {
                    let result = over;
                    self.work.filled(1, result)?
                }
            }
            BvOp::DivSOv => {
                let mut minimum = self.work.filled(width, self.falsity())?;
                minimum[width - 1] = self.truth();
                let ones = self.work.filled(width, self.truth())?;
                let is_min = self.equal(a, &minimum)?;
                let is_minus_one = self.equal(&words[1], &ones)?;
                {
                    let result = self.and(is_min, is_minus_one)?;
                    self.work.filled(1, result)?
                }
            }
            BvOp::Shl | BvOp::Lshr | BvOp::Ashr => self.shift(kind, a, &words[1])?,
            BvOp::Udiv | BvOp::Urem | BvOp::Sdiv | BvOp::Srem | BvOp::Smod => {
                self.division(kind, a, &words[1])?
            }
            BvOp::NegOv => {
                let mut result = a[width - 1];
                for bit in &a[..width - 1] {
                    result = self.and(result, bit.negate())?;
                }
                {
                    self.work.filled(1, result)?
                }
            }
            BvOp::Distinct => {
                let mut result = self.truth();
                for (i, left) in words.iter().enumerate() {
                    for right in &words[i + 1..] {
                        let different = self.equal(left, right)?.negate();
                        result = self.and(result, different)?;
                    }
                }
                {
                    self.work.filled(1, result)?
                }
            }
            BvOp::Equal => {
                let result = self.equal(a, &words[1])?;
                self.work.filled(1, result)?
            }
            BvOp::Ult | BvOp::SubUOv => {
                let result = self.subtract(a, &words[1])?.1;
                self.work.filled(1, result)?
            }
            BvOp::Ule => {
                let result = self.subtract(&words[1], a)?.1.negate();
                self.work.filled(1, result)?
            }
            BvOp::Ugt => {
                let result = self.subtract(&words[1], a)?.1;
                self.work.filled(1, result)?
            }
            BvOp::Uge => {
                let result = self.subtract(a, &words[1])?.1.negate();
                self.work.filled(1, result)?
            }
            BvOp::Slt => {
                let result = self.signed_less(a, &words[1])?;
                self.work.filled(1, result)?
            }
            BvOp::Sle => {
                let result = self.signed_less(&words[1], a)?.negate();
                self.work.filled(1, result)?
            }
            BvOp::Sgt => {
                let result = self.signed_less(&words[1], a)?;
                self.work.filled(1, result)?
            }
            BvOp::Sge => {
                let result = self.signed_less(a, &words[1])?.negate();
                self.work.filled(1, result)?
            }
            BvOp::AddUOv => {
                let result = self.add(a, &words[1])?.1;
                self.work.filled(1, result)?
            }
            BvOp::AddSOv | BvOp::SubSOv => {
                let b = &words[1];
                let sign_result = if kind == BvOp::AddSOv {
                    self.add(a, b)?.0[width - 1]
                } else {
                    self.subtract(a, b)?.0[width - 1]
                };
                let sign_a = a[width - 1];
                let sign_b = b[width - 1];
                let zero = self.falsity();
                let (negative, positive) = if kind == BvOp::AddSOv {
                    (
                        self.choice(sign_b, sign_result.negate(), zero)?,
                        self.choice(sign_b, zero, sign_result)?,
                    )
                } else {
                    (
                        self.choice(sign_b, zero, sign_result.negate())?,
                        self.choice(sign_b, sign_result, zero)?,
                    )
                };
                {
                    let result = self.choice(sign_a, negative, positive)?;
                    self.work.filled(1, result)?
                }
            }
        })
    }

    fn shape_operation(
        &mut self,
        operation: BvParameterizedOperation,
        width: usize,
        operands: &[Vec<RefLit>],
    ) -> Result<Vec<RefLit>, WorkError> {
        let BvOpKind::Bv(kind) = operation.kind else {
            unreachable!("word operation")
        };
        let a = &operands[0];
        if kind == BvOp::Comp {
            let result = self.equal(a, &operands[1])?;
            return self.work.filled(1, result);
        }
        let result_width = operation
            .result_width(
                u32::try_from(width).expect("validated width fits u32"),
                u32::try_from(operands.get(1).map_or(width, Vec::len))
                    .expect("validated second width fits u32"),
            )
            .expect("validated derived width");
        let result_width =
            usize::try_from(result_width).expect("validated result width fits usize");
        let mut results = self.work.vector(result_width)?;
        for bit in 0..result_width {
            self.work.step()?;
            let result = match kind {
                BvOp::Not => a[bit].negate(),
                BvOp::And | BvOp::Nand => {
                    let result = self.and(a[bit], operands[1][bit])?;
                    if kind == BvOp::Nand {
                        result.negate()
                    } else {
                        result
                    }
                }
                BvOp::Or | BvOp::Nor => {
                    let result = self.or(a[bit], operands[1][bit])?;
                    if kind == BvOp::Nor {
                        result.negate()
                    } else {
                        result
                    }
                }
                BvOp::Xor | BvOp::Xnor => {
                    let result = self.xor(a[bit], operands[1][bit])?;
                    if kind == BvOp::Xnor {
                        result.negate()
                    } else {
                        result
                    }
                }
                BvOp::Concat => {
                    let b = &operands[1];
                    if bit < b.len() {
                        b[bit]
                    } else {
                        a[bit - b.len()]
                    }
                }
                BvOp::Extract => {
                    let BvParameter::Extract { low, .. } = operation.parameter else {
                        unreachable!("validated extract")
                    };
                    a[usize::try_from(low).expect("validated index fits usize") + bit]
                }
                BvOp::Repeat => a[bit % width],
                BvOp::ZeroExtend => {
                    if bit < width {
                        a[bit]
                    } else {
                        self.falsity()
                    }
                }
                BvOp::SignExtend => a[bit.min(width - 1)],
                BvOp::RotateLeft => {
                    let shift =
                        usize::try_from(operation.count()).expect("u32 count fits usize") % width;
                    let source = if bit >= shift {
                        bit - shift
                    } else {
                        width - (shift - bit)
                    };
                    a[source]
                }
                BvOp::RotateRight => {
                    let shift =
                        usize::try_from(operation.count()).expect("u32 count fits usize") % width;
                    let source = if bit < width - shift {
                        bit + shift
                    } else {
                        bit - (width - shift)
                    };
                    a[source]
                }
                _ => unreachable!("shape or bitwise operation"),
            };
            results.push(result);
        }
        Ok(results)
    }

    fn finish(self, mut results: Vec<RefLit>) -> Result<Reference, WorkError> {
        let mut reachable = self.work.filled(self.nodes.len(), false)?;
        let mut pending = self.work.vector(results.len())?;
        for (index, lit) in results.iter().enumerate() {
            if index.is_multiple_of(super::bitblast_work::POLL_INTERVAL) {
                self.work.poll()?;
            }
            pending.push(lit.node);
        }
        while let Some(node) = pending.pop() {
            self.work.step()?;
            if reachable[node] {
                continue;
            }
            reachable[node] = true;
            if let Node::And(left, right) = self.nodes[node] {
                self.work.grow(&mut pending, 2)?;
                pending.extend([left.node, right.node]);
            }
        }
        let mut remap = self.work.filled(self.nodes.len(), 0)?;
        let mut nodes = self.work.vector(self.nodes.len())?;
        for (index, &node) in self.nodes.iter().enumerate() {
            self.work.step()?;
            if !reachable[index] {
                continue;
            }
            remap[index] = nodes.len();
            nodes.push(match node {
                Node::And(left, right) => Node::And(
                    RefLit {
                        node: remap[left.node],
                        ..left
                    },
                    RefLit {
                        node: remap[right.node],
                        ..right
                    },
                ),
                leaf => leaf,
            });
        }
        for (index, lit) in results.iter_mut().enumerate() {
            if index.is_multiple_of(super::bitblast_work::POLL_INTERVAL) {
                self.work.poll()?;
            }
            lit.node = remap[lit.node];
        }
        self.work.poll()?;
        Ok(Reference { nodes, results })
    }
}

#[cfg(test)]
#[path = "bitblast_reference_tests.rs"]
mod tests;

#[cfg(test)]
pub(crate) fn reference_size(
    operation: BvOperation,
    width: usize,
    lengths: &[usize],
) -> (usize, usize) {
    let reference = Reference::build(operation, width, lengths).unwrap();
    (
        reference.nodes.len(),
        reference
            .nodes
            .iter()
            .filter(|node| matches!(node, Node::And(_, _)))
            .count(),
    )
}
