//! The independent first-layer check: a lowered gate cone is accepted only when
//! it computes the fixed-width bit-vector operation its record names. The check
//! reads an already accepted payload, evaluates the payload's wires with plain
//! integers over every assignment of distinct operand wires, and compares bits against
//! this module's own meaning of the named operation. It never calls the producer
//! and imports nothing from the engine.

use super::bitblast::{AcceptedBitBlast, BitBlast, BitRoot, BitWire, WireLit};
use std::sync::Arc;

/// The internal width bound this check honors; a width above it is a typed
/// refusal, not a silent pass.
pub(crate) const BV_WIDTH_BOUND: u32 = 4;

/// Caps exhaustive checking at 65,536 assignments, including variadic connectives.
pub(crate) const BV_OPERAND_WIRE_BOUND: usize = 16;

/// One of the fixed-width word or predicate operations a record names; the
/// closed set of the reference table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvOp {
    /// Two's-complement negation, a word result.
    Neg,
    /// Negation overflow: the operand is the minimum signed value.
    NegOv,
    /// Modular addition, a word result.
    Add,
    /// Modular subtraction, a word result.
    Sub,
    /// Modular multiplication, a word result.
    Mul,
    /// Unsigned addition overflow.
    AddUOv,
    /// Signed addition overflow.
    AddSOv,
    /// Unsigned subtraction overflow.
    SubUOv,
    /// Signed subtraction overflow.
    SubSOv,
    /// Unsigned multiplication overflow.
    MulUOv,
    /// Signed multiplication overflow.
    MulSOv,
    /// Signed division overflow: the minimum divided by minus one.
    DivSOv,
    /// Unsigned less-than.
    Ult,
    /// Unsigned less-or-equal.
    Ule,
    /// Unsigned greater-than.
    Ugt,
    /// Unsigned greater-or-equal.
    Uge,
    /// Signed less-than.
    Slt,
    /// Signed less-or-equal.
    Sle,
    /// Signed greater-than.
    Sgt,
    /// Signed greater-or-equal.
    Sge,
    /// Bitwise equality.
    Equal,
    /// Pairwise distinctness of two to three words.
    Distinct,
    /// Logical left shift, with amounts at least the width producing zero.
    Shl,
    /// Logical right shift, with amounts at least the width producing zero.
    Lshr,
    /// Arithmetic right shift, filling with the original sign bit.
    Ashr,
    /// Unsigned quotient, with zero divisor producing all ones.
    Udiv,
    /// Unsigned remainder, with zero divisor preserving the dividend.
    Urem,
    /// Signed quotient truncated toward zero.
    Sdiv,
    /// Signed remainder with the dividend's sign.
    Srem,
    /// Signed modulus with the divisor's sign.
    Smod,
    Not,
    And,
    Or,
    Xor,
    Nand,
    Nor,
    Xnor,
    Comp,
    Concat,
    Extract,
    Repeat,
    ZeroExtend,
    SignExtend,
    RotateLeft,
    RotateRight,
}

impl BvOp {
    pub(super) fn shape_or_bitwise(self) -> bool {
        matches!(
            self,
            Self::Not
                | Self::And
                | Self::Or
                | Self::Xor
                | Self::Nand
                | Self::Nor
                | Self::Xnor
                | Self::Comp
                | Self::Concat
                | Self::Extract
                | Self::Repeat
                | Self::ZeroExtend
                | Self::SignExtend
                | Self::RotateLeft
                | Self::RotateRight
        )
    }

    /// The operand word count range the operation takes: the inclusive (min, max).
    fn operand_arity(self) -> (usize, usize) {
        match self {
            BvOp::Neg
            | BvOp::NegOv
            | BvOp::Not
            | BvOp::Extract
            | BvOp::Repeat
            | BvOp::ZeroExtend
            | BvOp::SignExtend
            | BvOp::RotateLeft
            | BvOp::RotateRight => (1, 1),
            BvOp::Distinct => (2, 3),
            _ => (2, 2),
        }
    }

    /// True when the operation's result is a word, not a predicate.
    pub(crate) fn word_result(self) -> bool {
        matches!(
            self,
            BvOp::Neg
                | BvOp::Add
                | BvOp::Sub
                | BvOp::Mul
                | BvOp::Shl
                | BvOp::Lshr
                | BvOp::Ashr
                | BvOp::Udiv
                | BvOp::Urem
                | BvOp::Sdiv
                | BvOp::Srem
                | BvOp::Smod
                | BvOp::Not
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
                | BvOp::RotateRight
        )
    }
}

/// SMT-LIB Core meanings extend the word table; extraction selects one bit.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvOpKind {
    Bv(BvOp),
    /// Core: not returns true exactly when its Boolean argument is false.
    Not,
    /// Core: and returns true exactly when all its Boolean arguments are true.
    And,
    /// Core: or returns true exactly when at least one Boolean argument is true.
    Or,
    /// Core: binary xor returns true exactly when its arguments differ.
    Xor,
    /// Core: binary implication returns false exactly for true implying false.
    Implies,
    /// Core: ite returns its second argument when the condition is true, otherwise its third.
    Ite,
    /// Bit-vector extraction at equal indices selects that bit; bit zero is least significant.
    Bit,
}

impl BvOpKind {
    pub(super) fn operand_arity(self) -> (usize, usize) {
        match self {
            Self::Bv(op) => op.operand_arity(),
            Self::Not | Self::Bit => (1, 1),
            Self::And | Self::Or => (2, usize::MAX),
            Self::Ite => (3, 3),
            Self::Xor | Self::Implies => (2, 2),
        }
    }

    pub(crate) fn word_result(self) -> bool {
        matches!(self, Self::Bv(op) if op.word_result())
    }
}

/// The operation's result reference: a word, a list of signed bit references
/// least significant first, or a single predicate bit.
#[derive(Clone, Eq, PartialEq)]
pub(crate) enum BvResult<B = WireLit> {
    Word(Vec<B>),
    Predicate(B),
}

/// The operation kind and its optional selected-bit index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BvOperation {
    pub(crate) kind: BvOpKind,
    pub(crate) bit_index: Option<u32>,
}

impl From<BvOp> for BvOperation {
    fn from(kind: BvOp) -> Self {
        Self {
            kind: BvOpKind::Bv(kind),
            bit_index: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum BvParameter {
    None,
    Bit(u32),
    Extract { high: u32, low: u32 },
    Count(u32),
}

impl BvParameter {
    pub(crate) fn bit(value: u64) -> Result<Self, BvOpError> {
        Ok(Self::Bit(Self::checked(value)?))
    }

    pub(crate) fn count(value: u64) -> Result<Self, BvOpError> {
        Ok(Self::Count(Self::checked(value)?))
    }

    pub(crate) fn extract(high: u64, low: u64) -> Result<Self, BvOpError> {
        Ok(Self::Extract {
            high: Self::checked(high)?,
            low: Self::checked(low)?,
        })
    }

    fn checked(value: u64) -> Result<u32, BvOpError> {
        u32::try_from(value).map_err(|_| BvOpError::ParameterTooLarge { value })
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct BvParameterizedOperation {
    pub(crate) kind: BvOpKind,
    pub(crate) parameter: BvParameter,
}

impl From<BvOp> for BvParameterizedOperation {
    fn from(kind: BvOp) -> Self {
        Self {
            kind: BvOpKind::Bv(kind),
            parameter: BvParameter::None,
        }
    }
}

impl From<BvOperation> for BvParameterizedOperation {
    fn from(operation: BvOperation) -> Self {
        Self {
            kind: operation.kind,
            parameter: operation
                .bit_index
                .map_or(BvParameter::None, BvParameter::Bit),
        }
    }
}

impl BvParameterizedOperation {
    pub(super) fn selected_bit(self) -> u32 {
        let BvParameter::Bit(bit) = self.parameter else {
            unreachable!("validated selected bit")
        };
        bit
    }

    pub(super) fn count(self) -> u32 {
        let BvParameter::Count(count) = self.parameter else {
            unreachable!("validated count")
        };
        count
    }

    pub(super) fn result_width(self, width: u32, second_width: u32) -> Result<u32, BvOpError> {
        match (self.kind, self.parameter) {
            (BvOpKind::Bit, BvParameter::Bit(index)) if index < width => Ok(1),
            (BvOpKind::Bit, parameter) => Err(BvOpError::BitIndex {
                index: if let BvParameter::Bit(index) = parameter {
                    Some(index)
                } else {
                    None
                },
                width,
            }),
            (BvOpKind::Bv(BvOp::Extract), BvParameter::Extract { high, low }) => {
                if low > high || high >= width {
                    return Err(BvOpError::ExtractRange { high, low, width });
                }
                high.checked_sub(low)
                    .and_then(|n| n.checked_add(1))
                    .ok_or(BvOpError::DerivedWidthTooLarge)
            }
            (BvOpKind::Bv(BvOp::Repeat), BvParameter::Count(count)) => {
                if count == 0 {
                    return Err(BvOpError::RepeatZero);
                }
                width
                    .checked_mul(count)
                    .ok_or(BvOpError::DerivedWidthTooLarge)
            }
            (BvOpKind::Bv(BvOp::ZeroExtend | BvOp::SignExtend), BvParameter::Count(count)) => width
                .checked_add(count)
                .ok_or(BvOpError::DerivedWidthTooLarge),
            (BvOpKind::Bv(BvOp::RotateLeft | BvOp::RotateRight), BvParameter::Count(_)) => {
                Ok(width)
            }
            (
                BvOpKind::Bv(
                    BvOp::Extract
                    | BvOp::Repeat
                    | BvOp::ZeroExtend
                    | BvOp::SignExtend
                    | BvOp::RotateLeft
                    | BvOp::RotateRight,
                ),
                parameter,
            ) => Err(BvOpError::ParameterVariant {
                kind: self.kind,
                parameter,
            }),
            (_, BvParameter::Bit(index)) => Err(BvOpError::BitIndex {
                index: Some(index),
                width,
            }),
            (_, BvParameter::None) => match self.kind {
                BvOpKind::Bv(BvOp::Concat) => width
                    .checked_add(second_width)
                    .ok_or(BvOpError::DerivedWidthTooLarge),
                BvOpKind::Bv(BvOp::Comp) => Ok(1),
                _ if self.kind.word_result() || self.kind == BvOpKind::Ite => Ok(width),
                _ => Ok(1),
            },
            (_, parameter) => Err(BvOpError::ParameterVariant {
                kind: self.kind,
                parameter,
            }),
        }
    }
}

pub(super) fn validate_shape<I, B, O, E>(
    record: &BvOpRecord<I, B, O>,
    mut operand_step: impl FnMut() -> Result<(), E>,
) -> Result<u32, E>
where
    O: Copy + Into<BvParameterizedOperation>,
    E: From<BvOpError>,
{
    let operation = record.op.into();
    if record.width == 0 {
        return Err(BvOpError::WidthEmpty.into());
    }
    let (min, max) = operation.kind.operand_arity();
    if record.operands.len() < min || record.operands.len() > max {
        return Err(BvOpError::ArityMismatch {
            expected: min,
            got: record.operands.len(),
        }
        .into());
    }
    let boolean = matches!(
        operation.kind,
        BvOpKind::Not | BvOpKind::And | BvOpKind::Or | BvOpKind::Xor | BvOpKind::Implies
    );
    if boolean && record.width != 1 {
        return Err(BvOpError::BooleanWidth {
            width: record.width,
        }
        .into());
    }
    let mut second_width = record.width;
    for (operand_index, operand) in record.operands.iter().enumerate() {
        operand_step()?;
        let got = u32::try_from(operand.len()).map_err(|_| BvOpError::WidthDoesNotFit {
            width: operand.len(),
        })?;
        let expected = if operation.kind == BvOpKind::Ite && operand_index == 0 {
            1
        } else {
            record.width
        };
        if operation.kind == BvOpKind::Bv(BvOp::Concat) && operand_index == 1 {
            if got == 0 {
                return Err(BvOpError::WidthEmpty.into());
            }
            second_width = got;
        } else if got != expected {
            let operand =
                u32::try_from(operand_index).map_err(|_| BvOpError::RecordIndexTooLarge {
                    index: operand_index,
                })?;
            return Err(BvOpError::OperandLength {
                operand,
                expected,
                got,
            }
            .into());
        }
    }
    let result_width = operation.result_width(record.width, second_width)?;
    let got_word = matches!(record.result, BvResult::Word(_));
    let expected_word = if operation.kind == BvOpKind::Ite {
        record.width > 1 || got_word
    } else {
        operation.kind.word_result()
    };
    if got_word != expected_word {
        return Err(BvOpError::ResultShape {
            expected_word,
            got_word,
        }
        .into());
    }
    if let BvResult::Word(bits) = &record.result {
        let got = u32::try_from(bits.len())
            .map_err(|_| BvOpError::WidthDoesNotFit { width: bits.len() })?;
        if got != result_width {
            return Err(BvOpError::ResultLength {
                expected: result_width,
                got,
            }
            .into());
        }
    }
    Ok(result_width)
}

impl From<WireLit> for BitRoot {
    fn from(lit: WireLit) -> Self {
        Self::Wire(lit)
    }
}

/// The neutral operation record: which operation a lowered cone claims, the
/// width, constant or signed operand bits least significant first, and result.
/// Conditional operands have lengths one, width, width; the operation carries
/// the selected-bit parameter. `ident` is opaque and carried through unchanged.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct BvOpRecord<I, B = WireLit, O = BvOp> {
    pub(crate) op: O,
    pub(crate) width: u32,
    pub(crate) operands: Vec<Vec<B>>,
    pub(crate) result: BvResult<B>,
    pub(crate) ident: I,
}

/// A typed first-layer rejection; the variant names the first defect.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BvOpError {
    /// The width is zero.
    WidthEmpty,
    /// The width exceeds the internal bound.
    WidthTooLarge {
        width: u32,
    },
    /// The operand word count differs from the operation's arity.
    ArityMismatch {
        expected: usize,
        got: usize,
    },
    /// An operand word's bit count is not the width.
    OperandLength {
        operand: u32,
        expected: u32,
        got: u32,
    },
    /// The result shape differs from the operation's word-or-predicate kind.
    ResultShape {
        expected_word: bool,
        got_word: bool,
    },
    /// The word result's bit count is not the width.
    ResultLength {
        expected: u32,
        got: u32,
    },
    /// An operand bit references a wire beyond the payload.
    OperandOutOfWires {
        operand: u32,
        bit: u32,
        target: u32,
    },
    /// A result bit references a wire beyond the payload.
    ResultOutOfWires {
        bit: u32,
        target: u32,
    },
    /// A Boolean connective has a non-Boolean width.
    BooleanWidth {
        width: u32,
    },
    /// The selected-bit parameter is missing, extraneous, or out of range.
    BitIndex {
        index: Option<u32>,
        width: u32,
    },
    /// The operand cut exceeds the exhaustive-check budget.
    TooManyOperandWires {
        count: usize,
    },
    /// A result cone depends on an input wire the operands do not cover.
    InputOutsideOperands {
        wire: u32,
    },
    /// A word result bit differs from the meaning at the named operand values.
    WordMismatch {
        operands: Vec<u64>,
        operand_count: usize,
        bit: u32,
    },
    /// The predicate differs from the meaning at the named operand values.
    PredicateMismatch {
        operands: Vec<u64>,
        operand_count: usize,
    },
    ParameterTooLarge {
        value: u64,
    },
    ParameterVariant {
        kind: BvOpKind,
        parameter: BvParameter,
    },
    ExtractRange {
        high: u32,
        low: u32,
        width: u32,
    },
    RepeatZero,
    DerivedWidthTooLarge,
    WidthDoesNotFit {
        width: usize,
    },
    RecordIndexTooLarge {
        index: usize,
    },
}

/// The token of one accepted operation record, minted only by the check. It is
/// bound to the accepted payload it was checked against and to the record.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct AcceptedBvOp<I, B = WireLit, O = BvOp> {
    record: BvOpRecord<I, B, O>,
    payload: Arc<BitBlast<I>>,
    pub(crate) independent_wires: Vec<u32>,
    pub(crate) dependent_wires: Vec<u32>,
    pub(crate) assignments: u64,
}

impl<I: Clone + Eq, B: Clone + Eq, O: Clone + Eq> AcceptedBvOp<I, B, O> {
    fn accept(
        record: &BvOpRecord<I, B, O>,
        payload: &AcceptedBitBlast<I>,
        independent_wires: Vec<u32>,
        dependent_wires: Vec<u32>,
        assignments: u64,
    ) -> Self {
        Self {
            record: record.clone(),
            payload: payload.snapshot(),
            independent_wires,
            dependent_wires,
            assignments,
        }
    }

    /// True only when both the payload and the record are the accepted ones.
    pub(crate) fn matches(
        &self,
        payload: &AcceptedBitBlast<I>,
        record: &BvOpRecord<I, B, O>,
    ) -> bool {
        payload.matches_snapshot(&self.payload) && self.record == *record
    }
}

/// Proves the named meaning over all independent operand-wire assignments,
/// restoring dependent cut wires from their gate definitions on demand.
/// The checker derives dependence by walking each cut gate's children, stopping
/// at other cut wires: a gate is dependent if no foreign primary input is reached.
/// Wires have no constants; constants exist only as operand or result roots.
/// AcceptedBitBlast establishes acyclicity through bitblast::find_cycle.
/// For any primary-input assignment, its independent-wire values are enumerated.
/// Induction on that DAG shows each dependent wire's evaluated definition has
/// its real value. The checked operand and result words are then the real words.
/// Free independent gates add assignments and cannot omit any real assignment.
/// Memo values are cleared per assignment; literal signs apply after evaluation.
/// Result descent refuses foreign primary inputs, stopping at the operand cut.
/// This sound refusal can reject correct circuits simplified beyond that cut.
/// The compiler must build each operation over its operand words.
/// Does not vouch for operator, width, or index against the source, operand words
/// against source children, opaque identity, or any width above the bound.
pub(crate) fn check_bv_op<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
) -> Result<AcceptedBvOp<I, B, O>, BvOpError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    check_bv_op_with(token, record, &mut CutScratch::default())
}

/// The same check with marks reused across records, so one record costs its own
/// cone rather than the payload's wire count.
pub(crate) fn check_bv_op_with<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    scratch: &mut CutScratch,
) -> Result<AcceptedBvOp<I, B, O>, BvOpError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    let payload = token.payload();
    let wires = &payload.wires;
    let op = record.op.into();
    if record.width == 0 {
        return Err(BvOpError::WidthEmpty);
    }
    if record.width > BV_WIDTH_BOUND {
        return Err(BvOpError::WidthTooLarge {
            width: record.width,
        });
    }
    let result_width = validate_shape(record, || Ok::<(), BvOpError>(()))?;
    for operand in &record.operands {
        let operand_width = u32::try_from(operand.len()).expect("validated operand width");
        if operand_width > BV_WIDTH_BOUND {
            return Err(BvOpError::WidthTooLarge {
                width: operand_width,
            });
        }
    }
    if result_width > BV_WIDTH_BOUND {
        return Err(BvOpError::WidthTooLarge {
            width: result_width,
        });
    }
    let CutScratch {
        cuts,
        seen,
        memo,
        work,
    } = scratch;
    cuts.reset(wires.len());
    let mut operand_wires = Vec::new();
    for (oi, operand) in record.operands.iter().enumerate() {
        for (bi, &bit) in operand.iter().enumerate() {
            if let BitRoot::Wire(lit) = bit.into() {
                if lit.wire as usize >= wires.len() {
                    return Err(BvOpError::OperandOutOfWires {
                        operand: oi as u32,
                        bit: bi as u32,
                        target: lit.wire,
                    });
                }
                if cuts.insert(lit.wire) {
                    operand_wires.push(lit.wire);
                }
            }
        }
    }
    // Both the explicit cut budget and checked shift precede any assignment shift.
    assignment_count(operand_wires.len())?;
    operand_wires.sort_unstable();
    let (independent_wires, dependent_wires) =
        classify_cut_wires(wires, &operand_wires, &cuts.marked, seen);
    let assignments = assignment_count(independent_wires.len())?;
    let got_word = matches!(record.result, BvResult::Word(_));
    let result_bits: Vec<BitRoot> = match &record.result {
        BvResult::Word(bits) => bits.iter().map(|&bit| bit.into()).collect(),
        BvResult::Predicate(bit) => vec![(*bit).into()],
    };
    let mut result_wires = Vec::new();
    for (bi, bit) in result_bits.iter().enumerate() {
        if let BitRoot::Wire(lit) = bit {
            if lit.wire as usize >= wires.len() {
                return Err(BvOpError::ResultOutOfWires {
                    bit: bi as u32,
                    target: lit.wire,
                });
            }
            result_wires.push(lit.wire);
        }
    }
    if let Some(wire) = foreign_input(wires, &result_wires, &cuts.marked, seen) {
        return Err(BvOpError::InputOutsideOperands { wire });
    }
    let mut operand_values = vec![0u64; record.operands.len()];
    let lengths: Vec<_> = record.operands.iter().map(Vec::len).collect();
    for count in 0..assignments {
        memo.reset(wires.len());
        for (i, &wire) in independent_wires.iter().enumerate() {
            memo.set(wire, ((count >> i) & 1) == 1);
        }
        operand_values.fill(0);
        for (oi, operand) in record.operands.iter().enumerate() {
            for (bi, &bit) in operand.iter().enumerate() {
                if root_value(wires, memo, work, bit.into()) {
                    operand_values[oi] |= 1u64 << bi;
                }
            }
        }
        let expected = parameterized_meaning(op, record.width, &lengths, &operand_values);
        for (bi, &bit) in result_bits.iter().enumerate() {
            if root_value(wires, memo, work, bit) != ((expected >> bi) & 1 == 1) {
                return Err(if got_word {
                    BvOpError::WordMismatch {
                        operands: operand_values,
                        operand_count: record.operands.len(),
                        bit: bi as u32,
                    }
                } else {
                    BvOpError::PredicateMismatch {
                        operands: operand_values,
                        operand_count: record.operands.len(),
                    }
                });
            }
        }
    }
    Ok(AcceptedBvOp::accept(
        record,
        token,
        independent_wires,
        dependent_wires,
        assignments,
    ))
}

fn assignment_count(count: usize) -> Result<u64, BvOpError> {
    if count > BV_OPERAND_WIRE_BOUND {
        return Err(BvOpError::TooManyOperandWires { count });
    }
    1u64.checked_shl(count as u32)
        .ok_or(BvOpError::TooManyOperandWires { count })
}

/// The signed value of an unsigned word: the top bit is the sign.
fn signed_value(x: u64, width: u32) -> i64 {
    if x >= (1u64 << (width - 1)) {
        (x as i64) - (1i64 << width)
    } else {
        x as i64
    }
}

/// The word result of a word operation on unsigned operand values, reduced
/// modulo the width's power.
fn meaning_value(op: BvOp, width: u32, operands: &[u64]) -> u64 {
    let mask = (1u64 << width) - 1;
    let a = operands[0];
    let exact = match op {
        BvOp::Neg => a.wrapping_neg(),
        BvOp::Add => a + operands[1],
        BvOp::Sub => a.wrapping_sub(operands[1]),
        BvOp::Mul => a * operands[1],
        BvOp::Udiv => unsigned_division(a, operands[1], mask).0,
        BvOp::Urem => unsigned_division(a, operands[1], mask).1,
        BvOp::Sdiv | BvOp::Srem | BvOp::Smod => {
            let b = operands[1];
            let negative_a = a & (1u64 << (width - 1)) != 0;
            let negative_b = b & (1u64 << (width - 1)) != 0;
            let abs_a = if negative_a {
                a.wrapping_neg() & mask
            } else {
                a
            };
            let abs_b = if negative_b {
                b.wrapping_neg() & mask
            } else {
                b
            };
            let (quotient, remainder) = unsigned_division(abs_a, abs_b, mask);
            if op == BvOp::Sdiv {
                if negative_a != negative_b {
                    quotient.wrapping_neg()
                } else {
                    quotient
                }
            } else {
                let base = if negative_a {
                    remainder.wrapping_neg()
                } else {
                    remainder
                };
                if op == BvOp::Smod && negative_a != negative_b && remainder != 0 {
                    base.wrapping_add(b)
                } else {
                    base
                }
            }
        }
        BvOp::Shl | BvOp::Lshr | BvOp::Ashr => {
            let amount = operands[1];
            if amount >= u64::from(width) {
                if op == BvOp::Ashr && a & (1u64 << (width - 1)) != 0 {
                    mask
                } else {
                    0
                }
            } else {
                match op {
                    BvOp::Shl => a << amount,
                    BvOp::Lshr => a >> amount,
                    BvOp::Ashr => {
                        u64::from_ne_bytes((signed_value(a, width) >> amount).to_ne_bytes())
                    }
                    _ => unreachable!("shift kind"),
                }
            }
        }
        _ => panic!("a word meaning was requested for a predicate operation"),
    };
    exact & mask
}

fn unsigned_division(a: u64, b: u64, mask: u64) -> (u64, u64) {
    if b == 0 {
        (mask, a)
    } else {
        (a / b, a % b)
    }
}

/// The predicate result of a predicate operation on unsigned operand values.
fn meaning_predicate(op: BvOp, width: u32, operands: &[u64]) -> bool {
    let mask = (1u64 << width) - 1;
    let min = 1u64 << (width - 1);
    let a = operands[0];
    let b = operands.get(1).copied().unwrap_or(0);
    let sa = signed_value(a, width);
    let sb = signed_value(b, width);
    match op {
        BvOp::NegOv => a == min,
        BvOp::AddUOv => a + b > mask,
        BvOp::AddSOv => {
            let sr = signed_value((a + b) & mask, width);
            (sa < 0 && sb < 0 && sr >= 0) || (sa >= 0 && sb >= 0 && sr < 0)
        }
        BvOp::SubUOv => a < b,
        BvOp::SubSOv => {
            let sr = signed_value(a.wrapping_sub(b) & mask, width);
            (sa >= 0 && sb < 0 && sr < 0) || (sa < 0 && sb >= 0 && sr >= 0)
        }
        BvOp::MulUOv => a * b > mask,
        BvOp::MulSOv => sa * sb < -(min as i64) || sa * sb >= min as i64,
        BvOp::DivSOv => a == min && b == mask,
        BvOp::Ult => a < b,
        BvOp::Ule => a <= b,
        BvOp::Ugt => a > b,
        BvOp::Uge => a >= b,
        BvOp::Slt => sa < sb,
        BvOp::Sle => sa <= sb,
        BvOp::Sgt => sa > sb,
        BvOp::Sge => sa >= sb,
        BvOp::Equal => a == b,
        BvOp::Distinct => {
            for i in 0..operands.len() {
                for j in (i + 1)..operands.len() {
                    if operands[i] == operands[j] {
                        return false;
                    }
                }
            }
            true
        }
        _ => panic!("a predicate meaning was requested for a word operation"),
    }
}

/// The reference value of an operation at a width on unsigned operand values:
/// the word result for word operations, and zero or one for predicates.
fn meaning(op: BvOp, width: u32, operands: &[u64]) -> u64 {
    if op.word_result() {
        meaning_value(op, width, operands)
    } else {
        u64::from(meaning_predicate(op, width, operands))
    }
}

pub(super) fn parameterized_meaning(
    operation: BvParameterizedOperation,
    width: u32,
    lengths: &[usize],
    operands: &[u64],
) -> u64 {
    let a = operands[0];
    let mask = (1u64 << width) - 1;
    match operation.kind {
        BvOpKind::Bit => (a >> operation.selected_bit()) & 1,
        BvOpKind::Ite => operands[if a != 0 { 1 } else { 2 }],
        BvOpKind::Bv(kind) => match kind {
            BvOp::Not => (!a) & mask,
            BvOp::And => a & operands[1],
            BvOp::Or => a | operands[1],
            BvOp::Xor => a ^ operands[1],
            BvOp::Nand => (!(a & operands[1])) & mask,
            BvOp::Nor => (!(a | operands[1])) & mask,
            BvOp::Xnor => (!(a ^ operands[1])) & mask,
            BvOp::Comp => u64::from(a == operands[1]),
            BvOp::Concat => (a << lengths[1]) | operands[1],
            BvOp::Extract => {
                let BvParameter::Extract { high, low } = operation.parameter else {
                    unreachable!("validated extract")
                };
                (a >> low) & ((1u64 << (high - low + 1)) - 1)
            }
            BvOp::Repeat => {
                let mut result = 0;
                for copy in 0..operation.count() {
                    result |= a << (copy * width);
                }
                result
            }
            BvOp::ZeroExtend => a,
            BvOp::SignExtend => {
                if a & (1u64 << (width - 1)) == 0 {
                    a
                } else {
                    a | (((1u64 << operation.count()) - 1) << width)
                }
            }
            BvOp::RotateLeft | BvOp::RotateRight => {
                let count = operation.count() % width;
                if count == 0 {
                    return a;
                }
                if kind == BvOp::RotateLeft {
                    ((a << count) | (a >> (width - count))) & mask
                } else {
                    ((a >> count) | (a << (width - count))) & mask
                }
            }
            _ => operation_meaning(operation.kind, width, operands),
        },
        _ => operation_meaning(operation.kind, width, operands),
    }
}

pub(super) fn operation_meaning(op: BvOpKind, width: u32, operands: &[u64]) -> u64 {
    match op {
        BvOpKind::Bv(op) => meaning(op, width, operands),
        BvOpKind::Not => u64::from(operands[0] == 0),
        BvOpKind::And => u64::from(operands.iter().all(|&v| v != 0)),
        BvOpKind::Or => u64::from(operands.iter().any(|&v| v != 0)),
        BvOpKind::Xor => u64::from((operands[0] != 0) != (operands[1] != 0)),
        BvOpKind::Implies => u64::from(operands[0] == 0 || operands[1] != 0),
        BvOpKind::Ite | BvOpKind::Bit => unreachable!("handled with the record shape and index"),
    }
}

/// Wire-indexed marks and values that remember which entries they set, so a reset
/// costs the entries one record touched rather than the payload's wire count.
#[derive(Default)]
pub(crate) struct CutScratch {
    cuts: WireMarks,
    seen: WireMarks,
    memo: WireMemo,
    work: Vec<(u32, bool)>,
}

#[derive(Default)]
struct WireMarks {
    marked: Vec<bool>,
    set: Vec<u32>,
}

impl WireMarks {
    /// Clears every mark and covers `len` wires.
    fn reset(&mut self, len: usize) {
        for wire in self.set.drain(..) {
            self.marked[wire as usize] = false;
        }
        if self.marked.len() < len {
            self.marked.resize(len, false);
        }
    }

    /// Marks a wire; true when it was unmarked.
    fn insert(&mut self, wire: u32) -> bool {
        let mark = &mut self.marked[wire as usize];
        if *mark {
            return false;
        }
        *mark = true;
        self.set.push(wire);
        true
    }
}

#[derive(Default)]
struct WireMemo {
    values: Vec<Option<bool>>,
    set: Vec<u32>,
}

impl WireMemo {
    /// Forgets every value and covers `len` wires.
    fn reset(&mut self, len: usize) {
        for wire in self.set.drain(..) {
            self.values[wire as usize] = None;
        }
        if self.values.len() < len {
            self.values.resize(len, None);
        }
    }

    fn get(&self, wire: u32) -> Option<bool> {
        self.values[wire as usize]
    }

    /// Records the value of a wire that has none yet.
    fn set(&mut self, wire: u32, value: bool) {
        self.values[wire as usize] = Some(value);
        self.set.push(wire);
    }
}

/// Starts below each cut gate; acyclicity prevents reaching that gate again.
#[cfg(test)]
fn classify_cut(wires: &[BitWire], cuts: &[bool]) -> (Vec<u32>, Vec<u32>) {
    let cut_wires: Vec<u32> = (0..wires.len())
        .filter(|&wire| cuts[wire])
        .map(|wire| wire as u32)
        .collect();
    classify_cut_wires(wires, &cut_wires, cuts, &mut WireMarks::default())
}

/// Splits the ascending cut wires; starts below each cut gate, and acyclicity
/// prevents reaching that gate again.
fn classify_cut_wires(
    wires: &[BitWire],
    cut_wires: &[u32],
    cuts: &[bool],
    seen: &mut WireMarks,
) -> (Vec<u32>, Vec<u32>) {
    let mut independent = Vec::new();
    let mut dependent = Vec::new();
    for &wire in cut_wires {
        let is_dependent = match wires[wire as usize] {
            BitWire::Input => false,
            BitWire::And(left, right) => {
                foreign_input(wires, &[left.wire, right.wire], cuts, seen).is_none()
            }
        };
        if is_dependent {
            dependent.push(wire);
        } else {
            independent.push(wire);
        }
    }
    (independent, dependent)
}

/// Returns the first primary input reached outside the operand cut.
fn foreign_input(
    wires: &[BitWire],
    result_starts: &[u32],
    cuts: &[bool],
    seen: &mut WireMarks,
) -> Option<u32> {
    seen.reset(wires.len());
    let mut stack = result_starts.to_vec();
    while let Some(wire) = stack.pop() {
        let w = wire as usize;
        if cuts[w] || !seen.insert(wire) {
            continue;
        }
        match wires[w] {
            BitWire::Input => return Some(wire),
            BitWire::And(left, right) => stack.extend([left.wire, right.wire]),
        }
    }
    None
}

/// Evaluates gates after both children, with memoized cut values taking precedence.
fn wire_value(
    wires: &[BitWire],
    memo: &mut WireMemo,
    work: &mut Vec<(u32, bool)>,
    wire: u32,
) -> bool {
    work.push((wire, false));
    while let Some((wire, ready)) = work.pop() {
        if memo.get(wire).is_some() {
            continue;
        }
        match wires[wire as usize] {
            BitWire::Input => unreachable!("foreign inputs were refused before evaluation"),
            BitWire::And(left, right) => {
                if ready {
                    let a = memo.get(left.wire).expect("left evaluated") ^ left.negated;
                    let b = memo.get(right.wire).expect("right evaluated") ^ right.negated;
                    memo.set(wire, a && b);
                } else {
                    work.push((wire, true));
                    work.push((right.wire, false));
                    work.push((left.wire, false));
                }
            }
        }
    }
    memo.get(wire).expect("wire evaluated")
}

fn root_value(
    wires: &[BitWire],
    memo: &mut WireMemo,
    work: &mut Vec<(u32, bool)>,
    bit: BitRoot,
) -> bool {
    match bit {
        BitRoot::True => true,
        BitRoot::False => false,
        BitRoot::Wire(lit) => wire_value(wires, memo, work, lit.wire) ^ lit.negated,
    }
}

#[cfg(test)]
#[path = "bitblast_ops_tests.rs"]
mod tests;

#[cfg(test)]
pub(crate) fn bounded_meaning(op: BvOpKind, width: u32, operands: &[u64]) -> u64 {
    operation_meaning(op, width, operands)
}

#[cfg(test)]
pub(crate) const SHAPE_WORD_KINDS: [(BvOp, &str); 15] = [
    (BvOp::Not, "bvnot"),
    (BvOp::And, "bvand"),
    (BvOp::Or, "bvor"),
    (BvOp::Xor, "bvxor"),
    (BvOp::Nand, "bvnand"),
    (BvOp::Nor, "bvnor"),
    (BvOp::Xnor, "bvxnor"),
    (BvOp::Comp, "bvcomp"),
    (BvOp::Concat, "concat"),
    (BvOp::Extract, "extract"),
    (BvOp::Repeat, "repeat"),
    (BvOp::ZeroExtend, "zero_extend"),
    (BvOp::SignExtend, "sign_extend"),
    (BvOp::RotateLeft, "rotate_left"),
    (BvOp::RotateRight, "rotate_right"),
];
