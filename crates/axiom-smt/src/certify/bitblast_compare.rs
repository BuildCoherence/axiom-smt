use super::bitblast_reference_cache::ReferenceCache;
use super::bitblast_work::{Work, WorkError};
use super::hash::IdentityHashMap as HashMap;
use crate::check_control::CheckControl;
#[cfg(test)]
use crate::query::CheckLimits;
use std::sync::Arc;
#[cfg(test)]
use std::time::Duration;

#[cfg(test)]
pub(crate) const DEFAULT_COMPARE_WORK: usize = 8_000_000;
#[cfg(test)]
pub(crate) const DEFAULT_COMPARE_TIMEOUT: Duration = Duration::from_secs(3);

use super::bitblast::{AcceptedBitBlast, BitBlast, BitRoot};
use super::bitblast_canonical::{
    index, reduce_two_level, signed, AndKey, CanonicalBit, CanonicalTable,
};
use super::bitblast_ops::{
    validate_shape, BvOp, BvOpError, BvOpKind, BvOpRecord, BvParameterizedOperation, BvResult,
};
use super::bitblast_reference::{Node, RefLit, Reference};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CompareError {
    Shape(BvOpError),
    IndexTooLarge { count: usize },
    Work(WorkError),
    ResultCountMismatch { reference: usize, recorded: usize },
    MissingReferencePair { node: usize },
    ResultMismatch { bit: usize },
}

impl From<BvOpError> for CompareError {
    fn from(error: BvOpError) -> Self {
        Self::Shape(error)
    }
}

impl From<WorkError> for CompareError {
    fn from(error: WorkError) -> Self {
        Self::Work(error)
    }
}

pub(crate) struct AcceptedCircuitOp<I, B, O> {
    payload: Arc<BitBlast<I>>,
    record: BvOpRecord<I, B, O>,
}

impl<I: Clone + Eq, B: Clone + Eq, O: Clone + Eq> AcceptedCircuitOp<I, B, O> {
    pub(crate) fn matches(
        &self,
        payload: &AcceptedBitBlast<I>,
        record: &BvOpRecord<I, B, O>,
    ) -> bool {
        payload.matches_snapshot(&self.payload) && self.record == *record
    }
}

pub(crate) struct CircuitChecker<'a, I> {
    token: &'a AcceptedBitBlast<I>,
    table: Option<CanonicalTable<'a>>,
    references: ReferenceCache,
}

impl<'a, I: Clone + Eq> CircuitChecker<'a, I> {
    pub(crate) fn new(token: &'a AcceptedBitBlast<I>) -> Self {
        Self {
            token,
            table: None,
            references: ReferenceCache::default(),
        }
    }

    pub(crate) fn check<B, O>(
        &mut self,
        record: &BvOpRecord<I, B, O>,
        max_work: usize,
        control: &CheckControl,
    ) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
    where
        B: Copy + Eq + Into<BitRoot>,
        O: Copy + Eq + Into<BvParameterizedOperation>,
    {
        let mut work = Work::new(control, max_work)?;
        self.check_with_work(record, &mut work)
    }

    fn check_with_work<B, O>(
        &mut self,
        record: &BvOpRecord<I, B, O>,
        work: &mut Work<'_>,
    ) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
    where
        B: Copy + Eq + Into<BitRoot>,
        O: Copy + Eq + Into<BvParameterizedOperation>,
    {
        let result_bits = shape(self.token.payload().wires.len(), record, work)?;
        if record.op.into().kind == BvOpKind::Bv(BvOp::Mul) {
            for constant in 0..record.operands.len() {
                let mut minus_one = true;
                for &bit in &record.operands[constant] {
                    work.step()?;
                    if bit.into() != BitRoot::True {
                        minus_one = false;
                        break;
                    }
                }
                if !minus_one {
                    continue;
                }
                let operand = &record.operands[1 - constant];
                let lengths = work.filled(1, operand.len())?;
                let reference = self.references.reference(
                    BvOp::Neg.into(),
                    index(record.width),
                    lengths,
                    work,
                )?;
                match compare_operands_cached(
                    self.token,
                    std::slice::from_ref(operand),
                    &result_bits,
                    reference.as_ref(),
                    work,
                    &mut self.table,
                ) {
                    Ok(()) => return accept_record(self.token, record, work),
                    Err(
                        CompareError::MissingReferencePair { .. }
                        | CompareError::ResultMismatch { .. },
                    ) => break,
                    Err(error) => return Err(error),
                }
            }
            // A constant factor with few signed digits: the other factor's shifted copies, added
            // and subtracted by the digits, which sum to the factor modulo two to the width.
            if record.operands.len() == 2 {
                for constant in [1, 0] {
                    let Some(digits) = few_signed_digits(&record.operands[constant], work)? else {
                        continue;
                    };
                    let operand = &record.operands[1 - constant];
                    let reference = Reference::signed_digit_product(operand.len(), &digits, work)?;
                    match compare_operands_cached(
                        self.token,
                        std::slice::from_ref(operand),
                        &result_bits,
                        &reference,
                        work,
                        &mut self.table,
                    ) {
                        Ok(()) => return accept_record(self.token, record, work),
                        Err(
                            CompareError::MissingReferencePair { .. }
                            | CompareError::ResultMismatch { .. },
                        ) => {}
                        Err(error) => return Err(error),
                    }
                }
            }
            // A constant factor whose negation is the sparser: the product by that negation,
            // negated, which equals the product modulo two to the width. The second factor is
            // tried first, as the multiplier does.
            if record.operands.len() == 2 {
                for constant in [1, 0] {
                    let Some(factor) = sparser_negation(&record.operands[constant], work)? else {
                        continue;
                    };
                    let reference =
                        Reference::negated_constant_product(&factor, constant == 0, work)?;
                    match compare_operands_cached(
                        self.token,
                        std::slice::from_ref(&record.operands[1 - constant]),
                        &result_bits,
                        &reference,
                        work,
                        &mut self.table,
                    ) {
                        Ok(()) => return accept_record(self.token, record, work),
                        Err(
                            CompareError::MissingReferencePair { .. }
                            | CompareError::ResultMismatch { .. },
                        ) => {}
                        Err(error) => return Err(error),
                    }
                }
            }
        }
        let mut lengths = work.vector(record.operands.len())?;
        for operand in &record.operands {
            work.step()?;
            lengths.push(operand.len());
        }
        let reference =
            self.references
                .reference(record.op.into(), index(record.width), lengths, work)?;
        compare_reference_cached(
            self.token,
            record,
            &result_bits,
            reference.as_ref(),
            work,
            &mut self.table,
        )
    }
}

fn count(value: usize) -> Result<u32, CompareError> {
    u32::try_from(value).map_err(|_| CompareError::IndexTooLarge { count: value })
}

fn shape<I, B: Copy + Into<BitRoot>, O: Copy + Into<BvParameterizedOperation>>(
    wire_count: usize,
    record: &BvOpRecord<I, B, O>,
    work: &mut Work<'_>,
) -> Result<Vec<BitRoot>, CompareError> {
    validate_shape(record, || work.step().map_err(CompareError::Work))?;
    let fail = CompareError::Shape;
    for (operand_index, operand) in record.operands.iter().enumerate() {
        work.reserve(operand.len())?;
        for (bit, &root) in operand.iter().enumerate() {
            work.step()?;
            if let BitRoot::Wire(lit) = root.into() {
                if index(lit.wire) >= wire_count {
                    return Err(fail(BvOpError::OperandOutOfWires {
                        operand: count(operand_index)?,
                        bit: count(bit)?,
                        target: lit.wire,
                    }));
                }
            }
        }
    }
    let results: Vec<BitRoot> = match &record.result {
        BvResult::Word(bits) => {
            work.reserve(bits.len())?;
            let mut roots = work.vector(bits.len())?;
            for &bit in bits {
                work.step()?;
                roots.push(bit.into());
            }
            roots
        }
        BvResult::Predicate(bit) => work.filled(1, (*bit).into())?,
    };
    for (bit, root) in results.iter().enumerate() {
        work.step()?;
        if let BitRoot::Wire(lit) = root {
            if index(lit.wire) >= wire_count {
                return Err(fail(BvOpError::ResultOutOfWires {
                    bit: count(bit)?,
                    target: lit.wire,
                }));
            }
        }
    }
    Ok(results)
}

fn realised_literal(values: &[CanonicalBit], lit: RefLit) -> CanonicalBit {
    signed(values[lit.node], lit.negated)
}

fn realise_and(
    table: &CanonicalTable,
    extension: &mut HashMap<AndKey, CanonicalBit>,
    definitions: &mut Vec<AndKey>,
    next_virtual: &mut usize,
    left: CanonicalBit,
    right: CanonicalBit,
    work: &Work<'_>,
) -> Result<CanonicalBit, WorkError> {
    let children = |gate| {
        let CanonicalBit::Wire { wire, .. } = gate else {
            return None;
        };
        if wire < table.wires.len() {
            table.children(gate)
        } else {
            definitions.get(wire - table.wires.len()).copied()
        }
    };
    match reduce_two_level(left, right, children) {
        Ok(value) => Ok(value),
        Err(key) => {
            if let Some(&value) = table.pairs.get(&key) {
                return Ok(value);
            }
            if let Some(&value) = extension.get(&key) {
                return Ok(value);
            }
            // Virtual identities are disjoint from every payload wire slot.
            let wire = *next_virtual;
            *next_virtual = next_virtual
                .checked_add(1)
                .expect("allocated canonical arenas fit the identity space");
            let value = CanonicalBit::Wire {
                wire,
                negated: false,
            };
            work.map(extension, 1)?;
            work.grow(definitions, 1)?;
            definitions.push(key);
            extension.insert(key, value);
            Ok(value)
        }
    }
}

fn realise_controlled<B: Copy + Into<BitRoot>>(
    table: &CanonicalTable,
    reference: &Reference,
    operands: &[Vec<B>],
    work: &mut Work<'_>,
) -> Result<Vec<CanonicalBit>, WorkError> {
    work.reserve(reference.nodes.len())?;
    let mut values = work.vector(reference.nodes.len())?;
    let mut extension = HashMap::default();
    let mut definitions = Vec::new();
    let mut next_virtual = table.wires.len();
    for kind in &reference.nodes {
        work.step()?;
        let value = match *kind {
            Node::Constant(value) => CanonicalBit::Constant(value),
            Node::Operand { operand, bit } => table.root(operands[operand][bit].into()),
            Node::And(left, right) => realise_and(
                table,
                &mut extension,
                &mut definitions,
                &mut next_virtual,
                realised_literal(&values, left),
                realised_literal(&values, right),
                work,
            )?,
        };
        values.push(value);
    }
    Ok(values)
}

/// Checks the exact reference recipe over the record's operand leaves at every nonzero width.
#[cfg(test)]
pub(crate) fn check_bv_op_circuit<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(DEFAULT_COMPARE_TIMEOUT),
        ..CheckLimits::default()
    });
    check_bv_op_circuit_controlled(token, record, DEFAULT_COMPARE_WORK, &control)
}

pub(crate) fn check_bv_op_circuit_controlled_inner<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    max_work: usize,
    control: &CheckControl,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    CircuitChecker::new(token).check(record, max_work, control)
}

fn compare_reference_cached<'a, I, B, O>(
    token: &'a AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    result_bits: &[BitRoot],
    reference: &Reference,
    work: &mut Work<'_>,
    cache: &mut Option<CanonicalTable<'a>>,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    compare_operands_cached(token, &record.operands, result_bits, reference, work, cache)?;
    accept_record(token, record, work)
}

fn compare_operands_cached<'a, I: Clone + Eq, B: Copy + Into<BitRoot>>(
    token: &'a AcceptedBitBlast<I>,
    operands: &[Vec<B>],
    result_bits: &[BitRoot],
    reference: &Reference,
    work: &mut Work<'_>,
    cache: &mut Option<CanonicalTable<'a>>,
) -> Result<(), CompareError> {
    if reference.results.len() != result_bits.len() {
        return Err(CompareError::ResultCountMismatch {
            reference: reference.results.len(),
            recorded: result_bits.len(),
        });
    }
    if cache.is_none() {
        *cache = Some(CanonicalTable::new_controlled(token, work)?);
    }
    let table = cache.as_ref().expect("canonical table initialized");
    let values = realise_controlled(table, reference, operands, work)?;
    for (bit, (&expected, &got)) in reference.results.iter().zip(result_bits).enumerate() {
        work.step()?;
        let value = realised_literal(&values, expected);
        if matches!(value, CanonicalBit::Wire { wire, .. } if wire >= table.wires.len()) {
            return Err(CompareError::MissingReferencePair {
                node: expected.node,
            });
        }
        if value != table.root(got) {
            return Err(CompareError::ResultMismatch { bit });
        }
    }
    Ok(())
}

/// The non-adjacent signed binary digits, as (subtracted, position) from the least significant,
/// of an operand whose every bit is a constant, when they are at most half its set bits and at
/// least two fewer than both those and one more than its negation's set bits.
fn few_signed_digits<B: Copy + Into<BitRoot>>(
    operand: &[B],
    work: &mut Work<'_>,
) -> Result<Option<Vec<(bool, usize)>>, WorkError> {
    let mut bits = work.vector(operand.len())?;
    for &bit in operand {
        work.step()?;
        match bit.into() {
            BitRoot::True => bits.push(true),
            BitRoot::False => bits.push(false),
            BitRoot::Wire(_) => return Ok(None),
        }
    }
    let set = bits.iter().filter(|&&bit| bit).count();
    // The negation's set bits: the complement plus one.
    let mut carry = true;
    let mut negated_set = 0usize;
    for &bit in &bits {
        let complement = !bit;
        negated_set += usize::from(complement ^ carry);
        carry &= complement;
    }
    // Scan the value from the least significant bit with a pending carry: an odd remainder takes
    // digit +1 when it is 1 modulo 4 and -1, carrying one up, when it is 3.
    let mut digits = work.vector(operand.len())?;
    let mut carry = false;
    for (position, &bit) in bits.iter().enumerate() {
        work.step()?;
        if bit == carry {
            continue;
        }
        let subtract = bits.get(position + 1).copied().unwrap_or(false);
        digits.push((subtract, position));
        carry = subtract;
    }
    let few = 2 * digits.len() <= set && digits.len() + 2 <= set.min(negated_set + 1);
    Ok(few.then_some(digits))
}

/// The two's complement negation of an operand whose every bit is a constant, least significant
/// first, when it has at least two set bits fewer than the operand.
fn sparser_negation<B: Copy + Into<BitRoot>>(
    operand: &[B],
    work: &mut Work<'_>,
) -> Result<Option<Vec<bool>>, WorkError> {
    let mut bits = work.vector(operand.len())?;
    let mut set = 0usize;
    for &bit in operand {
        work.step()?;
        match bit.into() {
            BitRoot::True => {
                bits.push(true);
                set += 1;
            }
            BitRoot::False => bits.push(false),
            BitRoot::Wire(_) => return Ok(None),
        }
    }
    // The complement plus one.
    let mut carry = true;
    let mut negated_set = 0usize;
    for bit in &mut bits {
        let complement = !*bit;
        *bit = complement ^ carry;
        carry &= complement;
        negated_set += usize::from(*bit);
    }
    Ok((negated_set + 1 < set).then_some(bits))
}

fn accept_record<I: Clone + Eq, B: Copy, O: Copy>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    work: &mut Work<'_>,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError> {
    let mut operands = work.vector(record.operands.len())?;
    for operand in &record.operands {
        work.step()?;
        operands.push(work.copy(operand)?);
    }
    let result = match &record.result {
        BvResult::Word(bits) => BvResult::Word(work.copy(bits)?),
        BvResult::Predicate(bit) => BvResult::Predicate(*bit),
    };
    let accepted = AcceptedCircuitOp {
        payload: token.snapshot(),
        record: BvOpRecord {
            op: record.op,
            width: record.width,
            operands,
            result,
            ident: record.ident.clone(),
        },
    };
    work.poll()?;
    Ok(accepted)
}

#[cfg(test)]
#[path = "bitblast_compare_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "bitblast_two_level_tests.rs"]
mod two_level_tests;

#[cfg(test)]
fn realise<I, B: Copy + Into<BitRoot>, O>(
    table: &CanonicalTable,
    reference: &Reference,
    record: &BvOpRecord<I, B, O>,
) -> Vec<CanonicalBit> {
    let control = CheckControl::new(&CheckLimits::default());
    let mut work = Work::new(&control, 16_000_000).unwrap();
    realise_controlled(table, reference, &record.operands, &mut work).unwrap()
}

#[cfg(test)]
pub(crate) fn measured_compare<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    max_work: usize,
    control: &CheckControl,
) -> Result<(AcceptedCircuitOp<I, B, O>, usize), CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    let mut work = Work::new(control, max_work)?;
    let accepted = CircuitChecker::new(token).check_with_work(record, &mut work)?;
    Ok((accepted, work.spent()))
}

#[cfg(test)]
fn compare_reference<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    result_bits: &[BitRoot],
    reference: &Reference,
    work: &mut Work<'_>,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    compare_reference_cached(token, record, result_bits, reference, work, &mut None)
}

#[cfg(test)]
#[path = "bitblast_batch_tests.rs"]
mod batch_tests;

#[cfg(test)]
impl<I: Clone + Eq> CircuitChecker<'_, I> {
    pub(crate) fn without_reference_cache(token: &AcceptedBitBlast<I>) -> CircuitChecker<'_, I> {
        let mut checker = CircuitChecker::new(token);
        checker.references = ReferenceCache::disabled();
        checker
    }

    pub(crate) fn measured_outcome<B, O>(
        &mut self,
        record: &BvOpRecord<I, B, O>,
        max_work: usize,
        control: &CheckControl,
    ) -> (Result<AcceptedCircuitOp<I, B, O>, CompareError>, usize)
    where
        B: Copy + Eq + Into<BitRoot>,
        O: Copy + Eq + Into<BvParameterizedOperation>,
    {
        let mut work = match Work::new(control, max_work) {
            Ok(work) => work,
            Err(error) => return (Err(error.into()), 0),
        };
        let accepted = self.check_with_work(record, &mut work);
        (accepted, work.spent())
    }
}

#[cfg(not(test))]
pub(crate) use self::check_bv_op_circuit_controlled_inner as check_bv_op_circuit_controlled;

#[cfg(test)]
pub(crate) fn check_bv_op_circuit_controlled<I, B, O>(
    token: &AcceptedBitBlast<I>,
    record: &BvOpRecord<I, B, O>,
    max_work: usize,
    control: &CheckControl,
) -> Result<AcceptedCircuitOp<I, B, O>, CompareError>
where
    I: Clone + Eq,
    B: Copy + Eq + Into<BitRoot>,
    O: Copy + Eq + Into<BvParameterizedOperation>,
{
    let result = check_bv_op_circuit_controlled_inner(token, record, max_work, control);
    if !matches!(&result, Err(CompareError::Work(WorkError::Stopped(_)))) {
        crate::certify::bitblast_replay::capture_operation(token.payload(), record, max_work)
            .expect("capture operation replay artifact");
    }
    result
}
