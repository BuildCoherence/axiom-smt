use super::*;
use crate::certify::bv_eval::{evaluate_arithmetic, BvKind as Kind};
use crate::certify::uf_bv::{ArithmeticLemma, ArithmeticSchema};
use crate::engine::ir::BvKind;

/// Minimum width for general arithmetic abstraction. Unsigned quotient and
/// remainder have cheap refinements that also apply to 32-bit words.
const ABSTRACTION_WIDTH: u32 = 33;
/// Each operation takes at most `width / VALUE_BUDGET_DIVISOR` value lemmas (at least one).
const VALUE_BUDGET_DIVISOR: u32 = 8;
/// Low-bit multiply lemmas grow in steps of this many bits.
const PREFIX_STRIDE: u32 = 32;
/// Every round rebuilds and checks the whole circuit. Above this many gates a round costs about as much as an exact
/// expansion, so a round with a violation expands operations exactly instead of refining them one step at a time.
const CHEAP_ROUND_GATES: usize = 100_000;
/// The most exact lemmas one large round installs: its violated operations first, then the other abstracted
/// operations in order, including ones the candidate satisfies.
const EAGER_EXACT_LIMIT: usize = 32;

/// One abstracted operation: the original node, its operator and width, its original operands and fresh result.
pub(super) struct Application {
    pub(super) source: IrId,
    pub(super) kind: BvKind,
    pub(super) width: u32,
    pub(super) arguments: [IrId; 2],
    pub(super) result: IrId,
}

pub(super) fn kind(kind: BvKind) -> Option<Kind> {
    Some(match kind {
        BvKind::Multiply => Kind::BvMul,
        BvKind::Udiv => Kind::BvUdiv,
        BvKind::Urem => Kind::BvUrem,
        BvKind::Sdiv => Kind::BvSdiv,
        BvKind::Srem => Kind::BvSrem,
        _ => return None,
    })
}

/// Whether the route replaces this node's result with a fresh constant.
pub(super) fn selected(kind: IrKind, width: u32) -> bool {
    (matches!(kind, IrKind::BitVector(op) if self::kind(op).is_some())
        && width >= ABSTRACTION_WIDTH)
        || (matches!(kind, IrKind::BitVector(BvKind::Urem | BvKind::Udiv)) && width >= 32)
}

fn integer(word: &Word) -> rug::Integer {
    match word {
        Word::Narrow { bits, .. } => rug::Integer::from(*bits),
        Word::Wide { value, .. } => value.clone(),
    }
}

fn word(value: &Value, id: IrId) -> Result<Word, Error> {
    match value {
        Value::Word(word) => Ok(word.clone()),
        _ => Err(Error::InvalidCandidate(id)),
    }
}

/// An abstracted operation whose candidate result differs from the operator over its operands.
pub(super) struct Violation {
    index: usize,
    operands: [Word; 2],
    result: Word,
    expected: Word,
    order_peer: Option<IrId>,
}

/// The abstracted operations whose candidate result differs from the operator applied to its operands.
///
/// A result outside the candidate's cone constrains nothing and is skipped. An operand takes its candidate
/// value when the candidate lowered it, otherwise its value in the source projection, which extends the
/// candidate from the leaves.
pub(super) fn violations(
    source: &Source,
    reduced: &Reduced,
    projection: &[Value],
    candidate: &HashMap<IrId, Value>,
    control: &CheckControl,
) -> Result<Vec<Violation>, Error> {
    let operand = |original: IrId| {
        let mapped = *reduced
            .map
            .get(&original)
            .ok_or(Error::MissingNode(original))?;
        match candidate.get(&mapped) {
            Some(value) => word(value, mapped),
            None => {
                let position = source
                    .positions
                    .get(&original)
                    .and_then(|&position| usize::try_from(position).ok())
                    .ok_or(Error::MissingNode(original))?;
                word(
                    projection
                        .get(position)
                        .ok_or(Error::MissingNode(original))?,
                    original,
                )
            }
        }
    };
    let mut violations = Vec::new();
    let mut quotients = Vec::new();
    for (index, application) in reduced.arithmetic.iter().enumerate() {
        control.poll().map_err(Error::Stopped)?;
        let Some(result) = candidate.get(&application.result) else {
            continue;
        };
        let result = word(result, application.result)?;
        let [left, right] = application.arguments;
        let operands = [operand(left)?, operand(right)?];
        let expected = evaluate_arithmetic(
            kind(application.kind).ok_or(Error::InvalidOriginal(application.source))?,
            &operands[0],
            &operands[1],
        )
        .ok_or(Error::InvalidCandidate(application.source))?;
        if application.kind == BvKind::Udiv {
            quotients.push((
                right,
                integer(&operands[0]),
                std::cmp::Reverse(integer(&result)),
                application.source,
                (result != expected).then_some(violations.len()),
            ));
        }
        if result != expected {
            violations.push(Violation {
                index,
                operands,
                result,
                expected,
                order_peer: None,
            });
        }
    }
    // Adjacent inversions suffice to find a violated order relation.
    // Sort ties in descending result order to expose unequal quotients
    // for equal dividends. At least one side must be a violation.
    quotients.sort_unstable();
    for pair in quotients.windows(2) {
        control.poll().map_err(Error::Stopped)?;
        let (a, b) = (&pair[0], &pair[1]);
        if a.0 == b.0 && a.2 < b.2 {
            if let Some(i) = a.4 {
                violations[i].order_peer = Some(b.3);
            } else if let Some(i) = b.4 {
                violations[i].order_peer = Some(a.3);
            }
        }
    }
    Ok(violations)
}

/// The proposed arithmetic lemmas and, per operation, the schemas already accepted.
#[derive(Default)]
pub(super) struct State {
    pub(super) lemmas: Vec<ArithmeticLemma<IrId>>,
    accepted: usize,
    gates: usize,
    installed: HashSet<(usize, ArithmeticSchema<IrId>)>,
    values: HashMap<usize, u32>,
    prefixes: HashMap<usize, u32>,
    narrowed: HashSet<usize>,
    exact: HashSet<usize>,
}

impl State {
    // Only select this guarded lemma for a literal divisor. Its guard
    // then holds in every round, so it counts as an exact expansion.
    fn literal_split(arena: &IrArena, application: &Application) -> Option<ArithmeticSchema<IrId>> {
        if !matches!(application.kind, BvKind::Udiv | BvKind::Urem) {
            return None;
        }
        let bits = arena.bv_constant_bits(application.arguments[1]).ok()?;
        let shift = bits.iter().position(|&bit| bit)?;
        if shift == 0 || bits[shift + 1..].contains(&true) {
            return None;
        }
        Some(ArithmeticSchema::UnsignedSplit {
            shift: u32::try_from(shift).ok()?,
        })
    }

    pub(super) fn seed_splits(
        &mut self,
        context: &mut Context,
        arena: &mut IrArena,
        reduced: &Reduced,
        control: &CheckControl,
        remaining: usize,
    ) -> Result<(), Error> {
        for application in &reduced.arithmetic {
            control.poll().map_err(Error::Stopped)?;
            if self.lemmas.len() == remaining {
                break;
            }
            if let Some(schema) = Self::literal_split(arena, application) {
                let node = lemma_node(context, arena, application, &reduced.map, &schema)?;
                self.lemmas.push(ArithmeticLemma {
                    source: application.source,
                    schema,
                    node,
                });
            }
        }
        Ok(())
    }

    /// The next schema for a violated operation: a unit or divisor shortcut, a bounded number of value
    /// lemmas, one low-bit or narrowing step, then the exact operation.
    fn select(
        &self,
        application: &Application,
        violation: &Violation,
    ) -> Result<ArithmeticSchema<IrId>, Error> {
        let index = violation.index;
        let w = application.width;
        let [left, right] = &violation.operands;
        if application.kind == BvKind::Urem
            && !self
                .installed
                .contains(&(index, ArithmeticSchema::RemainderBounds))
        {
            return Ok(ArithmeticSchema::RemainderBounds);
        }
        if application.kind == BvKind::Urem
            && !self
                .installed
                .contains(&(index, ArithmeticSchema::RemainderStep))
        {
            let divisor = integer(right);
            let rest = integer(left) - &divisor;
            if rest >= 0 && (rest < divisor || integer(&violation.result) > rest) {
                return Ok(ArithmeticSchema::RemainderStep);
            }
        }
        if application.kind == BvKind::Multiply {
            for (side, operand) in violation.operands.iter().enumerate() {
                let value = integer(operand);
                for unit in [0, 1] {
                    let schema = ArithmeticSchema::MultiplyUnit { side, value: unit };
                    if value == unit && !self.installed.contains(&(index, schema.clone())) {
                        return Ok(schema);
                    }
                }
            }
        } else {
            for (constant, schema) in [(1, ArithmeticSchema::One), (0, ArithmeticSchema::Zero)] {
                if integer(right) == constant && !self.installed.contains(&(index, schema.clone()))
                {
                    return Ok(schema);
                }
            }
        }
        if let Some(peer) = violation.order_peer {
            return Ok(ArithmeticSchema::QuotientOrder { peer });
        }
        if application.kind == BvKind::Udiv
            && (integer(&violation.result) == 0) != (integer(&violation.expected) == 0)
            && !self
                .installed
                .contains(&(index, ArithmeticSchema::QuotientZero))
        {
            return Ok(ArithmeticSchema::QuotientZero);
        }
        if application.kind == BvKind::Udiv
            && integer(&violation.result).get_bit(w - 1)
            && !self
                .installed
                .contains(&(index, ArithmeticSchema::QuotientSign))
        {
            return Ok(ArithmeticSchema::QuotientSign);
        }
        let schema = ArithmeticSchema::Value {
            left: left.clone(),
            right: right.clone(),
        };
        if self.values.get(&index).copied().unwrap_or(0) < (w / VALUE_BUDGET_DIVISOR).max(1)
            && !self.installed.contains(&(index, schema.clone()))
        {
            return Ok(schema);
        }
        if application.kind == BvKind::Multiply {
            let different = integer(&violation.result) ^ integer(&violation.expected);
            let bit = different.find_one(0).ok_or(Error::NoProgress)?;
            let width = (bit + 1)
                .div_ceil(PREFIX_STRIDE)
                .saturating_mul(PREFIX_STRIDE)
                .min(w);
            if width < w && width > self.prefixes.get(&index).copied().unwrap_or(0) {
                return Ok(ArithmeticSchema::MultiplyLow { width });
            }
        } else if matches!(application.kind, BvKind::Udiv | BvKind::Urem)
            && !self.narrowed.contains(&index)
            && integer(right) != 0
        {
            let width = integer(left)
                .significant_bits()
                .max(integer(right).significant_bits())
                .max(1);
            if width < w {
                return Ok(ArithmeticSchema::UnsignedNarrow { width });
            }
        }
        self.exact(index)
    }

    fn exact(&self, index: usize) -> Result<ArithmeticSchema<IrId>, Error> {
        if self.exact.contains(&index) {
            return Err(Error::NoProgress);
        }
        Ok(ArithmeticSchema::Exact)
    }

    /// The operations and schemas to install for this round's violations. A large round expands up to
    /// [`EAGER_EXACT_LIMIT`] operations exactly; a small one takes one [`State::select`] step per violation.
    fn schemas(
        &self,
        applications: &[Application],
        violations: &[Violation],
        control: &CheckControl,
    ) -> Result<Vec<(usize, ArithmeticSchema<IrId>)>, Error> {
        if self.gates <= CHEAP_ROUND_GATES {
            return violations
                .iter()
                .map(|violation| {
                    Ok((
                        violation.index,
                        self.select(&applications[violation.index], violation)?,
                    ))
                })
                .collect();
        }
        if violations.is_empty() {
            return Ok(Vec::new());
        }
        let mut chosen = Vec::new();
        let mut seen = HashSet::new();
        let candidates = violations
            .iter()
            .map(|violation| violation.index)
            .chain(0..applications.len());
        for index in candidates {
            control.poll().map_err(Error::Stopped)?;
            if chosen.len() == EAGER_EXACT_LIMIT {
                break;
            }
            if !self.exact.contains(&index) && seen.insert(index) {
                chosen.push((index, ArithmeticSchema::Exact));
            }
        }
        if chosen.is_empty() {
            return Err(Error::NoProgress);
        }
        Ok(chosen)
    }

    /// Proposes this round's lemmas within `remaining`; the checker accepts them in the next round.
    pub(super) fn propose(
        &mut self,
        context: &mut Context,
        arena: &mut IrArena,
        reduced: &Reduced,
        violations: &[Violation],
        control: &CheckControl,
        remaining: usize,
    ) -> Result<usize, Error> {
        let mut added = 0;
        for (index, schema) in self.schemas(&reduced.arithmetic, violations, control)? {
            control.poll().map_err(Error::Stopped)?;
            if added >= remaining {
                return Err(Error::Incomplete(Bound::Lemmas(remaining)));
            }
            let application = &reduced.arithmetic[index];
            if self.installed.contains(&(index, schema.clone())) {
                return Err(Error::NoProgress);
            }
            let node = lemma_node(context, arena, application, &reduced.map, &schema)?;
            self.lemmas.push(ArithmeticLemma {
                source: application.source,
                schema,
                node,
            });
            added += 1;
        }
        Ok(added)
    }

    /// Counts the lemmas proposed since the last call, once the round that composed them was accepted, and
    /// records that round's gate count.
    pub(super) fn accept(&mut self, applications: &[Application], gates: usize) {
        self.gates = gates;
        for lemma in &self.lemmas[self.accepted..] {
            let Some(index) = applications
                .iter()
                .position(|application| application.source == lemma.source)
            else {
                continue;
            };
            self.installed.insert((index, lemma.schema.clone()));
            match lemma.schema {
                ArithmeticSchema::Value { .. } => *self.values.entry(index).or_default() += 1,
                ArithmeticSchema::MultiplyLow { width } => {
                    let prefix = self.prefixes.entry(index).or_default();
                    *prefix = (*prefix).max(width);
                }
                ArithmeticSchema::UnsignedNarrow { .. } => {
                    self.narrowed.insert(index);
                }
                ArithmeticSchema::Exact | ArithmeticSchema::UnsignedSplit { .. } => {
                    self.exact.insert(index);
                }
                ArithmeticSchema::MultiplyUnit { .. }
                | ArithmeticSchema::QuotientSign
                | ArithmeticSchema::QuotientZero
                | ArithmeticSchema::QuotientOrder { .. }
                | ArithmeticSchema::RemainderBounds
                | ArithmeticSchema::RemainderStep
                | ArithmeticSchema::One
                | ArithmeticSchema::Zero => {}
            }
        }
        self.accepted = self.lemmas.len();
    }
}

fn numeral(arena: &mut IrArena, sort: crate::term::Sort, word: &Word) -> Result<IrId, Error> {
    let value = integer(word);
    let bits: Vec<_> = (0..word.width()).map(|bit| value.get_bit(bit)).collect();
    Ok(arena.intern_bv_constant(sort, &bits)?)
}

fn operation(arena: &mut IrArena, kind: BvKind, left: IrId, right: IrId) -> Result<IrId, Error> {
    Ok(match kind {
        BvKind::Multiply => arena.intern_bv_multiply(left, right)?,
        BvKind::Udiv => arena.intern_bv_udiv(left, right)?,
        BvKind::Urem => arena.intern_bv_urem(left, right)?,
        BvKind::Sdiv => arena.intern_bv_sdiv(left, right)?,
        BvKind::Srem => arena.intern_bv_srem(left, right)?,
        _ => return Err(Error::InvalidOriginal(left)),
    })
}

/// Builds the root of `schema` over one operation, the formula the checker re-derives.
pub(super) fn lemma_node(
    context: &mut Context,
    arena: &mut IrArena,
    application: &Application,
    mapping: &HashMap<IrId, IrId>,
    schema: &ArithmeticSchema<IrId>,
) -> Result<IrId, Error> {
    let boolean = context.bool_sort();
    let [left, right] = application.arguments;
    let mapped = |id: IrId| mapping.get(&id).copied().ok_or(Error::MissingNode(id));
    let [left, right] = [mapped(left)?, mapped(right)?];
    let result = application.result;
    let width = application.width;
    let sort = arena.view(result)?.sort;
    let refused = |_| Error::InvalidOriginal(application.source);
    let zero = numeral(arena, sort, &Word::try_from_u64(width, 0).map_err(refused)?)?;
    let one = numeral(arena, sort, &Word::try_from_u64(width, 1).map_err(refused)?)?;
    let equal = |arena: &mut IrArena, a, b| equality(arena, boolean, a, b);
    let conjunction = |arena: &mut IrArena, a, b| {
        arena
            .intern_ground(Operator::And, boolean, &[a, b])
            .map_err(Error::from)
    };
    let (guard, expected) = match schema {
        ArithmeticSchema::Value { left: a, right: b } => {
            let value = evaluate_arithmetic(
                kind(application.kind).ok_or(Error::InvalidOriginal(application.source))?,
                a,
                b,
            )
            .ok_or(Error::InvalidOriginal(application.source))?;
            let a = numeral(arena, sort, a)?;
            let b = numeral(arena, sort, b)?;
            let expected = numeral(arena, sort, &value)?;
            let a = equal(arena, left, a)?;
            let b = equal(arena, right, b)?;
            (Some(conjunction(arena, a, b)?), expected)
        }
        ArithmeticSchema::MultiplyUnit { side, value } => {
            if *side > 1 || *value > 1 {
                return Err(Error::InvalidOriginal(application.source));
            }
            let operands = [left, right];
            (
                Some(equal(
                    arena,
                    operands[*side],
                    if *value == 0 { zero } else { one },
                )?),
                if *value == 0 {
                    zero
                } else {
                    operands[1 - side]
                },
            )
        }
        ArithmeticSchema::QuotientSign => {
            use crate::engine::ir::BvComparison::Ult;
            let large = arena.intern_bv_compare(Ult, one, right)?;
            let sign = arena.intern_bv_bit_select(result, width - 1)?;
            let nonnegative = arena.intern_ground(Operator::Not, boolean, &[sign])?;
            return Ok(arena.intern_ground(Operator::Implies, boolean, &[large, nonnegative])?);
        }
        ArithmeticSchema::QuotientZero => {
            let small =
                arena.intern_bv_compare(crate::engine::ir::BvComparison::Ult, left, right)?;
            let empty = equal(arena, result, zero)?;
            return equal(arena, small, empty);
        }
        ArithmeticSchema::QuotientOrder { peer } => {
            use crate::engine::ir::BvComparison::Ule;
            let dividend = mapped(
                arena
                    .view(*peer)?
                    .arguments()
                    .next()
                    .ok_or(Error::InvalidOriginal(*peer))?,
            )?;
            let quotient = mapped(*peer)?;
            let mut relation = |x, u, z, v| -> Result<IrId, Error> {
                let guard = arena.intern_bv_compare(Ule, x, u)?;
                let ordered = arena.intern_bv_compare(Ule, z, v)?;
                Ok(arena.intern_ground(Operator::Implies, boolean, &[guard, ordered])?)
            };
            let forward = relation(left, dividend, result, quotient)?;
            let reverse = relation(dividend, left, quotient, result)?;
            return conjunction(arena, forward, reverse);
        }
        ArithmeticSchema::RemainderBounds => {
            use crate::engine::ir::BvComparison::{Ule, Ult};
            let is_zero = equal(arena, right, zero)?;
            let unchanged = equal(arena, result, left)?;
            let below = arena.intern_bv_compare(Ult, result, right)?;
            let range =
                arena.intern_ground(Operator::Ite, boolean, &[is_zero, unchanged, below])?;
            let cap = arena.intern_bv_compare(Ule, result, left)?;
            let small = arena.intern_bv_compare(Ult, left, right)?;
            let identity = arena.intern_ground(Operator::Implies, boolean, &[small, unchanged])?;
            let limits = conjunction(arena, cap, identity)?;
            return conjunction(arena, range, limits);
        }
        ArithmeticSchema::RemainderStep => {
            use crate::engine::ir::BvComparison::{Ule, Ult};
            let fits = arena.intern_bv_compare(Ule, right, left)?;
            let rest = arena.intern_bv_subtract(left, right)?;
            let cap = arena.intern_bv_compare(Ule, result, rest)?;
            let reduced = arena.intern_bv_compare(Ult, rest, right)?;
            let done = equal(arena, result, rest)?;
            let identity = arena.intern_ground(Operator::Implies, boolean, &[reduced, done])?;
            let limits = conjunction(arena, cap, identity)?;
            return Ok(arena.intern_ground(Operator::Implies, boolean, &[fits, limits])?);
        }
        ArithmeticSchema::One => (
            Some(equal(arena, right, one)?),
            if matches!(application.kind, BvKind::Udiv | BvKind::Sdiv) {
                left
            } else {
                zero
            },
        ),
        ArithmeticSchema::Zero => {
            let expected = match application.kind {
                BvKind::Udiv | BvKind::Sdiv => {
                    let all = numeral(
                        arena,
                        sort,
                        &Word::try_from_int(width, (rug::Integer::from(1) << width) - 1)
                            .map_err(refused)?,
                    )?;
                    if application.kind == BvKind::Sdiv {
                        let negative = arena.intern_bv_bit_select(left, width - 1)?;
                        arena.intern_ground(Operator::Ite, sort, &[negative, one, all])?
                    } else {
                        all
                    }
                }
                _ => left,
            };
            (Some(equal(arena, right, zero)?), expected)
        }
        ArithmeticSchema::MultiplyLow { width: small } => {
            let x = arena.intern_bv_extract(context, left, small - 1, 0)?;
            let y = arena.intern_bv_extract(context, right, small - 1, 0)?;
            let z = arena.intern_bv_extract(context, result, small - 1, 0)?;
            let expected = operation(arena, BvKind::Multiply, x, y)?;
            return equal(arena, z, expected);
        }
        ArithmeticSchema::UnsignedNarrow { width: small } => {
            let x = arena.intern_bv_extract(context, left, small - 1, 0)?;
            let y = arena.intern_bv_extract(context, right, small - 1, 0)?;
            let zx = arena.intern_bv_zero_extend(context, x, width - small)?;
            let zy = arena.intern_bv_zero_extend(context, y, width - small)?;
            let gx = equal(arena, left, zx)?;
            let gy = equal(arena, right, zy)?;
            let guards = conjunction(arena, gx, gy)?;
            let divisor_zero = equal(arena, right, zero)?;
            let nonzero = arena.intern_ground(Operator::Not, boolean, &[divisor_zero])?;
            let guard = conjunction(arena, guards, nonzero)?;
            let exact = operation(arena, application.kind, x, y)?;
            let expected = arena.intern_bv_zero_extend(context, exact, width - small)?;
            (Some(guard), expected)
        }
        ArithmeticSchema::UnsignedSplit { shift } => {
            let k = *shift;
            if k == 0 || k >= width {
                return Err(Error::InvalidOriginal(application.source));
            }
            let mut bits = vec![false; width as usize];
            bits[k as usize] = true;
            let divisor = arena.intern_bv_constant(sort, &bits)?;
            let (high, low, padding) = match application.kind {
                BvKind::Udiv => (width - 1, k, k),
                BvKind::Urem => (k - 1, 0, width - k),
                _ => return Err(Error::InvalidOriginal(application.source)),
            };
            let part = arena.intern_bv_extract(context, left, high, low)?;
            let extended = arena.intern_bv_zero_extend(context, part, padding)?;
            (Some(equal(arena, right, divisor)?), extended)
        }
        ArithmeticSchema::Exact => (None, operation(arena, application.kind, left, right)?),
    };
    let conclusion = equal(arena, result, expected)?;
    match guard {
        Some(guard) => Ok(arena.intern_ground(Operator::Implies, boolean, &[guard, conclusion])?),
        None => Ok(conclusion),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn control() -> CheckControl {
        CheckControl::new(&crate::query::CheckLimits::default())
    }

    fn multiply() -> Application {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, 64).unwrap();
        let declaration = context.declare("x", &[], sort).unwrap();
        let x = arena.intern_bv_variable(&context, declaration).unwrap();
        Application {
            source: x,
            kind: BvKind::Multiply,
            width: 64,
            arguments: [x, x],
            result: x,
        }
    }

    fn violation(index: usize, left: u64, right: u64) -> Violation {
        Violation {
            index,
            operands: [Word::from_u64(64, left), Word::from_u64(64, right)],
            result: Word::from_u64(64, 0),
            expected: Word::from_u64(64, left.wrapping_mul(right)),
            order_peer: None,
        }
    }

    #[test]
    fn a_small_round_takes_one_select_step_per_violation() {
        let applications = [multiply()];
        let mut state = State {
            gates: CHEAP_ROUND_GATES,
            ..State::default()
        };
        let value = ArithmeticSchema::Value {
            left: Word::from_u64(64, 6),
            right: Word::from_u64(64, 7),
        };
        assert_eq!(
            state
                .schemas(&applications, &[violation(0, 6, 7)], &control())
                .unwrap(),
            [(0, value)]
        );
        assert_eq!(
            state
                .schemas(&applications, &[violation(0, 1, 7)], &control())
                .unwrap(),
            [(0, ArithmeticSchema::MultiplyUnit { side: 0, value: 1 })]
        );
        state.gates += 1;
        assert_eq!(
            state
                .schemas(&applications, &[violation(0, 1, 7)], &control())
                .unwrap(),
            [(0, ArithmeticSchema::Exact)]
        );
    }

    #[test]
    fn a_large_round_expands_violated_operations_first_up_to_the_limit() {
        let count = EAGER_EXACT_LIMIT + 2;
        let applications: Vec<_> = (0..count).map(|_| multiply()).collect();
        let mut state = State {
            gates: CHEAP_ROUND_GATES + 1,
            ..State::default()
        };
        assert!(state
            .schemas(&applications, &[], &control())
            .unwrap()
            .is_empty());
        state.exact.insert(0);
        let last = count - 1;
        let chosen = state
            .schemas(&applications, &[violation(last, 6, 7)], &control())
            .unwrap();
        let indices: Vec<_> = chosen.iter().map(|(index, _)| *index).collect();
        let expected: Vec<_> = [last].into_iter().chain(1..EAGER_EXACT_LIMIT).collect();
        assert_eq!(indices, expected);
        assert!(chosen
            .iter()
            .all(|(_, schema)| *schema == ArithmeticSchema::Exact));
        state.exact.extend(0..count);
        assert!(matches!(
            state.schemas(&applications, &[violation(last, 6, 7)], &control()),
            Err(Error::NoProgress)
        ));
    }
}
