use super::*;
use crate::certify::bv_eval::{evaluate_arithmetic, BvKind, BvPayload, Word};

/// Lemmas over abstracted operations. The checker derives each formula itself.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum ArithmeticSchema<I> {
    /// `x = left and y = right => z = op(left, right)`, the result computed by the independent evaluator.
    Value { left: Word, right: Word },
    /// For a multiply, the operand at `side` equal to 0 or 1 gives 0 or the other operand.
    MultiplyUnit { side: usize, value: u8 },
    /// A divisor of 1 gives the dividend as quotient and 0 as remainder.
    One,
    /// A divisor of 0 gives the total-division result the operator defines.
    Zero,
    /// For divisor at least two the unsigned quotient has a clear sign bit.
    QuotientSign,
    /// The unsigned quotient is zero exactly when the dividend is smaller.
    QuotientZero,
    /// Unsigned quotients with a shared divisor preserve dividend order.
    QuotientOrder { peer: I },
    /// Unsigned remainder bounds and the two cases that preserve the dividend.
    RemainderBounds,
    /// Subtracting a divisor that fits preserves the remainder.
    RemainderStep,
    /// The low `width` bits of a product are the product of the operands' low bits.
    MultiplyLow { width: u32 },
    /// Unsigned operands that fit `width` bits, with a nonzero divisor, divide at that width.
    UnsignedNarrow { width: u32 },
    /// At divisor 2^shift the unsigned quotient and remainder split the dividend.
    UnsignedSplit { shift: u32 },
    /// `z` equals the operation over the mapped operands at full width.
    Exact,
}

/// A proposed lemma root over the abstracted operation `source`, claimed to be an instance of `schema`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArithmeticLemma<I> {
    pub(crate) source: I,
    pub(crate) schema: ArithmeticSchema<I>,
    pub(crate) node: I,
}

/// The arithmetic lemma roots one check accepted, with the reduction they were accepted under.
pub(crate) struct AcceptedArithmetic<I> {
    roots: Vec<I>,
    binding: ReductionBinding<I>,
}

impl<I: Copy + Eq> AcceptedArithmetic<I> {
    /// Whether `roots` are exactly the accepted roots and the reduction is the one they were accepted under.
    pub(crate) fn authorizes<V: ReductionView<Id = I>>(
        &self,
        context: &Context,
        arena: &V,
        reduction: &Reduction<'_, I>,
        arrays: &Arrays<'_, I>,
        roots: &[I],
    ) -> bool {
        self.roots == roots && self.binding.matches(context, arena, reduction, arrays)
    }
}

/// A copy of everything a reduction check read, compared again before its lemma roots are used.
pub(super) struct ReductionBinding<I> {
    boolean: Sort,
    epoch: u64,
    declarations: Vec<Declaration>,
    original_roots: Vec<I>,
    mapping: Vec<(I, I)>,
    reduced_roots: Vec<I>,
    lemmas: Vec<I>,
    coverage: Coverage,
    roles: Vec<ArrayRole>,
    generated: Vec<(Generated<I>, I)>,
    array_lemmas: Vec<ArrayLemma<I>>,
}

impl<I: Copy + Eq> ReductionBinding<I> {
    pub(super) fn new<V: ReductionView<Id = I>>(
        context: &Context,
        arena: &V,
        reduction: &Reduction<'_, I>,
        arrays: &Arrays<'_, I>,
    ) -> Self {
        Self {
            boolean: context.bool_sort(),
            epoch: arena.arena_epoch(),
            declarations: reduction.original_declarations.to_vec(),
            original_roots: reduction.original_roots.to_vec(),
            mapping: reduction.supplied_mapping.to_vec(),
            reduced_roots: reduction.reduced_roots.to_vec(),
            lemmas: reduction.lemmas.to_vec(),
            coverage: reduction.coverage,
            roles: arrays.roles.to_vec(),
            generated: arrays.generated.to_vec(),
            array_lemmas: arrays.lemmas.to_vec(),
        }
    }

    fn matches<V: ReductionView<Id = I>>(
        &self,
        context: &Context,
        arena: &V,
        reduction: &Reduction<'_, I>,
        arrays: &Arrays<'_, I>,
    ) -> bool {
        self.boolean == context.bool_sort()
            && self.epoch == arena.arena_epoch()
            && self.declarations == reduction.original_declarations
            && self.original_roots == reduction.original_roots
            && self.mapping == reduction.supplied_mapping
            && self.reduced_roots == reduction.reduced_roots
            && self.lemmas == reduction.lemmas
            && self.coverage == reduction.coverage
            && self.roles == arrays.roles
            && self.generated == arrays.generated
            && self.array_lemmas == arrays.lemmas
    }
}

/// One abstracted operation as the checker reads it: the original operator and width, the mapped ordered
/// operands and the fresh result.
pub(super) struct ArithmeticDescriptor<I> {
    kind: BvKind,
    width: u32,
    arguments: [I; 2],
    result: I,
}

/// The operators whose results the reduction may replace with fresh constants.
pub(crate) fn supported(kind: BvKind) -> bool {
    matches!(
        kind,
        BvKind::BvMul | BvKind::BvUdiv | BvKind::BvUrem | BvKind::BvSdiv | BvKind::BvSrem
    )
}

/// A formula shape the checker matches node for node against a proposed root.
enum Expected<I> {
    Bound(I),
    Constant(Word),
    Ground(Operator, Option<u32>, Vec<Self>),
    BitVector(BvKind, BvPayload, Option<u32>, Vec<Self>),
}

fn eq<I>(left: Expected<I>, right: Expected<I>) -> Expected<I> {
    Expected::Ground(Operator::Equal, None, vec![left, right])
}

fn and<I>(left: Expected<I>, right: Expected<I>) -> Expected<I> {
    Expected::Ground(Operator::And, None, vec![left, right])
}

fn implies<I>(guard: Expected<I>, conclusion: Expected<I>) -> Expected<I> {
    Expected::Ground(Operator::Implies, None, vec![guard, conclusion])
}

/// The constant `value` at `width`, or `None` when the word constructor refuses it.
fn constant<I>(width: u32, value: u64) -> Option<Expected<I>> {
    Word::try_from_u64(width, value)
        .ok()
        .map(Expected::Constant)
}

fn low<I>(node: I, width: u32) -> Expected<I> {
    Expected::BitVector(
        BvKind::Extract,
        BvPayload::Extract {
            high: width - 1,
            low: 0,
        },
        Some(width),
        vec![Expected::Bound(node)],
    )
}

fn extend<I>(node: Expected<I>, small: u32, width: u32) -> Expected<I> {
    Expected::BitVector(
        BvKind::ZeroExtend,
        BvPayload::ExtendAmount(width - small),
        Some(width),
        vec![node],
    )
}

fn operation<I>(kind: BvKind, width: u32, left: Expected<I>, right: Expected<I>) -> Expected<I> {
    Expected::BitVector(kind, BvPayload::None, Some(width), vec![left, right])
}

impl<I: Copy + Eq> ArithmeticDescriptor<I> {
    /// The complete formula `schema` denotes over this operation, or `None` when the schema does not apply.
    fn formula(&self, schema: &ArithmeticSchema<I>, peer: Option<&Self>) -> Option<Expected<I>> {
        use Expected::Bound;
        let [x, y] = self.arguments;
        let z = self.result;
        let w = self.width;
        let division = matches!(self.kind, BvKind::BvUdiv | BvKind::BvSdiv);
        Some(match schema {
            ArithmeticSchema::Value { left, right } => {
                if left.width() != w || right.width() != w {
                    return None;
                }
                let result = evaluate_arithmetic(self.kind, left, right)?;
                implies(
                    and(
                        eq(Bound(x), Expected::Constant(left.clone())),
                        eq(Bound(y), Expected::Constant(right.clone())),
                    ),
                    eq(Bound(z), Expected::Constant(result)),
                )
            }
            ArithmeticSchema::MultiplyUnit { side, value } => {
                if self.kind != BvKind::BvMul || *side > 1 || *value > 1 {
                    return None;
                }
                let result = if *value == 0 {
                    constant(w, 0)?
                } else {
                    Bound(self.arguments[1 - side])
                };
                implies(
                    eq(
                        Bound(self.arguments[*side]),
                        constant(w, u64::from(*value))?,
                    ),
                    eq(Bound(z), result),
                )
            }
            ArithmeticSchema::One => {
                if self.kind == BvKind::BvMul {
                    return None;
                }
                implies(
                    eq(Bound(y), constant(w, 1)?),
                    eq(Bound(z), if division { Bound(x) } else { constant(w, 0)? }),
                )
            }
            ArithmeticSchema::Zero => {
                if self.kind == BvKind::BvMul {
                    return None;
                }
                let all = || {
                    Word::try_from_int(w, (rug::Integer::from(1) << w) - 1)
                        .ok()
                        .map(Expected::Constant)
                };
                let result = match self.kind {
                    BvKind::BvUdiv => all()?,
                    BvKind::BvSdiv => Expected::Ground(
                        Operator::Ite,
                        Some(w),
                        vec![
                            Expected::BitVector(
                                BvKind::BvSelect,
                                BvPayload::SelectIndex(w - 1),
                                None,
                                vec![Bound(x)],
                            ),
                            constant(w, 1)?,
                            all()?,
                        ],
                    ),
                    BvKind::BvUrem | BvKind::BvSrem => Bound(x),
                    _ => return None,
                };
                implies(eq(Bound(y), constant(w, 0)?), eq(Bound(z), result))
            }
            ArithmeticSchema::QuotientSign => {
                if self.kind != BvKind::BvUdiv {
                    return None;
                }
                let sign = Expected::BitVector(
                    BvKind::BvSelect,
                    BvPayload::SelectIndex(w - 1),
                    None,
                    vec![Bound(z)],
                );
                implies(
                    Expected::BitVector(
                        BvKind::BvUlt,
                        BvPayload::None,
                        None,
                        vec![constant(w, 1)?, Bound(y)],
                    ),
                    Expected::Ground(Operator::Not, None, vec![sign]),
                )
            }
            ArithmeticSchema::QuotientZero => {
                if self.kind != BvKind::BvUdiv {
                    return None;
                }
                // At y = 0, both predicates are false.
                eq(
                    Expected::BitVector(
                        BvKind::BvUlt,
                        BvPayload::None,
                        None,
                        vec![Bound(x), Bound(y)],
                    ),
                    eq(Bound(z), constant(w, 0)?),
                )
            }
            ArithmeticSchema::QuotientOrder { .. } => {
                let other = peer?;
                if self.kind != BvKind::BvUdiv
                    || other.kind != BvKind::BvUdiv
                    || other.width != w
                    || other.arguments[1] != y
                {
                    return None;
                }
                // With divisor zero both results are all ones. Otherwise
                // floor division by a fixed positive integer is monotone.
                let le = |a, b| {
                    Expected::BitVector(
                        BvKind::BvUle,
                        BvPayload::None,
                        None,
                        vec![Bound(a), Bound(b)],
                    )
                };
                let u = other.arguments[0];
                let v = other.result;
                and(implies(le(x, u), le(z, v)), implies(le(u, x), le(v, z)))
            }
            ArithmeticSchema::RemainderBounds => {
                if self.kind != BvKind::BvUrem {
                    return None;
                }
                let cmp = |kind, a, b| {
                    Expected::BitVector(kind, BvPayload::None, None, vec![Bound(a), Bound(b)])
                };
                // At y = 0 SMT-LIB returns x. Otherwise x mod y is strictly
                // below y, never exceeds x, and equals x for x < y.
                let range = Expected::Ground(
                    Operator::Ite,
                    None,
                    vec![
                        eq(Bound(y), constant(w, 0)?),
                        eq(Bound(z), Bound(x)),
                        cmp(BvKind::BvUlt, z, y),
                    ],
                );
                and(
                    range,
                    and(
                        cmp(BvKind::BvUle, z, x),
                        implies(cmp(BvKind::BvUlt, x, y), eq(Bound(z), Bound(x))),
                    ),
                )
            }
            ArithmeticSchema::RemainderStep => {
                if self.kind != BvKind::BvUrem {
                    return None;
                }
                let difference = || operation(BvKind::BvSub, w, Bound(x), Bound(y));
                let cmp = |kind, a, b| Expected::BitVector(kind, BvPayload::None, None, vec![a, b]);
                // For y <= x, x-y is exact. At y=0 the remainder equals x.
                // Otherwise reduce x-y, which is already final if below y.
                implies(
                    cmp(BvKind::BvUle, Bound(y), Bound(x)),
                    and(
                        cmp(BvKind::BvUle, Bound(z), difference()),
                        implies(
                            cmp(BvKind::BvUlt, difference(), Bound(y)),
                            eq(Bound(z), difference()),
                        ),
                    ),
                )
            }
            ArithmeticSchema::MultiplyLow { width } => {
                if self.kind != BvKind::BvMul || *width == 0 || *width >= w {
                    return None;
                }
                eq(
                    low(z, *width),
                    operation(BvKind::BvMul, *width, low(x, *width), low(y, *width)),
                )
            }
            ArithmeticSchema::UnsignedNarrow { width } => {
                if !matches!(self.kind, BvKind::BvUdiv | BvKind::BvUrem)
                    || *width == 0
                    || *width >= w
                {
                    return None;
                }
                let guard = and(
                    and(
                        eq(Bound(x), extend(low(x, *width), *width, w)),
                        eq(Bound(y), extend(low(y, *width), *width, w)),
                    ),
                    Expected::Ground(Operator::Not, None, vec![eq(Bound(y), constant(w, 0)?)]),
                );
                implies(
                    guard,
                    eq(
                        Bound(z),
                        extend(
                            operation(self.kind, *width, low(x, *width), low(y, *width)),
                            *width,
                            w,
                        ),
                    ),
                )
            }
            ArithmeticSchema::UnsignedSplit { shift } => {
                let k = *shift;
                if k == 0 || k >= w {
                    return None;
                }
                let slice = match self.kind {
                    BvKind::BvUdiv => extend(
                        Expected::BitVector(
                            BvKind::Extract,
                            BvPayload::Extract {
                                high: w - 1,
                                low: k,
                            },
                            Some(w - k),
                            vec![Bound(x)],
                        ),
                        w - k,
                        w,
                    ),
                    BvKind::BvUrem => extend(low(x, k), k, w),
                    _ => return None,
                };
                let divisor = Word::try_from_int(w, rug::Integer::from(1) << k).ok()?;
                implies(
                    eq(Bound(y), Expected::Constant(divisor)),
                    eq(Bound(z), slice),
                )
            }
            ArithmeticSchema::Exact => eq(Bound(z), operation(self.kind, w, Bound(x), Bound(y))),
        })
    }
}

impl<V: ReductionView> Checker<'_, V> {
    /// Reads the descriptor of an original operation whose result the reduction replaced.
    pub(super) fn arithmetic_descriptor(
        &mut self,
        original: V::Id,
        result: V::Id,
        mapping: &HashMap<V::Id, V::Id>,
    ) -> CheckResult<V, ArithmeticDescriptor<V::Id>> {
        let malformed = || CheckError::ArithmeticMapping(original);
        let (kind, payload) = self
            .arena
            .arithmetic_shape(original)
            .map_err(CheckError::InvalidBitVector)?
            .ok_or_else(malformed)?;
        let (_, sort, args) = self.node(original, CheckOperation::Binding)?;
        if !supported(kind) || payload != BvPayload::None || args.len() != 2 {
            return Err(malformed());
        }
        let width = self
            .arena
            .bv_width(original)
            .map_err(CheckError::InvalidBitVector)?
            .get();
        for &arg in &args {
            let (_, actual, _) = self.node(arg, CheckOperation::Binding)?;
            if actual != sort
                || self
                    .arena
                    .bv_width(arg)
                    .map_err(CheckError::InvalidBitVector)?
                    .get()
                    != width
            {
                return Err(malformed());
            }
        }
        Ok(ArithmeticDescriptor {
            kind,
            width,
            arguments: [
                *mapping.get(&args[0]).ok_or_else(malformed)?,
                *mapping.get(&args[1]).ok_or_else(malformed)?,
            ],
            result,
        })
    }

    /// Matches `actual` against `expected`: operators, indices, constants, widths and argument order.
    fn matches_arithmetic(
        &mut self,
        expected: Expected<V::Id>,
        actual: V::Id,
        position: usize,
    ) -> CheckResult<V, ()> {
        let malformed = || CheckError::ArithmeticSchema(position);
        let mut pending = vec![(expected, actual)];
        while let Some((expected, actual)) = pending.pop() {
            self.visit(CheckOperation::Lemma)?;
            if let Expected::Bound(bound) = expected {
                if bound != actual {
                    return Err(malformed());
                }
                continue;
            }
            let (kind, sort, arguments) = self.node(actual, CheckOperation::Lemma)?;
            let (width, expected_arguments): (Option<u32>, Vec<Expected<V::Id>>) = match expected {
                Expected::Bound(_) => unreachable!(),
                Expected::Constant(word) => {
                    let shape = self
                        .arena
                        .arithmetic_shape(actual)
                        .map_err(CheckError::InvalidBitVector)?;
                    if shape != Some((BvKind::Constant, BvPayload::Constant(word.clone())))
                        || !arguments.is_empty()
                    {
                        return Err(malformed());
                    }
                    (Some(word.width()), Vec::new())
                }
                Expected::Ground(operator, width, children) => {
                    if kind != NodeKind::Ground(operator) {
                        return Err(malformed());
                    }
                    (width, children)
                }
                Expected::BitVector(operator, payload, width, children) => {
                    let shape = self
                        .arena
                        .arithmetic_shape(actual)
                        .map_err(CheckError::InvalidBitVector)?;
                    if !matches!(kind, NodeKind::BitVector(_)) || shape != Some((operator, payload))
                    {
                        return Err(malformed());
                    }
                    (width, children)
                }
            };
            match width {
                None if sort != self.context.bool_sort() => return Err(malformed()),
                Some(width) => {
                    if !matches!(self.context.sort_descriptor(sort)?, SortDescriptor::BitVector(w) if w.get() == width)
                        || self
                            .arena
                            .bv_width(actual)
                            .map_err(CheckError::InvalidBitVector)?
                            .get()
                            != width
                    {
                        return Err(malformed());
                    }
                }
                None => {}
            }
            if expected_arguments.len() != arguments.len() {
                return Err(malformed());
            }
            pending.extend(expected_arguments.into_iter().zip(arguments));
        }
        Ok(())
    }

    /// Accepts each lemma only as its schema's formula over its operation's descriptor; a repeated root is refused.
    pub(super) fn arithmetic_lemmas(
        &mut self,
        lemmas: &[ArithmeticLemma<V::Id>],
        descriptors: &HashMap<V::Id, ArithmeticDescriptor<V::Id>>,
        binding: ReductionBinding<V::Id>,
    ) -> CheckResult<V, AcceptedArithmetic<V::Id>> {
        let mut roots = Vec::new();
        let mut seen = HashSet::default();
        for (position, lemma) in lemmas.iter().enumerate() {
            let descriptor = descriptors
                .get(&lemma.source)
                .ok_or(CheckError::ArithmeticSchema(position))?;
            let peer = match &lemma.schema {
                ArithmeticSchema::QuotientOrder { peer } => descriptors.get(peer),
                _ => None,
            };
            let formula = descriptor
                .formula(&lemma.schema, peer)
                .ok_or(CheckError::ArithmeticSchema(position))?;
            self.matches_arithmetic(formula, lemma.node, position)?;
            if !seen.insert(lemma.node) {
                return Err(CheckError::ArithmeticSchema(position));
            }
            roots.push(lemma.node);
        }
        Ok(AcceptedArithmetic { roots, binding })
    }
}
