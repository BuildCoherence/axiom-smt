//! Independent exact evaluation of bounded bit-vector candidates.
//!
//! Given a node table, the asserted roots and the temporary assumptions, and a value for every
//! variable, this kernel recomputes every assertion and assumption from the SMT-LIB
//! FixedSizeBitVectors meaning and reports true only when it is. It shares nothing with the
//! circuit compiler that produced the candidate: a meaning the compiler misreads is not
//! misread here.
//!
//! Two distinct word paths carry exact values. Words of width at most `NARROW_MAX` (63) are
//! carried as a `u64`; wider words are carried as an exact `rug` integer. The paths cross at
//! width 64: the narrow path cannot hold a 64-bit value without losing its top bit, so width 64
//! and above uses the integer path. Tests cross both paths at widths 63, 64, 65, 128 and 257.
//!
//! Evaluation is iterative over the node table in node order; each node is computed once, and
//! its arguments are strictly earlier, so no node is recomputed and there is no recursion on
//! depth. A node budget bounds the number of nodes computed; a table beyond it reports
//! `Incomplete{Bound}` with nothing partial.

mod descriptor;
pub(crate) mod uf;
pub(crate) use descriptor::descriptor_node;

use rug::Integer;

use crate::check_control::{CheckControl, StopReason};

/// The maximum width the narrow (`u64`) path carries; width 64 and above use the exact-integer path.
const NARROW_MAX: u32 = 63;

/// A node's result sort.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BvSort {
    /// The Boolean sort.
    Boolean,
    /// A bit-vector of `width` bits, at least one.
    BitVec { width: u32 },
}

impl BvSort {
    /// The width in bits, or `None` for the Boolean sort.
    fn width(self) -> Option<u32> {
        match self {
            BvSort::Boolean => None,
            BvSort::BitVec { width } => Some(width),
        }
    }
}

/// A node kind. This evaluator builds the whole QF_BV signature: the first priority (arithmetic,
/// the eight comparisons, the nine overflow predicates, a selected bit, `=` and `distinct`, and the
/// Boolean combinators) plus the bitwise operators, the shape operators, the three shifts, and the
/// division family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BvKind {
    Variable,
    Constant,
    // First priority: arithmetic.
    BvNeg,
    BvAdd,
    BvSub,
    BvMul,
    // First priority: comparisons.
    BvUlt,
    BvUle,
    BvUgt,
    BvUge,
    BvSlt,
    BvSle,
    BvSgt,
    BvSge,
    // First priority: overflow predicates.
    BvNegO,
    BvUAddO,
    BvSAddO,
    BvUSubO,
    BvSSubO,
    BvUMulO,
    BvSMulO,
    BvSDivO,
    // First priority: selected bit.
    BvSelect,
    // First priority: equality and disequality.
    Equal,
    Distinct,
    // First priority: Boolean combinators.
    Not,
    And,
    Or,
    Xor,
    Implies,
    Ite,
    // Bitwise.
    BvNot,
    BvAnd,
    BvOr,
    BvXor,
    // Width-changing.
    Concat,
    Extract,
    ZeroExtend,
    SignExtend,
    // Bitwise complements and the comparison-as-word.
    BvNand,
    BvNor,
    BvXnor,
    BvComp,
    // Shape: repetition and rotation.
    Repeat,
    RotateLeft,
    RotateRight,
    // Shifts.
    BvShl,
    Bvlshr,
    BvAshr,
    // Division family.
    BvUdiv,
    BvUrem,
    BvSdiv,
    BvSrem,
    BvSmod,
}

/// A node's scalar payload: a constant's bits or a select/extract/extend index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum BvPayload {
    /// No scalar payload.
    None,
    /// A constant's bit-vector value, at the node's declared width.
    Constant(Word),
    /// A select's bit index; index 0 is the least significant bit.
    SelectIndex(u32),
    /// An extract's high and low bit indices, inclusive, with high >= low.
    Extract { high: u32, low: u32 },
    /// A zero-extend / sign-extend amount in bits (the increase over the operand width).
    ExtendAmount(u32),
    /// A repeat count, at least 1; the result width is the count times the operand width.
    RepeatCount(u32),
    /// A rotate amount in bits; the rotation is by the amount modulo the operand width, so the
    /// amount may exceed it.
    RotateAmount(u32),
}

/// One node of the candidate's node table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BvNode {
    kind: BvKind,
    /// The node's declared result sort.
    sort: BvSort,
    /// Argument node indices in order; each is strictly earlier than this node.
    args: Vec<u32>,
    payload: BvPayload,
}

impl BvNode {
    /// A bit-vector constant.
    pub(crate) fn constant(width: u32, value: &Word) -> Self {
        Self {
            kind: BvKind::Constant,
            sort: BvSort::BitVec { width },
            args: Vec::new(),
            payload: BvPayload::Constant(value.clone()),
        }
    }

    /// A variable with the given result sort.
    pub(crate) fn variable(sort: BvSort) -> Self {
        Self {
            kind: BvKind::Variable,
            sort,
            args: Vec::new(),
            payload: BvPayload::None,
        }
    }

    /// An operator node with its result sort, ordered argument indices, and payload.
    pub(crate) fn op(kind: BvKind, sort: BvSort, args: &[u32], payload: BvPayload) -> Self {
        Self {
            kind,
            sort,
            args: args.to_vec(),
            payload,
        }
    }

    fn payload_constant(&self) -> &Word {
        if let BvPayload::Constant(word) = &self.payload {
            word
        } else {
            unreachable!("a constant node carries its bits")
        }
    }

    fn payload_select_index(&self) -> u32 {
        if let BvPayload::SelectIndex(index) = &self.payload {
            *index
        } else {
            unreachable!("a select node carries its index")
        }
    }
}

/// A bit-vector value of a known width. Invariant: the value is in `[0, 2^width)`. Words of width
/// at most `NARROW_MAX` are carried as a `u64`; wider words are carried as an exact integer.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Word {
    /// Width in `1..=NARROW_MAX`; the low `width` bits of `bits`.
    Narrow { width: u32, bits: u64 },
    /// Width >= 64; an exact integer in `[0, 2^width)`.
    Wide { width: u32, value: Integer },
}

impl Word {
    pub(crate) fn width(&self) -> u32 {
        match self {
            Word::Narrow { width, .. } => *width,
            Word::Wide { width, .. } => *width,
        }
    }

    /// A word of `width` from a `u64` in `[0, 2^width)`, or a typed refusal. The narrow form
    /// carries only widths of at most `NARROW_MAX`; a wider word takes the wide form.
    pub(crate) fn try_from_u64(width: u32, bits: u64) -> Result<Self, WordRefusal> {
        if width == 0 {
            return Err(WordRefusal::ZeroWidth);
        }
        if width <= NARROW_MAX {
            if bits >= 1u64 << width {
                return Err(WordRefusal::ValueOutOfRange);
            }
            Ok(Word::Narrow { width, bits })
        } else {
            Ok(Word::Wide {
                width,
                value: Integer::from(bits),
            })
        }
    }

    /// A word of `width` from an exact integer in `[0, 2^width)`, or a typed refusal. No
    /// reduction: a value outside the width is refused, not wrapped.
    pub(crate) fn try_from_int(width: u32, value: Integer) -> Result<Self, WordRefusal> {
        if width == 0 {
            return Err(WordRefusal::ZeroWidth);
        }
        if value.cmp(&Integer::from(0i64)).is_lt() || value.cmp(&two_to(width)).is_ge() {
            return Err(WordRefusal::ValueOutOfRange);
        }
        if width <= NARROW_MAX {
            Ok(Word::Narrow {
                width,
                bits: value
                    .to_u64()
                    .expect("below 2^width at a width of at most 63"),
            })
        } else {
            Ok(Word::Wide { width, value })
        }
    }
    /// A test-facing word of `width` from a `u64`: the checked form, panicking on a refusal.
    pub(crate) fn from_u64(width: u32, bits: u64) -> Self {
        Self::try_from_u64(width, bits)
            .expect("a well-formed test word carries its width and value")
    }

    /// A test-facing word of `width` from an exact integer: the checked form, panicking.
    pub(crate) fn from_int(width: u32, value: Integer) -> Self {
        Self::try_from_int(width, value)
            .expect("a well-formed test word carries its width and value")
    }
}

/// A typed refusal from the word constructors: the width is zero, or the value is outside the
/// width. The form follows the width by construction: narrow at most 63, wide at least 64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WordRefusal {
    /// The width is zero; a word needs at least one bit.
    ZeroWidth,
    /// The value is outside `[0, 2^width)`.
    ValueOutOfRange,
}

/// The value of a node: a Boolean or a bit-vector word.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Value {
    Bool(bool),
    Word(Word),
}

/// A root: an asserted node or a temporary assumption, each with its position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BvRoot {
    node: u32,
    position: u32,
}

impl BvRoot {
    pub(crate) fn new(node: u32, position: u32) -> Self {
        Self { node, position }
    }
}

/// A bounded bit-vector candidate: a node table, the value for each variable node, and the
/// asserted roots.
pub(crate) struct BvProblem {
    nodes: Vec<BvNode>,
    /// `values[i]` is the value of node `i` when node `i` is a variable; `None` otherwise.
    values: Vec<Option<Value>>,
    assertions: Vec<BvRoot>,
    assumptions: Vec<BvRoot>,
}

impl BvProblem {
    pub(crate) fn new(
        nodes: Vec<BvNode>,
        values: Vec<Option<Value>>,
        assertions: Vec<BvRoot>,
        assumptions: Vec<BvRoot>,
    ) -> Self {
        Self {
            nodes,
            values,
            assertions,
            assumptions,
        }
    }

    fn root(node: u32, position: u32) -> BvRoot {
        BvRoot::new(node, position)
    }
}

/// Where a false root lives: an assertion or a temporary assumption, each with its position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BvOccurrence {
    Assertion(u32),
    Assumption(u32),
}

/// A typed artifact error naming the node: the completed candidate is malformed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BvArtifactReason {
    /// A variable node has no value in the model.
    MissingValue,
    /// A variable's value has a width or sort that differs from the node's.
    ValueSortMismatch,
    /// A node has the wrong number of arguments for its kind.
    ArgumentCount,
    /// An argument's sort does not fit the node's kind.
    ArgumentSort,
    /// An argument index is not strictly earlier than its node.
    ForwardArgument,
    /// An argument index is out of range for the node table.
    OutOfRangeArgument,
    /// A select's bit index is outside the operand word.
    SelectIndexOutOfRange,
    /// A constant's value does not carry the node's declared sort.
    ConstantSortMismatch,
    /// A node's declared result sort does not match its kind's result sort.
    ResultSortMismatch,
    /// An asserted or assumed node index is out of range for the node table.
    RootOutOfRange,
    /// A word value does not carry its width: a zero width, the wrong form for the width, or a
    /// value outside `[0, 2^width)`.
    MalformedWord,
    /// A node's sort is a zero-width bit vector; a word needs at least one bit.
    ZeroWidthSort,
    /// A payload that does not fit the node's kind (the kind carries no payload, or a different
    /// one).
    PayloadMismatch,
    /// An asserted or assumed root is not a Boolean node.
    NonBooleanRoot,
    /// The node table is longer than the u32 node-index space.
    TableTooLong,
    /// An extract's indices are invalid: high < low, or high outside the operand word.
    ExtractRangeInvalid,
    /// A repeat count of zero; a repeat is at least one copy.
    RepeatCountZero,
}

/// The node budget was exhausted: evaluation is incomplete, never a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BvIncompleteReason {
    /// The work budget was exhausted at this node (the bound and the kind at the point of
    /// exhaustion).
    Bound { bound: usize, operation: BvKind },
}

/// The outcome of evaluating a candidate.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum BvEvalResult {
    /// Every assertion and every assumption evaluates to true.
    Satisfied,
    /// The first false root, in assertion-then-assumption position order.
    False { occurrence: BvOccurrence },
    /// A malformed node: a typed artifact error naming the node.
    Artifact { node: u32, reason: BvArtifactReason },
    /// The work budget exhausted before this node completed: nothing partial.
    Incomplete {
        node: u32,
        reason: BvIncompleteReason,
    },
    /// The control stopped.
    Stopped(StopReason),
}

/// Recompute every assertion and assumption and report the outcome.
///
/// `node_budget` bounds the charged work: a node costs 1 plus its widest word width in 64-bit
/// units (floored), and `distinct` charges that cost per pair. The control is polled once per
/// node and at least once per 1,024 charged units inside a node, so a long node (a wide
/// `distinct`, a `repeat` or `concat` chain) cannot outrun the check. Structural validation
/// runs to completion over the whole table before any evaluation or control polling and before
/// the budget is consumed, so a malformed candidate reports `Artifact` in preference to both a
/// stop and a bound: a malformed completed candidate cannot turn into unknown. A table longer
/// than the u32 node-index space is refused the same way, before the table is read.
pub(crate) fn evaluate(
    problem: &BvProblem,
    control: &CheckControl,
    node_budget: usize,
) -> BvEvalResult {
    match evaluate_values(problem, control, node_budget) {
        Ok(_) => BvEvalResult::Satisfied,
        Err(result) => result,
    }
}

/// Recomputes all exact values, accepting them only after every original root holds.
pub(crate) fn evaluate_values(
    problem: &BvProblem,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Vec<Value>, BvEvalResult> {
    if problem.nodes.len() > u32::MAX as usize {
        return Err(BvEvalResult::Artifact {
            node: 0,
            reason: BvArtifactReason::TableTooLong,
        });
    }
    if let Some((node, reason)) = validate(problem) {
        return Err(BvEvalResult::Artifact { node, reason });
    }
    let values = match evaluate_nodes(problem, control, node_budget) {
        Ok(values) => values,
        Err(BvEvalAbort::Stopped(reason)) => return Err(BvEvalResult::Stopped(reason)),
        Err(BvEvalAbort::Incomplete { node, reason }) => {
            return Err(BvEvalResult::Incomplete { node, reason })
        }
    };
    match first_false_or_satisfied(problem, &values) {
        BvEvalResult::Satisfied => Ok(values
            .into_iter()
            .map(|value| value.expect("validated node has an exact value"))
            .collect()),
        result => Err(result),
    }
}

/// An internal abort from node evaluation: a control stop or an exhausted budget.
enum BvEvalAbort {
    Stopped(StopReason),
    Incomplete {
        node: u32,
        reason: BvIncompleteReason,
    },
}

/// Poll at least once per this many charged work units inside a single node.
const POLL_EVERY_UNITS: usize = 1024;

/// The charged work against the bound, with the node currently being charged. The initial
/// `operation` is overwritten for every node before its first charge.
struct WorkBudget {
    charged: usize,
    bound: usize,
    since_poll: usize,
    node: u32,
    operation: BvKind,
}

impl WorkBudget {
    /// Charge `units` of work, refusing before the bound is exceeded and polling the control at
    /// least once per `POLL_EVERY_UNITS` charged units.
    fn charge(&mut self, control: &CheckControl, units: usize) -> Result<(), BvEvalAbort> {
        if self.charged + units > self.bound {
            return Err(BvEvalAbort::Incomplete {
                node: self.node,
                reason: BvIncompleteReason::Bound {
                    bound: self.bound,
                    operation: self.operation,
                },
            });
        }
        self.charged += units;
        self.since_poll += units;
        while self.since_poll >= POLL_EVERY_UNITS {
            self.since_poll -= POLL_EVERY_UNITS;
            control.poll().map_err(BvEvalAbort::Stopped)?;
        }
        Ok(())
    }
}

/// The cost of computing one node: 1 plus its widest word width in 64-bit units, floored.
fn node_cost(node: &BvNode, nodes: &[BvNode]) -> usize {
    let mut width = 0u32;
    if let Some(w) = node.sort.width() {
        width = w;
    }
    for &arg in &node.args {
        if let Some(w) = nodes[arg as usize].sort.width() {
            width = width.max(w);
        }
    }
    1 + width as usize / 64
}

/// Compute every node's value in node order, each node once. Returns the value per node index,
/// or an abort.
fn evaluate_nodes(
    problem: &BvProblem,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Vec<Option<Value>>, BvEvalAbort> {
    let nodes = &problem.nodes;
    let count = nodes.len();
    let mut values = vec![None; count];
    let mut budget = WorkBudget {
        charged: 0,
        bound: node_budget,
        since_poll: 0,
        node: 0,
        operation: BvKind::Variable,
    };
    for index in 0..count {
        control.poll().map_err(BvEvalAbort::Stopped)?;
        let node = &nodes[index];
        budget.node = index as u32;
        budget.operation = node.kind;
        let cost = node_cost(node, nodes);
        if node.kind == BvKind::Distinct {
            let distinct = distinct_all(node, &values, control, &mut budget, cost)?;
            values[index] = Some(Value::Bool(distinct));
        } else {
            budget.charge(control, cost)?;
            values[index] = Some(compute_supported(index, node, &problem.values, &values));
        }
    }
    Ok(values)
}

/// Compute a validated node's value. The match is exhaustive over every kind: each kind is
/// built here. `index` is the node's table position, read by the variable arm.
fn compute_supported(
    index: usize,
    node: &BvNode,
    model_values: &[Option<Value>],
    values: &[Option<Value>],
) -> Value {
    match node.kind {
        BvKind::Variable => model_values[index]
            .clone()
            .expect("validation gave the variable a value"),
        BvKind::Constant => Value::Word(node.payload_constant().clone()),
        BvKind::BvNeg => Value::Word(word_neg(arg_word(node, 0, values))),
        BvKind::BvAdd => Value::Word(word_add(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSub => Value::Word(word_sub(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvMul => Value::Word(word_mul(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUlt => Value::Bool(word_ult(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUle => Value::Bool(word_ule(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUgt => Value::Bool(word_ugt(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUge => Value::Bool(word_uge(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSlt => Value::Bool(word_slt(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSle => Value::Bool(word_sle(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSgt => Value::Bool(word_sgt(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSge => Value::Bool(word_sge(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvNegO => Value::Bool(word_neg_o(arg_word(node, 0, values))),
        BvKind::BvUAddO => Value::Bool(word_uadd_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSAddO => Value::Bool(word_sadd_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUSubO => Value::Bool(word_usub_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSSubO => Value::Bool(word_ssub_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUMulO => Value::Bool(word_umul_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSMulO => Value::Bool(word_smul_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSDivO => Value::Bool(word_sdiv_o(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSelect => Value::Word(word_select(
            arg_word(node, 0, values),
            node.payload_select_index(),
        )),
        BvKind::Equal => Value::Bool(equal_all(node, values)),
        // Distinct is computed in evaluate_nodes, which charges its pairs as work.
        BvKind::Not => Value::Bool(!arg_bool(node, 0, values)),
        BvKind::And => Value::Bool((0..node.args.len()).all(|k| arg_bool(node, k, values))),
        BvKind::Or => Value::Bool((0..node.args.len()).any(|k| arg_bool(node, k, values))),
        BvKind::Xor => Value::Bool(
            (0..node.args.len())
                .filter(|&k| arg_bool(node, k, values))
                .count()
                % 2
                == 1,
        ),
        BvKind::Implies => Value::Bool(!arg_bool(node, 0, values) || arg_bool(node, 1, values)),
        BvKind::Ite => {
            let cond = arg_bool(node, 0, values);
            let taken = node.args[usize::from(!cond) + 1];
            values[taken as usize]
                .clone()
                .expect("the chosen branch is strictly earlier")
        }
        // Bitwise, same width in and out.
        BvKind::BvNot => Value::Word(word_not(arg_word(node, 0, values))),
        BvKind::BvAnd => Value::Word(word_and(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvOr => Value::Word(word_or(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvXor => Value::Word(word_xor(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvNand => Value::Word(word_nand(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvNor => Value::Word(word_nor(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvXnor => Value::Word(word_xnor(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvComp => Value::Word(word_comp(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        // Shape: width-changing.
        BvKind::Concat => Value::Word(word_concat(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::Extract => {
            let BvPayload::Extract { high, low } = &node.payload else {
                unreachable!("validation fixed the extract's indices")
            };
            Value::Word(word_extract(arg_word(node, 0, values), *high, *low))
        }
        BvKind::ZeroExtend => {
            let BvPayload::ExtendAmount(amount) = node.payload else {
                unreachable!("validation fixed the extend amount")
            };
            Value::Word(word_zero_extend(arg_word(node, 0, values), amount))
        }
        BvKind::SignExtend => {
            let BvPayload::ExtendAmount(amount) = node.payload else {
                unreachable!("validation fixed the extend amount")
            };
            Value::Word(word_sign_extend(arg_word(node, 0, values), amount))
        }
        BvKind::Repeat => {
            let BvPayload::RepeatCount(count) = node.payload else {
                unreachable!("validation fixed the repeat count")
            };
            Value::Word(word_repeat(arg_word(node, 0, values), count))
        }
        BvKind::RotateLeft => {
            let BvPayload::RotateAmount(amount) = node.payload else {
                unreachable!("validation fixed the rotate amount")
            };
            Value::Word(word_rotate_left(arg_word(node, 0, values), amount))
        }
        BvKind::RotateRight => {
            let BvPayload::RotateAmount(amount) = node.payload else {
                unreachable!("validation fixed the rotate amount")
            };
            Value::Word(word_rotate_right(arg_word(node, 0, values), amount))
        }
        // Shifts: the amount is a word, compared with the width as a number of any size.
        BvKind::BvShl => Value::Word(word_shl(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::Bvlshr => Value::Word(word_lshr(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvAshr => Value::Word(word_ashr(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        // Division family.
        BvKind::BvUdiv => Value::Word(word_udiv(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvUrem => Value::Word(word_urem(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSdiv => Value::Word(word_sdiv(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSrem => Value::Word(word_srem(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::BvSmod => Value::Word(word_smod(
            arg_word(node, 0, values),
            arg_word(node, 1, values),
        )),
        BvKind::Distinct => unreachable!("distinct is charged and computed in evaluate_nodes"),
    }
}

/// The first false root in assertion-then-assumption position order, or `Satisfied`.
fn first_false_or_satisfied(problem: &BvProblem, values: &[Option<Value>]) -> BvEvalResult {
    let roots = problem
        .assertions
        .iter()
        .map(|r| (r.node, BvOccurrence::Assertion(r.position)))
        .chain(
            problem
                .assumptions
                .iter()
                .map(|r| (r.node, BvOccurrence::Assumption(r.position))),
        )
        .collect::<Vec<_>>();
    for (node, occurrence) in roots {
        if !root_is_true(node, values) {
            return BvEvalResult::False { occurrence };
        }
    }
    BvEvalResult::Satisfied
}

fn root_is_true(node: u32, values: &[Option<Value>]) -> bool {
    matches!(
        values[node as usize]
            .as_ref()
            .expect("a validated root is in range and evaluated"),
        Value::Bool(true)
    )
}

/// Structural validation over every node, then the roots. Returns the first fault, or none.
/// Every word the table gives us is checked: the form matches the width, and the bits are
/// inside the width. A table does not get to hand the kernel a word it did not build.
fn validate(problem: &BvProblem) -> Option<(u32, BvArtifactReason)> {
    match validate_controlled(problem, || Ok::<(), std::convert::Infallible>(())) {
        Ok(fault) => fault,
        Err(never) => match never {},
    }
}

/// A word the table gives us: width at least 1, the narrow form exactly when the width is at
/// most `NARROW_MAX` with bits below 2^width, the wide form exactly when it is at least 64
/// with 0 <= value < 2^width. The kernel trusts no word it is handed.
fn word_is_valid(word: &Word) -> bool {
    match word {
        Word::Narrow { width, bits } => (1..=NARROW_MAX).contains(width) && *bits < 1u64 << width,
        Word::Wide { width, value } => {
            *width >= 64
                && value.cmp(&Integer::from(0i64)).is_ge()
                && value.cmp(&two_to(*width)).is_lt()
        }
    }
}

/// The value of supported arithmetic over two valid words of one width, or `None`.
pub(crate) fn evaluate_arithmetic(kind: BvKind, left: &Word, right: &Word) -> Option<Word> {
    if !word_is_valid(left) || !word_is_valid(right) || left.width() != right.width() {
        return None;
    }
    Some(match kind {
        BvKind::BvAdd => word_add(left, right),
        BvKind::BvSub => word_sub(left, right),
        BvKind::BvMul => word_mul(left, right),
        BvKind::BvUdiv => word_udiv(left, right),
        BvKind::BvUrem => word_urem(left, right),
        BvKind::BvSdiv => word_sdiv(left, right),
        BvKind::BvSrem => word_srem(left, right),
        _ => return None,
    })
}

#[cfg(test)]
#[path = "bv_eval/arithmetic_tests.rs"]
mod arithmetic_tests;

/// Check an operator node's payload, argument count, argument sorts, and declared result sort.
/// A kind's indices are part of the node and exact: an extract outside the operand, a repeat
/// count of zero, and a result width that does not fit the width type are typed refusals
/// naming the node, never a wrap and never an unwind.
fn check_operator(node: &BvNode, nodes: &[BvNode]) -> Result<(), BvArtifactReason> {
    let arg_sorts: Vec<BvSort> = node
        .args
        .iter()
        .map(|&arg| nodes[arg as usize].sort)
        .collect();
    let no_payload = || {
        if !matches!(node.payload, BvPayload::None) {
            Err(BvArtifactReason::PayloadMismatch)
        } else {
            Ok(())
        }
    };
    match node.kind {
        BvKind::BvAdd
        | BvKind::BvSub
        | BvKind::BvMul
        | BvKind::BvAnd
        | BvKind::BvOr
        | BvKind::BvXor
        | BvKind::BvNand
        | BvKind::BvNor
        | BvKind::BvXnor
        | BvKind::BvShl
        | BvKind::Bvlshr
        | BvKind::BvAshr
        | BvKind::BvUdiv
        | BvKind::BvUrem
        | BvKind::BvSdiv
        | BvKind::BvSrem
        | BvKind::BvSmod => {
            no_payload()?;
            if arg_sorts.len() != 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let width = same_width(&arg_sorts).ok_or(BvArtifactReason::ArgumentSort)?;
            require_sort(node, BvSort::BitVec { width })
        }
        BvKind::BvNeg | BvKind::BvNot => {
            no_payload()?;
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            require_sort(node, BvSort::BitVec { width })
        }
        BvKind::BvUlt
        | BvKind::BvUle
        | BvKind::BvUgt
        | BvKind::BvUge
        | BvKind::BvSlt
        | BvKind::BvSle
        | BvKind::BvSgt
        | BvKind::BvSge
        | BvKind::BvUAddO
        | BvKind::BvSAddO
        | BvKind::BvUSubO
        | BvKind::BvSSubO
        | BvKind::BvUMulO
        | BvKind::BvSMulO
        | BvKind::BvSDivO => {
            no_payload()?;
            if arg_sorts.len() != 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if same_width(&arg_sorts).is_none() {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::BvNegO => {
            no_payload()?;
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if arg_sorts[0].width().is_none() {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::BvComp => {
            no_payload()?;
            if arg_sorts.len() != 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if same_width(&arg_sorts).is_none() {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::BitVec { width: 1 })
        }
        BvKind::BvSelect => {
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            let BvPayload::SelectIndex(index) = &node.payload else {
                return Err(BvArtifactReason::PayloadMismatch);
            };
            if *index >= width {
                return Err(BvArtifactReason::SelectIndexOutOfRange);
            }
            require_sort(node, BvSort::BitVec { width: 1 })
        }
        BvKind::Equal | BvKind::Distinct => {
            no_payload()?;
            if arg_sorts.len() < 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let first = arg_sorts[0];
            if !arg_sorts.iter().all(|sort| *sort == first) {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::Not => {
            no_payload()?;
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if arg_sorts[0] != BvSort::Boolean {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::And | BvKind::Or | BvKind::Xor => {
            no_payload()?;
            if arg_sorts.len() < 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if !arg_sorts.iter().all(|sort| *sort == BvSort::Boolean) {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::Implies => {
            no_payload()?;
            if arg_sorts.len() != 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if !arg_sorts.iter().all(|sort| *sort == BvSort::Boolean) {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, BvSort::Boolean)
        }
        BvKind::Ite => {
            no_payload()?;
            if arg_sorts.len() != 3 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            if arg_sorts[0] != BvSort::Boolean || arg_sorts[1] != arg_sorts[2] {
                return Err(BvArtifactReason::ArgumentSort);
            }
            require_sort(node, arg_sorts[1])
        }
        BvKind::Concat => {
            no_payload()?;
            if arg_sorts.len() != 2 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let (BvSort::BitVec { width: high }, BvSort::BitVec { width: low }) =
                (arg_sorts[0], arg_sorts[1])
            else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            let width = high
                .checked_add(low)
                .ok_or(BvArtifactReason::ResultSortMismatch)?;
            require_sort(node, BvSort::BitVec { width })
        }
        BvKind::Extract => {
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            let BvPayload::Extract { high, low } = &node.payload else {
                return Err(BvArtifactReason::PayloadMismatch);
            };
            if *high < *low || *high >= width {
                return Err(BvArtifactReason::ExtractRangeInvalid);
            }
            require_sort(
                node,
                BvSort::BitVec {
                    width: high - low + 1,
                },
            )
        }
        BvKind::ZeroExtend | BvKind::SignExtend => {
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            let BvPayload::ExtendAmount(amount) = node.payload else {
                return Err(BvArtifactReason::PayloadMismatch);
            };
            let result = width
                .checked_add(amount)
                .ok_or(BvArtifactReason::ResultSortMismatch)?;
            require_sort(node, BvSort::BitVec { width: result })
        }
        BvKind::Repeat => {
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            let BvPayload::RepeatCount(count) = node.payload else {
                return Err(BvArtifactReason::PayloadMismatch);
            };
            if count == 0 {
                return Err(BvArtifactReason::RepeatCountZero);
            }
            let result = width
                .checked_mul(count)
                .ok_or(BvArtifactReason::ResultSortMismatch)?;
            require_sort(node, BvSort::BitVec { width: result })
        }
        BvKind::RotateLeft | BvKind::RotateRight => {
            if arg_sorts.len() != 1 {
                return Err(BvArtifactReason::ArgumentCount);
            }
            let BvSort::BitVec { width } = arg_sorts[0] else {
                return Err(BvArtifactReason::ArgumentSort);
            };
            if !matches!(node.payload, BvPayload::RotateAmount(_)) {
                return Err(BvArtifactReason::PayloadMismatch);
            }
            require_sort(node, BvSort::BitVec { width })
        }
        BvKind::Variable | BvKind::Constant => {
            unreachable!("validate handles the non-operator arms itself")
        }
    }
}

/// The common width of a run of bit-vector sorts, or `None` if any is Boolean or the widths
/// disagree.
fn same_width(sorts: &[BvSort]) -> Option<u32> {
    let mut width = None;
    for sort in sorts {
        let BvSort::BitVec { width: w } = *sort else {
            return None;
        };
        match width {
            None => width = Some(w),
            Some(known) if known != w => return None,
            _ => {}
        }
    }
    width
}

fn require_sort(node: &BvNode, expected: BvSort) -> Result<(), BvArtifactReason> {
    if node.sort == expected {
        Ok(())
    } else {
        Err(BvArtifactReason::ResultSortMismatch)
    }
}

fn value_matches_sort(value: &Value, sort: BvSort) -> bool {
    match (value, sort) {
        (Value::Bool(_), BvSort::Boolean) => true,
        (Value::Word(word), BvSort::BitVec { width }) => word.width() == width,
        _ => false,
    }
}

fn arg_word<'a>(node: &BvNode, arg_index: usize, values: &'a [Option<Value>]) -> &'a Word {
    match values[node.args[arg_index] as usize]
        .as_ref()
        .expect("every argument is strictly earlier and evaluated")
    {
        Value::Word(word) => word,
        Value::Bool(_) => unreachable!("validation fixed this argument's sort"),
    }
}

fn arg_bool(node: &BvNode, arg_index: usize, values: &[Option<Value>]) -> bool {
    match values[node.args[arg_index] as usize]
        .as_ref()
        .expect("every argument is strictly earlier and evaluated")
    {
        Value::Bool(flag) => *flag,
        Value::Word(_) => unreachable!("validation fixed this argument's sort"),
    }
}

/// 2^width, as an exact integer (used by the wide path).
fn two_to(width: u32) -> Integer {
    Integer::from(1i64) << width
}

/// 2^(width - 1), as an exact integer: the sign boundary at the width.
fn half(width: u32) -> Integer {
    two_to(width - 1)
}

/// 2^width - 1, as an exact integer: the all-ones word at the width.
fn all_ones(width: u32) -> Integer {
    two_to(width) - 1
}

/// A word of `width` from a value the caller has kept in `[0, 2^width)`: the narrow form when
/// the width allows it, the wide form otherwise.
fn wide_word(width: u32, value: Integer) -> Word {
    Word::try_from_int(width, value).expect("the operation kept the value inside the width")
}

// Word arithmetic. Each op is the SMT-LIB meaning: operands are words of one width w, and the
// result is the exact mathematical value reduced modulo 2^w (add, sub, mul, neg).

/// SMT-LIB `(bvneg x)`: `(0 - x) mod 2^w`, i.e. the two's-complement negation.
fn word_neg(a: &Word) -> Word {
    match a {
        Word::Narrow { width, bits } => {
            let mask = (1u64 << width) - 1;
            Word::Narrow {
                width: *width,
                bits: (0u64.wrapping_sub(*bits)) & mask,
            }
        }
        Word::Wide { width, value } => {
            let modulus = two_to(*width);
            let wrapped = modulus.clone() - value.clone();
            Word::Wide {
                width: *width,
                value: wrapped.modulo(&modulus),
            }
        }
    }
}

/// SMT-LIB `(bvadd x y)`: `(x + y) mod 2^w`.
fn word_add(a: &Word, b: &Word) -> Word {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => {
            let mask = (1u64 << width) - 1;
            Word::Narrow {
                width: *width,
                bits: x.wrapping_add(*y) & mask,
            }
        }
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            let modulus = two_to(*width);
            let sum = x.clone() + y.clone();
            Word::Wide {
                width: *width,
                value: sum.modulo(&modulus),
            }
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

/// SMT-LIB `(bvsub x y)`: `(x - y) mod 2^w`.
fn word_sub(a: &Word, b: &Word) -> Word {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => {
            let mask = (1u64 << width) - 1;
            Word::Narrow {
                width: *width,
                bits: x.wrapping_sub(*y) & mask,
            }
        }
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            let modulus = two_to(*width);
            let diff = x.clone() - y.clone();
            Word::Wide {
                width: *width,
                value: diff.modulo(&modulus),
            }
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

/// SMT-LIB `(bvmul x y)`: `(x * y) mod 2^w`.
fn word_mul(a: &Word, b: &Word) -> Word {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => {
            let mask = (1u64 << width) - 1;
            Word::Narrow {
                width: *width,
                bits: x.wrapping_mul(*y) & mask,
            }
        }
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            let modulus = two_to(*width);
            let product = x.clone() * y.clone();
            Word::Wide {
                width: *width,
                value: product.modulo(&modulus),
            }
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

// Unsigned comparisons: the operands are read as unsigned integers 0 ..= 2^w - 1.

fn word_ult(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => x < y,
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => x.cmp(y).is_lt(),
        _ => unreachable!(),
    }
}

fn word_ule(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => x <= y,
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => x.cmp(y).is_le(),
        _ => unreachable!(),
    }
}

fn word_ugt(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => x > y,
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => x.cmp(y).is_gt(),
        _ => unreachable!(),
    }
}

fn word_uge(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => x >= y,
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => x.cmp(y).is_ge(),
        _ => unreachable!(),
    }
}

// Signed comparisons: the operands are read as two's-complement integers, the top bit the sign.

/// The signed (two's-complement) value of a word, carried on the same path the word is carried on.
enum SignedValue {
    /// The signed value at a narrow width, as an `i64`.
    Narrow(i64),
    /// The signed value at a wide width, as an exact integer.
    Wide(Integer),
}

fn word_signed(a: &Word) -> SignedValue {
    match a {
        Word::Narrow { width, bits } => {
            let half = 1u64 << (width - 1);
            let value = if *bits >= half {
                bits.wrapping_sub(1u64 << width) as i64
            } else {
                *bits as i64
            };
            SignedValue::Narrow(value)
        }
        Word::Wide { width, value } => {
            let half = two_to(*width - 1);
            let two = two_to(*width);
            let value = if value.cmp(&half).is_ge() {
                value.clone() - two
            } else {
                value.clone()
            };
            SignedValue::Wide(value)
        }
    }
}

fn signed_cmp(a: &Word, b: &Word) -> std::cmp::Ordering {
    match (word_signed(a), word_signed(b)) {
        (SignedValue::Narrow(x), SignedValue::Narrow(y)) => x.cmp(&y),
        (SignedValue::Wide(x), SignedValue::Wide(y)) => x.cmp(&y),
        _ => unreachable!("same-width operands share one representation"),
    }
}

fn word_slt(a: &Word, b: &Word) -> bool {
    signed_cmp(a, b).is_lt()
}

fn word_sle(a: &Word, b: &Word) -> bool {
    signed_cmp(a, b).is_le()
}

fn word_sgt(a: &Word, b: &Word) -> bool {
    signed_cmp(a, b).is_gt()
}

fn word_sge(a: &Word, b: &Word) -> bool {
    signed_cmp(a, b).is_ge()
}

// Overflow predicates: true exactly when the exact mathematical result does not fit the width.

/// SMT-LIB `(bvnego x)`: `x = 2^(w-1)` (the minimum signed value has no negation).
fn word_neg_o(a: &Word) -> bool {
    match a {
        Word::Narrow { width, bits } => *bits == 1u64 << (width - 1),
        Word::Wide { width, value } => value.cmp(&two_to(width - 1)).is_eq(),
    }
}

/// SMT-LIB `(bvuaddo x y)`: the unsigned sum `x + y` is at least 2^w.
fn word_uadd_o(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => *x + *y >= 1u64 << width,
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            (x.clone() + y.clone()).cmp(&two_to(*width)).is_ge()
        }
        _ => unreachable!(),
    }
}

/// SMT-LIB `(bvsaddo x y)`: the exact signed sum is outside `[ -2^(w-1), 2^(w-1) - 1 ]`.
fn word_sadd_o(a: &Word, b: &Word) -> bool {
    match (word_signed(a), word_signed(b)) {
        (SignedValue::Narrow(x), SignedValue::Narrow(y)) => {
            let half = 1i64 << (a.width() - 1);
            let sum = x + y;
            sum < -half || sum >= half
        }
        (SignedValue::Wide(x), SignedValue::Wide(y)) => {
            let half = two_to(a.width() - 1);
            let zero = Integer::from(0i64);
            let sum = x + y;
            (sum.clone() + half.clone()).cmp(&zero).is_lt() || sum.cmp(&half).is_ge()
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

/// SMT-LIB `(bvusubo x y)`: the unsigned `x - y` underflows, i.e. `x < y` unsigned.
fn word_usub_o(a: &Word, b: &Word) -> bool {
    word_ult(a, b)
}

/// SMT-LIB `(bvssubo x y)`: the exact signed difference is outside `[ -2^(w-1), 2^(w-1) - 1 ]`.
fn word_ssub_o(a: &Word, b: &Word) -> bool {
    match (word_signed(a), word_signed(b)) {
        (SignedValue::Narrow(x), SignedValue::Narrow(y)) => {
            let half = 1i64 << (a.width() - 1);
            let diff = x - y;
            diff < -half || diff >= half
        }
        (SignedValue::Wide(x), SignedValue::Wide(y)) => {
            let half = two_to(a.width() - 1);
            let zero = Integer::from(0i64);
            let diff = x - y;
            (diff.clone() + half.clone()).cmp(&zero).is_lt() || diff.cmp(&half).is_ge()
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

/// SMT-LIB `(bvumulo x y)`: the unsigned product `x * y` is at least 2^w.
fn word_umul_o(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => {
            (*x as u128) * (*y as u128) >= 1u128 << width
        }
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            (x.clone() * y.clone()).cmp(&two_to(*width)).is_ge()
        }
        _ => unreachable!(),
    }
}

/// SMT-LIB `(bvsmulo x y)`: the exact signed product is outside `[ -2^(w-1), 2^(w-1) - 1 ]`.
fn word_smul_o(a: &Word, b: &Word) -> bool {
    match (word_signed(a), word_signed(b)) {
        (SignedValue::Narrow(x), SignedValue::Narrow(y)) => {
            let half = 1i64 << (a.width() - 1);
            let product = (x as i128) * (y as i128);
            product < -(half as i128) || product >= half as i128
        }
        (SignedValue::Wide(x), SignedValue::Wide(y)) => {
            let half = two_to(a.width() - 1);
            let zero = Integer::from(0i64);
            let product = x * y;
            (product.clone() + half.clone()).cmp(&zero).is_lt() || product.cmp(&half).is_ge()
        }
        _ => unreachable!("same-width operands share one representation"),
    }
}

/// SMT-LIB `(bvsdivo x y)`: `x` is the minimum signed value and `y` is -1 (the one signed
/// division that overflows). A zero divisor is not an overflow.
fn word_sdiv_o(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { width, bits: x }, Word::Narrow { bits: y, .. }) => {
            *x == 1u64 << (width - 1) && *y == (1u64 << width) - 1
        }
        (Word::Wide { width, value: x }, Word::Wide { value: y, .. }) => {
            let min = two_to(*width - 1);
            let all_ones = two_to(*width) - Integer::from(1i64);
            x.cmp(&min).is_eq() && y.cmp(&all_ones).is_eq()
        }
        _ => unreachable!(),
    }
}

// Bitwise operators.

/// The operand's value as an exact integer, either word form.
fn as_value(a: &Word) -> Integer {
    match a {
        Word::Narrow { bits, .. } => Integer::from(*bits),
        Word::Wide { value, .. } => value.clone(),
    }
}

/// A number known to be below 2^32, taken as a count. The conversion is checked.
fn as_count(n: &Integer) -> u32 {
    let low = n.to_u64().expect("a count at most a width fits a u64");
    assert!(low <= u32::MAX as u64, "the count fits a u32");
    low as u32
}

/// A bitwise binary operator, narrow or wide: the result keeps the word form of the operands.
fn word_bitwise_binary(
    a: &Word,
    b: &Word,
    narrow: impl Fn(u64, u64) -> u64,
    wide: impl Fn(Integer, Integer) -> Integer,
) -> Word {
    let width = a.width();
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => {
            let bits = narrow(*x, *y);
            debug_assert!(bits < 1u64 << width, "the result fits the width");
            Word::Narrow { width, bits }
        }
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => {
            let result = wide(x.clone(), y.clone());
            debug_assert!(
                result.cmp(&two_to(width)).is_lt(),
                "the result fits the width"
            );
            Word::Wide {
                width,
                value: result,
            }
        }
        _ => unreachable!("same-width operands agree on the word form"),
    }
}

/// SMT-LIB `bvnot`: every bit complemented.
fn word_not(a: &Word) -> Word {
    let width = a.width();
    match a {
        Word::Narrow { bits, .. } => Word::Narrow {
            width,
            bits: !bits & ((1u64 << width) - 1),
        },
        Word::Wide { value, .. } => Word::Wide {
            width,
            value: all_ones(width) - value.clone(),
        },
    }
}

/// SMT-LIB `bvand`: bit by bit.
fn word_and(a: &Word, b: &Word) -> Word {
    word_bitwise_binary(a, b, |x, y| x & y, |x, y| x & y)
}

/// SMT-LIB `bvor`: bit by bit.
fn word_or(a: &Word, b: &Word) -> Word {
    word_bitwise_binary(a, b, |x, y| x | y, |x, y| x | y)
}

/// SMT-LIB `bvxor`: bit by bit.
fn word_xor(a: &Word, b: &Word) -> Word {
    word_bitwise_binary(a, b, |x, y| x ^ y, |x, y| x ^ y)
}

/// SMT-LIB `bvnand`: the bitwise complement of `bvand`.
fn word_nand(a: &Word, b: &Word) -> Word {
    word_not(&word_and(a, b))
}

/// SMT-LIB `bvnor`: the bitwise complement of `bvor`.
fn word_nor(a: &Word, b: &Word) -> Word {
    word_not(&word_or(a, b))
}

/// SMT-LIB `bvxnor`: the bitwise complement of `bvxor`.
fn word_xnor(a: &Word, b: &Word) -> Word {
    word_not(&word_xor(a, b))
}

/// SMT-LIB `bvcomp`: one bit out, 1 when the words are equal, else 0.
fn word_comp(a: &Word, b: &Word) -> Word {
    Word::Narrow {
        width: 1,
        bits: u64::from(word_eq(a, b)),
    }
}

// Shape operators.

/// SMT-LIB `concat`: `a` the high part, `b` the low part; width the sum.
fn word_concat(a: &Word, b: &Word) -> Word {
    let b_width = b.width();
    let result_width = a
        .width()
        .checked_add(b_width)
        .expect("check_operator kept the sum inside the width type");
    let value = as_value(a) * two_to(b_width) + as_value(b);
    debug_assert!(value.cmp(&two_to(result_width)).is_lt());
    wide_word(result_width, value)
}

/// SMT-LIB `(_ extract high low)`: bits `high` down to `low`; width `high - low + 1`.
fn word_extract(a: &Word, high: u32, low: u32) -> Word {
    let width = high - low + 1;
    match a {
        Word::Narrow { bits, .. } => {
            // A narrow operand has width at most 63, so the extract result does too.
            debug_assert!(low < 64, "the operand is narrow, so low is below 64");
            debug_assert!(width <= 63, "the extract of a narrow word fits narrow");
            Word::Narrow {
                width,
                bits: (bits >> low) & ((1u64 << width) - 1),
            }
        }
        Word::Wide { value, .. } => {
            let value = value.clone().modulo(&two_to(high + 1)) >> low;
            wide_word(width, value)
        }
    }
}

/// SMT-LIB `(_ zero_extend k)`: the same value, `k` zero bits on top; width `w + k`.
fn word_zero_extend(a: &Word, amount: u32) -> Word {
    let result_width = a.width() + amount;
    let value = as_value(a);
    debug_assert!(value.cmp(&two_to(result_width)).is_lt());
    wide_word(result_width, value)
}

/// SMT-LIB `(_ sign_extend k)`: the signed value, `k` copies of the top bit on top.
fn word_sign_extend(a: &Word, amount: u32) -> Word {
    let width = a.width();
    let result_width = width + amount;
    let (signed, negative) = as_signed(a);
    let value = if negative {
        signed + two_to(result_width)
    } else {
        signed
    };
    wide_word(result_width, value)
}

/// SMT-LIB `(_ repeat k)`: the operand written `k` times, high to low; width `k * w`.
fn word_repeat(a: &Word, count: u32) -> Word {
    let width = a.width();
    let result_width = width * count;
    let factor: Integer = (two_to(result_width) - 1) / (two_to(width) - 1);
    let value = as_value(a) * factor;
    debug_assert!(value.cmp(&two_to(result_width)).is_lt());
    wide_word(result_width, value)
}

/// SMT-LIB `(_ rotate_left k)`: bits shifted left by `k` modulo the width, wraparound.
fn word_rotate_left(a: &Word, amount: u32) -> Word {
    let width = a.width();
    let k = amount % width;
    if k == 0 {
        return a.clone();
    }
    let value = as_value(a);
    let low = value.clone().modulo(&two_to(width - k));
    let high = value >> (width - k);
    wide_word(width, low * two_to(k) + high)
}

/// SMT-LIB `(_ rotate_right k)`: bits shifted right by `k` modulo the width, wraparound.
fn word_rotate_right(a: &Word, amount: u32) -> Word {
    let width = a.width();
    let k = amount % width;
    if k == 0 {
        return a.clone();
    }
    let value = as_value(a);
    let low = value.clone().modulo(&two_to(k));
    let high = value >> k;
    wide_word(width, high + low * two_to(width - k))
}

// Shift operators. The amount is a word; it is compared with the width as a number of any
// size before it is used as a count.

/// SMT-LIB `bvshl`: logical left shift; the amount at or above the width gives zero.
fn word_shl(a: &Word, amount: &Word) -> Word {
    let width = a.width();
    let k = as_value(amount);
    if k.cmp(&Integer::from(width as i64)).is_ge() {
        return wide_word(width, Integer::from(0i64));
    }
    wide_word(
        width,
        (as_value(a) * two_to(as_count(&k))).modulo(&two_to(width)),
    )
}

/// SMT-LIB `bvlshr`: logical right shift; the amount at or above the width gives zero.
fn word_lshr(a: &Word, amount: &Word) -> Word {
    let width = a.width();
    let k = as_value(amount);
    if k.cmp(&Integer::from(width as i64)).is_ge() {
        return wide_word(width, Integer::from(0i64));
    }
    wide_word(width, as_value(a) >> as_count(&k))
}

/// SMT-LIB `bvashr`: arithmetic right shift with sign fill; the amount at or above the width
/// gives zero for a non-negative operand and all ones for a negative one.
fn word_ashr(a: &Word, amount: &Word) -> Word {
    let width = a.width();
    let k = as_value(amount);
    if k.cmp(&Integer::from(width as i64)).is_ge() {
        let negative = as_value(a).cmp(&half(width)).is_ge();
        return wide_word(
            width,
            if negative {
                all_ones(width)
            } else {
                Integer::from(0i64)
            },
        );
    }
    let (signed, negative) = as_signed(a);
    let k = as_count(&k);
    let shifted = if signed.cmp(&Integer::from(0i64)).is_lt() {
        let quotient: Integer = (-signed + two_to(k) - 1) / two_to(k);
        -quotient
    } else {
        signed >> k
    };
    wide_word(
        width,
        if negative {
            shifted + two_to(width)
        } else {
            shifted
        },
    )
}

// Division operators.

/// The operand's signed value and whether it is negative (top bit set).
fn as_signed(a: &Word) -> (Integer, bool) {
    let value = as_value(a);
    let negative = value.cmp(&half(a.width())).is_ge();
    let signed = if negative {
        value - two_to(a.width())
    } else {
        value
    };
    (signed, negative)
}

/// A signed quotient or remainder encoded back to the width's unsigned range.
fn encode_signed(width: u32, signed: Integer) -> Word {
    wide_word(
        width,
        if signed.cmp(&Integer::from(0i64)).is_lt() {
            signed + two_to(width)
        } else {
            signed
        },
    )
}

/// SMT-LIB `bvudiv`: floor division; all ones when the divisor is zero.
fn word_udiv(a: &Word, b: &Word) -> Word {
    let width = a.width();
    let divisor = as_value(b);
    if divisor.cmp(&Integer::from(0i64)).is_eq() {
        return wide_word(width, all_ones(width));
    }
    wide_word(
        width,
        (as_value(a) - as_value(a).modulo(&divisor)) / divisor,
    )
}

/// SMT-LIB `bvurem`: remainder; the whole dividend when the divisor is zero.
fn word_urem(a: &Word, b: &Word) -> Word {
    let width = a.width();
    let divisor = as_value(b);
    if divisor.cmp(&Integer::from(0i64)).is_eq() {
        return a.clone();
    }
    wide_word(width, as_value(a).modulo(&divisor))
}

/// SMT-LIB `bvsdiv`: the four sign cases over `bvudiv` - the quotient is `|a|` divided by
/// `|b|`, negated when exactly one operand is negative. The zero divisor falls out of the
/// same formula: `bvudiv` by zero is all ones, negated when the dividend alone is negative.
fn word_sdiv(a: &Word, b: &Word) -> Word {
    let (dividend, aneg) = as_signed(a);
    let (divisor, bneg) = as_signed(b);
    let quotient = if divisor.cmp(&Integer::from(0i64)).is_eq() {
        all_ones(a.width())
    } else {
        let magnitude = dividend.abs();
        let div_abs = divisor.abs();
        let rem = magnitude.clone().modulo(&div_abs);
        (magnitude - rem) / div_abs
    };
    encode_signed(a.width(), if aneg != bneg { -quotient } else { quotient })
}

/// SMT-LIB `bvsrem`: the four sign cases over `bvurem` - the sign follows the dividend. The
/// zero divisor falls out of the formula: the remainder of `|a|` by zero is `|a|`.
fn word_srem(a: &Word, b: &Word) -> Word {
    let (dividend, aneg) = as_signed(a);
    let (divisor, _) = as_signed(b);
    let remainder = if divisor.cmp(&Integer::from(0i64)).is_eq() {
        dividend.abs()
    } else {
        dividend.abs().modulo(&divisor.abs())
    };
    encode_signed(a.width(), if aneg { -remainder } else { remainder })
}

/// SMT-LIB `bvsmod`: the sign follows the divisor. Let `u = bvurem(|a|, |b|)`: zero stays
/// zero; else `neg(u) + b` when the dividend alone is negative, `u + b` when the divisor
/// alone is, `neg(u)` when both are, and `u` otherwise - all modulo 2^w. The zero divisor
/// falls out of the formula: `u` is then `|a|`, and the cases give back the dividend.
fn word_smod(a: &Word, b: &Word) -> Word {
    let width = a.width();
    let (dividend, aneg) = as_signed(a);
    let (divisor, bneg) = as_signed(b);
    let b_value = as_value(b);
    let u = if divisor.cmp(&Integer::from(0i64)).is_eq() {
        dividend.abs()
    } else {
        dividend.abs().modulo(&divisor.abs())
    };
    if u.cmp(&Integer::from(0i64)).is_eq() {
        return wide_word(width, Integer::from(0i64));
    }
    let signed = match (aneg, bneg) {
        (false, false) => u,
        (true, false) => -u + b_value,
        (false, true) => u + b_value,
        (true, true) => -u,
    };
    wide_word(width, signed.modulo(&two_to(width)))
}

/// SMT-LIB `(bvselect w i)`: bit `i` of `w`, index 0 the least significant bit, as a one-bit word.
fn word_select(a: &Word, index: u32) -> Word {
    let bit = match a {
        Word::Narrow { bits, .. } => (bits >> index) & 1,
        Word::Wide { value, .. } => u64::from(value.get_bit(index)),
    };
    Word::Narrow {
        width: 1,
        bits: bit,
    }
}

// Equality and disequality.

fn value_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Word(x), Value::Word(y)) => word_eq(x, y),
        _ => false,
    }
}

fn word_eq(a: &Word, b: &Word) -> bool {
    match (a, b) {
        (Word::Narrow { bits: x, .. }, Word::Narrow { bits: y, .. }) => x == y,
        (Word::Wide { value: x, .. }, Word::Wide { value: y, .. }) => x.cmp(y).is_eq(),
        _ => false,
    }
}

/// SMT-LIB `=`: every operand equals the first (one sort: words of one width, or Booleans).
fn equal_all(node: &BvNode, values: &[Option<Value>]) -> bool {
    let first = values[node.args[0] as usize]
        .as_ref()
        .expect("the first operand is strictly earlier and evaluated");
    node.args[1..].iter().all(|&arg| {
        value_eq(
            first,
            values[arg as usize].as_ref().expect("evaluated earlier"),
        )
    })
}

/// SMT-LIB `distinct`: no two operands are equal. Each pair's comparison is charged as work,
/// so a `distinct` with many operands cannot run the check past the budget or the control.
fn distinct_all(
    node: &BvNode,
    values: &[Option<Value>],
    control: &CheckControl,
    budget: &mut WorkBudget,
    pair_cost: usize,
) -> Result<bool, BvEvalAbort> {
    let args = &node.args;
    for i in 0..args.len() {
        for j in (i + 1)..args.len() {
            budget.charge(control, pair_cost)?;
            if value_eq(
                values[args[i] as usize]
                    .as_ref()
                    .expect("every argument is strictly earlier and evaluated"),
                values[args[j] as usize]
                    .as_ref()
                    .expect("evaluated earlier"),
            ) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
#[path = "bv_eval_tests.rs"]
mod tests;

fn validate_controlled<E>(
    problem: &BvProblem,
    mut control: impl FnMut() -> Result<(), E>,
) -> Result<Option<(u32, BvArtifactReason)>, E> {
    control()?;
    let mut remaining = POLL_EVERY_UNITS;
    let mut visit = || {
        remaining -= 1;
        if remaining == 0 {
            control()?;
            remaining = POLL_EVERY_UNITS;
        }
        Ok::<(), E>(())
    };
    let nodes = &problem.nodes;
    let count = nodes.len();
    for index in 0..count {
        visit()?;
        let node = &nodes[index];
        for &arg in &node.args {
            visit()?;
            if (arg as usize) >= count {
                return Ok(Some((index as u32, BvArtifactReason::OutOfRangeArgument)));
            }
            if arg >= index as u32 {
                return Ok(Some((index as u32, BvArtifactReason::ForwardArgument)));
            }
        }
        if node.sort.width() == Some(0) {
            return Ok(Some((index as u32, BvArtifactReason::ZeroWidthSort)));
        }
        match node.kind {
            BvKind::Variable => {
                if !matches!(node.payload, BvPayload::None) {
                    return Ok(Some((index as u32, BvArtifactReason::PayloadMismatch)));
                }
                let Some(value) = problem.values.get(index).and_then(Option::as_ref) else {
                    return Ok(Some((index as u32, BvArtifactReason::MissingValue)));
                };
                if let Value::Word(word) = value {
                    if !word_is_valid(word) {
                        return Ok(Some((index as u32, BvArtifactReason::MalformedWord)));
                    }
                }
                if !value_matches_sort(value, node.sort) {
                    return Ok(Some((index as u32, BvArtifactReason::ValueSortMismatch)));
                }
            }
            BvKind::Constant => {
                let BvPayload::Constant(word) = &node.payload else {
                    return Ok(Some((index as u32, BvArtifactReason::PayloadMismatch)));
                };
                if !word_is_valid(word) {
                    return Ok(Some((index as u32, BvArtifactReason::MalformedWord)));
                }
                let width = node.sort.width();
                if width.is_none_or(|w| word.width() != w) {
                    return Ok(Some((index as u32, BvArtifactReason::ConstantSortMismatch)));
                }
            }
            _ => {
                if let Err(reason) = check_operator(node, nodes) {
                    return Ok(Some((index as u32, reason)));
                }
            }
        }
    }
    for root in problem.assertions.iter().chain(problem.assumptions.iter()) {
        visit()?;
        if (root.node as usize) >= count {
            return Ok(Some((root.node, BvArtifactReason::RootOutOfRange)));
        }
        if nodes[root.node as usize].sort != BvSort::Boolean {
            return Ok(Some((root.node, BvArtifactReason::NonBooleanRoot)));
        }
    }
    Ok(None)
}
