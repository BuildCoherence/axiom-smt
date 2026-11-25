//! Independent concrete evaluation of the SMT-LIB UnicodeStrings theory
//! (QF_Strings ground fragments) on the original assertions and the
//! temporary assumptions, over a model's values, as a node table. One
//! verdict, exactly one: every original true under the model is
//! `Valid`; the first false original, assertions before assumptions,
//! by position, is `FalseAssertion` or `FalseAssumption`; a structurally
//! malformed table, model, or root is a typed `Refused` naming the node
//! or the constant; the two regular-language rewrite operators that are
//! not built are a typed `Incomplete` naming the operation, never a
//! guess; the work budget exhausted is a typed `Incomplete` naming the
//! bound; a cooperative stop is `Stopped`.
//!
//! The table is a flat `Vec<StrNode>`: a kind, a declared result sort,
//! argument node indices, and a payload. Children name lower-indexed
//! nodes only, so evaluation walks the table in node order, computes
//! each node once, and never recurses on the table's depth. Constants
//! carry no value in the table: the model is a slice parallel to the
//! table with a value for every constant node, exactly as the bound
//! bit-vector evaluator takes its values.
//!
//! A word is an exact sequence of alphabet code points in
//! `0..=MAX_STRING_CODE_POINT`; there is no normalization, no grapheme
//! folding, and no host parse. Integers are exact. Index arguments are
//! exact integers compared against the word's length before any
//! conversion to a machine index.
//!
//! `str.in_re` takes the word and a regular-language node. The
//! admitted regular expressions are the SMT-LIB regular-language
//! constructors as this module's own table: `re.none`, `re.all`,
//! `re.allchar`, `str.to_re` of a ground word, `re.range`, `re.++`,
//! `re.union`, `re.inter`, `re.*`, `re.+`, `re.opt`, `re.comp`,
//! `re.diff`, `(_ re.^ n)`, and `(_ re.loop n1 n2)`. Membership of the
//! concrete word is decided by the interval-method kernel. An `ite` over
//! languages is a language value for `=`, `distinct`, and `ite`; as the
//! operand of `str.in_re` or of a constructor, which take constructor
//! nodes only, it is refused. Every other regular expression, in
//! particular `str.replace_re` and `str.replace_re_all`, is not built: a
//! typed `Incomplete` naming the operation, never a guess.
//!
//! `=` and `distinct` over regular languages compare languages, not
//! structures: identical constructor structures are equal, two
//! `str.to_re` singletons compare by their words, and every other pair
//! is a typed `Incomplete`, never a guess.
//!
//! The work budget counts work, not nodes: each node's cost is the
//! charged bound on the loops the kernels run for that node (the word
//! functions charge the operand lengths, `str.in_re` charges the
//! interval count against the sub-table, exact-integer arithmetic
//! charges upper bounds on operand digit counts), a base unit per node, plus the
//! model's word lengths and integer storage charged before the first node.
//! Linear input validation precedes the work budget. Each charge is
//! checked against the remaining budget before its work runs; a cost
//! beyond the budget is an exhausted budget, reported, never a wrap.

use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::regular_language::MAX_STRING_CODE_POINT;

#[path = "string_eval_compute.rs"]
mod compute;
#[path = "string_eval_cost.rs"]
mod cost;
#[path = "string_eval_validate.rs"]
mod validate;

use compute::compute_value;
use cost::{decimal_digits, node_cost, LanguageSizes};
use validate::validate;

/// The four sorts the table's nodes declare.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StrSort {
    /// Boolean.
    Bool,
    /// Exact integer.
    Int,
    /// Concrete word.
    String,
    /// Regular language.
    RegLan,
}

/// One kind of node. First priority, the word operators: `str.++`
/// (n-ary, at least two), `str.len`, `str.at`, `str.substr`,
/// `str.indexof`, `str.contains`, `str.prefixof`, `str.suffixof`,
/// `str.<`, `str.<=`, `str.replace`, `str.replace_all`, `str.is_digit`,
/// `str.to_int`, `str.from_int`, `str.to_code`, `str.from_code`; the
/// membership: `str.in_re`; the regular-language constructors, one per
/// admitted expression; the core, one sort each: the Boolean
/// combinators, the integer arithmetic and comparisons the string
/// operators need, `ite`, n-ary `=` and `distinct`; and the constants
/// and literals of the three value sorts. The two rewrite operators
/// with a regular-language argument are declared and not built.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StrKind {
    // --- constants: the model supplies the value -------------------------
    /// A Boolean constant; the model gives the truth value.
    BoolConst,
    /// An integer constant; the model gives the exact value.
    IntConst,
    /// A word constant; the model gives the word.
    StringConst,
    /// A regular-language constant; evaluation refuses an unexpanded value.
    RegLanConst,
    // --- literals: the payload is the value ------------------------------
    /// A Boolean literal; the payload is the truth value.
    BoolLit,
    /// An integer literal; the payload is the exact value.
    IntLit,
    /// A word literal; the payload is the word.
    WordLit,
    // --- the Boolean core -------------------------------------------------
    /// `not`.
    Not,
    /// `and` (n-ary, at least two).
    And,
    /// `or` (n-ary, at least two).
    Or,
    /// `xor` (n-ary, at least two).
    Xor,
    /// `=>`.
    Implies,
    /// `ite` over one sort, Boolean, integer, word, or language.
    Ite,
    /// n-ary `=` over one sort (at least two).
    Equal,
    /// `distinct` over one sort (at least two).
    Distinct,
    // --- exact integer arithmetic and comparison --------------------------
    /// `+` on exact integers.
    IntAdd,
    /// `-` on exact integers.
    IntSub,
    /// unary `-` on an exact integer.
    IntNeg,
    /// `*` on exact integers.
    IntMul,
    /// Euclidean integer `div`.
    IntDiv,
    /// Euclidean integer `mod`.
    IntMod,
    /// `<` on exact integers.
    IntLt,
    /// `<=` on exact integers.
    IntLe,
    /// `>` on exact integers.
    IntGt,
    /// `>=` on exact integers.
    IntGe,
    // --- the word operators -----------------------------------------------
    /// `str.++` (n-ary, at least two).
    StrConcat,
    /// `str.len`.
    StrLen,
    /// `str.at`.
    StrAt,
    /// `str.substr`.
    StrSubstr,
    /// `str.indexof`.
    StrIndexof,
    /// `str.contains`.
    StrContains,
    /// `str.prefixof`.
    StrPrefixof,
    /// `str.suffixof`.
    StrSuffixof,
    /// `str.<`.
    StrLt,
    /// `str.<=`.
    StrLe,
    /// `str.replace`.
    StrReplace,
    /// `str.replace_all`.
    StrReplaceAll,
    /// `str.is_digit`.
    StrIsDigit,
    /// `str.to_int`.
    StrToInt,
    /// `str.from_int`.
    StrFromInt,
    /// `str.to_code`.
    StrToCode,
    /// `str.from_code`.
    StrFromCode,
    // --- the membership ----------------------------------------------------
    /// `str.in_re`: the word and a regular-language node.
    StrInRe,
    // --- the regular-language constructors ---------------------------------
    /// `re.none`: the empty language.
    ReNone,
    /// `re.all`: every word over the alphabet.
    ReAll,
    /// `re.allchar`: every one-code-point word.
    ReAllChar,
    /// `str.to_re` of a ground word; the payload is the word.
    ReToRe,
    /// `re.range` of two ground words; the payload is the endpoints.
    ReRange,
    /// `re.++` (at least two).
    ReConcat,
    /// `re.union` (at least two).
    ReUnion,
    /// `re.inter` (at least two).
    ReInter,
    /// `re.*`.
    ReStar,
    /// `re.+`.
    RePlus,
    /// `re.opt`.
    ReOpt,
    /// `re.comp`.
    ReComp,
    /// `re.diff`.
    ReDiff,
    /// `(_ re.^ n)`; the payload is the exact count.
    RePow,
    /// `(_ re.loop n1 n2)`; the payload is the exact bounds.
    ReLoop,
    // --- not built: typed, never guessed -----------------------------------
    /// `str.replace_re`: not built in this evaluator.
    StrReplaceRe,
    /// `str.replace_re_all`: not built in this evaluator.
    StrReplaceReAll,
}
/// The payload a kind carries besides its operand indices.
#[derive(Clone, Debug)]
pub(crate) enum StrPayload {
    /// No payload.
    None,
    /// A Boolean literal value.
    Bool(bool),
    /// An integer literal value.
    Int(ExactInteger),
    /// A word literal value, or the word of a `str.to_re`.
    Word(Word),
    /// The two endpoints of a `re.range`.
    ReRange(Word, Word),
    /// The exact count of a `(_ re.^ n)`.
    RePow(ExactInteger),
    /// The exact bounds of a `(_ re.loop n1 n2)`.
    ReLoop(ExactInteger, ExactInteger),
}

impl StrPayload {
    /// The no-payload value, the only one every kind accepts.
    pub(crate) const fn none() -> Self {
        Self::None
    }
}

/// The value of a node under the model, by sort.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum StrValue {
    /// A Boolean value.
    Bool(bool),
    /// An exact integer value.
    Int(ExactInteger),
    /// A word value.
    Word(Word),
    /// A regular-language value: the table node of the constructor
    /// structure denoting the language, always a constructor node.
    RegLan(u32),
}

/// One node of the table: the kind, the declared result sort, the
/// argument node indices (always lower than the node, in the kind's
/// order), and the payload.
#[derive(Clone, Debug)]
pub(crate) struct StrNode {
    kind: StrKind,
    sort: StrSort,
    args: Vec<u32>,
    payload: StrPayload,
}

impl StrNode {
    /// A constant node; unexpanded regular-language constants are refused.
    pub(crate) fn constant(sort: StrSort) -> Self {
        let kind = match sort {
            StrSort::Bool => StrKind::BoolConst,
            StrSort::Int => StrKind::IntConst,
            StrSort::String => StrKind::StringConst,
            StrSort::RegLan => StrKind::RegLanConst,
        };
        Self {
            kind,
            sort,
            args: Vec::new(),
            payload: StrPayload::none(),
        }
    }

    /// A literal node; the payload is the value.
    pub(crate) fn literal(kind: StrKind, sort: StrSort, payload: StrPayload) -> Self {
        Self {
            kind,
            sort,
            args: Vec::new(),
            payload,
        }
    }

    /// An operator node: the kind, its declared result sort, and its
    /// operand indices in the kind's order.
    pub(crate) fn op(kind: StrKind, sort: StrSort, args: Vec<u32>) -> Self {
        Self {
            kind,
            sort,
            args,
            payload: StrPayload::none(),
        }
    }

    /// An operator node carrying a payload: the regular-language
    /// constructors with one.
    pub(crate) fn op_with_payload(
        kind: StrKind,
        sort: StrSort,
        args: Vec<u32>,
        payload: StrPayload,
    ) -> Self {
        Self {
            kind,
            sort,
            args,
            payload,
        }
    }

    /// The node's kind.
    pub(crate) fn kind(&self) -> StrKind {
        self.kind
    }

    /// The node's declared result sort.
    pub(crate) fn sort(&self) -> StrSort {
        self.sort
    }

    /// The node's operand indices, in the kind's order.
    pub(crate) fn args(&self) -> &[u32] {
        &self.args
    }

    /// The node's payload.
    pub(crate) fn payload(&self) -> &StrPayload {
        &self.payload
    }
}
/// The structurally malformed input a typed refusal names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StrRefusalReason {
    /// The table is longer than a node index can name.
    TableTooLong,
    /// An operand index is at or past the table's length.
    OperandOutOfTable,
    /// An operand is the node itself or a later node.
    ForwardOperand,
    /// An operand of a regular-language constructor is not a
    /// constructor node.
    OperandNotConstructor,
    /// The node's operand count is wrong for its kind.
    OperandCount,
    /// An operand's declared sort is wrong for its position.
    OperandSort,
    /// The node's declared result sort is wrong for its kind.
    ResultSortMismatch,
    /// A regular-language constant has no expanded constructor value.
    RegLanConstant,
    /// A kind that carries a payload has none.
    PayloadMissing,
    /// The payload's shape is wrong for the kind.
    PayloadWrongKind,
    /// A payload word carries a code point above the alphabet's maximum.
    PayloadOutOfAlphabet,
    /// A constant has no model value.
    ModelValueMissing,
    /// The model value is not a value of the constant's sort.
    ModelValueSortMismatch,
    /// A model word carries a code point above the alphabet's maximum.
    ModelValueOutOfAlphabet,
    /// The model gives a value to a node that is not a constant.
    ModelValueOnNonConstant,
    /// The model is longer than the table: a slot past the table names
    /// no node.
    ModelLength,
    /// An assertion or assumption root is at or past the table's length.
    RootOutOfTable,
    /// An assertion or assumption root is not Boolean.
    RootNotBoolean,
}

/// The regular-language rewrite operator that is declared but not built.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NotBuiltOperation {
    /// `str.replace_re`.
    ReplaceRe,
    /// `str.replace_re_all`.
    ReplaceReAll,
}

/// Why concrete evaluation cannot decide an original under its model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StrIncompleteReason {
    /// The work budget is exhausted; the bound is the budget's limit.
    WorkBound { bound: usize },
    /// A word kernel's result would exceed the result-length bound.
    WordLength { bound: usize },
    /// The operator is not built.
    NotBuilt { operation: NotBuiltOperation },
    /// Two languages of different structure, not both singletons: their
    /// equality is not decided.
    LanguageEquality,
    /// A zero divisor has no interpretation in the model.
    ZeroDivisor,
}

/// The caller's bound on the work of one evaluation, charged per node
/// and against the model's value sizes before the first node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WorkBudget {
    limit: usize,
}

impl WorkBudget {
    /// A budget that never exhausts the work check.
    pub(crate) const fn unbounded() -> Self {
        Self { limit: usize::MAX }
    }

    pub(crate) const fn new(limit: usize) -> Self {
        Self { limit }
    }
}

/// The verdict of one evaluation of the original problem under the
/// model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StrEvalResult {
    /// Every original is true under the model.
    Valid,
    /// The first false original is the assertion at `position`,
    /// assertions before assumptions, by position.
    FalseAssertion { position: usize },
    /// The first false original is the assumption at `position`.
    FalseAssumption { position: usize },
    /// The table, the model, or a root is structurally malformed; the
    /// node or the constant is named.
    Refused { node: u32, reason: StrRefusalReason },
    /// An evaluation bound or an undecided operator prevents a verdict.
    Incomplete {
        node: u32,
        reason: StrIncompleteReason,
    },
    /// A cooperative stop, before any verdict.
    Stopped(StopReason),
}
/// Whether the kind is a constant whose value the model supplies.
fn is_constant(kind: StrKind) -> bool {
    matches!(
        kind,
        StrKind::BoolConst | StrKind::IntConst | StrKind::StringConst
    )
}

/// Whether the kind is one of the regular-language constructor kinds,
/// the only nodes a `str.in_re` operand or a constructor's operand may
/// denote directly.
fn is_re_constructor(kind: StrKind) -> bool {
    matches!(
        kind,
        StrKind::ReNone
            | StrKind::ReAll
            | StrKind::ReAllChar
            | StrKind::ReToRe
            | StrKind::ReRange
            | StrKind::ReConcat
            | StrKind::ReUnion
            | StrKind::ReInter
            | StrKind::ReStar
            | StrKind::RePlus
            | StrKind::ReOpt
            | StrKind::ReComp
            | StrKind::ReDiff
            | StrKind::RePow
            | StrKind::ReLoop
    )
}

/// Whether every code point of the word is in the alphabet.
fn word_in_alphabet(word: &Word) -> bool {
    word.points().iter().all(|&c| c <= MAX_STRING_CODE_POINT)
}

/// The first false original, assertions before assumptions, by
/// position; `Valid` when every original is true.
fn first_false_or_valid(
    values: &[Option<StrValue>],
    assertions: &[u32],
    assumptions: &[u32],
) -> StrEvalResult {
    for (position, &root) in assertions.iter().enumerate() {
        if !matches!(values[root as usize], Some(StrValue::Bool(true))) {
            return StrEvalResult::FalseAssertion { position };
        }
    }
    for (position, &root) in assumptions.iter().enumerate() {
        if !matches!(values[root as usize], Some(StrValue::Bool(true))) {
            return StrEvalResult::FalseAssumption { position };
        }
    }
    StrEvalResult::Valid
}

/// Evaluates validated originals under the model, charging setup before computation
/// and bounded kernel work during computation, then selects the first false original.
pub(crate) fn evaluate(
    table: &[StrNode],
    model: &[Option<StrValue>],
    assertions: &[u32],
    assumptions: &[u32],
    control: &CheckControl,
    budget: WorkBudget,
) -> StrEvalResult {
    if let Err((node, reason)) = validate(table, model, assertions, assumptions) {
        return StrEvalResult::Refused { node, reason };
    }
    let n = table.len();
    let exhausted = |node: u32| StrEvalResult::Incomplete {
        node,
        reason: StrIncompleteReason::WorkBound {
            bound: budget.limit,
        },
    };
    let mut remaining: u128 = budget.limit as u128;
    // One prepaid unit per slot covers the combined model/initialization pass.
    if remaining < n as u128 {
        return exhausted(0);
    }
    remaining -= n as u128;
    let mut values = Vec::with_capacity(n);
    let mut root_credit = 0;
    for (index, node) in table.iter().enumerate() {
        if !matches!(
            node.kind(),
            StrKind::Not | StrKind::And | StrKind::Or | StrKind::Xor | StrKind::Implies
        ) {
            root_credit += 1;
        }
        let copied = match model.get(index).and_then(Option::as_ref) {
            Some(StrValue::Word(w)) => w.len(),
            Some(StrValue::Int(n)) => decimal_digits(n),
            _ => 0,
        } as u128;
        if remaining < copied {
            return exhausted(0);
        }
        remaining -= copied;
        values.push(None);
    }
    let mut sizes = LanguageSizes::new();
    for i in 0..n {
        if let Err(reason) = control.poll() {
            return StrEvalResult::Stopped(reason);
        }
        let i = i as u32;
        let cost = match node_cost(table, &values, i, &mut sizes, remaining + 1, control) {
            Ok(Some(cost)) if cost <= remaining + 1 => cost,
            Ok(_) => return exhausted(i),
            Err(reason) => return StrEvalResult::Stopped(reason),
        };
        remaining -= cost - 1;
        match compute_value(
            table,
            &values,
            model,
            i,
            &mut sizes.re_table,
            control,
            (&mut remaining, budget.limit),
        ) {
            Ok(value) => values[i as usize] = Some(value),
            Err(result) => return result,
        }
    }
    // Cheap Boolean nodes spend their base on initialization. Other
    // nodes reserve one root visit; pay the rest before either scan.
    let roots = assertions.len() as u128 + assumptions.len() as u128;
    if remaining < roots.saturating_sub(root_credit) {
        return exhausted(
            assertions
                .first()
                .or(assumptions.first())
                .copied()
                .unwrap_or(0),
        );
    }
    first_false_or_valid(&values, assertions, assumptions)
}
