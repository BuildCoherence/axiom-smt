//! The certifier-owned exact evaluator for original Real, Int, and
//! mixed Real+Int problems.
//!
//! Recomputes every original assertion and assumption on a candidate
//! model with exact rationals and integers, sharing no arithmetic with
//! the solver. Structural validation runs before capability
//! classification, and capability classification before arithmetic: a
//! malformed table is rejected, a recognized-but-unbuilt operator
//! reports incomplete, and only then are values computed, bounded, and
//! polled.

use std::str::FromStr;

use crate::check_control::{CheckControl, StopReason};
use rug::Integer;

const POLL_INTERVAL: usize = 1024;

// ------------------------------------------------------------ sorts and values

/// One declared (uninterpreted) sort of the problem.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct RealSortId(pub u32);

/// The sort of one evaluated term: Boolean, Real, Int, or a declared
/// sort.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum RealSort {
    Boolean,
    Real,
    Int,
    Declared(RealSortId),
}

/// One value of a declared sort: the sort it belongs to and a
/// producer-assigned index. Two member values are equal exactly when
/// they carry the same sort and index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RealMemberId {
    pub sort: RealSortId,
    pub index: u32,
}

/// An exact rational stored as a numerator/denominator pair.
///
/// The constructor inspects nothing: the evaluator's validation pass is
/// the only place a malformed pair is observed, so a producer defect
/// stays an artifact error instead of a silently repaired value.
#[derive(Clone, Debug)]
pub(crate) struct RealRational {
    numerator: Integer,
    denominator: Integer,
}

impl RealRational {
    /// Builds the pair as stored; canonicity is the validator's job.
    pub(crate) fn from_parts(numerator: Integer, denominator: Integer) -> Self {
        Self {
            numerator,
            denominator,
        }
    }

    /// Parses the exact literal notation: `n`, `-n`, `n/d`, `-n/d`,
    /// `n.fraction`, `-n.fraction`; the result is canonical. Anything
    /// else refuses here, not later: a repeated plus, a second sign,
    /// and a zero denominator ("0/0" and "n/0") are not literal
    /// notation and are not values.
    pub(crate) fn parse(text: &str) -> Option<Self> {
        let (sign, body) = match text.strip_prefix('-') {
            Some(body) => (-1, body),
            None => (1, text),
        };
        if body.contains('+') || body.contains('-') {
            return None;
        }
        let (numerator, denominator) = if let Some((whole, rest)) = body.split_once('/') {
            if rest.contains('/') || rest.is_empty() || !rest.chars().all(|c| c.is_ascii_digit()) {
                return None;
            }
            if whole.is_empty() || !whole.chars().all(|c| c.is_ascii_digit()) {
                return None;
            }
            let denominator = Integer::from_str(rest).ok()?;
            if denominator.is_zero() {
                return None;
            }
            (Integer::from_str(whole).ok()?, denominator)
        } else if let Some((whole, fraction)) = body.split_once('.') {
            if fraction.is_empty() || !fraction.chars().all(|c| c.is_ascii_digit()) {
                return None;
            }
            if !whole.is_empty() && !whole.chars().all(|c| c.is_ascii_digit()) {
                return None;
            }
            let whole = if whole.is_empty() {
                Integer::from(0)
            } else {
                Integer::from_str(whole).ok()?
            };
            let digits = fraction.len();
            let fraction = Integer::from_str(fraction).ok()?;
            let mut scale = Integer::from(1);
            for _ in 0..digits {
                scale *= &Integer::from(10);
            }
            let numerator = whole * &scale + &fraction;
            (numerator, scale)
        } else if body.is_empty() || !body.chars().all(|c| c.is_ascii_digit()) {
            return None;
        } else {
            (Integer::from_str(body).ok()?, Integer::from(1))
        };
        Some(Self::reduced(Integer::from(sign) * &numerator, denominator))
    }

    pub(crate) fn numerator(&self) -> &Integer {
        &self.numerator
    }

    pub(crate) fn denominator(&self) -> &Integer {
        &self.denominator
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// Negative when the pair's value is negative, whatever its signs.
    pub(crate) fn is_negative(&self) -> bool {
        if self.denominator.is_zero() {
            return false;
        }
        (self.numerator.is_negative() && !self.denominator.is_negative())
            || (!self.numerator.is_negative() && self.denominator.is_negative())
    }

    /// Significant bits of the pair as stored; the bit bound measures
    /// values this way, numerator and denominator both counting.
    pub(crate) fn significant_bits(&self) -> usize {
        self.numerator.significant_bits() as usize + self.denominator.significant_bits() as usize
    }

    /// The value's canonical parts with a positive denominator.
    fn normalized(&self) -> (Integer, Integer) {
        if !self.denominator.is_negative() {
            return (self.numerator.clone(), self.denominator.clone());
        }
        (-self.numerator.clone(), -self.denominator.clone())
    }

    /// Exact addition; both operands canonical, the result reduced.
    pub(crate) fn add(&self, other: &Self) -> Self {
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        Self::reduced(n1 * &d2 + &n2 * &d1, d1 * d2)
    }

    /// Exact subtraction; both operands canonical, the result reduced.
    pub(crate) fn sub(&self, other: &Self) -> Self {
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        Self::reduced(n1 * &d2 - &n2 * &d1, d1 * d2)
    }

    /// Exact multiplication; both operands canonical, the result reduced.
    pub(crate) fn mul(&self, other: &Self) -> Self {
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        Self::reduced(n1 * n2, d1 * d2)
    }

    /// The exact quotient; `other` must be nonzero, the result reduced.
    pub(crate) fn divide(&self, other: &Self) -> Self {
        debug_assert!(
            !other.is_zero(),
            "zero divisor is the interpretation's value"
        );
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        Self::reduced(n1 * d2, d1 * n2)
    }

    /// The additive inverse; the result reduced.
    pub(crate) fn negated(&self) -> Self {
        let (n, d) = self.normalized();
        Self::reduced(-n, d)
    }

    fn reduced(numerator: Integer, denominator: Integer) -> Self {
        let (numerator, denominator) = if denominator.is_negative() {
            (-numerator, -denominator)
        } else {
            (numerator, denominator)
        };
        if numerator.is_zero() {
            return Self::from_parts(Integer::from(0), Integer::from(1));
        }
        let divisor = numerator.clone().abs().gcd(&denominator);
        let (numerator, _) = numerator.div_rem(divisor.clone());
        let (denominator, _) = denominator.div_rem(divisor);
        Self::from_parts(numerator, denominator)
    }
}

impl PartialEq for RealRational {
    fn eq(&self, other: &Self) -> bool {
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        if d1.is_zero() || d2.is_zero() {
            return n1 == n2 && d1 == d2;
        }
        n1 * d2 == n2 * d1
    }
}

impl Eq for RealRational {}

impl PartialOrd for RealRational {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RealRational {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let (n1, d1) = self.normalized();
        let (n2, d2) = other.normalized();
        if d1.is_zero() || d2.is_zero() {
            return n1.cmp(&n2).then_with(|| d1.cmp(&d2));
        }
        (n1 * d2).cmp(&(n2 * d1))
    }
}

#[derive(Clone, Debug)]
pub(crate) enum RealEvalValue {
    Real(RealRational),
    Int(Integer),
    Boolean(bool),
    Member(RealMemberId),
}

impl RealEvalValue {
    pub(crate) fn sort(&self) -> RealSort {
        match self {
            Self::Real(_) => RealSort::Real,
            Self::Int(_) => RealSort::Int,
            Self::Boolean(_) => RealSort::Boolean,
            Self::Member(member) => RealSort::Declared(member.sort),
        }
    }
}

impl PartialEq for RealEvalValue {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Real(a), Self::Real(b)) => a == b,
            (Self::Int(a), Self::Int(b)) => a == b,
            (Self::Boolean(a), Self::Boolean(b)) => a == b,
            (Self::Member(a), Self::Member(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for RealEvalValue {}

// ------------------------------------------------------------------ the table

/// One node's kind. The last group is recognized by the table but not
/// built by the evaluator: it reports incomplete with its kind, never a
/// value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum RealNodeKind {
    Variable(u32),
    RealNumeral,
    IntNumeral,
    BoolLiteral(bool),
    UnaryMinus,
    Add,
    Mul,
    Sub,
    Div,
    IntDiv,
    IntMod,
    IntAbs,
    ToReal,
    ToInt,
    IsInt,
    LessThan,
    LessEqual,
    GreaterThan,
    GreaterEqual,
    Equal,
    Distinct,
    Itte,
    Not,
    And,
    Or,
    Xor,
    Implies,
    Function(u32),
    Power,
    AbsoluteValue,
    Floor,
    Ceiling,
    Round,
}

/// One post-order node: its kind, its result sort, the earlier nodes it
/// reads, and the exact rational for numeral nodes; an integer numeral
/// stores its value as the rational over one.
#[derive(Clone, Debug)]
pub(crate) struct RealNode {
    pub kind: RealNodeKind,
    pub sort: RealSort,
    pub args: Box<[u32]>,
    pub constant: Option<RealRational>,
}

/// One problem symbol: a constant or a function.
#[derive(Clone, Debug)]
pub(crate) struct RealSymbol {
    pub name: String,
    pub result_sort: RealSort,
    pub argument_sorts: Box<[RealSort]>,
}

/// One row of a function interpretation: argument values to result value.
#[derive(Clone, Debug)]
pub(crate) struct RealFunctionRow {
    pub arguments: Box<[u32]>,
    pub result: u32,
}

/// A total function interpretation: finitely many rows plus the default
/// result for every argument tuple the rows do not name.
#[derive(Clone, Debug)]
pub(crate) struct RealFunctionInterpretation {
    pub rows: Box<[RealFunctionRow]>,
    pub default: u32,
}

/// One total exceptional operator: SMT-LIB division is total, so
/// `(/ x 0)` is some value; integer `div` and `mod` are total the same
/// way, so `(div m 0)` and `(mod m 0)` are some integers, each a
/// function of the numerator's value. The model carries each
/// interpretation like any other function: rows from the numerator's
/// value to the result plus a default, keyed by operator, not by name.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum RealExceptionalOperator {
    Division,
    IntegerDivision,
    IntegerModulus,
}

impl RealExceptionalOperator {
    /// The sort of the numerator value and of the result for this
    /// operator.
    pub(crate) fn sort(&self) -> RealSort {
        match self {
            Self::Division => RealSort::Real,
            Self::IntegerDivision | Self::IntegerModulus => RealSort::Int,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct RealExceptionalInterpretation {
    pub operator: RealExceptionalOperator,
    pub rows: Box<[RealFunctionRow]>,
    pub default: u32,
}

/// The candidate model: every symbol's value, every function's total
/// interpretation, and the total exceptional operators.
#[derive(Clone, Debug)]
pub(crate) struct RealModel {
    pub symbols: Box<[RealSymbol]>,
    pub values: Box<[RealEvalValue]>,
    pub symbol_values: Box<[Option<u32>]>,
    pub interpretations: Box<[Option<RealFunctionInterpretation>]>,
    pub exceptional: Box<[RealExceptionalInterpretation]>,
}

#[cfg(feature = "test-panic-injection")]
impl RealModel {
    /// The model with its first Real or Int value raised by one: a false candidate planted before
    /// the evaluation.
    pub(crate) fn raised(&self) -> Self {
        let mut model = self.clone();
        for value in model.values.iter_mut() {
            match value {
                RealEvalValue::Real(rational) => {
                    *rational = RealRational::from_parts(
                        Integer::from(rational.numerator() + rational.denominator()),
                        rational.denominator().clone(),
                    );
                    break;
                }
                RealEvalValue::Int(integer) => {
                    *integer += 1;
                    break;
                }
                RealEvalValue::Boolean(_) | RealEvalValue::Member(_) => {}
            }
        }
        model
    }
}

/// One root: the node holding it and its position in the problem.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RealRoot {
    pub node: u32,
    pub position: usize,
}

/// The roots of the problem, assertions first and assumptions separately.
#[derive(Clone, Debug)]
pub(crate) struct RealRoots {
    pub assertions: Box<[RealRoot]>,
    pub assumptions: Box<[RealRoot]>,
}

/// The two bounds the evaluator enforces while computing values.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RealLimits {
    /// The most unique nodes the evaluator may process.
    pub unique_nodes: usize,
    /// The most significant bits any intermediate value may carry.
    pub rational_bits: usize,
}

impl RealLimits {
    pub(crate) fn unbounded() -> Self {
        Self {
            unique_nodes: usize::MAX,
            rational_bits: usize::MAX,
        }
    }
}

// --------------------------------------------------------------- the verdict

/// Where a stored rational lives, so a malformed pair names its home.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealValueSite {
    ModelValue(u32),
    Numeral(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealRationalDefect {
    ZeroDenominator,
    NegativeDenominator,
    NonReduced,
    NonCanonicalZero,
    NonInteger,
}

/// Where one table that is too long for 32-bit addressing lives.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealTableSite {
    Nodes,
    Values,
    Symbols,
    Exceptional,
    Roots,
    FunctionRows(u32),
    ExceptionalRows(u32),
}

/// Where a value is used inside one interpretation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealResultSite {
    Row(u32),
    Default,
}

/// The candidate is malformed: a symbol with no value, a value of the
/// wrong sort, an interpretation whose rows do not fit, a node whose
/// arguments do not fit its kind, an argument index that is not an
/// earlier node, a table longer than its identifiers reach. The
/// evaluator never repairs a model; this names the node or symbol and
/// stops the check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealArtifactError {
    ArgumentNotEarlier {
        node: u32,
        argument: u32,
    },
    ArgumentCount {
        node: u32,
        kind: RealNodeKind,
        expected: usize,
        found: usize,
    },
    ArgumentSort {
        node: u32,
        argument: u32,
        expected: RealSort,
        found: RealSort,
    },
    ResultSort {
        node: u32,
        expected: RealSort,
        found: RealSort,
    },
    MissingNumeral {
        node: u32,
    },
    SymbolValueMissing {
        symbol: u32,
    },
    UnexpectedNumeral {
        node: u32,
    },
    UnknownSymbol {
        node: u32,
        symbol: u32,
    },
    VariableSymbolIsFunction {
        node: u32,
        symbol: u32,
    },
    FunctionSymbolIsConstant {
        node: u32,
        symbol: u32,
    },
    RootNodeOutOfTable {
        root: u32,
        node: u32,
    },
    RootNotBoolean {
        root: u32,
        node: u32,
        sort: RealSort,
    },
    ModelEntryCount {
        expected_symbols: usize,
        found: usize,
    },
    TableTooLarge {
        site: RealTableSite,
        found: usize,
    },
    UnknownValue {
        index: u32,
    },
    MalformedRational {
        site: RealValueSite,
        defect: RealRationalDefect,
    },
    SymbolValueSort {
        symbol: u32,
        expected: RealSort,
        found: RealSort,
    },
    MissingInterpretation {
        symbol: u32,
    },
    UnexpectedInterpretation {
        symbol: u32,
    },
    InterpretationArity {
        symbol: u32,
        row: u32,
        expected: usize,
        found: usize,
    },
    InterpretationArgumentSort {
        symbol: u32,
        row: u32,
        slot: usize,
        expected: RealSort,
        found: RealSort,
    },
    InterpretationResultSort {
        symbol: u32,
        site: RealResultSite,
        expected: RealSort,
        found: RealSort,
    },
    DuplicateRow {
        symbol: u32,
        row: u32,
        duplicate_of: u32,
    },
    ConflictingRow {
        symbol: u32,
        row: u32,
        conflict_with: u32,
    },
    DuplicateExceptional {
        at: u32,
        operator: RealExceptionalOperator,
    },
    ExceptionalArity {
        at: u32,
        row: u32,
        found: usize,
    },
    ExceptionalArgumentSort {
        at: u32,
        row: u32,
        found: RealSort,
    },
    ExceptionalResultSort {
        at: u32,
        site: RealResultSite,
        found: RealSort,
    },
    DuplicateExceptionalRow {
        at: u32,
        row: u32,
        duplicate_of: u32,
    },
    ConflictingExceptionalRow {
        at: u32,
        row: u32,
        conflict_with: u32,
    },
    ExceptionalInterpretationMissing {
        node: u32,
        operator: RealExceptionalOperator,
    },
}

/// The evaluation cannot be completed: a recognized kind is not built,
/// or a bound ran out.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealBound {
    UniqueNodes(usize),
    RationalBits(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealIncomplete {
    NotSupported {
        node: u32,
        kind: RealNodeKind,
    },
    BoundExhausted {
        bound: RealBound,
        operation: RealNodeKind,
        node: u32,
    },
}

/// The first false root, named as an assertion or an assumption by position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RealFalseRoot {
    Assertion { position: usize },
    Assumption { position: usize },
}

/// The verdict: every root's truth, and the first false one if any.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RealVerdict {
    pub assertions: Box<[bool]>,
    pub assumptions: Box<[bool]>,
    pub first_false: Option<RealFalseRoot>,
}

/// The evaluator's outcome. A malformed candidate is a typed artifact
/// error, not an unknown; a not-built kind or an exhausted bound is
/// incomplete, never a value; a stopped control is its own reason.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum RealEvaluation {
    Decided(RealVerdict),
    Incomplete(RealIncomplete),
    Stopped(StopReason),
    Rejected(RealArtifactError),
}

struct Poller<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> Poller<'a> {
    fn new(control: &'a CheckControl) -> Self {
        Self {
            control,
            remaining: 0,
        }
    }

    #[inline]
    fn visit(&mut self) -> Result<(), StopReason> {
        if self.remaining == 0 {
            self.poll()?;
        }
        self.remaining -= 1;
        Ok(())
    }

    #[cold]
    fn poll(&mut self) -> Result<(), StopReason> {
        self.control.poll()?;
        self.remaining = POLL_INTERVAL;
        Ok(())
    }
}

/// A table index from a 32-bit identifier. Safe because
/// `table_lengths_fit` checked every table is at most `u32::MAX`
/// before any identifier is cast: the node table, the model's values,
/// the symbols, the roots, and every interpretation's rows.
fn table_index(id: u32) -> usize {
    id as usize
}

/// Recomputes every assertion and assumption on the candidate model.
///
/// Validation sees the whole table before capability classification,
/// which sees the whole table before arithmetic; a malformed node there
/// for both is a rejection, not an unknown. Shared subterms are unique
/// nodes, so each is computed once in the table's order and no
/// evaluation recurses on the table's depth.
pub(crate) fn evaluate_originals(
    nodes: &[RealNode],
    roots: &RealRoots,
    model: &RealModel,
    limits: &RealLimits,
    control: &CheckControl,
) -> RealEvaluation {
    let mut poller = Poller::new(control);
    if let Err(reason) = poller.visit() {
        return RealEvaluation::Stopped(reason);
    }
    if let Err(outcome) = validate::validate_table(nodes, roots, model, &mut poller) {
        return outcome;
    }
    if let Err(reason) = poller.visit() {
        return RealEvaluation::Stopped(reason);
    }
    match compute::first_unsupported(nodes, &mut poller) {
        Err(reason) => return RealEvaluation::Stopped(reason),
        Ok(Some(node)) => {
            return RealEvaluation::Incomplete(RealIncomplete::NotSupported {
                node: node as u32,
                kind: nodes[node].kind,
            });
        }
        Ok(None) => {}
    }
    compute::evaluate_values(nodes, roots, model, limits, &mut poller)
}

impl RealRational {
    fn into_value(self) -> RealEvalValue {
        RealEvalValue::Real(self)
    }

    /// The value is checked integral before an integer numeral is
    /// computed; the canonical integral rational carries the integer in
    /// its numerator.
    fn into_int_value(self) -> RealEvalValue {
        RealEvalValue::Int(self.numerator)
    }
}

impl RealEvalValue {
    fn as_rational(&self) -> &RealRational {
        match self {
            Self::Real(rational) => rational,
            _ => unreachable!("arithmetic arguments are checked Real"),
        }
    }

    fn as_int(&self) -> &Integer {
        match self {
            Self::Int(integer) => integer,
            _ => unreachable!("integer arguments are checked Int"),
        }
    }

    fn as_rational_opt(&self) -> Option<&RealRational> {
        match self {
            Self::Real(rational) => Some(rational),
            _ => None,
        }
    }
}

#[path = "real_eval_compute.rs"]
mod compute;
#[path = "real_eval_validate.rs"]
mod validate;

#[cfg(test)]
#[path = "real_eval_bounds_tests.rs"]
mod bounds_tests;
#[cfg(test)]
#[path = "real_int_reference_tests.rs"]
mod int_reference_tests;
#[cfg(test)]
#[path = "real_eval_int_tests.rs"]
mod int_tests;
#[cfg(test)]
#[path = "real_reference_tests.rs"]
mod reference_tests;
#[cfg(test)]
#[path = "real_eval_tests.rs"]
mod tests;
