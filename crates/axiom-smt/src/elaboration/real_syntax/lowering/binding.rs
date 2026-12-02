//! The arithmetic lanes' binding of the lowered problem to the assertions as read.
//!
//! Two normalizers read into one interned canonical language: one from the reader's forms and declarations, with its
//! own `let`, `define-fun` and literal handling, and one from the frozen arena. Neither reads the preparation or the
//! lowering. Every canonical rule keeps the meaning of a term: a Boolean connective sorts and deduplicates its own
//! operands (one junction per application of the source, never flattened into another, so a shared operand costs once),
//! arithmetic becomes a linear sum over leaves with exact coefficients, and a comparison becomes one relation of a sum
//! against zero, scaled by a positive factor (an equality by any nonzero one). Equal canonical terms for every
//! assertion therefore state the same problem, so a refutation of the lowered roots refutes the assertions as read. A
//! model is judged on the read terms' canonical forms. The integer lane's binding is in `integer`.

use std::hash::{BuildHasher, Hash};

use crate::engine::hash::{FxBuildHasher, FxHashMap, FxHashSet};

use super::pipe::Parsed;
use crate::certify::real_eval::{RealEvalValue, RealModel};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::ir::{IrArena, IrId, IrKind, RealComparison, RealKind};
use crate::exact::{ExactInteger, ExactRational};
use crate::reader::{SExpr, SExprKind, TokenKind};
use crate::term::{Context, Operator};

mod integer;
mod nonlinear;
mod typed;

pub(in crate::elaboration::real_syntax) use nonlinear::{
    polynomial_inequality_candidate, positive_sum_candidate, PolynomialInequalitySearch,
    PositiveSumSearch, Source as NonlinearSource,
};

pub(in crate::elaboration::real_syntax) use integer::{
    bind as bind_integer, bind_refinement as bind_integer_refinement,
    bind_search_view as bind_integer_search_view,
};

/// Work units, one per canonical node, sum term or child read, before the binding gives up.
const WORK_BUDGET: usize = 1 << 26;

/// Why the lowered problem is not bound to the assertions as read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Unbound {
    /// The reader holds `read` assertions and the lowering `lowered` roots.
    Count { read: usize, lowered: usize },
    /// The assertion at this position states another formula than its lowered root.
    Assertion(usize),
    /// A read form outside the binding's language, or ill-sorted.
    Read(String),
    /// A lowered node outside the binding's language, or ill-sorted.
    Lowered(String),
    /// The lowered rows besides the roots are not exactly the rows that define its fresh variables.
    Definitions,
    /// The work budget ran out.
    Budget,
    /// The caller's stop control fired.
    Stopped,
}

type Id = u32;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Relation {
    /// The sum is at most zero.
    Le,
    /// The sum is below zero.
    Lt,
    /// The sum is zero.
    Eq,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Form {
    Const(bool),
    /// A Boolean constant, by its symbol in the reader's environment.
    Var(usize),
    Not(Id),
    /// Two or more conjuncts, sorted, no duplicate, none a constant.
    And(Vec<Id>),
    Or(Vec<Id>),
    /// Two distinct operands, the smaller first.
    Iff(Id, Id),
    /// A sum, at least one leaf, against zero.
    Atom(Relation, Id),
}

/// A linear sum: leaves by increasing id with nonzero coefficients, and a constant.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Sum {
    terms: Vec<(Id, ExactRational)>,
    constant: ExactRational,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Leaf {
    /// A Real constant, by its symbol in the reader's environment.
    Var(usize),
    /// A numeric `ite` over a form and two sums.
    Ite(Id, Id, Id),
    /// The integer quotient of a sum by a nonzero integer, as `div` defines it.
    Div(Id, ExactRational),
    /// The remainder of a sum by a nonzero integer, as `mod` defines it.
    Mod(Id, ExactRational),
    /// A Boolean constant as the integer 1 when true and 0 when false, by its symbol in the reader's environment.
    Proxy(usize),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Value {
    Form(Id),
    Sum(Id),
}

fn zero() -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(0))
}

fn one() -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(1))
}

fn is_zero(value: &ExactRational) -> bool {
    *value == zero()
}

/// The quotient (or with `remainder` the remainder) of two integers, the divisor nonzero, as SMT-LIB's `div` and `mod`
/// define them: the remainder lies between 0 and the divisor's absolute value less one. `None` off the integers.
fn euclid(
    numerator: &ExactRational,
    divisor: &ExactRational,
    remainder: bool,
) -> Option<ExactRational> {
    if numerator.denominator() != ExactInteger::from(1)
        || divisor.denominator() != ExactInteger::from(1)
        || is_zero(divisor)
    {
        return None;
    }
    let (quotient, rest) = numerator
        .numerator()
        .to_rug()
        .div_rem_euc(divisor.numerator().to_rug());
    let value = if remainder { rest } else { quotient };
    Some(ExactRational::from_integer(ExactInteger::from_rug(value)))
}

/// No id: the end of a hash's chain.
const NONE: Id = Id::MAX;

/// Values by id, each stored once: a hash's ids are chained from the last one interned under it.
struct Interner<T> {
    items: Vec<T>,
    heads: FxHashMap<u64, Id>,
    /// Per id, the id interned before it under the same hash, or `NONE`.
    next: Vec<Id>,
}

impl<T> Default for Interner<T> {
    fn default() -> Self {
        Self {
            items: Vec::new(),
            heads: FxHashMap::default(),
            next: Vec::new(),
        }
    }
}

impl<T: Eq + Hash> Interner<T> {
    fn intern(&mut self, item: T) -> Result<Id, Unbound> {
        let hash = FxBuildHasher::default().hash_one(&item);
        let head = self.heads.get(&hash).copied().unwrap_or(NONE);
        let mut cursor = head;
        while cursor != NONE {
            if self.items[cursor as usize] == item {
                return Ok(cursor);
            }
            cursor = self.next[cursor as usize];
        }
        let id = Id::try_from(self.items.len())
            .ok()
            .filter(|&id| id != NONE)
            .ok_or(Unbound::Budget)?;
        self.items.push(item);
        self.next.push(head);
        self.heads.insert(hash, id);
        Ok(id)
    }
}

impl<T> std::ops::Index<usize> for Interner<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        &self.items[index]
    }
}

/// The interned canonical terms both normalizers build.
#[derive(Default)]
struct Store {
    forms: Interner<Form>,
    sums: Interner<Sum>,
    leaves: Interner<Leaf>,
    /// Each leaf's sum, the leaf alone, by leaf.
    leaf_sums: Vec<Id>,
    work: usize,
}

impl Store {
    fn charge(&mut self, units: usize) -> Result<(), Unbound> {
        self.work = self.work.saturating_add(units);
        if self.work > WORK_BUDGET {
            return Err(Unbound::Budget);
        }
        Ok(())
    }

    fn form(&mut self, form: Form) -> Result<Id, Unbound> {
        self.charge(1)?;
        self.forms.intern(form)
    }

    fn sum(&mut self, sum: Sum) -> Result<Id, Unbound> {
        self.charge(1 + sum.terms.len())?;
        self.sums.intern(sum)
    }

    /// The sum of `leaf` alone.
    fn leaf(&mut self, leaf: Leaf) -> Result<Id, Unbound> {
        self.charge(1)?;
        let id = self.leaves.intern(leaf)?;
        if let Some(&sum) = self.leaf_sums.get(id as usize) {
            // The work of the sum's lookup.
            self.charge(2)?;
            return Ok(sum);
        }
        let sum = self.sum(Sum {
            terms: vec![(id, one())],
            constant: zero(),
        })?;
        self.leaf_sums.push(sum);
        Ok(sum)
    }

    fn constant(&mut self, value: ExactRational) -> Result<Id, Unbound> {
        self.sum(Sum {
            terms: Vec::new(),
            constant: value,
        })
    }

    fn constant_of(&self, sum: Id) -> Option<&ExactRational> {
        let sum = &self.sums[sum as usize];
        sum.terms.is_empty().then_some(&sum.constant)
    }

    fn not(&mut self, operand: Id) -> Result<Id, Unbound> {
        match self.forms[operand as usize] {
            Form::Const(value) => self.form(Form::Const(!value)),
            Form::Not(inner) => Ok(inner),
            _ => self.form(Form::Not(operand)),
        }
    }

    /// A conjunction (`conjunction`) or a disjunction of `operands`; an operand that is itself a junction stays one
    /// operand.
    fn junction(&mut self, conjunction: bool, operands: &[Id]) -> Result<Id, Unbound> {
        let mut flat = Vec::with_capacity(operands.len());
        for &operand in operands {
            self.charge(1)?;
            match &self.forms[operand as usize] {
                Form::Const(value) if *value == conjunction => {}
                Form::Const(_) => return self.form(Form::Const(!conjunction)),
                _ => flat.push(operand),
            }
        }
        flat.sort_unstable();
        flat.dedup();
        match flat.len() {
            0 => self.form(Form::Const(conjunction)),
            1 => Ok(flat[0]),
            _ if conjunction => self.form(Form::And(flat)),
            _ => self.form(Form::Or(flat)),
        }
    }

    fn iff(&mut self, left: Id, right: Id) -> Result<Id, Unbound> {
        if left == right {
            return self.form(Form::Const(true));
        }
        self.form(Form::Iff(left.min(right), left.max(right)))
    }

    /// A Boolean `ite` as the disjunction of its two guarded branches.
    fn ite_form(&mut self, condition: Id, then: Id, otherwise: Id) -> Result<Id, Unbound> {
        let first = self.junction(true, &[condition, then])?;
        let negated = self.not(condition)?;
        let second = self.junction(true, &[negated, otherwise])?;
        self.junction(false, &[first, second])
    }

    fn ite_sum(&mut self, condition: Id, then: Id, otherwise: Id) -> Result<Id, Unbound> {
        match self.forms[condition as usize] {
            Form::Const(true) => Ok(then),
            Form::Const(false) => Ok(otherwise),
            _ if then == otherwise => Ok(then),
            _ => self.leaf(Leaf::Ite(condition, then, otherwise)),
        }
    }

    /// `factor` times `sum`.
    fn scale(&mut self, sum: Id, factor: &ExactRational) -> Result<Id, Unbound> {
        if is_zero(factor) {
            return self.constant(zero());
        }
        let source = &self.sums[sum as usize];
        let scaled = Sum {
            terms: source
                .terms
                .iter()
                .map(|(leaf, coefficient)| (*leaf, coefficient.mul(factor)))
                .collect(),
            constant: source.constant.mul(factor),
        };
        self.sum(scaled)
    }

    /// The sum of `operands`, each times its sign: `true` adds, `false` subtracts.
    fn add(&mut self, operands: &[(Id, bool)]) -> Result<Id, Unbound> {
        let signed: Vec<(Id, ExactRational)> = operands
            .iter()
            .map(|&(operand, positive)| (operand, if positive { one() } else { one().neg() }))
            .collect();
        self.linear(&signed, zero())
    }

    /// The sum of `terms`, each a sum times its coefficient, and `constant`.
    fn linear(
        &mut self,
        terms: &[(Id, ExactRational)],
        constant: ExactRational,
    ) -> Result<Id, Unbound> {
        let mut scaled: Vec<(Id, ExactRational)> = Vec::new();
        let mut constant = constant;
        for (operand, factor) in terms {
            let source = &self.sums[*operand as usize];
            self.work = self.work.saturating_add(1 + source.terms.len());
            scaled.extend(
                source
                    .terms
                    .iter()
                    .map(|(leaf, coefficient)| (*leaf, coefficient.mul(factor))),
            );
            constant = constant.add(&source.constant.mul(factor));
        }
        self.charge(0)?;
        scaled.sort_unstable_by_key(|(leaf, _)| *leaf);
        let mut terms: Vec<(Id, ExactRational)> = Vec::with_capacity(scaled.len());
        for (leaf, coefficient) in scaled {
            match terms.last_mut() {
                Some((last, total)) if *last == leaf => *total = total.add(&coefficient),
                _ => terms.push((leaf, coefficient)),
            }
        }
        terms.retain(|(_, coefficient)| !is_zero(coefficient));
        self.sum(Sum { terms, constant })
    }

    /// `div` (or with `remainder` `mod`) of `numerator` by a nonzero integer constant `divisor`; `None` otherwise.
    fn division(
        &mut self,
        numerator: Id,
        divisor: Id,
        remainder: bool,
    ) -> Result<Option<Id>, Unbound> {
        let Some(divisor) = self.constant_of(divisor).cloned() else {
            return Ok(None);
        };
        if divisor.denominator() != ExactInteger::from(1) || is_zero(&divisor) {
            return Ok(None);
        }
        if let Some(value) = self.constant_of(numerator).cloned() {
            return match euclid(&value, &divisor, remainder) {
                Some(value) => self.constant(value).map(Some),
                None => Ok(None),
            };
        }
        let leaf = if remainder {
            Leaf::Mod(numerator, divisor)
        } else {
            Leaf::Div(numerator, divisor)
        };
        self.leaf(leaf).map(Some)
    }

    /// `abs` of `operand`: the `ite` of `operand >= 0`, `operand` and its negation.
    fn absolute(&mut self, operand: Id) -> Result<Id, Unbound> {
        if let Some(value) = self.constant_of(operand).cloned() {
            return self.constant(value.abs());
        }
        let origin = self.constant(zero())?;
        let condition = self.compare(RealComparison::Ge, operand, origin)?;
        let negated = self.scale(operand, &one().neg())?;
        self.ite_sum(condition, operand, negated)
    }

    fn product(&mut self, left: Id, right: Id) -> Result<Option<Id>, Unbound> {
        if let Some(factor) = self.constant_of(left).cloned() {
            return self.scale(right, &factor).map(Some);
        }
        if let Some(factor) = self.constant_of(right).cloned() {
            return self.scale(left, &factor).map(Some);
        }
        Ok(None)
    }

    /// `left / right` for a nonzero constant `right`; `None` otherwise.
    fn quotient(&mut self, left: Id, right: Id) -> Result<Option<Id>, Unbound> {
        match self.constant_of(right).cloned() {
            Some(divisor) if !is_zero(&divisor) => {
                let factor = one().div(&divisor).map_err(|_| Unbound::Budget)?;
                self.scale(left, &factor).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// `sum` against zero by `relation`: a constant sum decides; otherwise the first leaf's coefficient is scaled to
    /// one in absolute value, and to one exactly for an equality.
    fn atom(&mut self, relation: Relation, sum: Id) -> Result<Id, Unbound> {
        let source = &self.sums[sum as usize];
        let Some((_, lead)) = source.terms.first() else {
            let value = &source.constant;
            let holds = match relation {
                Relation::Le => *value <= zero(),
                Relation::Lt => *value < zero(),
                Relation::Eq => is_zero(value),
            };
            return self.form(Form::Const(holds));
        };
        let lead = if relation == Relation::Eq {
            lead.clone()
        } else {
            lead.abs()
        };
        let factor = one().div(&lead).map_err(|_| Unbound::Budget)?;
        let normal = self.scale(sum, &factor)?;
        self.form(Form::Atom(relation, normal))
    }

    /// `left` against `right` by an ordering comparison.
    fn compare(&mut self, comparison: RealComparison, left: Id, right: Id) -> Result<Id, Unbound> {
        match comparison {
            RealComparison::Le => {
                let sum = self.add(&[(left, true), (right, false)])?;
                self.atom(Relation::Le, sum)
            }
            RealComparison::Lt => {
                let sum = self.add(&[(left, true), (right, false)])?;
                self.atom(Relation::Lt, sum)
            }
            RealComparison::Ge => {
                let sum = self.add(&[(right, true), (left, false)])?;
                self.atom(Relation::Le, sum)
            }
            RealComparison::Gt => {
                let sum = self.add(&[(right, true), (left, false)])?;
                self.atom(Relation::Lt, sum)
            }
        }
    }

    /// The equality of two values of one sort; `None` when the sorts differ.
    fn equal(&mut self, left: Value, right: Value) -> Result<Option<Id>, Unbound> {
        match (left, right) {
            (Value::Form(left), Value::Form(right)) => self.iff(left, right).map(Some),
            (Value::Sum(left), Value::Sum(right)) => {
                let sum = self.add(&[(left, true), (right, false)])?;
                self.atom(Relation::Eq, sum).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The adjacent-pair conjunction of a chain of equalities.
    fn equal_chain(&mut self, operands: &[Value]) -> Result<Option<Id>, Unbound> {
        let mut pairs = Vec::with_capacity(operands.len().saturating_sub(1));
        for pair in operands.windows(2) {
            match self.equal(pair[0], pair[1])? {
                Some(atom) => pairs.push(atom),
                None => return Ok(None),
            }
        }
        self.pairs(&pairs).map(Some)
    }

    /// The conjunction of a chain's pairs as both lowerings build it: ((p0 and p1) and p2) ...
    fn pairs(&mut self, pairs: &[Id]) -> Result<Id, Unbound> {
        let Some((&first, rest)) = pairs.split_first() else {
            return self.form(Form::Const(true));
        };
        let mut result = first;
        for &pair in rest {
            result = self.junction(true, &[result, pair])?;
        }
        Ok(result)
    }

    /// The all-pairs conjunction of disequalities.
    fn distinct(&mut self, operands: &[Value]) -> Result<Option<Id>, Unbound> {
        let mut pairs = Vec::new();
        for (index, &left) in operands.iter().enumerate() {
            for &right in &operands[index + 1..] {
                let Some(atom) = self.equal(left, right)? else {
                    return Ok(None);
                };
                pairs.push(self.not(atom)?);
            }
        }
        self.pairs(&pairs).map(Some)
    }
}

/// An operator of the binding's language applied to read or lowered operands; `None` when the operator is outside the
/// language or the operands' sorts do not fit it.
fn apply(store: &mut Store, operator: &str, operands: &[Value]) -> Result<Option<Value>, Unbound> {
    let forms: Option<Vec<Id>> = operands
        .iter()
        .map(|value| match value {
            Value::Form(id) => Some(*id),
            Value::Sum(_) => None,
        })
        .collect();
    let sums: Option<Vec<Id>> = operands
        .iter()
        .map(|value| match value {
            Value::Sum(id) => Some(*id),
            Value::Form(_) => None,
        })
        .collect();
    let count = operands.len();
    let form = |id: Result<Id, Unbound>| id.map(|id| Some(Value::Form(id)));
    let sum = |id: Result<Id, Unbound>| id.map(|id| Some(Value::Sum(id)));
    match (operator, forms, sums) {
        ("true", _, _) if count == 0 => form(store.form(Form::Const(true))),
        ("false", _, _) if count == 0 => form(store.form(Form::Const(false))),
        ("not", Some(forms), _) if count == 1 => form(store.not(forms[0])),
        ("and", Some(forms), _) if count >= 1 => form(store.junction(true, &forms)),
        ("or", Some(forms), _) if count >= 1 => form(store.junction(false, &forms)),
        ("=>", Some(forms), _) if count >= 2 => {
            // Right-associative: (=> a b c) is (=> a (=> b c)).
            let mut result = forms[count - 1];
            for &premise in forms[..count - 1].iter().rev() {
                let negated = store.not(premise)?;
                result = store.junction(false, &[negated, result])?;
            }
            form(Ok(result))
        }
        ("xor", Some(forms), _) if count >= 2 => {
            // Left-associative: (xor a b c) is (xor (xor a b) c).
            let mut result = forms[0];
            for &next in &forms[1..] {
                let same = store.iff(result, next)?;
                result = store.not(same)?;
            }
            form(Ok(result))
        }
        ("=", _, _) if count >= 2 => Ok(store.equal_chain(operands)?.map(Value::Form)),
        ("distinct", _, _) if count >= 2 => Ok(store.distinct(operands)?.map(Value::Form)),
        ("ite", _, _) if count == 3 => match operands {
            [Value::Form(condition), Value::Form(then), Value::Form(otherwise)] => {
                form(store.ite_form(*condition, *then, *otherwise))
            }
            [Value::Form(condition), Value::Sum(then), Value::Sum(otherwise)] => {
                sum(store.ite_sum(*condition, *then, *otherwise))
            }
            _ => Ok(None),
        },
        ("+", _, Some(sums)) if count >= 1 => {
            let signed: Vec<(Id, bool)> = sums.iter().map(|&id| (id, true)).collect();
            sum(store.add(&signed))
        }
        ("-", _, Some(sums)) if count == 1 => sum(store.scale(sums[0], &one().neg())),
        ("-", _, Some(sums)) if count >= 2 => {
            // Left-associative: (- a b c) is a - b - c.
            let mut signed: Vec<(Id, bool)> = vec![(sums[0], true)];
            signed.extend(sums[1..].iter().map(|&id| (id, false)));
            sum(store.add(&signed))
        }
        ("*", _, Some(sums)) if count >= 2 => {
            let mut result = sums[0];
            for &next in &sums[1..] {
                match store.product(result, next)? {
                    Some(product) => result = product,
                    None => return Ok(None),
                }
            }
            sum(Ok(result))
        }
        ("/", _, Some(sums)) if count >= 2 => {
            // Left-associative: (/ a b c) is (/ (/ a b) c).
            let mut result = sums[0];
            for &divisor in &sums[1..] {
                match store.quotient(result, divisor)? {
                    Some(quotient) => result = quotient,
                    None => return Ok(None),
                }
            }
            sum(Ok(result))
        }
        ("div", _, Some(sums)) if count >= 2 => {
            // Left-associative: (div a b c) is (div (div a b) c).
            let mut result = sums[0];
            for &divisor in &sums[1..] {
                match store.division(result, divisor, false)? {
                    Some(quotient) => result = quotient,
                    None => return Ok(None),
                }
            }
            sum(Ok(result))
        }
        ("mod", _, Some(sums)) if count == 2 => {
            Ok(store.division(sums[0], sums[1], true)?.map(Value::Sum))
        }
        ("abs", _, Some(sums)) if count == 1 => sum(store.absolute(sums[0])),
        ("<" | "<=" | ">" | ">=", _, Some(sums)) if count >= 2 => {
            let comparison = match operator {
                "<" => RealComparison::Lt,
                "<=" => RealComparison::Le,
                ">" => RealComparison::Gt,
                _ => RealComparison::Ge,
            };
            let mut pairs = Vec::with_capacity(count - 1);
            for pair in sums.windows(2) {
                pairs.push(store.compare(comparison, pair[0], pair[1])?);
            }
            form(store.pairs(&pairs))
        }
        _ => Ok(None),
    }
}

fn sort_fits(sort: RealSyntaxSort, value: Value) -> bool {
    matches!(
        (sort, value),
        (RealSyntaxSort::Boolean, Value::Form(_))
            | (
                RealSyntaxSort::Real | RealSyntaxSort::Integer,
                Value::Sum(_)
            )
    )
}

/// The value of a declared constant of the reader's environment.
fn declared(
    store: &mut Store,
    symbol: usize,
    sort: RealSyntaxSort,
) -> Result<Option<Value>, Unbound> {
    match sort {
        RealSyntaxSort::Boolean => store
            .form(Form::Var(symbol))
            .map(|id| Some(Value::Form(id))),
        RealSyntaxSort::Real | RealSyntaxSort::Integer => {
            store.leaf(Leaf::Var(symbol)).map(|id| Some(Value::Sum(id)))
        }
        RealSyntaxSort::Uninterpreted(_) => Ok(None),
    }
}

/// The step the reader's side takes next.
enum Task<'a> {
    Visit(&'a SExpr),
    /// Apply this list's head to the values its operands left.
    Apply(&'a SExpr, usize),
    /// Bind the values the `let` bindings left, then read the body.
    Bind(&'a [SExpr], &'a SExpr),
    /// Drop the `let` bindings again.
    Unbind(&'a [SExpr]),
    /// Leave a defined function's body: memoize its value under this call.
    Return(usize, Vec<Value>),
    /// Leave a label's term: memoize its value under the label.
    Label(&'a str),
}

fn atom_text(form: &SExpr) -> Option<(&str, TokenKind)> {
    match &form.kind {
        SExprKind::Atom(token) => Some((token.text.as_str(), token.kind)),
        SExprKind::List(_) => None,
    }
}

/// The name a `let` binding binds; the binding was checked when its `let` was visited.
fn bound_name(binding: &SExpr) -> &str {
    let SExprKind::List(pair) = &binding.kind else {
        unreachable!("checked at the let")
    };
    atom_text(&pair[0]).expect("checked at the let").0
}

/// The exact value of a numeral or decimal spelling.
fn literal(text: &str, kind: TokenKind) -> Option<ExactRational> {
    match kind {
        TokenKind::Numeral => Some(ExactRational::from_integer(ExactInteger::parse(text).ok()?)),
        TokenKind::Decimal => {
            let (whole, fraction) = text.split_once('.')?;
            let digits = ExactInteger::parse(&format!("{whole}{fraction}")).ok()?;
            let scale = ExactInteger::from(10).pow(u32::try_from(fraction.len()).ok()?);
            ExactRational::new(digits, scale).ok()
        }
        _ => None,
    }
}

/// The index `n` of a `(_ divisible n)` head, a positive numeral.
fn divisible_index(head: &SExpr) -> Option<ExactRational> {
    let SExprKind::List(parts) = &head.kind else {
        return None;
    };
    match parts.as_slice() {
        [underscore, name, index]
            if atom_text(underscore) == Some(("_", TokenKind::Reserved))
                && matches!(
                    atom_text(name),
                    Some((
                        "divisible",
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ))
                ) =>
        {
            let (text, kind) = atom_text(index)?;
            let value = literal(text, kind).filter(|_| kind == TokenKind::Numeral)?;
            (value > zero()).then_some(value)
        }
        _ => None,
    }
}

/// The operator spelling of a list's head, and the list's operands.
fn application(form: &SExpr) -> Option<(&str, &[SExpr])> {
    match &form.kind {
        SExprKind::List(children) => {
            let (head, _) = children.first().and_then(atom_text).filter(|(_, kind)| {
                matches!(
                    kind,
                    TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
                )
            })?;
            Some((head, &children[1..]))
        }
        SExprKind::Atom(_) => None,
    }
}

/// The operands of an application, a sum chain read as one sum: a `+` operand of a `+` contributes its operands, and a
/// `-` of two or more operands that is the first operand of a `-` contributes its own. The sum is the same.
fn chain_operands(form: &SExpr) -> Vec<&SExpr> {
    let Some((head, operands)) = application(form) else {
        unreachable!("an application is a list with an operator")
    };
    match head {
        "+" => {
            let mut found = Vec::with_capacity(operands.len());
            let mut stack: Vec<&SExpr> = operands.iter().rev().collect();
            while let Some(operand) = stack.pop() {
                match application(operand) {
                    Some(("+", inner)) if !inner.is_empty() => stack.extend(inner.iter().rev()),
                    _ => found.push(operand),
                }
            }
            found
        }
        "-" if operands.len() >= 2 => {
            let mut rests = vec![&operands[1..]];
            let mut first = &operands[0];
            while let Some(("-", inner)) = application(first) {
                if inner.len() < 2 {
                    break;
                }
                rests.push(&inner[1..]);
                first = &inner[0];
            }
            let mut found = vec![first];
            for rest in rests.into_iter().rev() {
                found.extend(rest);
            }
            found
        }
        _ => operands.iter().collect(),
    }
}

fn unread(form: &SExpr, why: &str) -> Unbound {
    let text = match &form.kind {
        SExprKind::Atom(token) => token.text.clone(),
        SExprKind::List(children) => match children.first().and_then(atom_text) {
            Some((head, _)) => format!("({head} ...)"),
            None => "(...)".to_string(),
        },
    };
    Unbound::Read(format!("{why}: {text}"))
}

trait ReadStore {
    fn charge(&mut self, units: usize) -> Result<(), Unbound>;
    fn constant(&mut self, value: ExactRational) -> Result<Value, Unbound>;
    fn boolean(&mut self, value: bool) -> Result<Value, Unbound>;
    fn declared(&mut self, symbol: usize, sort: RealSyntaxSort) -> Result<Option<Value>, Unbound>;
    fn apply(&mut self, head: &str, args: &[Value]) -> Result<Option<Value>, Unbound>;
    fn flatten_linear(&self) -> bool {
        true
    }
}

impl ReadStore for Store {
    fn charge(&mut self, units: usize) -> Result<(), Unbound> {
        Store::charge(self, units)
    }
    fn constant(&mut self, value: ExactRational) -> Result<Value, Unbound> {
        Store::constant(self, value).map(Value::Sum)
    }
    fn boolean(&mut self, value: bool) -> Result<Value, Unbound> {
        self.form(Form::Const(value)).map(Value::Form)
    }
    fn declared(&mut self, symbol: usize, sort: RealSyntaxSort) -> Result<Option<Value>, Unbound> {
        declared(self, symbol, sort)
    }
    fn apply(&mut self, head: &str, args: &[Value]) -> Result<Option<Value>, Unbound> {
        apply(self, head, args)
    }
}

/// The reader's side: the assertions as read, with the environment's own declarations and definitions.
struct ReadSide<'a> {
    parsed: &'a Parsed,
    /// Defined-function calls already read: (definition, arguments) to the body's value.
    calls: FxHashMap<(usize, Vec<Value>), Value>,
    /// Each `:named` label of the assertions and definition bodies, to the term it names: collected on the first
    /// symbol the reader's side does not otherwise know.
    labels: Option<FxHashMap<&'a str, &'a SExpr>>,
    /// Labels already read, to their terms' values.
    named: FxHashMap<&'a str, Value>,
}

impl<'a> ReadSide<'a> {
    fn new(parsed: &'a Parsed) -> Self {
        Self {
            parsed,
            calls: FxHashMap::default(),
            labels: None,
            named: FxHashMap::default(),
        }
    }

    /// The label `text` and the term it names, if `text` is a label.
    fn label(&mut self, text: &str) -> Option<(&'a str, &'a SExpr)> {
        let parsed = self.parsed;
        let labels = self.labels.get_or_insert_with(|| Self::labels(parsed));
        labels
            .get_key_value(text)
            .map(|(&label, &term)| (label, term))
    }

    fn labels(parsed: &'a Parsed) -> FxHashMap<&'a str, &'a SExpr> {
        let mut labels = FxHashMap::default();
        let mut stack: Vec<&'a SExpr> = parsed.forms.iter().collect();
        stack.extend(
            parsed
                .environment
                .definitions
                .iter()
                .map(|definition| &definition.body),
        );
        while let Some(form) = stack.pop() {
            let SExprKind::List(children) = &form.kind else {
                continue;
            };
            if let (Some(("!", TokenKind::Reserved)), Some(term)) =
                (children.first().and_then(atom_text), children.get(1))
            {
                for pair in children[2..].windows(2) {
                    if let (
                        Some((":named", TokenKind::Keyword)),
                        Some((label, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)),
                    ) = (atom_text(&pair[0]), atom_text(&pair[1]))
                    {
                        labels.insert(label, term);
                    }
                }
            }
            stack.extend(children);
        }
        labels
    }

    /// The value of the assertion `root`. Each defined function's body is read with only its parameters in scope.
    fn read(
        &mut self,
        store: &mut impl ReadStore,
        control: &CheckControl,
        root: &'a SExpr,
    ) -> Result<Value, Unbound> {
        let environment = &self.parsed.environment;
        // The names in scope, innermost last per name: an assertion's `let` bindings, or a body's parameters and
        // `let` bindings.
        let mut scopes: Vec<FxHashMap<&'a str, Vec<Value>>> = vec![FxHashMap::default()];
        // The labels whose terms are being read.
        let mut reading: FxHashSet<&'a str> = FxHashSet::default();
        let mut tasks = vec![Task::Visit(root)];
        let mut values: Vec<Value> = Vec::new();
        let mut polled = 0usize;
        while let Some(task) = tasks.pop() {
            polled += 1;
            if polled.is_multiple_of(4096) {
                control.poll().map_err(|_| Unbound::Stopped)?;
            }
            store.charge(1)?;
            match task {
                Task::Visit(form) => match &form.kind {
                    SExprKind::Atom(token) => {
                        let text = token.text.as_str();
                        if let Some(value) = literal(text, token.kind) {
                            values.push(store.constant(value)?);
                            continue;
                        }
                        if !matches!(
                            token.kind,
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                        ) {
                            return Err(unread(form, "an unknown symbol"));
                        }
                        let scoped = scopes
                            .last()
                            .and_then(|names| names.get(text))
                            .and_then(|stack| stack.last());
                        if let Some(&value) = scoped {
                            values.push(value);
                        } else if matches!(text, "true" | "false") {
                            values.push(store.boolean(text == "true")?);
                        } else if let Some(&symbol) = environment.symbol_by_name.get(text) {
                            let declaration = &environment.symbols[symbol];
                            if !declaration.arg_sorts.is_empty() {
                                return Err(unread(form, "a function symbol without arguments"));
                            }
                            let value = store
                                .declared(symbol, declaration.result_sort)?
                                .ok_or_else(|| {
                                    unread(form, "a constant of a sort outside the binding")
                                })?;
                            values.push(value);
                        } else if let Some(&definition) = environment.definition_by_name.get(text) {
                            if !environment.definitions[definition].params.is_empty() {
                                return Err(unread(form, "a defined function without arguments"));
                            }
                            match self.calls.get(&(definition, Vec::new())) {
                                Some(&value) => values.push(value),
                                None => {
                                    scopes.push(FxHashMap::default());
                                    tasks.push(Task::Return(definition, Vec::new()));
                                    tasks.push(Task::Visit(
                                        &environment.definitions[definition].body,
                                    ));
                                }
                            }
                        } else if let Some((label, term)) = self.label(text) {
                            // A label names a closed term: it is read with no name in scope.
                            match self.named.get(label) {
                                Some(&value) => values.push(value),
                                None if reading.contains(label) => {
                                    return Err(unread(form, "a label inside its own term"));
                                }
                                None => {
                                    reading.insert(label);
                                    scopes.push(FxHashMap::default());
                                    tasks.push(Task::Label(label));
                                    tasks.push(Task::Visit(term));
                                }
                            }
                        } else {
                            return Err(unread(form, "an unknown symbol"));
                        }
                    }
                    SExprKind::List(children) => {
                        if children.first().and_then(divisible_index).is_some() {
                            tasks.push(Task::Apply(form, children.len() - 1));
                            for child in children[1..].iter().rev() {
                                tasks.push(Task::Visit(child));
                            }
                            continue;
                        }
                        let Some((head, kind)) =
                            children.first().and_then(atom_text).filter(|(_, kind)| {
                                matches!(
                                    kind,
                                    TokenKind::SimpleSymbol
                                        | TokenKind::QuotedSymbol
                                        | TokenKind::Reserved
                                )
                            })
                        else {
                            return Err(unread(form, "a list without an operator"));
                        };
                        match head {
                            "!" if kind == TokenKind::Reserved => {
                                let term = children
                                    .get(1)
                                    .ok_or_else(|| unread(form, "an empty annotation"))?;
                                tasks.push(Task::Visit(term));
                            }
                            "let" if kind == TokenKind::Reserved => {
                                let (3, Some(bindings), Some(body)) =
                                    (children.len(), children.get(1), children.get(2))
                                else {
                                    return Err(unread(form, "a malformed let"));
                                };
                                let SExprKind::List(bindings) = &bindings.kind else {
                                    return Err(unread(form, "a malformed let"));
                                };
                                tasks.push(Task::Bind(bindings, body));
                                for binding in bindings.iter().rev() {
                                    match &binding.kind {
                                        SExprKind::List(pair)
                                            if pair.len() == 2
                                                && matches!(
                                                    atom_text(&pair[0]),
                                                    Some((
                                                        _,
                                                        TokenKind::SimpleSymbol
                                                            | TokenKind::QuotedSymbol
                                                    ))
                                                ) =>
                                        {
                                            tasks.push(Task::Visit(&pair[1]));
                                        }
                                        _ => return Err(unread(form, "a malformed let binding")),
                                    }
                                }
                            }
                            "+" | "-" if store.flatten_linear() => {
                                let operands = chain_operands(form);
                                tasks.push(Task::Apply(form, operands.len()));
                                for child in operands.into_iter().rev() {
                                    tasks.push(Task::Visit(child));
                                }
                            }
                            _ => {
                                tasks.push(Task::Apply(form, children.len() - 1));
                                for child in children[1..].iter().rev() {
                                    tasks.push(Task::Visit(child));
                                }
                            }
                        }
                    }
                },
                Task::Bind(bindings, body) => {
                    // Parallel binding: every bound term was read with the outer names.
                    let start = values.len() - bindings.len();
                    let bound: Vec<Value> = values.drain(start..).collect();
                    let names = scopes.last_mut().expect("a scope");
                    for (binding, value) in bindings.iter().zip(bound) {
                        names.entry(bound_name(binding)).or_default().push(value);
                    }
                    tasks.push(Task::Unbind(bindings));
                    tasks.push(Task::Visit(body));
                }
                Task::Unbind(bindings) => {
                    let names = scopes.last_mut().expect("a scope");
                    for binding in bindings {
                        names
                            .get_mut(bound_name(binding))
                            .and_then(Vec::pop)
                            .expect("bound at its let");
                    }
                }
                Task::Return(definition, arguments) => {
                    scopes.pop();
                    let value = *values.last().expect("a body leaves its value");
                    let definition_view = &environment.definitions[definition];
                    if !sort_fits(definition_view.result_sort, value) {
                        return Err(Unbound::Read(format!(
                            "the body of {} outside its sort",
                            definition_view.name
                        )));
                    }
                    self.calls.insert((definition, arguments), value);
                }
                Task::Label(label) => {
                    scopes.pop();
                    reading.remove(label);
                    let value = *values.last().expect("a term leaves its value");
                    self.named.insert(label, value);
                }
                Task::Apply(form, count) => {
                    let start = values.len() - count;
                    let SExprKind::List(children) = &form.kind else {
                        unreachable!("an application is a list")
                    };
                    if let Some(index) = divisible_index(&children[0]) {
                        // (_ divisible n) holds of t exactly when (mod t n) is zero.
                        let [operand @ Value::Sum(_)] = values[start..] else {
                            return Err(unread(form, "a divisibility of another arity or sort"));
                        };
                        values.truncate(start);
                        let divisor = store.constant(index)?;
                        let remainder = store
                            .apply("mod", &[operand, divisor])?
                            .ok_or_else(|| unread(form, "a divisibility outside the binding"))?;
                        let origin = store.constant(zero())?;
                        let atom = store.apply("=", &[remainder, origin])?.expect("two sums");
                        values.push(atom);
                        continue;
                    }
                    let (head, _) = atom_text(&children[0]).expect("checked at its visit");
                    let shadowed = scopes.last().is_some_and(|names| {
                        names.get(head).is_some_and(|stack| !stack.is_empty())
                    });
                    if shadowed {
                        return Err(unread(form, "a bound name applied"));
                    }
                    if let Some(&definition) = environment.definition_by_name.get(head) {
                        let operands = values.split_off(start);
                        let parameters = &environment.definitions[definition].params;
                        if parameters.len() != count {
                            return Err(unread(form, "a defined function with another arity"));
                        }
                        let mut names: FxHashMap<&'a str, Vec<Value>> = FxHashMap::default();
                        for ((name, sort), &value) in parameters.iter().zip(&operands) {
                            if !sort_fits(*sort, value) {
                                return Err(unread(
                                    form,
                                    "an argument outside its parameter's sort",
                                ));
                            }
                            names.entry(name.as_ref()).or_default().push(value);
                        }
                        match self.calls.get(&(definition, operands.clone())) {
                            Some(&value) => values.push(value),
                            None => {
                                scopes.push(names);
                                tasks.push(Task::Return(definition, operands));
                                tasks.push(Task::Visit(&environment.definitions[definition].body));
                            }
                        }
                        continue;
                    }
                    let value = store
                        .apply(head, &values[start..])?
                        .ok_or_else(|| unread(form, "an operator outside the binding"))?;
                    values.truncate(start);
                    values.push(value);
                }
            }
        }
        match values.as_slice() {
            [value] => Ok(*value),
            _ => Err(Unbound::Read("an assertion without one value".to_string())),
        }
    }
}

fn linear_kind(kind: IrKind) -> bool {
    matches!(
        kind,
        IrKind::Real(RealKind::Add | RealKind::Subtract | RealKind::Negate | RealKind::Scale(_))
    )
}

/// The linear nodes below `roots` whose only use is as an operand of another linear node: each is read through by
/// that node, so a chain of them is read once.
fn inner_linear(arena: &IrArena, roots: &[IrId]) -> Result<FxHashSet<IrId>, Unbound> {
    let ir = |error: crate::engine::ir::IrError| Unbound::Lowered(format!("{error:?}"));
    // Per node: its uses, whether the last use is inside a linear node, and whether it is linear itself.
    let mut uses: FxHashMap<IrId, (usize, bool)> = FxHashMap::default();
    let mut linear: FxHashSet<IrId> = FxHashSet::default();
    let mut visited: FxHashSet<IrId> = FxHashSet::default();
    let mut stack: Vec<IrId> = roots.to_vec();
    while let Some(node) = stack.pop() {
        if !visited.insert(node) {
            continue;
        }
        let view = arena.view(node).map_err(ir)?;
        let within = linear_kind(view.kind);
        if within {
            linear.insert(node);
        }
        for argument in view.arguments() {
            let entry = uses.entry(argument).or_insert((0, false));
            entry.0 += 1;
            entry.1 = within;
            stack.push(argument);
        }
    }
    Ok(linear
        .into_iter()
        .filter(|node| {
            uses.get(node)
                .is_some_and(|&(count, within)| count == 1 && within)
        })
        .collect())
}

/// The canonical sum of the linear node `node`, read through its inner linear operands.
fn linear_sum(
    store: &mut Store,
    arena: &IrArena,
    node: IrId,
    inner: &FxHashSet<IrId>,
    seen: &FxHashMap<IrId, Value>,
) -> Result<Id, Unbound> {
    let ir = |error: crate::engine::ir::IrError| Unbound::Lowered(format!("{error:?}"));
    let mut terms: Vec<(Id, ExactRational)> = Vec::new();
    let mut stack = vec![(node, one())];
    while let Some((link, coefficient)) = stack.pop() {
        store.charge(1)?;
        if link != node && !inner.contains(&link) {
            match seen.get(&link) {
                Some(Value::Sum(sum)) => terms.push((*sum, coefficient)),
                _ => return Err(Unbound::Lowered(format!("{link:?} is not a resolved sum"))),
            }
            continue;
        }
        let view = arena.view(link).map_err(ir)?;
        let arguments: Vec<IrId> = view.arguments().collect();
        match (view.kind, arguments.as_slice()) {
            (IrKind::Real(RealKind::Add), [_, _, ..]) => {
                stack.extend(
                    arguments
                        .iter()
                        .map(|&argument| (argument, coefficient.clone())),
                );
            }
            (IrKind::Real(RealKind::Subtract), [left, right]) => {
                stack.push((*right, coefficient.neg()));
                stack.push((*left, coefficient));
            }
            (IrKind::Real(RealKind::Negate), [operand]) => {
                stack.push((*operand, coefficient.neg()))
            }
            (IrKind::Real(RealKind::Scale(_)), [operand]) => {
                let factor = arena
                    .real_scale_factor(link)
                    .map_err(|error| Unbound::Lowered(format!("{error:?}")))?;
                stack.push((*operand, coefficient.mul(&factor)));
            }
            _ => {
                return Err(Unbound::Lowered(format!(
                    "{:?} over {} operands",
                    view.kind,
                    arguments.len()
                )))
            }
        }
    }
    store.linear(&terms, zero())
}

/// The value of the lowered node `root`, nodes memoized in `seen`; the nodes of `inner` are read through by the linear
/// node that uses them.
fn lowered(
    store: &mut Store,
    parsed: &Parsed,
    context: &Context,
    arena: &IrArena,
    root: IrId,
    inner: &FxHashSet<IrId>,
    seen: &mut FxHashMap<IrId, Value>,
) -> Result<Value, Unbound> {
    let ir = |error: crate::engine::ir::IrError| Unbound::Lowered(format!("{error:?}"));
    let mut stack = vec![(root, false)];
    while let Some((node, expanded)) = stack.pop() {
        if seen.contains_key(&node) {
            continue;
        }
        let view = arena.view(node).map_err(ir)?;
        if !expanded {
            stack.push((node, true));
            for argument in view.arguments() {
                if !seen.contains_key(&argument) {
                    stack.push((argument, false));
                }
            }
            continue;
        }
        store.charge(1 + view.arguments().len())?;
        if linear_kind(view.kind) {
            if !inner.contains(&node) {
                let sum = linear_sum(store, arena, node, inner, seen)?;
                seen.insert(node, Value::Sum(sum));
            }
            continue;
        }
        let operands: Vec<Value> = view.arguments().map(|argument| seen[&argument]).collect();
        let sums = || -> Option<Vec<Id>> {
            operands
                .iter()
                .map(|value| match value {
                    Value::Sum(id) => Some(*id),
                    Value::Form(_) => None,
                })
                .collect()
        };
        let outside =
            || Unbound::Lowered(format!("{:?} over {} operands", view.kind, operands.len()));
        let value = match view.kind {
            IrKind::Ground(Operator::Apply(declaration)) if operands.is_empty() => {
                let name = context
                    .declaration(declaration)
                    .map_err(|error| Unbound::Lowered(format!("{error:?}")))?
                    .name;
                let environment = &parsed.environment;
                let symbol = *environment
                    .symbol_by_name
                    .get(name)
                    .ok_or_else(|| Unbound::Lowered(format!("an undeclared constant {name}")))?;
                let declaration = &environment.symbols[symbol];
                let boolean = view.sort == context.bool_sort();
                let expected = if boolean {
                    RealSyntaxSort::Boolean
                } else {
                    RealSyntaxSort::Real
                };
                if !declaration.arg_sorts.is_empty() || declaration.result_sort != expected {
                    return Err(Unbound::Lowered(format!("{name} at another sort")));
                }
                declared(store, symbol, expected)?.ok_or_else(outside)?
            }
            IrKind::Ground(Operator::BoolConst(value)) => {
                Value::Form(store.form(Form::Const(value))?)
            }
            IrKind::Ground(operator) => {
                let spelling = match operator {
                    Operator::Not => "not",
                    Operator::And => "and",
                    Operator::Or => "or",
                    Operator::Implies => "=>",
                    Operator::Xor => "xor",
                    Operator::Equal => "=",
                    Operator::Distinct => "distinct",
                    Operator::Ite => "ite",
                    _ => return Err(outside()),
                };
                apply(store, spelling, &operands)?.ok_or_else(outside)?
            }
            IrKind::Real(kind) => {
                let sums = sums().ok_or_else(outside)?;
                match (kind, sums.as_slice()) {
                    (RealKind::Constant(_), []) => {
                        let value = arena
                            .real_constant(node)
                            .map_err(|error| Unbound::Lowered(format!("{error:?}")))?;
                        Value::Sum(store.constant(value)?)
                    }
                    (RealKind::Compare(comparison), [left, right]) => {
                        Value::Form(store.compare(comparison, *left, *right)?)
                    }
                    _ => return Err(outside()),
                }
            }
            _ => return Err(outside()),
        };
        seen.insert(node, value);
    }
    Ok(seen[&root])
}

/// The assertions as read, each shown to state the same formula as its lowered root.
pub(crate) struct Bound {
    store: Store,
    roots: Vec<Id>,
}

/// Binds the lowered `roots` to the reader's assertions, position by position.
pub(crate) fn bind(
    parsed: &Parsed,
    context: &Context,
    arena: &IrArena,
    roots: &[IrId],
    control: &CheckControl,
) -> Result<Bound, Unbound> {
    if parsed.forms.len() != roots.len() {
        return Err(Unbound::Count {
            read: parsed.forms.len(),
            lowered: roots.len(),
        });
    }
    let mut store = Store::default();
    let mut read_side = ReadSide::new(parsed);
    let mut seen = FxHashMap::default();
    let inner = inner_linear(arena, roots)?;
    let mut bound = Vec::with_capacity(roots.len());
    for (position, (form, &root)) in parsed.forms.iter().zip(roots).enumerate() {
        let Value::Form(read) = read_side.read(&mut store, control, form)? else {
            return Err(unread(form, "an assertion that is not Boolean"));
        };
        let Value::Form(lowered) =
            lowered(&mut store, parsed, context, arena, root, &inner, &mut seen)?
        else {
            return Err(Unbound::Lowered(format!("root {position} is not Boolean")));
        };
        if read != lowered {
            return Err(Unbound::Assertion(position));
        }
        bound.push(read);
    }
    Ok(Bound {
        store,
        roots: bound,
    })
}

/// A model's value of one symbol of the reader's environment.
#[derive(Clone, Debug)]
enum Assigned {
    Number(ExactRational),
    Boolean(bool),
}

impl Bound {
    /// The first assertion as read that `model` does not satisfy, or `Err` with why the model gives no verdict.
    pub(crate) fn falsified(
        &self,
        parsed: &Parsed,
        model: &RealModel,
    ) -> Result<Option<usize>, String> {
        let mut assigned: FxHashMap<usize, Assigned> = FxHashMap::default();
        for (symbol, value) in model.symbols.iter().zip(model.symbol_values.iter()) {
            let (Some(&id), Some(value)) = (
                parsed.environment.symbol_by_name.get(symbol.name.as_str()),
                value,
            ) else {
                continue;
            };
            let value = match &model.values[*value as usize] {
                RealEvalValue::Real(value) => Assigned::Number(
                    ExactRational::new(
                        ExactInteger::from_rug(value.numerator().clone()),
                        ExactInteger::from_rug(value.denominator().clone()),
                    )
                    .map_err(|error| format!("{error:?}"))?,
                ),
                RealEvalValue::Int(value) => Assigned::Number(ExactRational::from_integer(
                    ExactInteger::from_rug(value.clone()),
                )),
                RealEvalValue::Boolean(value) => Assigned::Boolean(*value),
                other => return Err(format!("{} has the value {other:?}", symbol.name)),
            };
            assigned.insert(id, value);
        }
        let mut forms: FxHashMap<Id, bool> = FxHashMap::default();
        let mut sums: FxHashMap<Id, ExactRational> = FxHashMap::default();
        for (position, &root) in self.roots.iter().enumerate() {
            if !self.truth(root, &assigned, &mut forms, &mut sums)? {
                return Ok(Some(position));
            }
        }
        Ok(None)
    }

    /// The truth of a canonical form under `assigned`, forms and sums memoized; children are interned before their
    /// parents, so the walk visits ids in increasing order below `form`.
    fn truth(
        &self,
        form: Id,
        assigned: &FxHashMap<usize, Assigned>,
        forms: &mut FxHashMap<Id, bool>,
        sums: &mut FxHashMap<Id, ExactRational>,
    ) -> Result<bool, String> {
        enum Item {
            Form(Id),
            Sum(Id),
        }
        let mut stack = vec![(Item::Form(form), false)];
        while let Some((item, expanded)) = stack.pop() {
            match item {
                Item::Form(id) => {
                    if forms.contains_key(&id) {
                        continue;
                    }
                    let node = &self.store.forms[id as usize];
                    if !expanded {
                        stack.push((Item::Form(id), true));
                        match node {
                            Form::Not(child) => stack.push((Item::Form(*child), false)),
                            Form::And(children) | Form::Or(children) => stack
                                .extend(children.iter().map(|&child| (Item::Form(child), false))),
                            Form::Iff(left, right) => {
                                stack.push((Item::Form(*left), false));
                                stack.push((Item::Form(*right), false));
                            }
                            Form::Atom(_, sum) => stack.push((Item::Sum(*sum), false)),
                            Form::Const(_) | Form::Var(_) => {}
                        }
                        continue;
                    }
                    let value = match node {
                        Form::Const(value) => *value,
                        Form::Var(symbol) => match assigned.get(symbol) {
                            Some(Assigned::Boolean(value)) => *value,
                            _ => return Err(format!("no Boolean value for symbol {symbol}")),
                        },
                        Form::Not(child) => !forms[child],
                        Form::And(children) => children.iter().all(|child| forms[child]),
                        Form::Or(children) => children.iter().any(|child| forms[child]),
                        Form::Iff(left, right) => forms[left] == forms[right],
                        Form::Atom(relation, sum) => {
                            let value = &sums[sum];
                            match relation {
                                Relation::Le => *value <= zero(),
                                Relation::Lt => *value < zero(),
                                Relation::Eq => is_zero(value),
                            }
                        }
                    };
                    forms.insert(id, value);
                }
                Item::Sum(id) => {
                    if sums.contains_key(&id) {
                        continue;
                    }
                    let sum = &self.store.sums[id as usize];
                    if !expanded {
                        stack.push((Item::Sum(id), true));
                        for (leaf, _) in &sum.terms {
                            match &self.store.leaves[*leaf as usize] {
                                Leaf::Ite(condition, then, otherwise) => {
                                    stack.push((Item::Form(*condition), false));
                                    stack.push((Item::Sum(*then), false));
                                    stack.push((Item::Sum(*otherwise), false));
                                }
                                Leaf::Div(numerator, _) | Leaf::Mod(numerator, _) => {
                                    stack.push((Item::Sum(*numerator), false));
                                }
                                Leaf::Var(_) | Leaf::Proxy(_) => {}
                            }
                        }
                        continue;
                    }
                    let mut value = sum.constant.clone();
                    for (leaf, coefficient) in &sum.terms {
                        let leaf_value = match &self.store.leaves[*leaf as usize] {
                            Leaf::Var(symbol) => match assigned.get(symbol) {
                                Some(Assigned::Number(value)) => value.clone(),
                                _ => return Err(format!("no numeric value for symbol {symbol}")),
                            },
                            Leaf::Div(numerator, divisor) | Leaf::Mod(numerator, divisor) => {
                                let remainder =
                                    matches!(self.store.leaves[*leaf as usize], Leaf::Mod(..));
                                euclid(&sums[numerator], divisor, remainder).ok_or_else(|| {
                                    format!("a division of the non-integer {:?}", sums[numerator])
                                })?
                            }
                            Leaf::Proxy(symbol) => {
                                return Err(format!(
                                    "a lowered proxy of symbol {symbol} in a read form"
                                ))
                            }
                            Leaf::Ite(condition, then, otherwise) => {
                                if forms[condition] {
                                    sums[then].clone()
                                } else {
                                    sums[otherwise].clone()
                                }
                            }
                        };
                        value = value.add(&coefficient.mul(&leaf_value));
                    }
                    sums.insert(id, value);
                }
            }
        }
        Ok(forms[&form])
    }
}

#[cfg(test)]
mod tests_interner;
