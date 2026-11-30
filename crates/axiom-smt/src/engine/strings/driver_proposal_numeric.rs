use std::collections::BTreeMap;

use super::*;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::theory::lia::integer_problem::{
    solve_integer_problem, IntegerNode, IntegerOutcome, IntegerPolicy, IntegerProblem,
};
use crate::exact::ExactRational;

const DIGIT_BRANCHES: usize = 256;
const DIGIT_NODES: usize = 16_384;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Linear {
    terms: BTreeMap<u32, i64>,
    constant: i64,
}

impl Linear {
    fn constant(constant: i64) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant,
        }
    }

    fn variable(variable: u32) -> Self {
        Self {
            terms: BTreeMap::from([(variable, 1)]),
            constant: 0,
        }
    }

    fn scaled(mut self, factor: i64) -> Option<Self> {
        self.constant = self.constant.checked_mul(factor)?;
        for coefficient in self.terms.values_mut() {
            *coefficient = coefficient.checked_mul(factor)?;
        }
        self.terms.retain(|_, coefficient| *coefficient != 0);
        Some(self)
    }

    fn plus(mut self, other: Self) -> Option<Self> {
        self.constant = self.constant.checked_add(other.constant)?;
        for (variable, coefficient) in other.terms {
            let previous = self.terms.entry(variable).or_default();
            *previous = previous.checked_add(coefficient)?;
        }
        self.terms.retain(|_, coefficient| *coefficient != 0);
        Some(self)
    }

    fn fixed(&self) -> Option<i64> {
        self.terms.is_empty().then_some(self.constant)
    }

    fn expression(&self) -> Expression {
        let rational = |value| ExactRational::from_integer(ExactInteger::from(value));
        Expression {
            terms: self.terms.iter().map(|(&v, &c)| (v, rational(c))).collect(),
            constant: rational(self.constant),
        }
    }
}

#[derive(Clone, Copy)]
enum Boolean {
    Fixed(bool),
    Node(u32),
}

#[derive(Clone, Copy)]
enum Letter {
    Fixed(CodePoint),
    Digit(u32),
}

#[derive(Clone)]
enum Value {
    Number(Linear),
    Word(Vec<Letter>),
    Boolean(Boolean),
}

impl Value {
    fn number(self) -> Option<Linear> {
        match self {
            Self::Number(number) => Some(number),
            _ => None,
        }
    }

    fn word(self) -> Option<Vec<Letter>> {
        match self {
            Self::Word(word) => Some(word),
            _ => None,
        }
    }

    fn boolean(self) -> Option<Boolean> {
        match self {
            Self::Boolean(boolean) => Some(boolean),
            _ => None,
        }
    }
}

struct Builder<'a> {
    names: FxHashMap<&'a str, Value>,
    problem: IntegerProblem,
    control: &'a CheckControl,
}

impl Builder<'_> {
    fn node(&mut self, node: IntegerNode) -> Option<Boolean> {
        if self.problem.nodes.len() >= DIGIT_NODES {
            return None;
        }
        let index = u32::try_from(self.problem.nodes.len()).ok()?;
        self.problem.nodes.push(node);
        Some(Boolean::Node(index))
    }

    fn negate(&mut self, boolean: Boolean) -> Option<Boolean> {
        match boolean {
            Boolean::Fixed(value) => Some(Boolean::Fixed(!value)),
            Boolean::Node(index) => self.node(IntegerNode::Not(index)),
        }
    }

    fn join(&mut self, left: Boolean, right: Boolean, and: bool) -> Option<Boolean> {
        match (left, right) {
            (Boolean::Fixed(value), other) | (other, Boolean::Fixed(value)) => {
                Some(if value == and {
                    other
                } else {
                    Boolean::Fixed(value)
                })
            }
            (Boolean::Node(a), Boolean::Node(b)) => self.node(if and {
                IntegerNode::And(a, b)
            } else {
                IntegerNode::Or(a, b)
            }),
        }
    }

    fn compare(&mut self, left: Linear, relation: Relation, right: Linear) -> Option<Boolean> {
        if let (Some(a), Some(b)) = (left.fixed(), right.fixed()) {
            return Some(Boolean::Fixed(match relation {
                Relation::Less => a < b,
                Relation::LessEqual => a <= b,
                Relation::Equal => a == b,
                Relation::Distinct => a != b,
                Relation::GreaterEqual => a >= b,
                Relation::Greater => a > b,
            }));
        }
        let atom = u32::try_from(self.problem.atoms.len()).ok()?;
        self.problem
            .atoms
            .push((left.expression(), relation, right.expression()));
        self.node(IntegerNode::Atom(atom))
    }

    fn equal(&mut self, left: Value, right: Value) -> Option<Boolean> {
        match (left, right) {
            (Value::Number(a), Value::Number(b)) => self.compare(a, Relation::Equal, b),
            (Value::Word(a), Value::Word(b)) => self.words_equal(&a, &b),
            (Value::Boolean(a), Value::Boolean(b)) => {
                let both = self.join(a, b, true)?;
                let na = self.negate(a)?;
                let nb = self.negate(b)?;
                let neither = self.join(na, nb, true)?;
                self.join(both, neither, false)
            }
            _ => None,
        }
    }

    fn words_equal(&mut self, left: &[Letter], right: &[Letter]) -> Option<Boolean> {
        if left.len() != right.len() {
            return Some(Boolean::Fixed(false));
        }
        let mut result = Boolean::Fixed(true);
        for (&a, &b) in left.iter().zip(right) {
            self.control.poll().ok()?;
            let value = match (a, b) {
                (Letter::Fixed(a), Letter::Fixed(b)) => Boolean::Fixed(a == b),
                (Letter::Digit(a), Letter::Digit(b)) => {
                    self.compare(Linear::variable(a), Relation::Equal, Linear::variable(b))?
                }
                (Letter::Digit(variable), Letter::Fixed(point))
                | (Letter::Fixed(point), Letter::Digit(variable)) => {
                    match point
                        .as_u32()
                        .checked_sub(u32::from(b'0'))
                        .filter(|d| *d <= 9)
                    {
                        Some(digit) => self.compare(
                            Linear::variable(variable),
                            Relation::Equal,
                            Linear::constant(i64::from(digit)),
                        )?,
                        None => Boolean::Fixed(false),
                    }
                }
            };
            result = self.join(result, value, true)?;
        }
        Some(result)
    }

    fn assert(&mut self, boolean: Boolean) -> Option<bool> {
        match boolean {
            Boolean::Fixed(value) => Some(value),
            Boolean::Node(index) => {
                self.problem.assertions.push(index as usize);
                Some(true)
            }
        }
    }

    fn read(&mut self, form: &Form, depth: usize) -> Option<Value> {
        self.control.poll().ok()?;
        if depth > DEPTH || self.problem.nodes.len() >= DIGIT_NODES {
            return None;
        }
        match form {
            Form::Sym(name) => {
                return match name.as_str() {
                    "true" => Some(Value::Boolean(Boolean::Fixed(true))),
                    "false" => Some(Value::Boolean(Boolean::Fixed(false))),
                    _ => self.names.get(name.as_str()).cloned(),
                }
            }
            Form::Num(text) => return text.parse().ok().map(Linear::constant).map(Value::Number),
            Form::Str(word) if word.len() <= WORD_LENGTH => {
                return Some(Value::Word(
                    word.iter().copied().map(Letter::Fixed).collect(),
                ))
            }
            _ => {}
        }
        let args = form.args()?;
        let head = form.head()?;
        if head == "ite" {
            let [condition, yes, no] = args else {
                return None;
            };
            let condition = self.read(condition, depth + 1)?.boolean()?;
            return match condition {
                Boolean::Fixed(value) => self.read(if value { yes } else { no }, depth + 1),
                _ => {
                    let yes = self.read(yes, depth + 1)?.boolean()?;
                    let no = self.read(no, depth + 1)?.boolean()?;
                    let first = self.join(condition, yes, true)?;
                    let negated = self.negate(condition)?;
                    let second = self.join(negated, no, true)?;
                    self.join(first, second, false).map(Value::Boolean)
                }
            };
        }
        if matches!(head, "and" | "or") {
            let and = head == "and";
            let mut result = Boolean::Fixed(and);
            for arg in args {
                let next = self.read(arg, depth + 1)?.boolean()?;
                result = self.join(result, next, and)?;
            }
            return Some(Value::Boolean(result));
        }
        if matches!(head, "+" | "-" | "*") {
            let mut values = args.iter();
            let mut result = self.read(values.next()?, depth + 1)?.number()?;
            if head == "-" && args.len() == 1 {
                result = result.scaled(-1)?;
            }
            for arg in values {
                let next = self.read(arg, depth + 1)?.number()?;
                result = match head {
                    "+" => result.plus(next)?,
                    "-" => result.plus(next.scaled(-1)?)?,
                    "*" => match (result.fixed(), next.fixed()) {
                        (Some(factor), _) => next.scaled(factor)?,
                        (_, Some(factor)) => result.scaled(factor)?,
                        _ => return None,
                    },
                    _ => return None,
                };
            }
            return Some(Value::Number(result));
        }
        match (head, args) {
            ("not", [arg]) => {
                let value = self.read(arg, depth + 1)?.boolean()?;
                self.negate(value).map(Value::Boolean)
            }
            ("=" | "distinct", [a, b]) => {
                let a = self.read(a, depth + 1)?;
                let b = self.read(b, depth + 1)?;
                let result = self.equal(a, b)?;
                Some(Value::Boolean(if head == "distinct" {
                    self.negate(result)?
                } else {
                    result
                }))
            }
            ("<" | "<=" | ">" | ">=", [a, b]) => {
                let a = self.read(a, depth + 1)?.number()?;
                let b = self.read(b, depth + 1)?.number()?;
                let relation = match head {
                    "<" => Relation::Less,
                    "<=" => Relation::LessEqual,
                    ">" => Relation::Greater,
                    _ => Relation::GreaterEqual,
                };
                self.compare(a, relation, b).map(Value::Boolean)
            }
            ("str.len", [subject]) => Some(Value::Number(Linear::constant(
                i64::try_from(self.read(subject, depth + 1)?.word()?.len()).ok()?,
            ))),
            ("str.at", [subject, index]) => {
                let word = self.read(subject, depth + 1)?.word()?;
                let index = self.read(index, depth + 1)?.number()?.fixed()?;
                Some(Value::Word(
                    usize::try_from(index)
                        .ok()
                        .and_then(|i| word.get(i))
                        .copied()
                        .into_iter()
                        .collect(),
                ))
            }
            ("str.substr", [subject, from, count]) => {
                let word = self.read(subject, depth + 1)?.word()?;
                let from = self.read(from, depth + 1)?.number()?.fixed()?;
                let count = self.read(count, depth + 1)?.number()?.fixed()?;
                let sliced = match (usize::try_from(from), usize::try_from(count)) {
                    (Ok(from), Ok(count)) if from < word.len() => {
                        word[from..].iter().take(count).copied().collect()
                    }
                    _ => Vec::new(),
                };
                Some(Value::Word(sliced))
            }
            ("str.++", _) => {
                let mut word = Vec::new();
                for part in args {
                    word.extend(self.read(part, depth + 1)?.word()?);
                    if word.len() > WORD_LENGTH {
                        return None;
                    }
                }
                Some(Value::Word(word))
            }
            ("str.to_int", [subject]) => {
                let word = self.read(subject, depth + 1)?.word()?;
                if word.is_empty() {
                    return Some(Value::Number(Linear::constant(-1)));
                }
                let mut number = Linear::constant(0);
                for letter in word {
                    self.control.poll().ok()?;
                    let digit = match letter {
                        Letter::Digit(variable) => Linear::variable(variable),
                        Letter::Fixed(point) => match point
                            .as_u32()
                            .checked_sub(u32::from(b'0'))
                            .filter(|d| *d <= 9)
                        {
                            Some(value) => Linear::constant(i64::from(value)),
                            None => return Some(Value::Number(Linear::constant(-1))),
                        },
                    };
                    number = number.scaled(10)?.plus(digit)?;
                }
                Some(Value::Number(number))
            }
            ("str.prefixof" | "str.suffixof" | "str.contains", [a, b]) => {
                let a = self.read(a, depth + 1)?.word()?;
                let b = self.read(b, depth + 1)?.word()?;
                let result = if head == "str.contains" {
                    if b.len() > a.len() {
                        Boolean::Fixed(false)
                    } else {
                        let mut result = Boolean::Fixed(false);
                        for from in 0..=a.len() - b.len() {
                            let next = self.words_equal(&a[from..from + b.len()], &b)?;
                            result = self.join(result, next, false)?;
                        }
                        result
                    }
                } else if a.len() > b.len() {
                    Boolean::Fixed(false)
                } else {
                    let from = if head == "str.prefixof" {
                        0
                    } else {
                        b.len() - a.len()
                    };
                    self.words_equal(&a, &b[from..from + a.len()])?
                };
                Some(Value::Boolean(result))
            }
            ("str.in_re", [subject, regex]) => {
                let word = self.read(subject, depth + 1)?.word()?;
                let (range, nonempty) = match (regex.head(), regex.args()) {
                    (Some("re.+"), Some([range])) => (range, true),
                    (Some("re.*"), Some([range])) => (range, false),
                    _ => return None,
                };
                let (Some("re.range"), Some([Form::Str(low), Form::Str(high)])) =
                    (range.head(), range.args())
                else {
                    return None;
                };
                let ([low], [high]) = (low.as_slice(), high.as_slice()) else {
                    return None;
                };
                let mut result = Boolean::Fixed(!nonempty || !word.is_empty());
                for letter in word {
                    self.control.poll().ok()?;
                    let next = match letter {
                        Letter::Fixed(point) => Boolean::Fixed(
                            low.as_u32() <= point.as_u32() && point.as_u32() <= high.as_u32(),
                        ),
                        Letter::Digit(variable) => {
                            let lower = self.compare(
                                Linear::variable(variable),
                                Relation::GreaterEqual,
                                Linear::constant(i64::from(low.as_u32()) - i64::from(b'0')),
                            )?;
                            let upper = self.compare(
                                Linear::variable(variable),
                                Relation::LessEqual,
                                Linear::constant(i64::from(high.as_u32()) - i64::from(b'0')),
                            )?;
                            self.join(lower, upper, true)?
                        }
                    };
                    result = self.join(result, next, true)?;
                }
                Some(Value::Boolean(result))
            }
            _ => None,
        }
    }
}

pub(super) fn model(
    lowered: &Lowered,
    free: &[usize],
    base: &[ConstantValue],
    control: &Rc<CheckControl>,
) -> Option<Vec<ConstantValue>> {
    if free.is_empty() || free.len() > 2 || base.len() != lowered.declarations.len() {
        return None;
    }
    let demanded = super::demands(&lowered.assertions, control)?;
    let mut judge = CandidateJudge::new(lowered, control)?;
    for total in 0..=NUMERIC_LENGTH * free.len() {
        for first in 0..=total.min(NUMERIC_LENGTH) {
            control.poll().ok()?;
            let second = total - first;
            if second > NUMERIC_LENGTH || (free.len() == 1 && second != 0) {
                continue;
            }
            let lengths = [first, second];
            let templates = lengths
                .iter()
                .map(|&length| vec![None; length])
                .collect::<Vec<_>>();
            if let Some(candidate) = solve_template(
                lowered, free, base, &templates, &demanded, &mut judge, control,
            ) {
                return Some(candidate);
            }
        }
    }
    None
}

fn solve_template(
    lowered: &Lowered,
    free: &[usize],
    base: &[ConstantValue],
    templates: &[Vec<Option<CodePoint>>],
    demanded: &[(&Form, bool)],
    judge: &mut CandidateJudge,
    control: &Rc<CheckControl>,
) -> Option<Vec<ConstantValue>> {
    let mut builder = Builder {
        names: FxHashMap::default(),
        problem: IntegerProblem::default(),
        control,
    };
    let mut positions = Vec::new();
    for (index, (declaration, value)) in lowered.declarations.iter().zip(base).enumerate() {
        let value = if let Some(position) = free.iter().position(|&variable| variable == index) {
            let mut word = Vec::new();
            for point in &templates[position] {
                let letter = if let Some(point) = point {
                    Letter::Fixed(*point)
                } else {
                    let variable = builder.problem.variables;
                    builder.problem.variables += 1;
                    Letter::Digit(variable)
                };
                word.push(letter);
                positions.push((index, letter));
            }
            Value::Word(word)
        } else {
            match value {
                ConstantValue::Word(word) if word.len() <= WORD_LENGTH => {
                    Value::Word(word.iter().copied().map(Letter::Fixed).collect())
                }
                ConstantValue::Int(number) => Value::Number(Linear::constant(number.as_small()?)),
                ConstantValue::Bool(value) => Value::Boolean(Boolean::Fixed(*value)),
                _ => return None,
            }
        };
        builder.names.insert(declaration.name.as_str(), value);
    }
    let mut viable = true;
    for &(form, positive) in demanded {
        if let Some(Value::Boolean(mut boolean)) = builder.read(form, 0) {
            if !positive {
                boolean = builder.negate(boolean)?;
            }
            if !builder.assert(boolean)? {
                viable = false;
                break;
            }
        }
        control.poll().ok()?;
    }
    if !viable {
        return None;
    }
    for variable in 0..builder.problem.variables {
        for (relation, bound) in [(Relation::GreaterEqual, 0), (Relation::LessEqual, 9)] {
            let boolean = builder.compare(
                Linear::variable(variable),
                relation,
                Linear::constant(bound),
            )?;
            builder.assert(boolean)?;
        }
    }
    let IntegerOutcome::Model(values) = solve_integer_problem(
        &builder.problem,
        DIGIT_BRANCHES,
        IntegerPolicy::LeastFill,
        control.clone(),
    ) else {
        return None;
    };
    let mut candidate = base.to_vec();
    for &index in free {
        candidate[index] = ConstantValue::Word(Vec::new());
    }
    for (index, letter) in positions {
        let point = match letter {
            Letter::Fixed(point) => point,
            Letter::Digit(variable) => {
                let (digit, denominator) = values.get(variable as usize)?.as_small()?;
                if denominator != 1 || !(0..=9).contains(&digit) {
                    return None;
                }
                CodePoint::new(u32::from(b'0') + u32::try_from(digit).ok()?)?
            }
        };
        let ConstantValue::Word(word) = &mut candidate[index] else {
            return None;
        };
        word.push(point);
    }
    if judge.accepts(&candidate, control) {
        return Some(candidate);
    }
    None
}

pub(super) fn punctuated(
    lowered: &Lowered,
    free: &[usize],
    base: &[ConstantValue],
    control: &Rc<CheckControl>,
) -> Option<Vec<ConstantValue>> {
    if free.len() != 1 {
        return None;
    }
    let demanded = super::demands(&lowered.assertions, control)?;
    let names = lowered
        .declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| declaration.sort.sym_text() == Some("String"))
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect();
    let seed = super::views::model(&demanded, &names, free, base, control)?;
    let ConstantValue::Word(seed) = &seed[free[0]] else {
        return None;
    };
    if !seed.iter().any(|point| {
        point.as_u32() != 0 && !(u32::from(b'0')..=u32::from(b'9')).contains(&point.as_u32())
    }) {
        return None;
    }
    let mut signs = Vec::new();
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        if let (Some("str.prefixof"), Some([Form::Str(prefix), subject])) =
            (form.head(), form.args())
        {
            if prefix
                .iter()
                .map(|point| point.as_u32())
                .eq([u32::from(b'-')])
            {
                if let Some((variable, at)) = super::views::start(subject, &names, control) {
                    if variable == free[0] && !signs.contains(&at) {
                        signs.push(at);
                    }
                }
            }
        }
        if let Form::List(parts) = form {
            pending.extend(parts.iter().skip(1));
        }
    }
    let variants = 1usize.checked_shl(u32::try_from(signs.len()).ok()?)?;
    if variants > DIGIT_BRANCHES {
        return None;
    }
    let mut judge = CandidateJudge::new(lowered, control)?;
    for length in seed.len()..=SEED_LENGTH {
        for mask in 0..variants {
            let mut template: Vec<_> = seed
                .iter()
                .map(|point| (point.as_u32() != 0).then_some(*point))
                .collect();
            template.resize(length, None);
            let mut viable = true;
            for (bit, &at) in signs.iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    let Some(slot) = template.get_mut(at) else {
                        viable = false;
                        break;
                    };
                    let minus = CodePoint::new(u32::from(b'-'))?;
                    if slot.is_some_and(|point| point != minus) {
                        viable = false;
                        break;
                    }
                    *slot = Some(minus);
                }
            }
            if viable {
                if let Some(candidate) = solve_template(
                    lowered,
                    free,
                    base,
                    &[template],
                    &demanded,
                    &mut judge,
                    control,
                ) {
                    return Some(candidate);
                }
            }
        }
    }
    None
}

#[cfg(test)]
#[path = "driver_proposal_numeric_tests.rs"]
mod tests;
