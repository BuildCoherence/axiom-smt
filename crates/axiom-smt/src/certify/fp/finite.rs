use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::{atom, items, parse, reserved, symbol, Array, Environment, Function, Nested, Value};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind};
use crate::term::floating_point::Sort;
use rug::Integer;

const MAX_ASSIGNMENTS: usize = 4096;
const MAX_ANALYSIS_WORK: usize = 32768;
const MAX_DEPTH: usize = 128;

pub(crate) mod abstraction;
pub(crate) mod affine;
pub(crate) mod interval;
mod lookup;
mod sampling;
pub(crate) mod unused;

fn constant_call(
    env: &Environment,
    head: &SExpr,
    arguments: Vec<Value>,
    control: &CheckControl,
) -> Result<Value, String> {
    let mut call = parse(&format!(
        "(f{})",
        (0..arguments.len())
            .map(|i| format!(" |@finite{i}|"))
            .collect::<String>()
    ))?
    .remove(0);
    let SExprKind::List(xs) = &mut call.kind else {
        unreachable!()
    };
    xs[0] = head.clone();
    let values = arguments
        .into_iter()
        .enumerate()
        .map(|(i, value)| (format!("@finite{i}"), value))
        .collect();
    env.eval(&call, &values, control)
}

#[cfg(test)]
thread_local! {
    static CANCEL_AFTER_COVERAGE: std::cell::RefCell<Option<crate::query::CancellationToken>> = const { std::cell::RefCell::new(None) };
}

pub(crate) enum Outcome {
    Sat(String, Box<Environment>),
    Unsat,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Leaf {
    Scalar(String, Sort),
    Read(String, u32, Integer, u32),
}

impl Leaf {
    fn width(&self) -> Option<u32> {
        match self {
            Self::Scalar(_, Sort::Bits(width)) | Self::Read(_, _, _, width) => Some(*width),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Word(Vec<Leaf>);

impl Word {
    fn width(&self) -> u32 {
        self.0.iter().map(|leaf| leaf.width().unwrap()).sum()
    }
}

#[derive(Clone)]
struct Bound {
    word: Word,
    signed: bool,
    low: Integer,
    high: Integer,
}

impl Bound {
    fn count(&self) -> Option<usize> {
        if self.high < self.low {
            Some(0)
        } else {
            (self.high.clone() - &self.low + 1u32).to_usize()
        }
    }
}

#[derive(Default)]
struct Expression {
    word: Option<Word>,
    array: Option<(String, u32, u32)>,
    value: Option<Value>,
    support: HashSet<Leaf>,
    bounds: Vec<Bound>,
}

impl Expression {
    fn scalar(name: &str, sort: Sort) -> Self {
        let leaf = Leaf::Scalar(name.into(), sort);
        Self {
            word: matches!(sort, Sort::Bits(_)).then(|| Word(vec![leaf.clone()])),
            array: match sort {
                Sort::Array(index, element) => Some((name.into(), index, element)),
                _ => None,
            },
            support: HashSet::from([leaf]),
            ..Self::default()
        }
    }
}

struct Analysis<'a> {
    env: Environment,
    symbols: HashMap<String, Rc<Expression>>,
    declarations: Vec<(String, Sort)>,
    assertions: Vec<&'a SExpr>,
    control: &'a CheckControl,
}

pub(super) fn default_value(sort: Sort) -> Value {
    match sort {
        Sort::Bool => Value::Boolean(false),
        Sort::Bits(width) => Value::Bits(width, Integer::new()),
        Sort::Float(format) => Value::Float(format, 0),
        Sort::Rounding => Value::Rounding(0),
        Sort::Real => Value::Real(0.into()),
        Sort::FloatArray(index, f) => Value::Array(Array {
            index,
            element: Sort::Float(f),
            default: Integer::new(),
            rows: Default::default(),
        }),
        Sort::BoolArray(index) => Value::Array(Array {
            index,
            element: Sort::Bool,
            default: Integer::new(),
            rows: Default::default(),
        }),
        Sort::Array(index, element) => Value::Array(Array {
            index,
            element: Sort::Bits(element),
            default: Integer::new(),
            rows: Default::default(),
        }),
        Sort::NestedArray(index, inner) => {
            let Value::Array(default) = default_value(inner.sort()) else {
                unreachable!("scalar inner array")
            };
            Value::Nested(Box::new(Nested {
                index,
                default,
                rows: Default::default(),
            }))
        }
    }
}

impl<'a> Analysis<'a> {
    fn read(commands: &[&'a SExpr], control: &'a CheckControl) -> Result<Self, String> {
        let mut analysis = Self {
            env: Environment::default(),
            symbols: HashMap::new(),
            declarations: Vec::new(),
            assertions: Vec::new(),
            control,
        };
        for command in commands {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            let xs = items(command)?;
            match (xs.first().and_then(atom), xs.len()) {
                (Some("declare-const"), 3) | (Some("declare-fun"), 4) => {
                    if xs.len() == 4 && !items(&xs[2])?.is_empty() {
                        return Err("finite FP function declaration".into());
                    }
                    let name = symbol(&xs[1])?;
                    let sort = analysis.env.read_sort(xs.last().unwrap())?;
                    if analysis.symbols.contains_key(name)
                        || analysis.env.functions.contains_key(name)
                    {
                        return Err("duplicate finite FP declaration".into());
                    }
                    analysis
                        .symbols
                        .insert(name.into(), Rc::new(Expression::scalar(name, sort)));
                    analysis.declarations.push((name.into(), sort));
                    analysis.env.values.insert(name.into(), default_value(sort));
                }
                (Some("define-sort"), 4) if items(&xs[2])?.is_empty() => {
                    let sort = analysis.env.read_sort(&xs[3])?;
                    analysis.env.aliases.insert(symbol(&xs[1])?.into(), sort);
                }
                (Some("define-fun"), 5) => {
                    let name = symbol(&xs[1])?;
                    if analysis.symbols.contains_key(name)
                        || analysis.env.functions.contains_key(name)
                    {
                        return Err("duplicate finite FP definition".into());
                    }
                    let mut parameters = Vec::new();
                    for parameter in items(&xs[2])? {
                        let pair = items(parameter)?;
                        if pair.len() != 2 {
                            return Err("finite FP parameter".into());
                        }
                        parameters
                            .push((symbol(&pair[0])?.into(), analysis.env.read_sort(&pair[1])?));
                    }
                    analysis.env.functions.insert(
                        name.into(),
                        Function {
                            parameters,
                            result: analysis.env.read_sort(&xs[3])?,
                            body: xs[4].clone(),
                        },
                    );
                }
                (Some("assert"), 2) => analysis.assertions.push(&xs[1]),
                _ => return Err("unsupported finite FP command".into()),
            }
        }
        Ok(analysis)
    }

    // Use an empty evaluator: the analysis environment contains arbitrary
    // defaults for enumeration. Only an asserted SMT equality fixes a
    // variable. In particular fp.eq does not fix the sign of zero.
    fn forced_conflict(&self) -> Option<()> {
        if !self.env.functions.is_empty()
            || self.assertions.len() > 256
            || !self
                .declarations
                .iter()
                .any(|(_, s)| matches!(s, Sort::Float(_)))
            || self.declarations.iter().any(|(name, sort)| {
                matches!(name.as_str(), "true" | "false")
                    || crate::term::floating_point::rounding(name).is_some()
                    || !matches!(
                        sort,
                        Sort::Float(_) | Sort::Rounding | Sort::Bits(_) | Sort::Bool
                    )
            })
        {
            return None;
        }
        let env = Environment::default();
        let mut known = HashMap::new();
        let mut equations = Vec::new();
        for &assertion in &self.assertions {
            let Ok([eq, a, b]) = items(assertion) else {
                continue;
            };
            if atom(eq) != Some("=") {
                continue;
            }
            for (var, rhs) in [(a, b), (b, a)] {
                if let Some(name) = atom(var) {
                    if let Some(value) = self.env.values.get(name) {
                        equations.push((name, value.sort(), rhs));
                    }
                }
            }
        }
        loop {
            let before = known.len();
            for &(name, sort, rhs) in &equations {
                self.control.poll().ok()?;
                if !known.contains_key(name) {
                    if let Ok(value) = env.eval(rhs, &known, self.control) {
                        if value.sort() == sort {
                            known.insert(name.to_owned(), value);
                        }
                    }
                }
            }
            if known.len() == before {
                break;
            }
        }
        if !known.is_empty() {
            for &assertion in &self.assertions {
                self.control.poll().ok()?;
                if let Ok(Value::Boolean(false)) = env.eval(assertion, &known, self.control) {
                    return Some(());
                }
            }
        }
        None
    }

    fn expression(
        &self,
        expr: &SExpr,
        locals: &HashMap<String, Rc<Expression>>,
        depth: usize,
    ) -> Result<Rc<Expression>, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth >= MAX_DEPTH {
            return Err("finite FP expression depth".into());
        }
        if let Some(name) = atom(expr) {
            if let Some(value) = locals.get(name).or_else(|| self.symbols.get(name)) {
                return Ok(Rc::clone(value));
            }
            if let Some(function) = self.env.functions.get(name) {
                if !function.parameters.is_empty() {
                    return Err("finite FP function arity".into());
                }
                return self.expression(&function.body, &HashMap::new(), depth + 1);
            }
        }
        let SExprKind::List(xs) = &expr.kind else {
            return Ok(Rc::new(Expression {
                value: Some(self.env.eval(expr, &HashMap::new(), self.control)?),
                ..Expression::default()
            }));
        };
        let head = xs.first().ok_or("empty finite FP expression")?;
        if reserved(head, "let") && xs.len() == 3 {
            let mut next = HashMap::new();
            for (name, value) in locals {
                self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                next.insert(name.clone(), Rc::clone(value));
            }
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("finite FP let binding".into());
                }
                next.insert(
                    symbol(&pair[0])?.into(),
                    self.expression(&pair[1], locals, depth + 1)?,
                );
            }
            return self.expression(&xs[2], &next, depth + 1);
        }
        if reserved(head, "!") && xs.len() >= 2 {
            return self.expression(&xs[1], locals, depth + 1);
        }
        if reserved(head, "_") {
            return Ok(Rc::new(Expression {
                value: Some(self.env.eval(expr, &HashMap::new(), self.control)?),
                ..Expression::default()
            }));
        }
        let args = xs[1..]
            .iter()
            .map(|arg| self.expression(arg, locals, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(function) = atom(head).and_then(|name| self.env.functions.get(name)) {
            if function.parameters.len() != args.len() {
                return Err("finite FP function arity".into());
            }
            let locals = function
                .parameters
                .iter()
                .zip(args)
                .map(|((name, _), arg)| (name.clone(), arg))
                .collect();
            return self.expression(&function.body, &locals, depth + 1);
        }
        if atom(head) == Some("select") {
            if let [array, index] = args.as_slice() {
                if let (Some((name, iw, ew)), Some(Value::Bits(width, index))) =
                    (&array.array, &index.value)
                {
                    if iw == width {
                        let leaf = Leaf::Read(name.clone(), *iw, index.clone(), *ew);
                        return Ok(Rc::new(Expression {
                            word: Some(Word(vec![leaf.clone()])),
                            support: HashSet::from([leaf]),
                            ..Expression::default()
                        }));
                    }
                }
            }
        }
        let mut result = Expression::default();
        for arg in &args {
            for leaf in &arg.support {
                self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                result.support.insert(leaf.clone());
            }
        }
        if atom(head) == Some("concat") && args.len() >= 2 && args.iter().all(|a| a.word.is_some())
        {
            let word = Word(
                args.iter()
                    .flat_map(|a| a.word.as_ref().unwrap().0.iter().cloned())
                    .collect(),
            );
            if word.width() <= 128 {
                result.word = Some(word);
            }
        }
        if atom(head) == Some("and") {
            for arg in &args {
                for bound in &arg.bounds {
                    self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    result.bounds.push(bound.clone());
                }
            }
        }
        if let (Some(operator), [left, right]) = (atom(head), args.as_slice()) {
            if let Some(bound) = comparison(operator, left, right) {
                result.bounds.push(bound);
            }
        }
        if result.support.is_empty() {
            let values = args
                .iter()
                .map(|arg| {
                    arg.value
                        .clone()
                        .ok_or("finite FP constant argument".to_string())
                })
                .collect::<Result<Vec<_>, _>>()?;
            result.value = Some(constant_call(&self.env, head, values, self.control)?);
        }
        Ok(Rc::new(result))
    }
}

fn comparison(operator: &str, left: &Expression, right: &Expression) -> Option<Bound> {
    let (word, width, mut value, reverse) =
        match (&left.word, &left.value, &right.word, &right.value) {
            (Some(word), _, _, Some(Value::Bits(width, value))) => {
                (word.clone(), *width, value.clone(), false)
            }
            (_, Some(Value::Bits(width, value)), Some(word), _) => {
                (word.clone(), *width, value.clone(), true)
            }
            _ => return None,
        };
    if width != word.width() {
        return None;
    }
    let signed = operator.starts_with("bvs");
    let limit = Integer::from(1) << (width - u32::from(signed));
    let mut low = if signed {
        -limit.clone()
    } else {
        Integer::new()
    };
    let mut high = limit - 1;
    if signed && value.get_bit(width - 1) {
        value -= Integer::from(1) << width;
    }
    let operator = match (operator, reverse) {
        ("bvult" | "bvslt", false) | ("bvugt" | "bvsgt", true) => "<",
        ("bvule" | "bvsle", false) | ("bvuge" | "bvsge", true) => "<=",
        ("bvugt" | "bvsgt", false) | ("bvult" | "bvslt", true) => ">",
        ("bvuge" | "bvsge", false) | ("bvule" | "bvsle", true) => ">=",
        ("=", _) => "=",
        _ => return None,
    };
    match operator {
        "<" => high = value - 1,
        "<=" => high = value,
        ">" => low = value + 1,
        ">=" => low = value,
        _ => {
            low = value.clone();
            high = value;
        }
    }
    Some(Bound {
        word,
        signed,
        low,
        high,
    })
}

fn domains(
    support: &HashSet<Leaf>,
    bounds: Vec<Bound>,
    control: &CheckControl,
) -> Result<Option<Vec<Bound>>, String> {
    let mut merged: HashMap<(Word, bool), Bound> = HashMap::new();
    for bound in bounds {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        merged
            .entry((bound.word.clone(), bound.signed))
            .and_modify(|old| {
                old.low = old.low.clone().max(bound.low.clone());
                old.high = old.high.clone().min(bound.high.clone());
            })
            .or_insert(bound);
    }
    let mut merged = merged.into_values().collect::<Vec<_>>();
    merged.sort_by_key(Bound::count);
    let mut covered = HashSet::new();
    let mut selected = Vec::new();
    for bound in merged {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if bound.word.0.iter().all(|leaf| covered.contains(leaf)) {
            continue;
        }
        let Some(count) = bound.count() else { continue };
        if count > MAX_ASSIGNMENTS {
            continue;
        }
        covered.extend(bound.word.0.iter().cloned());
        selected.push(bound);
    }
    for leaf in support.difference(&covered) {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Some(width) = leaf.width() else {
            return Ok(None);
        };
        if width > MAX_ASSIGNMENTS.ilog2() {
            return Ok(None);
        }
        selected.push(Bound {
            word: Word(vec![leaf.clone()]),
            signed: false,
            low: Integer::new(),
            high: (Integer::from(1) << width) - 1,
        });
    }
    let mut count = 1usize;
    for domain in &selected {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Some(next) = domain.count().and_then(|size| count.checked_mul(size)) else {
            return Ok(None);
        };
        count = next;
        if count > MAX_ASSIGNMENTS {
            return Ok(None);
        }
    }
    Ok(Some(selected))
}

fn assignment(domains: &[Bound], mut ordinal: usize) -> Option<HashMap<Leaf, Integer>> {
    let mut values = HashMap::new();
    for domain in domains {
        let count = domain.count()?;
        let mut value = domain.low.clone() + ordinal % count;
        ordinal /= count;
        value &= (Integer::from(1) << domain.word.width()) - 1;
        for leaf in domain.word.0.iter().rev() {
            let width = leaf.width()?;
            let part: Integer = value.clone() & ((Integer::from(1) << width) - 1);
            value >>= width;
            if values
                .insert(leaf.clone(), part.clone())
                .is_some_and(|old| old != part)
            {
                return None;
            }
        }
    }
    Some(values)
}

pub(super) fn has_fp(commands: &[&SExpr], control: &CheckControl) -> Result<bool, String> {
    let mut pending = commands.to_vec();
    let mut floating_point = false;
    while let Some(expr) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if atom(expr).is_some_and(|name| {
            name.starts_with("fp.") || name == "to_fp" || name == "to_fp_unsigned"
        }) {
            floating_point = true;
            break;
        }
        if let SExprKind::List(xs) = &expr.kind {
            pending.extend(xs);
        }
    }
    Ok(floating_point)
}

pub(crate) fn check(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Outcome>, String> {
    if !has_fp(commands, control)? {
        return Ok(None);
    }
    let analysis_control = control.within_work(MAX_ANALYSIS_WORK);
    let mut analysis = Analysis::read(commands, &analysis_control)?;
    let mut support = HashSet::new();
    let mut bounds = Vec::new();
    for assertion in &analysis.assertions {
        let expression = match analysis.expression(assertion, &HashMap::new(), 0) {
            Ok(expression) => expression,
            Err(reason) => {
                if lookup::conflict(analysis, control).is_some() {
                    return Ok(Some(Outcome::Unsat));
                }
                return Err(reason);
            }
        };
        for leaf in &expression.support {
            analysis_control
                .poll()
                .map_err(|e| format!("stopped: {e:?}"))?;
            support.insert(leaf.clone());
        }
        for bound in &expression.bounds {
            analysis_control
                .poll()
                .map_err(|e| format!("stopped: {e:?}"))?;
            bounds.push(bound.clone());
        }
    }
    let Some(domains) = domains(&support, bounds, control)? else {
        if analysis.forced_conflict().is_some() {
            return Ok(Some(Outcome::Unsat));
        }
        return sampling::check(commands, control);
    };
    let count = domains
        .iter()
        .try_fold(1usize, |n, d| n.checked_mul(d.count()?))
        .ok_or("finite FP assignment count")?;
    for ordinal in 0..count {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Some(values) = assignment(&domains, ordinal) else {
            continue;
        };
        for value in analysis.env.values.values_mut() {
            if let Value::Array(array) = value {
                array.rows.clear();
            }
        }
        for (leaf, value) in values {
            match leaf {
                Leaf::Scalar(name, Sort::Bits(width)) => {
                    analysis.env.values.insert(name, Value::Bits(width, value));
                }
                Leaf::Read(name, _, index, _) => {
                    let Some(Value::Array(array)) = analysis.env.values.get_mut(&name) else {
                        return Err("finite FP array binding".into());
                    };
                    array.rows.insert(index, value);
                }
                _ => return Err("finite FP scalar binding".into()),
            }
        }
        let mut satisfied = true;
        for assertion in &analysis.assertions {
            match analysis.env.eval(assertion, &HashMap::new(), control)? {
                Value::Boolean(true) => {}
                Value::Boolean(false) => {
                    satisfied = false;
                    break;
                }
                _ => return Err("finite FP assertion sort".into()),
            }
        }
        if satisfied {
            let mut printed = String::from("(");
            for (name, sort) in &analysis.declarations {
                printed.push_str(&format!(
                    "\n (define-fun |{name}| () {} {})",
                    sort.text(),
                    analysis.env.values[name].text()
                ));
            }
            printed.push_str("\n)");
            let env = super::judge(commands, &printed, control)?;
            return Ok(Some(Outcome::Sat(printed, Box::new(env))));
        }
    }
    #[cfg(test)]
    if let Some(token) = CANCEL_AFTER_COVERAGE.with(|fault| fault.borrow_mut().take()) {
        token.cancel();
    }
    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
    Ok(Some(Outcome::Unsat))
}

#[cfg(test)]
mod tests;
