//! The SAT judge: every live assertion evaluated exactly on the printed model, read from the
//! commands as parsed. The model's definitions are read back from the `get-model` text, so a
//! function application is evaluated through its printed table at the argument values, and an
//! abstraction constant is never consulted. It shares no code with the term graph, the
//! abstraction or the arithmetic lane: its own `let` scopes, `define-fun` frames and operator
//! semantics; array values compare extensionally, kept normal by `ArrayValue`.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rug::Rational;

use super::model::{ArrayValue, Value};
use crate::reader::{FormReader, ReadOutcome, SExpr, SExprKind, TokenKind};

pub(super) mod array_quantifiers;
mod bit_vector;
mod datatype;
mod function_table;
mod prefix_exists;

#[cfg(test)]
mod prefix_exists_tests;

#[cfg(test)]
mod datatype_tests;
#[cfg(test)]
mod exceptional_tests;

fn reserved(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Reserved => Some(&token.text),
        _ => None,
    }
}

/// Whether every live assertion is true on the model `printed`; an error names the first that is
/// not, or why one cannot be evaluated.
pub(super) fn judge(commands: &[&SExpr], printed: &str) -> Result<(), String> {
    load(commands, printed).map(|_| ())
}

pub(super) fn evaluate(
    commands: &[&SExpr],
    printed: &str,
    terms: &[SExpr],
) -> Result<Vec<Value>, String> {
    let mut judge = load(commands, printed)?;
    terms.iter().map(|term| judge.eval(term)).collect()
}

pub(super) fn values(
    commands: &[&SExpr],
    printed: &str,
    terms: &[crate::reader::Node<'_>],
    real: bool,
) -> Result<Vec<String>, String> {
    let sorts = super::term::query_sorts(commands, terms, real)?;
    let mut judge = load(commands, printed)?;
    terms
        .iter()
        .zip(sorts)
        .map(|(term, sort)| {
            if sort.is_array() {
                return Err("array-sorted get-value is unsupported".into());
            }
            let value = judge.eval(&term.to_sexpr())?;
            super::model::print_value(&value, &sort)
        })
        .collect()
}

fn load(commands: &[&SExpr], printed: &str) -> Result<Judge, String> {
    let mut reader = FormReader::new("model");
    reader
        .feed(printed.as_bytes())
        .map_err(|e| format!("model text: {e:?}"))?;
    reader.finish();
    let model = match reader.next_form() {
        Ok(ReadOutcome::Item(form)) => form.to_sexpr(),
        _ => return Err("model text is not one form".into()),
    };
    let SExprKind::List(definitions) = &model.kind else {
        return Err("model text is not a list".into());
    };
    let declarations = datatype::Declarations::read(commands)?;
    let tables_unshadowed = declarations.builtin_sorts_only();
    let mut judge = Judge {
        globals: HashMap::new(),
        macros: Rc::new(HashMap::new()),
        exceptional: Rc::new(HashMap::new()),
        declarations,
        tables: HashMap::new(),
        tables_unshadowed,
    };
    for (position, command) in definitions
        .iter()
        .chain(commands.iter().copied())
        .enumerate()
    {
        let SExprKind::List(items) = &command.kind else {
            return Err("a command that is not a list".into());
        };
        match reserved(&items[0]) {
            Some("define-fun") => {
                let [_, name, params, _, body] = items.as_slice() else {
                    return Err("a malformed define-fun".into());
                };
                let exceptional =
                    position < definitions.len() && exceptional_operator(name).is_some();
                let name = symbol(name).ok_or("a define-fun without a name")?;
                let SExprKind::List(params) = &params.kind else {
                    return Err("a malformed define-fun".into());
                };
                let names = params
                    .iter()
                    .map(|p| match &p.kind {
                        SExprKind::List(pair) if pair.len() == 2 => pair
                            .first()
                            .and_then(symbol)
                            .map(|name| (name.to_owned(), pair[1].clone())),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or("a malformed parameter")?;
                judge.tables.remove(name);
                judge.tables_unshadowed &= !function_table::operator_name(name);
                if position < definitions.len() && !exceptional {
                    if let Some(table) = function_table::Table::read(&names, &items[3], body) {
                        judge.tables.insert(name.to_owned(), table);
                    }
                }
                if exceptional {
                    let sort = if name == "/" { "Real" } else { "Int" };
                    if names.len() != 2
                        || names.iter().any(|(_, s)| symbol(s) != Some(sort))
                        || symbol(&items[3]) != Some(sort)
                    {
                        return Err("an ill-sorted exceptional interpretation".into());
                    }
                    if Rc::make_mut(&mut judge.exceptional)
                        .insert(
                            name.to_owned(),
                            (names, body.clone(), vec![items[3].clone()]),
                        )
                        .is_some()
                    {
                        return Err("a duplicate exceptional interpretation".into());
                    }
                    continue;
                }
                judge.declarations.signature(name, &names, &items[3])?;
                if names.is_empty() {
                    let value = judge.eval(body)?;
                    judge.declarations.check_type(&value, &items[3])?;
                    judge.globals.insert(name.to_owned(), value);
                } else {
                    Rc::make_mut(&mut judge.macros).insert(
                        name.to_owned(),
                        (names, body.clone(), vec![items[3].clone()]),
                    );
                }
            }
            Some("declare-const") => {
                if let [_, name, sort] = items.as_slice() {
                    if let Some(value) = symbol(name).and_then(|name| judge.globals.get(name)) {
                        judge.declarations.check_type(value, sort)?;
                    }
                }
            }
            Some("declare-fun") => {
                if let [_, name, _, sort] = items.as_slice() {
                    let name = symbol(name).ok_or("a declaration name")?;
                    if let Some(value) = judge.globals.get(name) {
                        judge.declarations.check_type(value, sort)?;
                    }
                    if let Some((_, _, results)) = Rc::make_mut(&mut judge.macros).get_mut(name) {
                        results.push(sort.clone());
                    }
                }
            }
            Some("assert") => {
                let term = items.get(1).ok_or("assert without a term")?;
                if judge.eval(term)? != Value::Bool(true) {
                    return Err(format!("form {position}: an assertion is false"));
                }
            }
            _ => {}
        }
    }
    Ok(judge)
}

type Macro = (Vec<(String, SExpr)>, SExpr, Vec<SExpr>);

struct Judge {
    /// The model's constants, nullary definitions and `:named` labels.
    globals: HashMap<String, Value>,
    macros: Rc<HashMap<String, Macro>>,
    exceptional: Rc<HashMap<String, Macro>>,
    declarations: datatype::Declarations,
    tables: HashMap<String, function_table::Table>,
    tables_unshadowed: bool,
}

fn symbol(e: &SExpr) -> Option<&str> {
    match &e.kind {
        SExprKind::Atom(t)
            if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) =>
        {
            Some(&t.text)
        }
        _ => None,
    }
}

fn exceptional_operator(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token)
            if token.kind != TokenKind::QuotedSymbol
                && matches!(token.text.as_str(), "/" | "div" | "mod") =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

enum Task<'e> {
    Eval(&'e SExpr),
    StoreExists(&'e SExpr),
    PrefixExists {
        width: u32,
        exclusions: usize,
        guards: usize,
    },
    Apply(&'e SExpr, usize),
    Bind(&'e SExpr),
    Leave,
    Label(String),
    CheckType(&'e SExpr),
    CheckQualification(&'e SExpr),
    LeaveExceptional(String),
}

/// A scope frame: let-bound names, or a definition's parameters (a barrier: the body sees no
/// enclosing let).
struct Frame {
    names: HashMap<String, Value>,
    barrier: bool,
}

impl Judge {
    fn lookup(&self, frames: &[Frame], name: &str) -> Option<Value> {
        for frame in frames.iter().rev() {
            if let Some(v) = frame.names.get(name) {
                return Some(v.clone());
            }
            if frame.barrier {
                break;
            }
        }
        self.globals.get(name).cloned()
    }

    fn eval(&mut self, term: &SExpr) -> Result<Value, String> {
        let macros = Rc::clone(&self.macros);
        let exceptional = Rc::clone(&self.exceptional);
        let mut active_exceptional = HashSet::new();
        let mut frames: Vec<Frame> = Vec::new();
        let mut tasks = vec![Task::Eval(term)];
        let mut values: Vec<Value> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Eval(e) => match &e.kind {
                    SExprKind::Atom(t) => values.push(match t.kind {
                        TokenKind::Binary | TokenKind::Hexadecimal => {
                            let (n, w) = bit_vector::literal(t.kind, &t.text)?
                                .ok_or("a malformed BV literal")?;
                            Value::BitVec(n, w)
                        }
                        TokenKind::Numeral => Value::Number(Rational::from(
                            t.text
                                .parse::<rug::Integer>()
                                .map_err(|_| "a malformed numeral")?,
                        )),
                        TokenKind::Decimal => {
                            let (whole, fraction) =
                                t.text.split_once('.').ok_or("a malformed decimal")?;
                            let numerator: rug::Integer = format!("{whole}{fraction}")
                                .parse()
                                .map_err(|_| "a malformed decimal")?;
                            let scale = rug::Integer::from(rug::Integer::u_pow_u(
                                10,
                                fraction.len() as u32,
                            ));
                            Value::Number(Rational::from((numerator, scale)))
                        }
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                            match self.lookup(&frames, &t.text) {
                                Some(v) => v,
                                None => match t.text.as_str() {
                                    "true" => Value::Bool(true),
                                    "false" => Value::Bool(false),
                                    other => self
                                        .declarations
                                        .constructor(other, &[])?
                                        .ok_or_else(|| format!("no value for {other}"))?,
                                },
                            }
                        }
                        _ => return Err(format!("a literal {}", t.text)),
                    }),
                    SExprKind::List(items) => {
                        let head = items.first().ok_or("an empty application")?;
                        if reserved(head) == Some("as") {
                            let [_, value, sort] = items.as_slice() else {
                                return Err("a malformed qualified value".into());
                            };
                            let name = symbol(value)
                                .ok_or("a qualified identifier that is not a symbol")?;
                            if self.lookup(&frames, name).is_some()
                                || macros.contains_key(name)
                                || matches!(name, "true" | "false")
                            {
                                tasks.push(Task::CheckQualification(sort));
                                tasks.push(Task::Eval(value));
                                continue;
                            }
                        }
                        if let Some(value) = self.declarations.qualified(e)? {
                            values.push(value);
                            continue;
                        }
                        if reserved(head) == Some("_") {
                            if let Some(value) = bit_vector::evaluate(e, &[])? {
                                values.push(value);
                                continue;
                            }
                        }
                        match reserved(head) {
                            Some("exists") => {
                                let unshadowed =
                                    ["and", "not", "=", "bvult", "bvugt"].iter().all(|name| {
                                        !macros.contains_key(*name)
                                            && self.lookup(&frames, name).is_none()
                                    });
                                if let Some(pattern) = if unshadowed {
                                    prefix_exists::recognize(e)?
                                } else {
                                    None
                                } {
                                    tasks.push(Task::PrefixExists {
                                        width: pattern.width,
                                        exclusions: pattern.excluded.len(),
                                        guards: pattern.guards.len(),
                                    });
                                    for guard in pattern.guards.into_iter().rev() {
                                        tasks.push(Task::Eval(guard));
                                    }
                                    for excluded in pattern.excluded.into_iter().rev() {
                                        tasks.push(Task::Eval(excluded));
                                    }
                                    tasks.push(Task::Eval(pattern.upper));
                                    continue;
                                }
                                let (sort, array, base, index) = store_exists(e)?;
                                tasks.push(Task::StoreExists(sort));
                                tasks.extend([index, base, array].map(Task::Eval));
                            }
                            Some("let") => {
                                let [_, bindings, _] = items.as_slice() else {
                                    return Err("a malformed let".into());
                                };
                                let SExprKind::List(bindings) = &bindings.kind else {
                                    return Err("a malformed let".into());
                                };
                                tasks.push(Task::Bind(e));
                                for b in bindings.iter().rev() {
                                    let SExprKind::List(pair) = &b.kind else {
                                        return Err("a malformed binding".into());
                                    };
                                    tasks.push(Task::Eval(
                                        pair.get(1).ok_or("a malformed binding")?,
                                    ));
                                }
                            }
                            Some("!") => {
                                let mut rest = items[2..].iter();
                                while let Some(key) = rest.next() {
                                    if let (SExprKind::Atom(k), Some(v)) = (&key.kind, rest.next())
                                    {
                                        if k.kind == TokenKind::Keyword && k.text == ":named" {
                                            let label = symbol(v).ok_or("a malformed label")?;
                                            tasks.push(Task::Label(label.to_owned()));
                                        }
                                    }
                                }
                                tasks.push(Task::Eval(items.get(1).ok_or("an empty annotation")?));
                            }
                            _ => {
                                tasks.push(Task::Apply(e, items.len() - 1));
                                for arg in items[1..].iter().rev() {
                                    tasks.push(Task::Eval(arg));
                                }
                            }
                        }
                    }
                },
                Task::PrefixExists {
                    width,
                    exclusions,
                    guards,
                } => {
                    let count = 1usize
                        .checked_add(exclusions)
                        .and_then(|n| n.checked_add(guards))
                        .ok_or("prefix existential arity")?;
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or("prefix existential values")?;
                    let value = prefix_exists::decide(width, exclusions, guards, &values[start..])?;
                    values.truncate(start);
                    values.push(value);
                }
                Task::StoreExists(sort) => {
                    let index = values.pop().ok_or("existential index")?;
                    let base = values.pop().ok_or("existential base")?;
                    let array = values.pop().ok_or("existential array")?;
                    let value = self.apply("select", &[array.clone(), index.clone()])?;
                    self.declarations.check_bound_type(&value, sort)?;
                    let update = self.apply("store", &[base, index, value])?;
                    values.push(Value::Bool(equal(&array, &update)));
                }
                Task::Bind(e) => {
                    let SExprKind::List(items) = &e.kind else {
                        unreachable!("a let")
                    };
                    let SExprKind::List(bindings) = &items[1].kind else {
                        unreachable!("a let")
                    };
                    let start = values.len() - bindings.len();
                    let bound: Vec<Value> = values.drain(start..).collect();
                    let mut names = HashMap::new();
                    for (b, v) in bindings.iter().zip(bound) {
                        let SExprKind::List(pair) = &b.kind else {
                            unreachable!("checked")
                        };
                        let name = symbol(&pair[0]).ok_or("a malformed binding")?;
                        names.insert(name.to_owned(), v);
                    }
                    frames.push(Frame {
                        names,
                        barrier: false,
                    });
                    tasks.push(Task::Leave);
                    tasks.push(Task::Eval(&items[2]));
                }
                Task::CheckType(sort) => {
                    self.declarations
                        .check_type(values.last().ok_or("a function without a result")?, sort)?;
                }
                Task::CheckQualification(sort) => {
                    self.declarations.check_qualification(
                        values.last().ok_or("a qualification without a value")?,
                        sort,
                    )?;
                }
                Task::Leave => {
                    frames.pop();
                }
                Task::LeaveExceptional(name) => {
                    active_exceptional.remove(&name);
                }
                Task::Label(label) => {
                    let value = values.last().cloned().ok_or("a label without a term")?;
                    self.globals.insert(label, value);
                }
                Task::Apply(e, n) => {
                    let SExprKind::List(items) = &e.kind else {
                        unreachable!("an application")
                    };
                    let start = values.len() - n;
                    let args: Vec<Value> = values.drain(start..).collect();
                    if constant_array(&items[0]) {
                        let [default] = args.as_slice() else {
                            return Err("a constant array of arity other than 1".into());
                        };
                        let mut array = ArrayValue::constant(default.clone());
                        array.index_width = bit_vector::array_index_width(&items[0])?;
                        values.push(Value::Array(Rc::new(array)));
                        continue;
                    }
                    if let Some(value) = self.declarations.tester(&items[0], &args)? {
                        values.push(value);
                        continue;
                    }
                    if let Some(value) =
                        self.declarations.qualified_application(&items[0], &args)?
                    {
                        values.push(value);
                        continue;
                    }
                    if let Some(value) = bit_vector::evaluate(&items[0], &args)? {
                        values.push(value);
                        continue;
                    }
                    let name = symbol(&items[0]).ok_or("an indexed or qualified operator")?;
                    if let Some(value) = self.declarations.constructor(name, &args)? {
                        values.push(value);
                        continue;
                    }
                    if let Some(value) = self.declarations.selector(name, &args)? {
                        values.push(value);
                        continue;
                    }
                    let uses_exceptional = exceptional.contains_key(name)
                        && matches!(args.as_slice(), [Value::Number(_), Value::Number(_)]);
                    if uses_exceptional && macros.contains_key(name) {
                        return Err("an ambiguous exceptional interpretation".into());
                    }
                    let interpretation = if uses_exceptional {
                        match args.as_slice() {
                            [Value::Number(_), Value::Number(divisor)] if *divisor == 0 => {
                                exceptional.get(name)
                            }
                            _ => None,
                        }
                    } else {
                        macros.get(name)
                    };
                    if let Some((params, body, results)) = interpretation {
                        if uses_exceptional {
                            if !active_exceptional.insert(name.to_owned()) {
                                return Err("a recursive exceptional interpretation".into());
                            }
                            tasks.push(Task::LeaveExceptional(name.to_owned()));
                        }
                        if params.len() != args.len() {
                            return Err(format!("{name} applied to {} arguments", args.len()));
                        }
                        for ((_, sort), value) in params.iter().zip(&args) {
                            self.declarations.check_type(value, sort)?;
                        }
                        if !uses_exceptional
                            && self.tables_unshadowed
                            && !self.globals.contains_key("true")
                            && !self.globals.contains_key("false")
                        {
                            if let Some(value) = self
                                .tables
                                .get(name)
                                .and_then(|table| table.evaluate(&args))
                            {
                                for sort in results {
                                    self.declarations.check_type(&value, sort)?;
                                }
                                values.push(value);
                                continue;
                            }
                        }
                        frames.push(Frame {
                            names: params
                                .iter()
                                .map(|(name, _)| name.clone())
                                .zip(args)
                                .collect(),
                            barrier: true,
                        });
                        for sort in results {
                            tasks.push(Task::CheckType(sort));
                        }
                        tasks.push(Task::Leave);
                        tasks.push(Task::Eval(body));
                        continue;
                    }
                    values.push(self.apply(name, &args)?);
                }
            }
        }
        values.pop().ok_or_else(|| "an empty term".into())
    }

    fn apply(&self, name: &str, args: &[Value]) -> Result<Value, String> {
        let number = |v: &Value| match v {
            Value::Number(n) => Ok(n.clone()),
            _ => Err(format!("{name}: a number expected")),
        };
        let boolean = |v: &Value| match v {
            Value::Bool(b) => Ok(*b),
            _ => Err(format!("{name}: a Boolean expected")),
        };
        let numbers = || args.iter().map(number).collect::<Result<Vec<_>, _>>();
        let bools = || args.iter().map(boolean).collect::<Result<Vec<_>, _>>();
        let pairwise = |test: fn(&Rational, &Rational) -> bool| -> Result<Value, String> {
            let n = numbers()?;
            Ok(Value::Bool(n.windows(2).all(|w| test(&w[0], &w[1]))))
        };
        Ok(match name {
            "not" => Value::Bool(!boolean(&args[0])?),
            "and" => Value::Bool(bools()?.iter().all(|&b| b)),
            "or" => Value::Bool(bools()?.iter().any(|&b| b)),
            "xor" => Value::Bool(bools()?.iter().fold(false, |a, &b| a != b)),
            "=>" => {
                let b = bools()?;
                let mut acc = *b.last().ok_or("=> without arguments")?;
                for &p in b[..b.len() - 1].iter().rev() {
                    acc = !p || acc;
                }
                Value::Bool(acc)
            }
            "=" => Value::Bool(args.windows(2).all(|w| equal(&w[0], &w[1]))),
            "distinct" => Value::Bool(
                args.iter()
                    .enumerate()
                    .all(|(i, a)| args[..i].iter().all(|b| !equal(a, b))),
            ),
            "<" => pairwise(|a, b| a < b)?,
            "<=" => pairwise(|a, b| a <= b)?,
            ">" => pairwise(|a, b| a > b)?,
            ">=" => pairwise(|a, b| a >= b)?,
            "+" => Value::Number(numbers()?.into_iter().sum()),
            "*" => Value::Number(numbers()?.into_iter().product()),
            "-" => {
                let n = numbers()?;
                match n.split_first() {
                    Some((only, [])) => Value::Number(-only.clone()),
                    Some((first, rest)) => {
                        Value::Number(rest.iter().fold(first.clone(), |a, b| a - b))
                    }
                    None => return Err("- without arguments".into()),
                }
            }
            "/" => {
                let n = numbers()?;
                let mut acc = n[0].clone();
                for d in &n[1..] {
                    if *d == 0 {
                        return Err("division by zero".into());
                    }
                    acc /= d;
                }
                Value::Number(acc)
            }
            "div" | "mod" => {
                let (a, b) = (number(&args[0])?, number(&args[1])?);
                if b == 0 {
                    return Err("integer division by zero".into());
                }
                let (a, b) = (a.numer().clone(), b.numer().clone());
                let mut r = rug::Integer::from(&a % &b);
                if r < 0 {
                    r += b.clone().abs();
                }
                let q = (a - &r) / b;
                Value::Number(Rational::from(if name == "div" { q } else { r }))
            }
            "abs" => Value::Number(number(&args[0])?.abs()),
            "to_real" | "to_int" | "is_int" => {
                let [value] = args else {
                    return Err(format!("{name}: one argument expected"));
                };
                let value = number(value)?;
                match name {
                    "to_real" if value.denom() == &1 => Value::Number(value),
                    "to_real" => return Err("to_real: an integer expected".into()),
                    "is_int" => Value::Bool(value.denom() == &1),
                    _ => {
                        let mut whole = rug::Integer::from(value.numer() / value.denom());
                        if value < 0 && value.denom() != &1 {
                            whole -= 1;
                        }
                        Value::Number(whole.into())
                    }
                }
            }
            "ite" => {
                if boolean(&args[0])? {
                    args[1].clone()
                } else {
                    args[2].clone()
                }
            }
            "select" => {
                let Value::Array(array) = &args[0] else {
                    return Err("select of a non-array".into());
                };
                let index = match &args[1] {
                    Value::BitVec(n, _) => Rational::from(n.clone()),
                    value => number(value)?,
                };
                array.get(&index)
            }
            "store" => {
                let Value::Array(array) = &args[0] else {
                    return Err("store into a non-array".into());
                };
                let index = match &args[1] {
                    Value::BitVec(n, _) => Rational::from(n.clone()),
                    value => number(value)?,
                };
                Value::Array(Rc::new(array.store(index, args[2].clone())))
            }
            other => return Err(format!("no interpretation for {other}")),
        })
    }
}

fn store_exists(term: &SExpr) -> Result<(&SExpr, &SExpr, &SExpr, &SExpr), String> {
    let SExprKind::List(quantified) = &term.kind else {
        return Err("unsupported existential".into());
    };
    let [exists, bindings, body] = quantified.as_slice() else {
        return Err("existential arity".into());
    };
    if reserved(exists) != Some("exists") {
        return Err("existential head".into());
    }
    let SExprKind::List(bindings) = &bindings.kind else {
        return Err("existential bindings".into());
    };
    let [binding] = bindings.as_slice() else {
        return Err("existential bindings".into());
    };
    let SExprKind::List(binding) = &binding.kind else {
        return Err("existential binding".into());
    };
    let [name, sort] = binding.as_slice() else {
        return Err("existential binding".into());
    };
    let name = symbol(name).ok_or("existential name")?;
    let SExprKind::List(equality) = &body.kind else {
        return Err("existential body".into());
    };
    let [head, left, right] = equality.as_slice() else {
        return Err("existential equality".into());
    };
    if !matches!(&head.kind, SExprKind::Atom(t) if t.kind == TokenKind::SimpleSymbol && t.text == "=")
    {
        return Err("existential equality".into());
    }
    for (array, update) in [(left, right), (right, left)] {
        let SExprKind::List(store) = &update.kind else {
            continue;
        };
        let [head, base, index, value] = store.as_slice() else {
            continue;
        };
        if !matches!(&head.kind, SExprKind::Atom(t) if t.kind == TokenKind::SimpleSymbol && t.text == "store")
            || symbol(value) != Some(name)
        {
            continue;
        }
        let mut pending = vec![array, base, index];
        let mut independent = true;
        while let Some(term) = pending.pop() {
            match &term.kind {
                SExprKind::Atom(t) if t.text == name => {
                    independent = false;
                    break;
                }
                SExprKind::List(items) => pending.extend(items),
                _ => {}
            }
        }
        if independent {
            return Ok((sort, array, base, index));
        }
    }
    Err("existential store dependency".into())
}

/// Whether `head` is `(as const <sort>)`.
fn constant_array(head: &SExpr) -> bool {
    match &head.kind {
        SExprKind::List(items) => {
            items.len() == 3
                && reserved(&items[0]) == Some("as")
                && symbol(&items[1]) == Some("const")
        }
        SExprKind::Atom(_) => false,
    }
}

fn equal(a: &Value, b: &Value) -> bool {
    let (Value::Array(a), Value::Array(b)) = (a, b) else {
        return a == b;
    };
    let keys: HashSet<_> = a.entries.keys().chain(b.entries.keys()).collect();
    if keys.iter().any(|key| !equal(&a.get(key), &b.get(key))) {
        return false;
    }
    let covered = a
        .index_width
        .is_some_and(|width| keys.len() == (rug::Integer::from(1) << width));
    covered || equal(&a.default, &b.default)
}
