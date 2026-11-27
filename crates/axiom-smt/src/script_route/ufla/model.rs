//! Values, total models and the `get-model` printer of the route.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::super::arithmetic::ExceptionalModel;
use rug::Rational;

use super::term::{Script, Signature, Sort};

/// A value of a sort the route reads; arrays are total: finitely many entries over a default.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) enum Value {
    Number(Rational),
    Bool(bool),
    BitVec(rug::Integer, u32),
    Array(Rc<ArrayValue>),
    Datatype(String, Vec<Value>),
    Uninterpreted(String, String),
}

/// Rows structurally equal to the default are removed; the original judge compares finite index domains separately.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct ArrayValue {
    pub(super) index_width: Option<u32>,
    pub(super) default: Value,
    pub(super) entries: BTreeMap<Rational, Value>,
}

impl ArrayValue {
    pub(super) fn constant(default: Value) -> Self {
        Self {
            default,
            index_width: None,
            entries: BTreeMap::new(),
        }
    }

    pub(super) fn get(&self, index: &Rational) -> Value {
        self.entries
            .get(index)
            .cloned()
            .unwrap_or_else(|| self.default.clone())
    }

    pub(super) fn store(&self, index: Rational, value: Value) -> Self {
        let mut next = self.clone();
        next.set(index, value);
        next
    }

    pub(super) fn set(&mut self, index: Rational, value: Value) {
        if value == self.default {
            self.entries.remove(&index);
        } else {
            self.entries.insert(index, value);
        }
    }
}

/// The value every sort starts from: 0, 0.0, false, or the constant array of it.
pub(super) fn zero(sort: &Sort) -> Value {
    match sort {
        Sort::Bool => Value::Bool(false),
        Sort::Int | Sort::Real | Sort::BitVec(_) => Value::Number(Rational::new()),
        Sort::Array(_, element) => Value::Array(Rc::new(ArrayValue::constant(zero(element)))),
    }
}

/// A total function: one result per listed argument tuple, the default for every other tuple.
#[derive(Clone, Debug, Default)]
pub(super) struct Table {
    pub(super) rows: Vec<(Vec<Value>, Value)>,
    pub(super) default: Option<Value>,
}

/// A total model: every declared constant and every declared function.
#[derive(Clone, Debug, Default)]
pub(super) struct Model {
    pub(super) constants: HashMap<String, Value>,
    pub(super) functions: HashMap<String, Table>,
    pub(super) exceptional: Vec<ExceptionalModel>,
}

pub(super) struct Proposal {
    constants: Vec<(String, Sort)>,
    functions: HashMap<String, Signature>,
    model: Model,
}

impl Proposal {
    pub(super) fn new(script: &Script, model: Model) -> Self {
        Self {
            constants: script.constants.clone(),
            functions: script.functions.clone(),
            model,
        }
    }

    pub(super) fn candidate(&self, script: &Script) -> Option<Cow<'_, Model>> {
        let mut same_functions = self.functions.len() == script.functions.len();
        for (name, signature) in &script.functions {
            if let Some(previous) = self.functions.get(name) {
                if previous.arguments != signature.arguments || previous.result != signature.result
                {
                    return None;
                }
                let table = self.model.functions.get(name)?;
                if table
                    .rows
                    .iter()
                    .any(|(arguments, _)| arguments.len() != signature.arguments.len())
                {
                    return None;
                }
            } else {
                same_functions = false;
            }
        }
        if self.constants == script.constants && same_functions {
            return Some(Cow::Borrowed(&self.model));
        }
        let previous: HashMap<_, _> = self
            .constants
            .iter()
            .map(|(name, sort)| (name, sort))
            .collect();
        let mut model = Model::default();
        for (name, sort) in &script.constants {
            let value = if let Some(old_sort) = previous.get(name) {
                if *old_sort != sort {
                    return None;
                }
                self.model.constants.get(name)?.clone()
            } else {
                zero(sort)
            };
            model.constants.insert(name.clone(), value);
        }
        for name in script.functions.keys() {
            model.functions.insert(
                name.clone(),
                self.model.functions.get(name).cloned().unwrap_or_default(),
            );
        }
        model.exceptional = self.model.exceptional.clone();
        Some(Cow::Owned(model))
    }
}

/// A value as SMT-LIB prints it in `sort`.
pub(super) fn print_value(value: &Value, sort: &Sort) -> Result<String, String> {
    match (value, sort) {
        (Value::Bool(b), Sort::Bool) => Ok(b.to_string()),
        (Value::Number(n), Sort::Int) if n.denom() == &1 => Ok(integer(n.numer())),
        (Value::Number(n), Sort::Real) => Ok(real(n)),
        (Value::Number(n), Sort::BitVec(width)) if n.denom() == &1 => bit_vector(n.numer(), *width),
        (Value::BitVec(n, width), Sort::BitVec(expected)) if width == expected => {
            bit_vector(n, *width)
        }
        (Value::Array(array), Sort::Array(index, element)) => {
            let mut text = "(store ".repeat(array.entries.len());
            text.push_str(&format!(
                "((as const {}) {})",
                sort.text(),
                print_value(&array.default, element)?
            ));
            for (i, v) in &array.entries {
                text.push_str(&format!(
                    " {} {})",
                    print_value(&Value::Number(i.clone()), index)?,
                    print_value(v, element)?
                ));
            }
            Ok(text)
        }
        _ => Err(format!("a value of another sort than {}", sort.text())),
    }
}

fn bit_vector(value: &rug::Integer, width: u32) -> Result<String, String> {
    if *value < 0 || value.significant_bits() > width {
        return Err("a bit-vector model value outside its width".into());
    }
    let digits = format!("{value:b}");
    Ok(format!("#b{:0>width$}", digits, width = width as usize))
}

fn integer(value: &rug::Integer) -> String {
    if *value < 0 {
        format!("(- {})", rug::Integer::from(value.abs_ref()))
    } else {
        value.to_string()
    }
}

fn real(value: &Rational) -> String {
    let magnitude = rug::Integer::from(value.numer().abs_ref());
    let text = if *value.denom() == 1 {
        format!("{magnitude}.0")
    } else {
        format!("(/ {magnitude}.0 {}.0)", value.denom())
    };
    if *value.numer() < 0 {
        format!("(- {text})")
    } else {
        text
    }
}

fn quoted(name: &str) -> Result<String, String> {
    if name
        .chars()
        .any(|c| c == '|' || c == '\\' || c.is_control())
    {
        return Err(format!("model symbol {name} cannot be quoted"));
    }
    Ok(format!("|{name}|"))
}

/// The `get-model` response: every declared constant, then every declared function as a total
/// `ite` table over its rows.
pub(super) fn print(script: &Script, model: &Model) -> Result<String, String> {
    let mut text = String::from("(");
    for (name, sort) in &script.constants {
        let value = model
            .constants
            .get(name)
            .ok_or_else(|| format!("model constant {name} missing"))?;
        text.push_str(&format!(
            "\n  (define-fun {} () {} {})",
            quoted(name)?,
            sort.text(),
            print_value(value, sort)?
        ));
    }
    for name in &script.function_order {
        let signature = &script.functions[name];
        let table = model
            .functions
            .get(name)
            .ok_or_else(|| format!("model function {name} missing"))?;
        let params: Vec<String> = (1..=signature.arguments.len())
            .map(|i| format!("x!{i}"))
            .collect();
        let declared: Vec<String> = params
            .iter()
            .zip(&signature.arguments)
            .map(|(p, s)| format!("({p} {})", s.text()))
            .collect();
        let default = table
            .default
            .clone()
            .unwrap_or_else(|| zero(&signature.result));
        // One `ite` per row, appended in order and closed once: linear in the table.
        let mut body = String::new();
        for (arguments, result) in &table.rows {
            let mut tests = Vec::new();
            for ((p, s), a) in params.iter().zip(&signature.arguments).zip(arguments) {
                tests.push(format!("(= {p} {})", print_value(a, s)?));
            }
            let test = if tests.len() == 1 {
                tests.pop().expect("one test")
            } else {
                format!("(and {})", tests.join(" "))
            };
            body.push_str(&format!(
                "(ite {test} {} ",
                print_value(result, &signature.result)?
            ));
        }
        body.push_str(&print_value(&default, &signature.result)?);
        body.push_str(&")".repeat(table.rows.len()));
        text.push_str(&format!(
            "\n  (define-fun {} ({}) {} {body})",
            quoted(name)?,
            declared.join(" "),
            signature.result.text()
        ));
    }
    for table in &model.exceptional {
        text.push_str(&format!("\n  {}", table.definition()));
    }
    text.push_str("\n)");
    Ok(text)
}
