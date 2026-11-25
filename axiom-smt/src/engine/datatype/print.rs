//! SMT-LIB text of an accepted datatype model: the definitions `get-model` prints and the values
//! `get-value` prints, read from the model the independent evaluator found every original
//! assertion true on.

use std::fmt::Write;

use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::model::{FlatModel, ValueNode};
use super::signature::Signature;
use super::Input;

const POLL_INTERVAL: usize = 1024;

/// The source spelling of a context's sorts and of its constructors, selectors, and functions.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Names {
    sorts: FxHashMap<Sort, String>,
    symbols: FxHashMap<Declaration, String>,
    qualified: FxHashSet<Declaration>,
    uninterpreted: FxHashMap<Sort, usize>,
}

impl Names {
    /// Records the text of `sort`; an uninterpreted sort also gets the index its values carry.
    pub(crate) fn sort(&mut self, sort: Sort, text: String, uninterpreted: bool) {
        if uninterpreted {
            let index = self.uninterpreted.len();
            self.uninterpreted.entry(sort).or_insert(index);
        }
        self.sorts.insert(sort, text);
    }

    /// Records the text of `declaration`; a qualified nullary constructor prints as `(as C T)`.
    pub(crate) fn symbol(&mut self, declaration: Declaration, text: String, qualified: bool) {
        if qualified {
            self.qualified.insert(declaration);
        }
        self.symbols.insert(declaration, text);
    }

    fn sort_text(&self, sort: Sort) -> Result<&str, String> {
        self.sorts
            .get(&sort)
            .map(String::as_str)
            .ok_or_else(|| "model sort has no source name".into())
    }

    fn symbol_text(&self, declaration: Declaration) -> Result<&str, String> {
        self.symbols
            .get(&declaration)
            .map(String::as_str)
            .ok_or_else(|| "model symbol has no source name".into())
    }
}

/// A datatype value: a node of the model, or one a requested term builds.
#[derive(Clone, Debug)]
enum Value {
    Node(usize),
    Bool(bool),
    Uninterp(Sort, u32),
    Tree {
        instance: usize,
        constructor: usize,
        fields: Vec<Value>,
    },
}

/// The model's values as text, one per node, built from the fields up.
struct Texts<'a> {
    context: &'a Context,
    signature: &'a Signature,
    names: &'a Names,
    nodes: &'a [ValueNode],
    texts: Vec<String>,
}

impl<'a> Texts<'a> {
    fn new(
        context: &'a Context,
        signature: &'a Signature,
        names: &'a Names,
        model: &'a FlatModel,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let mut texts = Self {
            context,
            signature,
            names,
            nodes: &model.nodes,
            texts: Vec::with_capacity(model.nodes.len()),
        };
        for (id, node) in model.nodes.iter().enumerate() {
            if id.is_multiple_of(POLL_INTERVAL) {
                control
                    .poll()
                    .map_err(|reason| format!("model printing stopped: {reason:?}"))?;
            }
            let text = match node {
                ValueNode::Bool(value) => value.to_string(),
                ValueNode::Uninterp { sort, ordinal } => texts.uninterp(*sort, *ordinal)?,
                ValueNode::Datatype {
                    instance,
                    constructor,
                    fields,
                } => {
                    if fields.iter().any(|&field| field >= id) {
                        return Err("model value forest is not topological".into());
                    }
                    let fields: Vec<&str> =
                        fields.iter().map(|&f| texts.texts[f].as_str()).collect();
                    texts.constructor(*instance, *constructor, &fields)?
                }
            };
            texts.texts.push(text);
        }
        Ok(texts)
    }

    fn uninterp(&self, sort: Sort, ordinal: u32) -> Result<String, String> {
        let index = self
            .names
            .uninterpreted
            .get(&sort)
            .ok_or("uninterpreted model value has no sort index")?;
        Ok(format!(
            "(as @m{index}_{ordinal} {})",
            self.names.sort_text(sort)?
        ))
    }

    fn constructor(
        &self,
        instance: usize,
        constructor: usize,
        fields: &[&str],
    ) -> Result<String, String> {
        let sort = self
            .signature
            .sorts
            .get(instance)
            .ok_or("model datatype instance out of range")?;
        let declaration = sort
            .constructors
            .get(constructor)
            .ok_or("model constructor out of range")?
            .declaration;
        let name = self.names.symbol_text(declaration)?;
        Ok(if fields.is_empty() {
            if self.names.qualified.contains(&declaration) {
                format!("(as {name} {})", self.names.sort_text(sort.sort)?)
            } else {
                name.to_owned()
            }
        } else {
            format!("({name} {})", fields.join(" "))
        })
    }

    fn node(&self, id: usize) -> Result<&str, String> {
        self.texts
            .get(id)
            .map(String::as_str)
            .ok_or_else(|| "model value index out of range".into())
    }

    fn value(&self, value: &Value) -> Result<String, String> {
        Ok(match value {
            Value::Node(id) => self.node(*id)?.to_owned(),
            Value::Bool(value) => value.to_string(),
            Value::Uninterp(sort, ordinal) => self.uninterp(*sort, *ordinal)?,
            Value::Tree {
                instance,
                constructor,
                fields,
            } => {
                let fields = fields
                    .iter()
                    .map(|field| self.value(field))
                    .collect::<Result<Vec<_>, _>>()?;
                let fields: Vec<&str> = fields.iter().map(String::as_str).collect();
                self.constructor(*instance, *constructor, &fields)?
            }
        })
    }

    fn declaration_sorts(&self, declaration: Declaration) -> Result<(Vec<Sort>, Sort), String> {
        let view = self
            .context
            .declaration(declaration)
            .map_err(|error| format!("{error:?}"))?;
        Ok((view.arguments.to_vec(), view.result))
    }

    /// `(define-fun name ((x!0 S0) ...) R body)` for a table over `arguments`.
    fn definition(
        &self,
        declaration: Declaration,
        arguments: &[Sort],
        result: Sort,
        body: &str,
    ) -> Result<String, String> {
        let mut parameters = String::new();
        for (index, &sort) in arguments.iter().enumerate() {
            if index > 0 {
                parameters.push(' ');
            }
            write!(parameters, "(x!{index} {})", self.names.sort_text(sort)?).unwrap();
        }
        Ok(format!(
            "(define-fun {} ({parameters}) {} {body})",
            self.names.symbol_text(declaration)?,
            self.names.sort_text(result)?
        ))
    }

    /// The `ite` chain of a table's rows over `x!0 ...`, ending in its default.
    fn table(&self, rows: &[(Vec<usize>, usize)], default: usize) -> Result<String, String> {
        let mut body = self.node(default)?.to_owned();
        for (arguments, result) in rows.iter().rev() {
            let tests = arguments
                .iter()
                .enumerate()
                .map(|(index, &argument)| Ok(format!("(= x!{index} {})", self.node(argument)?)))
                .collect::<Result<Vec<_>, String>>()?;
            let condition = if tests.len() == 1 {
                tests.into_iter().next().unwrap()
            } else {
                format!("(and {})", tests.join(" "))
            };
            body = format!("(ite {condition} {} {body})", self.node(*result)?);
        }
        Ok(body)
    }
}

/// The text `get-model` prints for `model`: every constant and function the original assertions
/// read, and every selector's values on the other constructors, as `define-fun`s.
pub(crate) fn model(
    input: &Input,
    names: &Names,
    model: &FlatModel,
    control: &CheckControl,
) -> Result<String, String> {
    let texts = Texts::new(&input.context, &input.signature, names, model, control)?;
    let mut definitions = Vec::new();
    let mut seen = FxHashSet::default();
    for &(term, value) in &model.constants {
        let Operator::Apply(declaration) = term_operator(&input.context, term)? else {
            return Err("model constant is not a declared symbol".into());
        };
        if seen.insert(declaration) {
            let (_, result) = texts.declaration_sorts(declaration)?;
            definitions.push(texts.definition(declaration, &[], result, texts.node(value)?)?);
        }
    }
    let mut functions: Vec<_> = model.functions.iter().collect();
    functions.sort_by_key(|function| names.symbols.get(&function.declaration));
    for function in functions {
        control
            .poll()
            .map_err(|reason| format!("model printing stopped: {reason:?}"))?;
        let mut rows = function.rows.clone();
        rows.sort();
        let (arguments, result) = texts.declaration_sorts(function.declaration)?;
        let body = texts.table(&rows, function.default)?;
        definitions.push(texts.definition(function.declaration, &arguments, result, &body)?);
    }
    let positions = selector_positions(&input.signature);
    let mut selectors: Vec<_> = model.selectors.iter().collect();
    selectors.sort_by_key(|selector| positions.get(&selector.declaration));
    for selector in selectors {
        control
            .poll()
            .map_err(|reason| format!("model printing stopped: {reason:?}"))?;
        let &(instance, constructor, _) = positions
            .get(&selector.declaration)
            .ok_or("model selector is not a declared selector")?;
        let owner = &input.signature.sorts[instance].constructors[constructor];
        let mut rows: Vec<_> = selector
            .rows
            .iter()
            .map(|&(argument, result)| (vec![argument], result))
            .collect();
        rows.sort();
        let (arguments, result) = texts.declaration_sorts(selector.declaration)?;
        let name = names.symbol_text(selector.declaration)?;
        let body = format!(
            "(ite ((_ is {}) x!0) ({name} x!0) {})",
            names.symbol_text(owner.declaration)?,
            texts.table(&rows, selector.default)?
        );
        definitions.push(texts.definition(selector.declaration, &arguments, result, &body)?);
    }
    let mut output = String::from("(\n");
    for definition in definitions {
        writeln!(output, "  {definition}").unwrap();
    }
    output.push(')');
    Ok(output)
}

fn term_operator(context: &Context, term: Term) -> Result<Operator, String> {
    Ok(context
        .term(term)
        .map_err(|error| format!("{error:?}"))?
        .operator)
}

/// Each selector's datatype instance, constructor, and field.
fn selector_positions(signature: &Signature) -> FxHashMap<Declaration, (usize, usize, usize)> {
    let mut positions = FxHashMap::default();
    for (instance, sort) in signature.sorts.iter().enumerate() {
        for (constructor, metadata) in sort.constructors.iter().enumerate() {
            for (field, &selector) in metadata.selectors.iter().enumerate() {
                positions.insert(selector, (instance, constructor, field));
            }
        }
    }
    positions
}

/// What a declaration of the requested terms' context is to the model.
enum Symbol {
    Constructor(usize, usize),
    Tester(usize, usize),
    Selector(usize, usize, usize),
    Other,
}

/// The model read by declaration name, so terms built in another context of the same script can
/// be evaluated on it.
struct Reader<'a> {
    texts: Texts<'a>,
    model: &'a FlatModel,
    constants: FxHashMap<&'a str, usize>,
    functions: FxHashMap<&'a str, usize>,
    selectors: FxHashMap<&'a str, usize>,
    interned: FxHashMap<&'a ValueNode, usize>,
}

impl<'a> Reader<'a> {
    fn new(
        input: &'a Input,
        names: &'a Names,
        model: &'a FlatModel,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let texts = Texts::new(&input.context, &input.signature, names, model, control)?;
        let name = |declaration: Declaration| {
            input
                .context
                .declaration_name(declaration)
                .map_err(|error| format!("{error:?}"))
        };
        let mut constants = FxHashMap::default();
        for &(term, value) in &model.constants {
            let Operator::Apply(declaration) = term_operator(&input.context, term)? else {
                return Err("model constant is not a declared symbol".into());
            };
            constants.insert(name(declaration)?, value);
        }
        let mut functions = FxHashMap::default();
        for (index, function) in model.functions.iter().enumerate() {
            functions.insert(name(function.declaration)?, index);
        }
        let mut selectors = FxHashMap::default();
        for (index, selector) in model.selectors.iter().enumerate() {
            selectors.insert(name(selector.declaration)?, index);
        }
        let interned = model
            .nodes
            .iter()
            .enumerate()
            .map(|(id, node)| (node, id))
            .collect();
        Ok(Self {
            texts,
            model,
            constants,
            functions,
            selectors,
            interned,
        })
    }

    /// A value as the model writes it: Booleans and uninterpreted elements by themselves, and a
    /// tree the model holds as its node.
    fn normal(&self, value: Value) -> Value {
        match value {
            Value::Node(id) => match &self.model.nodes[id] {
                ValueNode::Bool(value) => Value::Bool(*value),
                ValueNode::Uninterp { sort, ordinal } => Value::Uninterp(*sort, *ordinal),
                ValueNode::Datatype { .. } => Value::Node(id),
            },
            Value::Tree {
                instance,
                constructor,
                fields,
            } => {
                let ids: Option<Vec<usize>> =
                    fields.iter().map(|field| self.node_id(field)).collect();
                let node = ids.and_then(|fields| {
                    self.interned
                        .get(&ValueNode::Datatype {
                            instance,
                            constructor,
                            fields,
                        })
                        .copied()
                });
                match node {
                    Some(id) => Value::Node(id),
                    None => Value::Tree {
                        instance,
                        constructor,
                        fields,
                    },
                }
            }
            other => other,
        }
    }

    /// The model node of a value, when the model holds it.
    fn node_id(&self, value: &Value) -> Option<usize> {
        let node = match value {
            Value::Node(id) => return Some(*id),
            Value::Bool(value) => ValueNode::Bool(*value),
            Value::Uninterp(sort, ordinal) => ValueNode::Uninterp {
                sort: *sort,
                ordinal: *ordinal,
            },
            Value::Tree { .. } => return None,
        };
        self.interned.get(&node).copied()
    }

    /// The constructor and fields of a datatype value.
    fn shape(&self, value: &Value) -> Option<(usize, usize, Vec<Value>)> {
        match value {
            Value::Node(id) => match &self.model.nodes[*id] {
                ValueNode::Datatype {
                    instance,
                    constructor,
                    fields,
                } => Some((
                    *instance,
                    *constructor,
                    fields
                        .iter()
                        .map(|&field| self.normal(Value::Node(field)))
                        .collect(),
                )),
                _ => None,
            },
            Value::Tree {
                instance,
                constructor,
                fields,
            } => Some((*instance, *constructor, fields.clone())),
            _ => None,
        }
    }

    fn equal(&self, left: &Value, right: &Value) -> bool {
        match (left, right) {
            (Value::Node(a), Value::Node(b)) => a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Uninterp(s, a), Value::Uninterp(t, b)) => s == t && a == b,
            _ => match (self.shape(left), self.shape(right)) {
                (Some((i, c, f)), Some((j, d, g))) => {
                    i == j && c == d && f.iter().zip(&g).all(|(a, b)| self.equal(a, b))
                }
                _ => false,
            },
        }
    }
}

/// The value of each of `terms`, built in `context` over `signature` from the same script as the
/// model's input, as `get-value` prints them.
pub(crate) fn values(
    input: &Input,
    names: &Names,
    model: &FlatModel,
    context: &Context,
    signature: &Signature,
    terms: &[Term],
    control: &CheckControl,
) -> Result<Vec<String>, String> {
    let reader = Reader::new(input, names, model, control)?;
    let mut symbols = FxHashMap::default();
    for (instance, sort) in signature.sorts.iter().enumerate() {
        for (constructor, metadata) in sort.constructors.iter().enumerate() {
            symbols.insert(
                metadata.declaration,
                Symbol::Constructor(instance, constructor),
            );
            symbols.insert(metadata.tester, Symbol::Tester(instance, constructor));
            for (field, &selector) in metadata.selectors.iter().enumerate() {
                symbols.insert(selector, Symbol::Selector(instance, constructor, field));
            }
        }
    }
    if signature.sorts.len() > input.signature.sorts.len()
        || signature
            .sorts
            .iter()
            .zip(input.signature.sorts.iter())
            .any(|(a, b)| a.constructors.len() != b.constructors.len())
    {
        return Err("get-value names a datatype the model does not cover".into());
    }
    let mut evaluator = Evaluator {
        reader: &reader,
        context,
        signature,
        symbols,
        values: FxHashMap::default(),
        work: 0,
        control,
    };
    terms
        .iter()
        .map(|&term| {
            let value = evaluator.evaluate(term)?;
            reader.texts.value(&value)
        })
        .collect()
}

struct Evaluator<'a> {
    reader: &'a Reader<'a>,
    context: &'a Context,
    signature: &'a Signature,
    symbols: FxHashMap<Declaration, Symbol>,
    values: FxHashMap<Term, Value>,
    work: usize,
    control: &'a CheckControl,
}

impl Evaluator<'_> {
    /// Evaluates `root` children first, without recursion.
    fn evaluate(&mut self, root: Term) -> Result<Value, String> {
        let mut pending = vec![(root, false)];
        while let Some((term, expanded)) = pending.pop() {
            if self.values.contains_key(&term) {
                continue;
            }
            self.work += 1;
            if self.work.is_multiple_of(POLL_INTERVAL) {
                self.control
                    .poll()
                    .map_err(|reason| format!("value evaluation stopped: {reason:?}"))?;
            }
            let view = self
                .context
                .term(term)
                .map_err(|error| format!("{error:?}"))?;
            let arguments: Vec<Term> = view.arguments().collect();
            if !expanded {
                pending.push((term, true));
                pending.extend(
                    arguments
                        .into_iter()
                        .rev()
                        .map(|argument| (argument, false)),
                );
                continue;
            }
            let values: Vec<Value> = arguments
                .iter()
                .map(|argument| self.values[argument].clone())
                .collect();
            let value = self.apply(view.operator, view.sort, &values)?;
            let value = self.reader.normal(value);
            self.values.insert(term, value);
        }
        Ok(self.values[&root].clone())
    }

    fn boolean(value: &Value) -> Result<bool, String> {
        match value {
            Value::Bool(value) => Ok(*value),
            _ => Err("value of a Boolean term is not Boolean".into()),
        }
    }

    fn apply(&self, operator: Operator, sort: Sort, arguments: &[Value]) -> Result<Value, String> {
        let booleans = || {
            arguments
                .iter()
                .map(Self::boolean)
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match operator {
            Operator::BoolConst(value) => Value::Bool(value),
            Operator::Not => {
                let values = booleans()?;
                let operand = values.first().ok_or("not without operand")?;
                Value::Bool(!operand)
            }
            Operator::And => Value::Bool(booleans()?.into_iter().all(|value| value)),
            Operator::Or => Value::Bool(booleans()?.into_iter().any(|value| value)),
            Operator::Xor => Value::Bool(booleans()?.into_iter().fold(false, |a, b| a ^ b)),
            Operator::Implies => {
                let values = booleans()?;
                let (&last, premises) = values.split_last().ok_or("implication without operand")?;
                Value::Bool(last || premises.iter().any(|&premise| !premise))
            }
            Operator::Equal => Value::Bool(
                arguments
                    .windows(2)
                    .all(|pair| self.reader.equal(&pair[0], &pair[1])),
            ),
            Operator::Distinct => Value::Bool(
                arguments
                    .iter()
                    .enumerate()
                    .all(|(i, a)| arguments[i + 1..].iter().all(|b| !self.reader.equal(a, b))),
            ),
            Operator::Ite => {
                let [condition, then, other] = arguments else {
                    return Err("ite without three operands".into());
                };
                if Self::boolean(condition)? {
                    then.clone()
                } else {
                    other.clone()
                }
            }
            Operator::Apply(declaration) => self.call(declaration, sort, arguments)?,
            Operator::BitVector(_) => return Err("bit-vector term in a datatype value".into()),
        })
    }

    fn call(
        &self,
        declaration: Declaration,
        sort: Sort,
        arguments: &[Value],
    ) -> Result<Value, String> {
        let reader = self.reader;
        match self.symbols.get(&declaration).unwrap_or(&Symbol::Other) {
            &Symbol::Constructor(instance, constructor) => Ok(Value::Tree {
                instance,
                constructor,
                fields: arguments.to_vec(),
            }),
            &Symbol::Tester(instance, constructor) => {
                let shape = reader.shape(arguments.first().ok_or("tester without operand")?);
                Ok(Value::Bool(shape.is_some_and(|(i, c, _)| {
                    i == instance && c == constructor
                })))
            }
            &Symbol::Selector(instance, constructor, field) => {
                let argument = arguments.first().ok_or("selector without operand")?;
                match reader.shape(argument) {
                    Some((i, c, fields)) if i == instance && c == constructor => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| "selector field out of range".into()),
                    _ => {
                        let name = self.name(declaration)?;
                        let table = reader
                            .selectors
                            .get(name)
                            .map(|&index| &reader.model.selectors[index])
                            .ok_or("selector without a model table")?;
                        let row = reader.node_id(argument).and_then(|id| {
                            table.rows.iter().find(|row| row.0 == id).map(|row| row.1)
                        });
                        Ok(Value::Node(row.unwrap_or(table.default)))
                    }
                }
            }
            Symbol::Other => {
                let name = self.name(declaration)?;
                if arguments.is_empty() {
                    return match reader.constants.get(name) {
                        Some(&value) => Ok(Value::Node(value)),
                        None => self.default(sort),
                    };
                }
                let Some(&index) = reader.functions.get(name) else {
                    return self.default(sort);
                };
                let function = &reader.model.functions[index];
                let ids: Option<Vec<usize>> = arguments
                    .iter()
                    .map(|argument| reader.node_id(argument))
                    .collect();
                let row = ids.and_then(|ids| {
                    function
                        .rows
                        .iter()
                        .find(|row| row.0 == ids)
                        .map(|row| row.1)
                });
                Ok(Value::Node(row.unwrap_or(function.default)))
            }
        }
    }

    fn name(&self, declaration: Declaration) -> Result<&str, String> {
        self.context
            .declaration_name(declaration)
            .map_err(|error| format!("{error:?}"))
    }

    /// The value a symbol the model does not fix takes at `sort`.
    fn default(&self, sort: Sort) -> Result<Value, String> {
        if sort == self.context.bool_sort() {
            return Ok(Value::Bool(false));
        }
        if let Some(instance) = self.signature.sort_index(sort) {
            return self
                .reader
                .model
                .defaults
                .get(instance)
                .map(|&id| Value::Node(id))
                .ok_or_else(|| "datatype instance without a default value".into());
        }
        let name = self
            .context
            .sort_name(sort)
            .map_err(|error| format!("{error:?}"))?
            .ok_or("unnamed sort")?;
        let model_sort = self
            .reader
            .texts
            .names
            .uninterpreted
            .keys()
            .find(|&&model_sort| {
                self.reader
                    .texts
                    .context
                    .sort_name(model_sort)
                    .ok()
                    .flatten()
                    == Some(name)
            })
            .ok_or("uninterpreted sort the model does not cover")?;
        Ok(Value::Uninterp(*model_sort, 0))
    }
}

#[cfg(test)]
mod tests;
