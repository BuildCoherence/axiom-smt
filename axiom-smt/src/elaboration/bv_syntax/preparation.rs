use std::collections::{HashMap, HashSet};

use crate::check_control::CheckControl;
use crate::reader::{Node, NodeKind, TokenKind};
use num_bigint::BigUint;

use super::{
    arity, binder, count, error, identifier, indexed, numeral, operator, outside, reserved,
    spelling, Environment, Error, ErrorKind, Failure, Id, Kind, Operator, Prepared, PreparedNode,
    Sort, Symbol,
};

pub(super) const POLL_INTERVAL: usize = 256;

struct Builder<'e> {
    environment: &'e Environment,
    nodes: Vec<PreparedNode>,
    locals: HashMap<String, Id>,
    constants: HashMap<String, Id>,
    calls: HashMap<(usize, Vec<Id>), Id>,
    functions: HashMap<(usize, Vec<Id>), Id>,
    control: &'e CheckControl,
    node_budget: usize,
    work: usize,
    binding_forms: usize,
}

impl Builder<'_> {
    fn tick(&mut self) -> Result<(), Failure> {
        if self.work.is_multiple_of(POLL_INTERVAL) {
            self.control.poll().map_err(Failure::Stopped)?;
        }
        self.work = self.work.wrapping_add(1);
        Ok(())
    }

    fn push(&mut self, form: Node<'_>, kind: Kind, sort: Sort) -> Result<Id, Failure> {
        self.tick()?;
        if self.nodes.len() >= self.node_budget {
            return Err(Failure::Incomplete {
                bound: self.node_budget,
            });
        }
        let id = self.nodes.len();
        self.nodes.push(PreparedNode {
            kind,
            sort,
            span: form.span(),
        });
        Ok(id)
    }

    fn symbol(&mut self, form: Node<'_>, name: &str) -> Result<Id, Failure> {
        if let Some(id) = self.locals.get(name).or_else(|| self.constants.get(name)) {
            return Ok(*id);
        }
        match self.environment.symbols.get(name) {
            Some(Symbol::Constant(sort)) => {
                let id = self.push(form, Kind::Symbol(name.into()), *sort)?;
                self.constants.insert(name.into(), id);
                Ok(id)
            }
            Some(Symbol::Function(id)) => self.function(form, *id, Vec::new()),
            Some(Symbol::Definition(id)) => {
                let id = self.call(form, *id, Vec::new())?;
                self.constants.insert(name.into(), id);
                Ok(id)
            }
            None => Err(error(form, ErrorKind::UnknownSymbol(name.into())).into()),
        }
    }

    fn call(
        &mut self,
        form: Node<'_>,
        definition: usize,
        arguments: Vec<Id>,
    ) -> Result<Id, Failure> {
        let function = &self.environment.definitions[definition];
        arity(
            form,
            spelling(form),
            function.parameters.len(),
            Some(function.parameters.len()),
            arguments.len(),
        )?;
        for ((_, expected), &id) in function.parameters.iter().zip(&arguments) {
            operator::same_sort(*expected, self.nodes[id].sort).map_err(|kind| Error {
                span: self.nodes[id].span.clone(),
                kind,
            })?;
        }
        let sort = function.body.nodes[function.body.root].sort;
        let key = (definition, arguments);
        if let Some(id) = self.calls.get(&key) {
            return Ok(*id);
        }
        let id = self.push(
            form,
            Kind::Call {
                definition,
                arguments: key.1.clone().into_boxed_slice(),
            },
            sort,
        )?;
        self.calls.insert(key, id);
        Ok(id)
    }

    fn function(
        &mut self,
        form: Node<'_>,
        function: usize,
        arguments: Vec<Id>,
    ) -> Result<Id, Failure> {
        let signature = &self.environment.functions[function];
        arity(
            form,
            &signature.name,
            signature.argument_sorts.len(),
            Some(signature.argument_sorts.len()),
            arguments.len(),
        )?;
        for (&expected, &id) in signature.argument_sorts.iter().zip(&arguments) {
            self.tick()?;
            operator::same_sort(expected, self.nodes[id].sort).map_err(|kind| Error {
                span: self.nodes[id].span.clone(),
                kind,
            })?;
        }
        let sort = signature.result;
        let key = (function, arguments);
        if let Some(&id) = self.functions.get(&key) {
            return Ok(id);
        }
        let id = self.push(
            form,
            Kind::Function {
                function,
                arguments: key.1.clone().into_boxed_slice(),
            },
            sort,
        )?;
        self.functions.insert(key, id);
        Ok(id)
    }

    fn array(&mut self, form: Node<'_>, store: bool, arguments: Vec<Id>) -> Result<Id, Failure> {
        let name = if store { "store" } else { "select" };
        let count = if store { 3 } else { 2 };
        arity(form, name, count, Some(count), arguments.len())?;
        let array = self.nodes[arguments[0]].sort;
        let Sort::Array(sort) = array else {
            return Err(outside(form, name).into());
        };
        let &(index, element) = self
            .environment
            .arrays
            .get(&sort)
            .ok_or_else(|| outside(form, name))?;
        for (&expected, &id) in [index, element].iter().zip(&arguments[1..]) {
            operator::same_sort(expected, self.nodes[id].sort).map_err(|kind| Error {
                span: self.nodes[id].span.clone(),
                kind,
            })?;
        }
        self.push(
            form,
            Kind::Array {
                store,
                arguments: arguments.into_boxed_slice(),
            },
            if store { array } else { element },
        )
    }

    fn apply(&mut self, form: Node<'_>, op: Operator, arguments: Vec<Id>) -> Result<Id, Failure> {
        let (minimum, maximum) = op.arity();
        arity(form, op.name(), minimum, maximum, arguments.len())?;
        if op.left_associative() {
            let mut left = arguments[0];
            for &right in &arguments[1..] {
                self.tick()?;
                left = self.binary(form, op, vec![left, right])?;
            }
            Ok(left)
        } else {
            self.binary(form, op, arguments)
        }
    }

    fn binary(&mut self, form: Node<'_>, op: Operator, arguments: Vec<Id>) -> Result<Id, Failure> {
        let sorts: Vec<_> = arguments.iter().map(|&id| self.nodes[id].sort).collect();
        let sort = op.result(&sorts).map_err(|kind| error(form, kind))?;
        self.push(
            form,
            Kind::Apply {
                operator: op,
                arguments: arguments.into_boxed_slice(),
            },
            sort,
        )
    }
}

enum Step<'a> {
    Visit(Node<'a>),
    Apply(Node<'a>, Operator, usize),
    Call(Node<'a>, usize, usize),
    Function(Node<'a>, usize, usize),
    Array(Node<'a>, bool, usize),
    Bind {
        names: Vec<String>,
        count: usize,
        body: Node<'a>,
    },
    Restore(Vec<(String, Option<Id>)>),
}

pub(super) fn prepare_parameters(
    root: Node<'_>,
    environment: &Environment,
    parameters: &[(String, Sort)],
    control: &CheckControl,
    node_budget: usize,
) -> Result<Prepared, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    let mut builder = Builder {
        environment,
        nodes: Vec::new(),
        locals: HashMap::new(),
        constants: HashMap::new(),
        calls: HashMap::new(),
        functions: HashMap::new(),
        control,
        node_budget,
        work: 0,
        binding_forms: 0,
    };
    for (index, (name, sort)) in parameters.iter().enumerate() {
        if builder.locals.contains_key(name) {
            return Err(error(root, ErrorKind::DuplicateBinding(name.clone())).into());
        }
        let id = builder.push(root, Kind::Parameter(index), *sort)?;
        builder.locals.insert(name.clone(), id);
    }
    let mut pending = vec![Step::Visit(root)];
    let mut results = Vec::new();
    while let Some(step) = pending.pop() {
        builder.tick()?;
        match step {
            Step::Visit(form) => match form.kind() {
                NodeKind::Atom(token) => {
                    let id = match token.kind() {
                        TokenKind::Binary | TokenKind::Hexadecimal => {
                            let radix = if token.kind() == TokenKind::Binary {
                                2
                            } else {
                                16
                            };
                            let digits = &token.text()[2..];
                            let width = u32::try_from(digits.len())
                                .ok()
                                .and_then(|n| n.checked_mul(if radix == 2 { 1 } else { 4 }))
                                .ok_or_else(|| {
                                    error(
                                        form,
                                        ErrorKind::WidthOrCountDoesNotFit {
                                            form: "literal width".into(),
                                            value: digits.len().to_string(),
                                        },
                                    )
                                })?;
                            let value = BigUint::parse_bytes(digits.as_bytes(), radix)
                                .ok_or_else(|| outside(form, token.text()))?;
                            builder.push(
                                form,
                                Kind::Literal(value),
                                Sort::bits(width).ok_or_else(|| outside(form, token.text()))?,
                            )?
                        }
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                            if matches!(token.text(), "true" | "false")
                                && !builder.locals.contains_key(token.text())
                                && !environment.symbols.contains_key(token.text()) =>
                        {
                            builder.push(form, Kind::Boolean(token.text() == "true"), Sort::Bool)?
                        }
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                            builder.symbol(form, token.text())?
                        }
                        _ => return Err(outside(form, token.text()).into()),
                    };
                    results.push(id);
                }
                NodeKind::List(items) => {
                    let Some(head) = items.first() else {
                        return Err(outside(form, "()").into());
                    };
                    if reserved(head, "_") {
                        arity(form, "bv literal", 3, Some(3), items.len())?;
                        let value_form = items.get(1);
                        let Some(value) = identifier(value_form).and_then(|s| s.strip_prefix("bv"))
                        else {
                            return Err(outside(value_form, spelling(value_form)).into());
                        };
                        if !numeral(value) {
                            return Err(outside(value_form, spelling(value_form)).into());
                        }
                        let width = count(items.get(2), "BitVec")?;
                        let sort = Sort::bits(width).ok_or_else(|| {
                            error(
                                items.get(2),
                                ErrorKind::InvalidCount {
                                    form: "BitVec".into(),
                                    value: "0".into(),
                                },
                            )
                        })?;
                        let value = BigUint::parse_bytes(value.as_bytes(), 10)
                            .ok_or_else(|| outside(value_form, spelling(value_form)))?;
                        let bits = value.bits();
                        if bits > u64::from(width) {
                            return Err(
                                error(form, ErrorKind::LiteralDoesNotFit { width, bits }).into()
                            );
                        }
                        results.push(builder.push(form, Kind::Literal(value), sort)?);
                    } else if reserved(head, "let") {
                        builder.binding_forms += 1;
                        arity(form, "let", 3, Some(3), items.len())?;
                        let bindings_form = items.get(1);
                        let NodeKind::List(bindings) = bindings_form.kind() else {
                            return Err(outside(bindings_form, "let bindings").into());
                        };
                        if bindings.is_empty() {
                            return Err(outside(bindings_form, "empty let bindings").into());
                        }
                        let mut names = Vec::new();
                        let mut values = Vec::new();
                        let mut seen = HashSet::new();
                        for binding in bindings.iter() {
                            builder.tick()?;
                            let NodeKind::List(pair) = binding.kind() else {
                                return Err(outside(binding, "let binding").into());
                            };
                            arity(binding, "let binding", 2, Some(2), pair.len())?;
                            let name = binder(pair.get(0))?;
                            if !seen.insert(name) {
                                return Err(error(
                                    pair.get(0),
                                    ErrorKind::DuplicateBinding(name.into()),
                                )
                                .into());
                            }
                            names.push(name.into());
                            values.push(pair.get(1));
                        }
                        pending.push(Step::Bind {
                            count: names.len(),
                            names,
                            body: items.get(2),
                        });
                        pending.extend(values.into_iter().rev().map(Step::Visit));
                    } else {
                        let args: Vec<_> = items.iter().skip(1).collect();
                        if let NodeKind::List(_) = head.kind() {
                            let op = indexed(head)?;
                            let (minimum, maximum) = op.arity();
                            arity(form, op.name(), minimum, maximum, args.len())?;
                            pending.push(Step::Apply(form, op, args.len()));
                        } else {
                            let name =
                                identifier(head).ok_or_else(|| outside(head, spelling(head)))?;
                            if let Some(op) = Operator::parse(name) {
                                let (minimum, maximum) = op.arity();
                                arity(form, name, minimum, maximum, args.len())?;
                                pending.push(Step::Apply(form, op, args.len()));
                            } else if builder.locals.contains_key(name) {
                                return Err(outside(
                                    head,
                                    format!("application of bound variable {name}"),
                                )
                                .into());
                            } else if let Some(Symbol::Function(id)) = environment.symbols.get(name)
                            {
                                pending.push(Step::Function(form, *id, args.len()));
                            } else if let Some(Symbol::Definition(id)) =
                                environment.symbols.get(name)
                            {
                                arity(form, name, 1, None, args.len())?;
                                pending.push(Step::Call(form, *id, args.len()));
                            } else if matches!(name, "select" | "store")
                                && !environment.arrays.is_empty()
                            {
                                pending.push(Step::Array(form, name == "store", args.len()));
                            } else if matches!(name, "select" | "store") {
                                return Err(outside(head, "Array").into());
                            } else {
                                return Err(outside(head, name).into());
                            }
                        }
                        pending.extend(args.into_iter().rev().map(Step::Visit));
                    }
                }
            },
            Step::Apply(form, operator, count) => {
                let args = results.split_off(results.len() - count);
                results.push(builder.apply(form, operator, args)?);
            }
            Step::Function(form, function, count) => {
                let args = results.split_off(results.len() - count);
                results.push(builder.function(form, function, args)?);
            }
            Step::Array(form, store, count) => {
                let args = results.split_off(results.len() - count);
                results.push(builder.array(form, store, args)?);
            }
            Step::Call(form, definition, count) => {
                let args = results.split_off(results.len() - count);
                results.push(builder.call(form, definition, args)?);
            }
            Step::Bind { names, count, body } => {
                let values = results.split_off(results.len() - count);
                let mut restore = Vec::with_capacity(count);
                for (name, value) in names.into_iter().zip(values) {
                    builder.tick()?;
                    let previous = builder.locals.insert(name.clone(), value);
                    restore.push((name, previous));
                }
                pending.push(Step::Restore(restore));
                pending.push(Step::Visit(body));
            }
            Step::Restore(previous) => {
                for (name, value) in previous {
                    builder.tick()?;
                    if let Some(value) = value {
                        builder.locals.insert(name, value);
                    } else {
                        builder.locals.remove(&name);
                    }
                }
            }
        }
    }
    control.poll().map_err(Failure::Stopped)?;
    let root = results.pop().expect("one root result");
    assert!(results.is_empty());
    Ok(Prepared {
        nodes: builder.nodes,
        root,
        binding_forms: builder.binding_forms,
    })
}
