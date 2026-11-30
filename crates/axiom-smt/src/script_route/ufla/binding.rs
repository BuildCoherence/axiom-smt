pub(super) mod projection;

use std::collections::HashMap;

use rug::ops::Pow;
use rug::Rational;

use super::term::{self, Script, Sort};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};

type Id = usize;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Kind {
    Number(Rational),
    Boolean(bool),
    Constant(String),
    Parameter(usize),
    Application(String, Vec<Id>),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Term {
    kind: Kind,
    sort: Sort,
}

#[derive(Default)]
struct Store {
    terms: Vec<Term>,
    index: HashMap<Term, Id>,
    work: usize,
}

impl Store {
    fn lift(
        &mut self,
        head: String,
        arguments: Vec<Id>,
        sort: Sort,
        control: &CheckControl,
    ) -> Result<Id, String> {
        if head == "ite"
            || !arguments.iter().any(|&id| {
                self.terms[id].sort.is_array()
                    && matches!(&self.terms[id].kind, Kind::Application(name, _) if name == "ite")
            })
        {
            return Ok(self.intern(Kind::Application(head, arguments), sort));
        }
        let mut pending = vec![(arguments.clone(), false)];
        let mut results = HashMap::new();
        while let Some((args, ready)) = pending.pop() {
            self.poll(control)?;
            if results.contains_key(&args) {
                continue;
            }
            let branch = args.iter().enumerate().find_map(|(position, &id)| {
                if !self.terms[id].sort.is_array() {
                    return None;
                }
                match &self.terms[id].kind {
                    Kind::Application(name, children) if name == "ite" && children.len() == 3 => {
                        Some((position, children.clone()))
                    }
                    _ => None,
                }
            });
            let Some((position, children)) = branch else {
                let id = if head == "=" && args.windows(2).all(|pair| pair[0] == pair[1]) {
                    self.intern(Kind::Boolean(true), Sort::Bool)
                } else {
                    self.intern(Kind::Application(head.clone(), args.clone()), sort.clone())
                };
                results.insert(args, id);
                continue;
            };
            let mut yes = args.clone();
            yes[position] = children[1];
            let mut no = args.clone();
            no[position] = children[2];
            if ready {
                let id = self.intern(
                    Kind::Application("ite".into(), vec![children[0], results[&yes], results[&no]]),
                    sort.clone(),
                );
                results.insert(args, id);
            } else {
                pending.extend([(args, true), (no, false), (yes, false)]);
            }
        }
        Ok(results[&arguments])
    }

    fn poll(&mut self, control: &CheckControl) -> Result<(), String> {
        control
            .poll()
            .map_err(|stop| format!("stopped: {stop:?}"))?;
        self.work += 1;
        // The arithmetic binding uses the same bound on canonical work.
        if self.work > 1 << 26 {
            return Err("source binding work budget".into());
        }
        Ok(())
    }

    fn intern(&mut self, kind: Kind, sort: Sort) -> Id {
        let term = Term { kind, sort };
        if let Some(&id) = self.index.get(&term) {
            return id;
        }
        let id = self.terms.len();
        self.index.insert(term.clone(), id);
        self.terms.push(term);
        id
    }
}

#[derive(Clone)]
struct Definition {
    parameters: Vec<Sort>,
    body: Id,
}

#[derive(Default)]
struct Source {
    globals: HashMap<String, Id>,
    functions: HashMap<String, (Vec<Sort>, Sort)>,
    definitions: HashMap<String, Definition>,
    aliases: HashMap<String, (Vec<String>, SExpr)>,
    constants: Vec<(String, Sort)>,
    function_order: Vec<String>,
}

fn items(expression: &SExpr) -> Result<&[SExpr], String> {
    match &expression.kind {
        SExprKind::List(items) => Ok(items),
        _ => Err("source binding expected a list".into()),
    }
}

fn symbol(expression: &SExpr) -> Result<&str, String> {
    match &expression.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("source binding expected a symbol".into()),
    }
}

impl Source {
    fn sort(
        &self,
        expression: &SExpr,
        parameters: &HashMap<String, Sort>,
        store: &mut Store,
        control: &CheckControl,
    ) -> Result<Sort, String> {
        enum Task<'a> {
            Read(&'a SExpr, std::rc::Rc<HashMap<String, Sort>>),
            Array,
            Expand(&'a [String], &'a SExpr),
        }
        let mut pending = vec![Task::Read(expression, std::rc::Rc::new(parameters.clone()))];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            store.poll(control)?;
            match task {
                Task::Array => {
                    let element = values.pop().ok_or("source array element sort")?;
                    let index = values.pop().ok_or("source array index sort")?;
                    values.push(Sort::Array(Box::new(index), Box::new(element)));
                }
                Task::Expand(names, body) => {
                    let start = values
                        .len()
                        .checked_sub(names.len())
                        .ok_or("source alias arguments")?;
                    let bound = names.iter().cloned().zip(values.drain(start..)).collect();
                    pending.push(Task::Read(body, std::rc::Rc::new(bound)));
                }
                Task::Read(expression, parameters) => {
                    let (name, arguments) = match &expression.kind {
                        SExprKind::Atom(_) => (symbol(expression)?, &[][..]),
                        SExprKind::List(parts) => {
                            let (head, rest) = parts.split_first().ok_or("empty source sort")?;
                            (symbol(head)?, rest)
                        }
                    };
                    if arguments.is_empty() {
                        if let Some(sort) = parameters.get(name) {
                            values.push(sort.clone());
                            continue;
                        }
                        let builtin = match name {
                            "Bool" => Some(Sort::Bool),
                            "Int" => Some(Sort::Int),
                            "Real" => Some(Sort::Real),
                            _ => None,
                        };
                        if let Some(sort) = builtin {
                            values.push(sort);
                            continue;
                        }
                    }
                    if name == "Array" {
                        let [index, element] = arguments else {
                            return Err("source Array sort arity".into());
                        };
                        pending.push(Task::Array);
                        pending.push(Task::Read(element, parameters.clone()));
                        pending.push(Task::Read(index, parameters));
                    } else {
                        let (names, body) =
                            self.aliases.get(name).ok_or("unresolved source sort")?;
                        if names.len() != arguments.len() {
                            return Err("source sort alias arity".into());
                        }
                        pending.push(Task::Expand(names, body));
                        pending.extend(
                            arguments
                                .iter()
                                .rev()
                                .map(|argument| Task::Read(argument, parameters.clone())),
                        );
                    }
                }
            }
        }
        match values.as_slice() {
            [sort] => Ok(sort.clone()),
            _ => Err("source sort stack".into()),
        }
    }

    fn read(
        &mut self,
        commands: &[&SExpr],
        real: bool,
        store: &mut Store,
        control: &CheckControl,
    ) -> Result<Vec<Id>, String> {
        let mut roots = Vec::new();
        for command in commands {
            store.poll(control)?;
            let parts = items(command)?;
            let head = parts.first().ok_or("empty source command")?;
            match symbol(head)? {
                "define-sort" => {
                    let [_, name, parameters, body] = parts else {
                        return Err("source define-sort arity".into());
                    };
                    let parameters = items(parameters)?
                        .iter()
                        .map(|parameter| symbol(parameter).map(str::to_owned))
                        .collect::<Result<_, _>>()?;
                    self.aliases
                        .insert(symbol(name)?.into(), (parameters, body.clone()));
                }
                "declare-sort" => {}
                "declare-const" | "declare-fun" => {
                    let name = symbol(parts.get(1).ok_or("source declaration name")?)?;
                    let (arguments, result) = match parts {
                        [_, _, result] => (Vec::new(), result),
                        [_, _, arguments, result] => {
                            let arguments = items(arguments)?
                                .iter()
                                .map(|argument| {
                                    self.sort(argument, &HashMap::new(), store, control)
                                })
                                .collect::<Result<Vec<_>, _>>()?;
                            (arguments, result)
                        }
                        _ => return Err("source declaration arity".into()),
                    };
                    let result = self.sort(result, &HashMap::new(), store, control)?;
                    if arguments.is_empty() {
                        let id = store.intern(Kind::Constant(name.into()), result.clone());
                        self.globals.insert(name.into(), id);
                        self.constants.push((name.into(), result));
                    } else {
                        self.functions.insert(name.into(), (arguments, result));
                        self.function_order.push(name.into());
                    }
                }
                "define-fun" => {
                    let [_, name, parameters, result, body] = parts else {
                        return Err("source define-fun arity".into());
                    };
                    let mut sorts = Vec::new();
                    let mut frame = HashMap::new();
                    for (position, parameter) in items(parameters)?.iter().enumerate() {
                        let [name, sort] = items(parameter)? else {
                            return Err("source parameter arity".into());
                        };
                        let sort = self.sort(sort, &HashMap::new(), store, control)?;
                        let id = store.intern(Kind::Parameter(position), sort.clone());
                        frame.insert(symbol(name)?.to_owned(), id);
                        sorts.push(sort);
                    }
                    let expected = self.sort(result, &HashMap::new(), store, control)?;
                    let body = self.expression(body, real, frame, store, control)?;
                    if store.terms[body].sort != expected {
                        return Err("source definition result sort".into());
                    }
                    if sorts.is_empty() {
                        self.globals.insert(symbol(name)?.into(), body);
                    } else {
                        self.definitions.insert(
                            symbol(name)?.into(),
                            Definition {
                                parameters: sorts,
                                body,
                            },
                        );
                    }
                }
                "assert" => {
                    let [_, body] = parts else {
                        return Err("source assert arity".into());
                    };
                    let root = self.expression(body, real, HashMap::new(), store, control)?;
                    if store.terms[root].sort != Sort::Bool {
                        return Err("source assertion sort".into());
                    }
                    roots.push(root);
                }
                _ => return Err("unsupported source command in binding".into()),
            }
        }
        Ok(roots)
    }

    fn expression(
        &mut self,
        expression: &SExpr,
        real: bool,
        initial: HashMap<String, Id>,
        store: &mut Store,
        control: &CheckControl,
    ) -> Result<Id, String> {
        enum Task<'a> {
            Read(&'a SExpr),
            StoreExists(&'a SExpr),
            Apply(&'a SExpr, usize),
            Bind(&'a [SExpr], &'a SExpr),
            Leave,
            Label(&'a [SExpr]),
        }
        let mut frames = vec![initial];
        let mut pending = vec![Task::Read(expression)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            store.poll(control)?;
            match task {
                Task::Read(expression) => match &expression.kind {
                    SExprKind::Atom(token) => {
                        let sort = if real { Sort::Real } else { Sort::Int };
                        let value = match token.kind {
                            TokenKind::Numeral => {
                                let value = token
                                    .text
                                    .parse::<rug::Integer>()
                                    .map_err(|_| "source numeral")?;
                                store.intern(Kind::Number(value.into()), sort)
                            }
                            TokenKind::Decimal if real => {
                                let (whole, fraction) =
                                    token.text.split_once('.').ok_or("source decimal")?;
                                let numerator = format!("{whole}{fraction}")
                                    .parse::<rug::Integer>()
                                    .map_err(|_| "source decimal digits")?;
                                let denominator = rug::Integer::from(10).pow(
                                    u32::try_from(fraction.len())
                                        .map_err(|_| "source decimal size")?,
                                );
                                store.intern(
                                    Kind::Number(Rational::from((numerator, denominator))),
                                    Sort::Real,
                                )
                            }
                            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                                let name = token.text.as_str();
                                if let Some(id) = frames
                                    .iter()
                                    .rev()
                                    .find_map(|frame| frame.get(name))
                                    .or_else(|| self.globals.get(name))
                                {
                                    *id
                                } else {
                                    match name {
                                        "true" => store.intern(Kind::Boolean(true), Sort::Bool),
                                        "false" => store.intern(Kind::Boolean(false), Sort::Bool),
                                        _ => {
                                            return Err(format!("unresolved source symbol {name}"))
                                        }
                                    }
                                }
                            }
                            _ => return Err("unsupported source literal".into()),
                        };
                        values.push(value);
                    }
                    SExprKind::List(parts) => {
                        let (head, arguments) = parts.split_first().ok_or("empty source term")?;
                        let syntax = match &head.kind {
                            SExprKind::Atom(token) if token.kind == TokenKind::Reserved => {
                                Some(token.text.as_str())
                            }
                            _ => None,
                        };
                        match syntax {
                            Some("exists") => {
                                let witness = super::ground::store_exists(expression)
                                    .ok_or("unsupported source existential")?;
                                pending.push(Task::StoreExists(witness.sort));
                                pending.extend(
                                    [witness.index, witness.base, witness.array].map(Task::Read),
                                );
                            }
                            Some("let") => {
                                let [bindings, body] = arguments else {
                                    return Err("source let arity".into());
                                };
                                let bindings = items(bindings)?;
                                pending.push(Task::Bind(bindings, body));
                                for binding in bindings.iter().rev() {
                                    let [_, value] = items(binding)? else {
                                        return Err("source binding arity".into());
                                    };
                                    pending.push(Task::Read(value));
                                }
                            }
                            Some("!") => {
                                let (body, attributes) =
                                    arguments.split_first().ok_or("source annotation body")?;
                                pending.push(Task::Label(attributes));
                                pending.push(Task::Read(body));
                            }
                            _ => {
                                pending.push(Task::Apply(head, arguments.len()));
                                pending.extend(arguments.iter().rev().map(Task::Read));
                            }
                        }
                    }
                },
                Task::Bind(bindings, body) => {
                    let start = values
                        .len()
                        .checked_sub(bindings.len())
                        .ok_or("source let values")?;
                    let mut frame = HashMap::new();
                    for (binding, value) in bindings.iter().zip(values.drain(start..)) {
                        frame.insert(symbol(&items(binding)?[0])?.to_owned(), value);
                    }
                    frames.push(frame);
                    pending.push(Task::Leave);
                    pending.push(Task::Read(body));
                }
                Task::StoreExists(sort) => {
                    let at = values.pop().ok_or("source existential index")?;
                    let base = values.pop().ok_or("source existential base")?;
                    let array = values.pop().ok_or("source existential array")?;
                    let declared = self.sort(sort, &HashMap::new(), store, control)?;
                    let read = self.application("select", vec![array, at], real, store, control)?;
                    if store.terms[read].sort != declared {
                        return Err("source existential element sort".into());
                    }
                    let update =
                        self.application("store", vec![base, at, read], real, store, control)?;
                    values.push(self.application(
                        "=",
                        vec![array, update],
                        real,
                        store,
                        control,
                    )?);
                }
                Task::Leave => {
                    frames.pop();
                }
                Task::Label(attributes) => {
                    for pair in attributes.chunks_exact(2) {
                        if matches!(&pair[0].kind, SExprKind::Atom(token)
                            if token.kind == TokenKind::Keyword && token.text == ":named")
                        {
                            self.globals.insert(
                                symbol(&pair[1])?.into(),
                                *values.last().ok_or("source label value")?,
                            );
                        }
                    }
                }
                Task::Apply(head, count) => {
                    let start = values
                        .len()
                        .checked_sub(count)
                        .ok_or("source application values")?;
                    let arguments = values.split_off(start);
                    values.push(self.application(
                        symbol(head)?,
                        arguments,
                        real,
                        store,
                        control,
                    )?);
                }
            }
        }
        match values.as_slice() {
            [root] => Ok(*root),
            _ => Err("source expression stack".into()),
        }
    }

    fn application(
        &self,
        head: &str,
        arguments: Vec<Id>,
        real: bool,
        store: &mut Store,
        control: &CheckControl,
    ) -> Result<Id, String> {
        let sorts: Vec<_> = arguments
            .iter()
            .map(|&id| store.terms[id].sort.clone())
            .collect();
        let number = if real { Sort::Real } else { Sort::Int };
        let all = |sort: &Sort| sorts.iter().all(|argument| argument == sort);
        let sort = match (head, sorts.as_slice()) {
            ("not", [Sort::Bool]) => Sort::Bool,
            ("and" | "or" | "xor" | "=>", _) if !sorts.is_empty() && all(&Sort::Bool) => Sort::Bool,
            ("=" | "distinct", [first, _, ..]) if all(first) => Sort::Bool,
            ("<" | "<=" | ">" | ">=", [_, _, ..]) if all(&number) => Sort::Bool,
            ("+" | "*", [_, _, ..]) if all(&number) => number,
            ("-", [_, ..]) if all(&number) => number,
            ("/", [_, _, ..]) if real && all(&number) => number,
            ("div" | "mod", [Sort::Int, Sort::Int]) => Sort::Int,
            ("abs", [Sort::Int]) => Sort::Int,
            ("ite", [Sort::Bool, then, otherwise]) if then == otherwise => then.clone(),
            ("select", [Sort::Array(index, element), at]) if **index == *at => (**element).clone(),
            ("store", [array @ Sort::Array(index, element), at, value])
                if **index == *at && **element == *value =>
            {
                array.clone()
            }
            _ => {
                if let Some((parameters, result)) = self.functions.get(head) {
                    if *parameters != sorts {
                        return Err("source function argument sorts".into());
                    }
                    result.clone()
                } else if let Some(definition) = self.definitions.get(head) {
                    if definition.parameters != sorts {
                        return Err("source macro argument sorts".into());
                    }
                    return substitute(definition.body, &arguments, store, control);
                } else {
                    return Err(format!("unsupported source application {head}"));
                }
            }
        };
        store.lift(head.into(), arguments, sort, control)
    }
}

fn substitute(
    body: Id,
    arguments: &[Id],
    store: &mut Store,
    control: &CheckControl,
) -> Result<Id, String> {
    let mut mapped = HashMap::new();
    let mut pending = vec![(body, false)];
    while let Some((id, ready)) = pending.pop() {
        store.poll(control)?;
        if mapped.contains_key(&id) {
            continue;
        }
        let term = store.terms[id].clone();
        let replacement = match term.kind {
            Kind::Parameter(position) => {
                *arguments.get(position).ok_or("source macro parameter")?
            }
            Kind::Application(head, children) => {
                if !ready {
                    pending.push((id, true));
                    pending.extend(children.iter().map(|&child| (child, false)));
                    continue;
                }
                let children = children.iter().map(|child| mapped[child]).collect();
                store.lift(head, children, term.sort, control)?
            }
            _ => id,
        };
        mapped.insert(id, replacement);
    }
    Ok(mapped[&body])
}

pub(super) fn bind(
    commands: &[&SExpr],
    script: &Script,
    real: bool,
    control: &CheckControl,
) -> Result<(), String> {
    let mut store = Store::default();
    let mut source = Source::default();
    let expected = source.read(commands, real, &mut store, control)?;
    if expected.len() != script.roots.len() {
        return Err("source assertion occurrence count".into());
    }
    if source.constants != script.constants
        || source.function_order != script.function_order
        || source.functions.len() != script.functions.len()
        || source.functions.iter().any(|(name, (arguments, result))| {
            !script.functions.get(name).is_some_and(|signature| {
                signature.arguments == *arguments && signature.result == *result
            })
        })
    {
        return Err("source declaration identities".into());
    }
    let mut mapped = HashMap::new();
    for (position, (&root, expected)) in script.roots.iter().zip(expected).enumerate() {
        let mut pending = vec![(root, false)];
        while let Some((id, ready)) = pending.pop() {
            store.poll(control)?;
            if mapped.contains_key(&id) {
                continue;
            }
            let (node, sort) = script.arena.get(id).ok_or("missing source-bound node")?;
            let kind = match node {
                term::Node::Number(number) => Kind::Number(number.clone()),
                term::Node::Bool(value) => Kind::Boolean(*value),
                term::Node::Var(name) => Kind::Constant(name.clone()),
                term::Node::App(head, children) => {
                    if children.iter().any(|&child| child >= id) {
                        return Err("source-bound graph is not topological".into());
                    }
                    if !ready {
                        pending.push((id, true));
                        pending.extend(children.iter().map(|&child| (child, false)));
                        continue;
                    }
                    // The source reader above reads only symbol heads, so an indexed head can never match a source
                    // application; refusing it keeps a quoted |(_ ...)| name distinct from the operator (TOKEN-KIND-2).
                    let term::Head::Symbol(name) = head else {
                        return Err("indexed operator in a source-bound assertion".into());
                    };
                    Kind::Application(
                        name.clone(),
                        children.iter().map(|child| mapped[child]).collect(),
                    )
                }
                term::Node::Fresh(_) | term::Node::Param(..) => {
                    return Err("non-source node in assertion".into())
                }
            };
            mapped.insert(id, store.intern(kind, sort.clone()));
        }
        if mapped[&root] != expected {
            return Err(format!(
                "source assertion {position} differs from the refuted root"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "binding_tests.rs"]
mod tests;

#[cfg(test)]
pub(super) mod tamper {
    use std::cell::Cell;

    use super::Script;

    type Alteration = fn(&mut Script);

    thread_local! {
        static ALTERATION: Cell<Option<Alteration>> = const { Cell::new(None) };
    }

    pub(in super::super) fn set(alteration: Option<Alteration>) {
        ALTERATION.with(|slot| slot.set(alteration));
    }

    pub(in super::super) fn apply(script: &mut Script) {
        if let Some(alteration) = ALTERATION.with(Cell::get) {
            alteration(script);
        }
    }
}
