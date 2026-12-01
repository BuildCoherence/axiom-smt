use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::super::arithmetic::{
    ProjectedRefutation as Accepted, ProjectionEnvironment as Environment,
    ProjectionGraph as Graph, ProjectionNode as Node, ProjectionOperator as Op,
    ProjectionSort as Ty,
};
use crate::check_control::CheckControl;

use super::super::erase::Key;
use super::super::source::{signature, Operator, Signature, Snapshot, Sort};
use super::super::{poll, Result};
use super::Arithmetic;

pub(crate) struct BridgedUnsat {
    source: Rc<Snapshot>,
    text: String,
    accepted: Accepted,
}

impl BridgedUnsat {
    pub(in super::super) fn current(
        &self,
        source: &Rc<Snapshot>,
        owner: &Rc<()>,
        revision: u64,
        control: &CheckControl,
    ) -> bool {
        poll(control).is_ok()
            && Rc::ptr_eq(&self.source, source)
            && Rc::ptr_eq(&source.owner, owner)
            && source.revision == revision
            && self.accepted.matches(&self.text)
    }
}

#[derive(Clone)]
enum Expected {
    Unused,
    Boolean(bool),
    Number(rug::Integer),
    RealNumber(String),
    Core(Op),
    Function(usize),
    Bound(usize),
    Quantifier(bool, Vec<(usize, Sort)>),
}

struct Image<'a> {
    source: &'a Snapshot,
    arithmetic: Arithmetic,
    nodes: Vec<Expected>,
    sorts: Vec<Sort>,
    functions: Vec<Key>,
}

impl Image<'_> {
    fn native(&self, sort: &Sort) -> bool {
        matches!(
            (self.arithmetic, sort),
            (Arithmetic::Integer, Sort::Int) | (Arithmetic::Real, Sort::Real)
        )
    }

    fn number_type(&self) -> Ty {
        match self.arithmetic {
            Arithmetic::Integer => Ty::Integer,
            Arithmetic::Real => Ty::Real,
        }
    }

    fn sort(&self, sort: &Sort) -> Result<Ty> {
        match sort {
            Sort::Bool => Ok(Ty::Boolean),
            Sort::Int if self.arithmetic == Arithmetic::Integer => Ok(Ty::Integer),
            Sort::Real if self.arithmetic == Arithmetic::Real => Ok(Ty::Real),
            _ => self
                .sorts
                .iter()
                .position(|original| original == sort)
                .map(Ty::Uninterpreted)
                .ok_or_else(|| "unmapped original sort".into()),
        }
    }

    fn declarations(&self, env: &Environment, control: &CheckControl) -> Result<()> {
        if !env.definitions.is_empty()
            || env.sorts.len() != self.sorts.len()
            || env.symbols.len() != self.functions.len()
        {
            return Err("changed bridge environment".into());
        }
        for (id, name) in env.sorts.iter().enumerate() {
            poll(control)?;
            if name.as_ref() != format!("u{id}") {
                return Err("changed bridge sort map".into());
            }
        }
        for (id, (key, symbol)) in self.functions.iter().zip(&env.symbols).enumerate() {
            poll(control)?;
            let arguments = key
                .signature
                .arguments
                .iter()
                .map(|sort| {
                    if *sort == Sort::Bool {
                        Ok(self.number_type())
                    } else {
                        self.sort(sort)
                    }
                })
                .collect::<Result<Vec<_>>>()?;
            if symbol.name.as_ref() != format!("f{id}")
                || symbol.arg_sorts != arguments
                || symbol.result_sort != self.sort(&key.signature.result)?
            {
                return Err("changed bridge head map".into());
            }
        }
        Ok(())
    }

    fn compare(&self, graphs: &[Graph], control: &CheckControl) -> Result<()> {
        if graphs.len() != self.source.assertions.len() {
            return Err("changed bridge assertion roster".into());
        }
        for (assertion, graph) in self.source.assertions.iter().zip(graphs) {
            if !graph.definitions.is_empty() {
                return Err("bridge definitions are not emitted".into());
            }
            let mut seen = HashSet::new();
            let mut pending = vec![(assertion.root, graph.root, Vec::new())];
            while let Some((original_id, private_id, scope)) = pending.pop() {
                poll(control)?;
                if !seen.insert((original_id, private_id, scope.clone())) {
                    continue;
                }
                let original = self.source.terms.get(original_id).ok_or("original edge")?;
                let private = graph.nodes.get(private_id).ok_or("private edge")?;
                if private.sort() != self.sort(&original.sort)? {
                    return Err("changed bridge node sort".into());
                }
                let mut child_scope = scope.clone();
                let children = match (&self.nodes[original_id], private) {
                    (
                        Expected::Boolean(value),
                        Node::Application {
                            operator, children, ..
                        },
                    ) if *operator == if *value { Op::True } else { Op::False }
                        && children.is_empty() =>
                    {
                        children.clone()
                    }
                    (Expected::Number(value), Node::IntegerLiteral { value: parsed, .. })
                        if *value == parsed.to_rug() =>
                    {
                        Vec::new()
                    }
                    (Expected::RealNumber(expected), Node::Literal { spelling, .. })
                        if expected == spelling.as_ref() =>
                    {
                        Vec::new()
                    }
                    (
                        Expected::Core(expected),
                        Node::Application {
                            operator, children, ..
                        },
                    ) if operator == expected => children.clone(),
                    (
                        Expected::Function(expected),
                        Node::Application {
                            operator: Op::Symbol(actual),
                            children,
                            ..
                        },
                    ) if expected == actual => {
                        if children.len() != original.arguments.len() {
                            return Err("changed bridge function arity".into());
                        }
                        let mut decoded = Vec::new();
                        for (&old, &new) in original.arguments.iter().zip(children) {
                            poll(control)?;
                            if self.source.terms[old].sort == Sort::Bool {
                                let Some(Node::Application {
                                    operator: Op::Ite,
                                    children: code,
                                    sort,
                                    ..
                                }) = graph.nodes.get(new)
                                else {
                                    return Err("missing Boolean bridge code".into());
                                };
                                if *sort != self.number_type()
                                    || code.len() != 3
                                    || !number(graph, code[1], 1, self.number_type())
                                    || !number(graph, code[2], 0, self.number_type())
                                {
                                    return Err("changed Boolean bridge code".into());
                                }
                                decoded.push(code[0]);
                            } else {
                                decoded.push(new);
                            }
                        }
                        decoded
                    }
                    (Expected::Bound(id), Node::Bound { index, .. })
                        if scope.iter().rev().position(|bound| bound == id) == Some(*index) =>
                    {
                        Vec::new()
                    }
                    (
                        Expected::Quantifier(universal, binders),
                        Node::Quantifier {
                            universal: parsed,
                            binders: actual,
                            children,
                        },
                    ) if universal == parsed && binders.len() == actual.len() => {
                        for ((id, ty), (_, parsed_ty)) in binders.iter().zip(actual) {
                            poll(control)?;
                            if self.sort(ty)? != *parsed_ty {
                                return Err("changed bridge binder sort".into());
                            }
                            child_scope.push(*id);
                        }
                        children.clone()
                    }
                    _ => return Err("changed bridge expression".into()),
                };
                if children.len() != original.arguments.len() {
                    return Err("changed bridge child roster".into());
                }
                pending.extend(
                    original
                        .arguments
                        .iter()
                        .copied()
                        .zip(children)
                        .map(|(a, b)| (a, b, child_scope.clone())),
                );
            }
        }
        Ok(())
    }
}

fn number(graph: &Graph, id: usize, expected: i32, sort: Ty) -> bool {
    match (sort, graph.nodes.get(id)) {
        (Ty::Integer, Some(Node::IntegerLiteral { value, .. })) => value.to_rug() == expected,
        (Ty::Real, Some(Node::Literal { value, .. })) => value.to_rug() == expected,
        _ => false,
    }
}

fn core(name: &str) -> Result<Op> {
    Ok(match name {
        "not" => Op::Not,
        "and" => Op::And,
        "or" => Op::Or,
        "xor" => Op::Xor,
        "=>" => Op::Implies,
        "=" => Op::Equal,
        "distinct" => Op::Distinct,
        "ite" => Op::Ite,
        "+" => Op::Add,
        "-" => Op::Sub,
        "*" => Op::Mul,
        "<" => Op::Lt,
        "<=" => Op::Leq,
        ">" => Op::Gt,
        ">=" => Op::Geq,
        _ => return Err("unsupported bridge core operator".into()),
    })
}

fn expected<'a>(
    source: &'a Snapshot,
    arithmetic: Arithmetic,
    control: &CheckControl,
) -> Result<Image<'a>> {
    let mut live = HashSet::new();
    let mut pending = source
        .assertions
        .iter()
        .map(|assertion| assertion.root)
        .collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        poll(control)?;
        if live.insert(id) {
            pending.extend(
                &source
                    .terms
                    .get(id)
                    .ok_or("missing original root")?
                    .arguments,
            );
        }
    }
    let mut image = Image {
        source,
        arithmetic,
        nodes: Vec::new(),
        sorts: Vec::new(),
        functions: Vec::new(),
    };
    let mut constant = Vec::new();
    let mut owners = HashMap::new();
    for (id, term) in source.terms.iter().enumerate() {
        poll(control)?;
        if term.arguments.iter().any(|&child| child >= id) {
            return Err("non-topological bridge source".into());
        }
        if !live.contains(&id) {
            image.nodes.push(Expected::Unused);
            constant.push(false);
            continue;
        }
        let arguments = term
            .arguments
            .iter()
            .map(|&child| source.terms[child].sort.clone())
            .collect::<Vec<_>>();
        if term.sort != Sort::Bool && !image.native(&term.sort) && !image.sorts.contains(&term.sort)
        {
            image.sorts.push(term.sort.clone());
        }
        let mut closed = false;
        let node = match &term.operator {
            Operator::Bool(value) if arguments.is_empty() && term.sort == Sort::Bool => {
                Expected::Boolean(*value)
            }
            Operator::Bound(id) if arguments.is_empty() => Expected::Bound(*id),
            Operator::Quantifier(universal, binders)
                if arguments == [Sort::Bool] && term.sort == Sort::Bool && !binders.is_empty() =>
            {
                for (binder, sort) in binders {
                    poll(control)?;
                    if owners.insert(*binder, id).is_some() {
                        return Err("bridge binder has multiple owners".into());
                    }
                    if *sort != Sort::Bool && !image.native(sort) && !image.sorts.contains(sort) {
                        image.sorts.push(sort.clone());
                    }
                }
                Expected::Quantifier(*universal, binders.clone())
            }
            Operator::Core(name) => {
                let (is_core, result) = signature(name, &[], &arguments)?;
                if !is_core || result != term.sort {
                    return Err("invalid original bridge core".into());
                }
                Expected::Core(core(name)?)
            }
            Operator::Literal(value)
                if arithmetic == Arithmetic::Integer
                    && term.sort == Sort::Int
                    && !value.is_empty()
                    && value.bytes().all(|byte| byte.is_ascii_digit()) =>
            {
                closed = true;
                Expected::Number(value.parse().map_err(|_| "invalid original integer")?)
            }
            Operator::Literal(value)
                if arithmetic == Arithmetic::Real && term.sort == Sort::Real =>
            {
                closed = true;
                Expected::RealNumber(value.clone())
            }
            operator => {
                let mut retained = None;
                if let Operator::Theory(name, indices) = operator {
                    let (is_core, result) = if name == "const-array" {
                        (false, term.sort.clone())
                    } else {
                        signature(name, indices, &arguments)?
                    };
                    if is_core || result != term.sort {
                        return Err("invalid original bridge theory signature".into());
                    }
                    if indices.is_empty() && arguments.iter().all(|sort| image.native(sort)) {
                        match name.as_str() {
                            "+" | "-" if image.native(&term.sort) => retained = Some(core(name)?),
                            "*" if image.native(&term.sort)
                                && term
                                    .arguments
                                    .iter()
                                    .filter(|&&child| !constant[child])
                                    .count()
                                    <= 1 =>
                            {
                                retained = Some(Op::Mul)
                            }
                            "<" | "<=" | ">" | ">="
                                if term.sort == Sort::Bool && arguments.len() == 2 =>
                            {
                                retained = Some(core(name)?)
                            }
                            _ => {}
                        }
                        closed = image.native(&term.sort)
                            && matches!(name.as_str(), "+" | "-" | "*")
                            && term.arguments.iter().all(|&child| constant[child]);
                    }
                }
                if let Some(operator) = retained {
                    Expected::Core(operator)
                } else {
                    let key = Key {
                        operator: operator.clone(),
                        signature: Signature {
                            arguments,
                            result: term.sort.clone(),
                        },
                    };
                    let function = match image.functions.iter().position(|other| *other == key) {
                        Some(index) => index,
                        None => {
                            image.functions.push(key);
                            image.functions.len() - 1
                        }
                    };
                    Expected::Function(function)
                }
            }
        };
        image.nodes.push(node);
        constant.push(closed);
    }
    for &id in &live {
        poll(control)?;
        if let Operator::Bound(binder) = &source.terms[id].operator {
            if !owners.contains_key(binder) {
                return Err("bridge variable has no binder owner".into());
            }
        }
    }
    Ok(image)
}

pub(super) fn bind(
    source: Rc<Snapshot>,
    text: String,
    accepted: Accepted,
    arithmetic: Arithmetic,
    control: &CheckControl,
) -> Result<BridgedUnsat> {
    if !accepted.matches(&text) {
        return Err("bridge receipt belongs to another text".into());
    }
    let erased = super::super::erase::erase(&source, control)?;
    super::super::binding::bind(&source, erased, control)?;
    let image = expected(&source, arithmetic, control)?;
    let (environment, graphs) = accepted.prepared_source();
    image.declarations(environment, control)?;
    image.compare(graphs, control)?;
    Ok(BridgedUnsat {
        source,
        text,
        accepted,
    })
}
