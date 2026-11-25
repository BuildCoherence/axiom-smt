//! Integer function models from finite lists and disequalities, with original evaluation authoritative.

use std::collections::{BTreeSet, HashMap};

use rug::Rational;

use super::model::{zero, Model, Table, Value};
use super::term::{Id, Node, Script, Sort};
use crate::check_control::CheckControl;
use crate::engine::euf::{Euf, FuncId, NodeId};
use crate::engine::lit::{LBool, Var};
use crate::engine::theory::{Theory, TheoryCtx, TheoryRequests};

#[derive(Default)]
struct Constraints {
    equal: Vec<(Id, Id)>,
    distinct: Vec<(Id, Id)>,
    lists: Vec<(Id, Vec<Rational>)>,
}

fn number(script: &Script, id: Id) -> Option<&Rational> {
    match script.arena.node(id) {
        Node::Number(value) if value.denom() == &1 => Some(value),
        _ => None,
    }
}

fn pin(script: &Script, id: Id) -> Option<(Id, Rational)> {
    let Node::App(name, args) = script.arena.node(id) else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    if name != "=" {
        return None;
    }
    match (number(script, *left), number(script, *right)) {
        (None, Some(value)) => Some((*left, value.clone())),
        (Some(value), None) => Some((*right, value.clone())),
        _ => None,
    }
}

fn constraints(script: &Script, control: &CheckControl) -> Option<Constraints> {
    let mut result = Constraints::default();
    let mut pending = script.roots.clone();
    let mut visited = 0usize;
    while let Some(id) = pending.pop() {
        if visited.is_multiple_of(1024) {
            control.poll().ok()?;
        }
        visited += 1;
        match script.arena.node(id) {
            Node::Bool(true) => {}
            Node::App(name, args) if name == "and" => pending.extend(args),
            Node::App(name, args) if name == "=" && args.len() == 2 => {
                result.equal.push((args[0], args[1]));
                if let Some((term, value)) = pin(script, id) {
                    result.lists.push((term, vec![value]));
                }
            }
            Node::App(name, args) if name == "distinct" => {
                for (at, &left) in args.iter().enumerate() {
                    control.poll().ok()?;
                    result
                        .distinct
                        .extend(args[at + 1..].iter().map(|&right| (left, right)));
                }
            }
            Node::App(name, args) if name == "not" && args.len() == 1 => {
                let Node::App(inner, terms) = script.arena.node(args[0]) else {
                    return None;
                };
                if inner != "=" || terms.len() != 2 {
                    return None;
                }
                result.distinct.push((terms[0], terms[1]));
            }
            Node::App(name, args) if name == "or" => {
                if args
                    .iter()
                    .any(|&arg| matches!(script.arena.node(arg), Node::Bool(true)))
                {
                    continue;
                }
                let pins: Option<Vec<_>> = args
                    .iter()
                    .filter(|&&arg| !matches!(script.arena.node(arg), Node::Bool(false)))
                    .map(|&arg| pin(script, arg))
                    .collect();
                let pins = pins?;
                let term = pins.first()?.0;
                if pins.iter().any(|(other, _)| *other != term) {
                    return None;
                }
                result
                    .lists
                    .push((term, pins.into_iter().map(|(_, value)| value).collect()));
            }
            _ => return None,
        }
    }
    Some(result)
}

fn congruence(
    script: &Script,
    equal: &[(Id, Id)],
    control: &CheckControl,
) -> Option<Vec<Option<NodeId>>> {
    let mut euf = Euf::new();
    let mut symbols = HashMap::new();
    let mut numerals = HashMap::new();
    let mut next = 0u32;
    let mut nodes = vec![None; script.arena.len()];
    for at in 0..nodes.len() {
        if at % 1024 == 0 {
            control.poll().ok()?;
        }
        let id = Id::try_from(at).ok()?;
        if *script.arena.sort(id) != Sort::Int {
            continue;
        }
        let (function, arguments) = match script.arena.node(id) {
            Node::Number(value) if value.denom() == &1 => {
                let function = *numerals.entry(value.clone()).or_insert_with(|| {
                    let function = FuncId(next);
                    next += 1;
                    function
                });
                (function, Vec::new())
            }
            Node::Var(name) => {
                let function = *symbols.entry(name.to_string()).or_insert_with(|| {
                    let function = FuncId(next);
                    next += 1;
                    function
                });
                (function, Vec::new())
            }
            Node::App(name, arguments) if script.functions.contains_key(name.as_str()) => {
                let function = *symbols.entry(name.to_string()).or_insert_with(|| {
                    let function = FuncId(next);
                    next += 1;
                    function
                });
                let arguments: Option<Vec<_>> =
                    arguments.iter().map(|&arg| nodes[arg as usize]).collect();
                (function, arguments?)
            }
            _ => return None,
        };
        if function.0 >= FuncId::RESERVED {
            return None;
        }
        nodes[at] = Some(euf.app(function, &arguments));
    }
    let mut literals = Vec::with_capacity(equal.len());
    for (at, &(left, right)) in equal.iter().enumerate() {
        if at % 1024 == 0 {
            control.poll().ok()?;
        }
        let variable = Var(u32::try_from(at).ok()?);
        euf.register_eq(variable, nodes[left as usize]?, nodes[right as usize]?);
        literals.push(variable.pos());
    }
    let mut values = Vec::with_capacity(literals.len().checked_mul(2)?);
    for _ in &literals {
        values.extend([LBool::True, LBool::False]);
    }
    let mut requests = TheoryRequests::default();
    let mut context = TheoryCtx::new(&values, 0, &mut requests);
    euf.assert_lits(&literals, &mut context);
    if context.in_conflict() {
        return None;
    }
    for node in nodes.iter_mut().flatten() {
        *node = euf.root(*node);
    }
    Some(nodes)
}

struct Graph {
    classes: HashMap<NodeId, usize>,
    neighbours: Vec<Vec<usize>>,
    allowed: Vec<Option<Vec<bool>>>,
}

impl Graph {
    fn vertex(&mut self, class: NodeId) -> usize {
        *self.classes.entry(class).or_insert_with(|| {
            self.neighbours.push(Vec::new());
            self.allowed.push(None);
            self.neighbours.len() - 1
        })
    }

    fn restrict(
        &mut self,
        class: NodeId,
        options: &[Rational],
        colours: &HashMap<Rational, usize>,
    ) {
        let vertex = self.vertex(class);
        let mut keep = vec![false; colours.len()];
        for value in options {
            keep[colours[value]] = true;
        }
        let allowed = self.allowed[vertex].get_or_insert_with(|| vec![true; colours.len()]);
        for (slot, kept) in allowed.iter_mut().zip(keep) {
            *slot &= kept;
        }
    }
}

fn model(
    script: &Script,
    classes: &[Option<NodeId>],
    assigned: &HashMap<NodeId, Rational>,
) -> Option<Model> {
    let mut values = vec![None; script.arena.len()];
    let mut result = Model::default();
    for (name, sort) in &script.constants {
        result.constants.insert(name.clone(), zero(sort));
    }
    let mut tables: HashMap<String, HashMap<Vec<Value>, Value>> = script
        .functions
        .keys()
        .map(|name| (name.clone(), HashMap::new()))
        .collect();
    for (at, class) in classes.iter().enumerate() {
        let Some(class) = class else { continue };
        let id = Id::try_from(at).ok()?;
        let value = match script.arena.node(id) {
            Node::Number(value) => Value::Number(value.clone()),
            _ => Value::Number(assigned.get(class).cloned().unwrap_or_default()),
        };
        match script.arena.node(id) {
            Node::Var(name) => {
                result.constants.insert(name.clone(), value.clone());
            }
            Node::App(name, arguments) => {
                let arguments: Option<Vec<_>> = arguments
                    .iter()
                    .map(|&arg| values[arg as usize].clone())
                    .collect();
                let previous = tables
                    .get_mut(name.as_str())?
                    .insert(arguments?, value.clone());
                if previous.is_some_and(|previous| previous != value) {
                    return None;
                }
            }
            _ => {}
        }
        values[at] = Some(value);
    }
    for (name, rows) in tables {
        let mut rows: Vec<_> = rows.into_iter().collect();
        rows.sort_unstable();
        result.functions.insert(
            name,
            Table {
                rows,
                default: None,
            },
        );
    }
    Some(result)
}

/// A finite-domain candidate; no failed or exhausted colouring is an UNSAT answer.
pub(super) fn candidate(script: &Script, control: &CheckControl) -> Option<Model> {
    control.poll().ok()?;
    let constraints = constraints(script, control)?;
    let classes = congruence(script, &constraints.equal, control)?;
    let mut constants = HashMap::new();
    for (at, class) in classes.iter().enumerate() {
        let (Some(class), Some(value)) = (class, number(script, Id::try_from(at).ok()?)) else {
            continue;
        };
        if constants
            .insert(*class, value.clone())
            .is_some_and(|previous| previous != *value)
        {
            return None;
        }
    }
    let palette: BTreeSet<_> = constraints
        .lists
        .iter()
        .flat_map(|(_, options)| options.iter().cloned())
        .chain(constants.values().cloned())
        .collect();
    let palette: Vec<_> = palette.into_iter().collect();
    let colours: HashMap<_, _> = palette.iter().cloned().zip(0..).collect();
    let mut graph = Graph {
        classes: HashMap::new(),
        neighbours: Vec::new(),
        allowed: Vec::new(),
    };
    for &(left, right) in &constraints.distinct {
        let (left, right) = (
            graph.vertex(classes[left as usize]?),
            graph.vertex(classes[right as usize]?),
        );
        if left == right {
            return None;
        }
        graph.neighbours[left].push(right);
        graph.neighbours[right].push(left);
    }
    for (term, options) in &constraints.lists {
        graph.restrict(classes[*term as usize]?, options, &colours);
    }
    for (&class, value) in &constants {
        if graph.classes.contains_key(&class) {
            graph.restrict(class, std::slice::from_ref(value), &colours);
        }
    }
    if graph.allowed.iter().any(Option::is_none) {
        return None;
    }
    for neighbours in &mut graph.neighbours {
        neighbours.sort_unstable();
        neighbours.dedup();
    }
    let order = crate::engine::list_colouring::colour(
        &graph.neighbours,
        &graph.allowed,
        palette.len(),
        control,
    )
    .ok()??;
    let selected: HashMap<_, _> = order.into_iter().collect();
    let assigned = graph
        .classes
        .iter()
        .map(|(&class, vertex)| (class, palette[selected[vertex]].clone()))
        .collect();
    let result = model(script, &classes, &assigned)?;
    #[cfg(test)]
    let result = tamper(result);
    control.poll().ok()?;
    Some(result)
}

#[cfg(test)]
thread_local! {
    static BAD_MODEL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
fn tamper(mut model: Model) -> Model {
    if BAD_MODEL.get() {
        if let Some((_, Value::Number(value))) = model
            .functions
            .values_mut()
            .find_map(|table| table.rows.first_mut())
        {
            *value += 1;
        }
    }
    model
}

#[cfg(test)]
mod tests;
