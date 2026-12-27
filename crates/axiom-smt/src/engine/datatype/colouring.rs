//! A list colouring of a script that is a list-colouring problem, found before search so that the
//! search can decide it. Such a script asserts only `distinct`s and negated equalities between
//! terms of sorts with nullary constructors, pins of a term to a constructor, and disjunctions of
//! one term's pins. A DSATUR pass (Brélaz 1979) colours the terms, the one with the fewest colours
//! left first. A bounded tabu search can repair a failed greedy attempt. SAT still
//! waits for the evaluator.

use super::Input;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::IrId;
use crate::term::Operator;

mod tabu;

/// The constrained terms of one enumeration sort.
struct Graph {
    constructors: usize,
    vertices: Vec<IrId>,
    index: FxHashMap<IrId, usize>,
    neighbours: Vec<Vec<usize>>,
    /// The constructors each vertex may take, or `None` for all of them.
    allowed: Vec<Option<Vec<bool>>>,
}

impl Graph {
    fn new(constructors: usize) -> Self {
        Self {
            constructors,
            vertices: Vec::new(),
            index: FxHashMap::default(),
            neighbours: Vec::new(),
            allowed: Vec::new(),
        }
    }

    fn vertex(&mut self, term: IrId) -> usize {
        *self.index.entry(term).or_insert_with(|| {
            self.vertices.push(term);
            self.neighbours.push(Vec::new());
            self.allowed.push(None);
            self.vertices.len() - 1
        })
    }

    fn edge(&mut self, left: IrId, right: IrId) {
        let (left, right) = (self.vertex(left), self.vertex(right));
        if left != right {
            self.neighbours[left].push(right);
            self.neighbours[right].push(left);
        }
    }

    /// Keeps `term` to the constructors in `options`.
    fn restrict(&mut self, term: IrId, options: &[usize]) {
        let vertex = self.vertex(term);
        let mut keep = vec![false; self.constructors];
        for &option in options {
            keep[option] = true;
        }
        let allowed = self.allowed[vertex].get_or_insert_with(|| vec![true; self.constructors]);
        for (slot, kept) in allowed.iter_mut().zip(keep) {
            *slot &= kept;
        }
    }

    /// Each vertex with its colour, in the order the pass coloured them, or `None` when the pass
    /// leaves a vertex no colour.
    fn colour(&self, control: &CheckControl) -> Result<Option<Vec<(usize, usize)>>, StopReason> {
        let greedy = super::super::list_colouring::colour(
            &self.neighbours,
            &self.allowed,
            self.constructors,
            control,
        )?;
        if greedy.is_some() {
            return Ok(greedy);
        }
        self.recolour(control)
    }
}

/// Each term of a list-colouring script with the constructor index it takes, in the order the
/// colouring pass chose them; empty for any other script, or when the pass fails.
pub(super) fn colouring(
    input: &Input,
    control: &CheckControl,
) -> Result<Vec<(IrId, usize)>, StopReason> {
    let enumerations: Vec<_> = input
        .signature
        .sorts
        .iter()
        .map(|instance| {
            instance
                .constructors
                .iter()
                .all(|constructor| constructor.fields.is_empty())
        })
        .collect();
    let mut graphs: Vec<_> = input
        .signature
        .sorts
        .iter()
        .zip(&enumerations)
        .map(|(instance, &enumeration)| {
            enumeration.then(|| Graph::new(instance.constructors.len()))
        })
        .collect();
    let constants: FxHashMap<IrId, usize> = input
        .constructors
        .iter()
        .filter(|constructor| constructor.arguments.is_empty())
        .map(|constructor| (constructor.id, constructor.constructor_index))
        .collect();
    let enumeration = |term: IrId| {
        input
            .signature
            .sort_index(input.term(term).sort)
            .filter(|&sort| enumerations[sort])
    };
    // A pin of a term to a constructor, in either orientation.
    let pin = |equality: IrId| {
        let term = input.term(equality);
        let (Operator::Equal, &[left, right]) = (term.operator, &term.arguments[..]) else {
            return None;
        };
        let sort = enumeration(left)?;
        match (constants.get(&left), constants.get(&right)) {
            (None, Some(&constructor)) => Some((left, sort, constructor)),
            (Some(&constructor), None) => Some((right, sort, constructor)),
            _ => None,
        }
    };
    let mut edges = Vec::new();
    let mut lists = Vec::new();
    for (index, assertion) in input.original_assertions.iter().enumerate() {
        if index % 1024 == 0 {
            control.poll()?;
        }
        let Some(&id) = input.by_term.get(assertion) else {
            return Ok(Vec::new());
        };
        let term = input.term(id);
        let recognised = match term.operator {
            Operator::BoolConst(true) => true,
            Operator::Distinct => {
                let sort = enumeration(term.arguments[0]);
                for (at, &left) in term.arguments.iter().enumerate() {
                    for &right in &term.arguments[at + 1..] {
                        edges.push((left, right));
                    }
                }
                sort.is_some()
            }
            Operator::Not => {
                let inner = input.term(term.arguments[0]);
                match (inner.operator, &inner.arguments[..]) {
                    (Operator::Equal, &[left, right]) if enumeration(left).is_some() => {
                        edges.push((left, right));
                        true
                    }
                    _ => false,
                }
            }
            Operator::Equal => pin(id).is_some_and(|(vertex, sort, constructor)| {
                lists.push((vertex, sort, vec![constructor]));
                true
            }),
            Operator::Or => {
                let pins: Option<Vec<_>> = term
                    .arguments
                    .iter()
                    .filter(|&&case| input.term(case).operator != Operator::BoolConst(false))
                    .map(|&case| pin(case))
                    .collect();
                match pins {
                    Some(pins)
                        if !pins.is_empty()
                            && pins.iter().all(|&(vertex, _, _)| vertex == pins[0].0) =>
                    {
                        let (vertex, sort, _) = pins[0];
                        lists.push((vertex, sort, pins.iter().map(|pin| pin.2).collect()));
                        true
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        if !recognised {
            return Ok(Vec::new());
        }
    }
    for (left, right) in edges {
        let sort = enumeration(left).expect("recognised edge");
        let graph = graphs[sort].as_mut().expect("enumeration graph");
        graph.edge(left, right);
        for term in [left, right] {
            if let Some(&constructor) = constants.get(&term) {
                graph.restrict(term, &[constructor]);
            }
        }
    }
    for (vertex, sort, options) in lists {
        let graph = graphs[sort].as_mut().expect("enumeration graph");
        graph.restrict(vertex, &options);
    }
    let mut colours = Vec::new();
    for graph in graphs.iter().flatten() {
        let Some(order) = graph.colour(control)? else {
            return Ok(Vec::new());
        };
        colours.extend(
            order
                .into_iter()
                .map(|(vertex, colour)| (graph.vertices[vertex], colour)),
        );
    }
    Ok(colours)
}

#[cfg(test)]
mod tests;
