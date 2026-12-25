use std::collections::{BTreeMap, BTreeSet, HashMap};

use rug::Rational;

use super::*;

struct Budget<'a> {
    remaining: usize,
    control: &'a CheckControl,
}

impl Budget<'_> {
    fn spend(&mut self, amount: usize) -> Result<bool, String> {
        self.control
            .poll()
            .map_err(|reason| format!("stopped: {reason:?}"))?;
        let Some(remaining) = self.remaining.checked_sub(amount) else {
            return Ok(false);
        };
        self.remaining = remaining;
        Ok(true)
    }
}

struct Domain {
    values: BTreeSet<Rational>,
    sources: BTreeSet<usize>,
}

#[derive(Default)]
struct Vertex {
    domain: Option<Domain>,
    neighbours: BTreeMap<usize, usize>,
}

#[derive(Default)]
struct Graph {
    terms: HashMap<Id, usize>,
    vertices: Vec<Vertex>,
    seed: Option<Vec<usize>>,
}

impl Graph {
    fn vertex(&mut self, script: &Script, term: Id) -> usize {
        *self.terms.entry(term).or_insert_with(|| {
            let domain = integer(script, term).map(|value| Domain {
                values: BTreeSet::from([value]),
                sources: BTreeSet::new(),
            });
            self.vertices.push(Vertex {
                domain,
                ..Vertex::default()
            });
            self.vertices.len() - 1
        })
    }

    fn restrict(&mut self, script: &Script, term: Id, values: BTreeSet<Rational>, source: usize) {
        let vertex = self.vertex(script, term);
        let domain = self.vertices[vertex].domain.get_or_insert_with(|| Domain {
            values: values.clone(),
            sources: BTreeSet::new(),
        });
        domain.values.retain(|value| values.contains(value));
        domain.sources.insert(source);
        if domain.values.is_empty() {
            self.seed = Some(domain.sources.iter().copied().collect());
        }
    }

    fn edge(&mut self, script: &Script, left: Id, right: Id, source: usize) {
        let left = self.vertex(script, left);
        let right = self.vertex(script, right);
        if left == right {
            self.seed = Some(vec![source]);
        }
        self.vertices[left]
            .neighbours
            .entry(right)
            .or_insert(source);
        self.vertices[right]
            .neighbours
            .entry(left)
            .or_insert(source);
    }
}

fn pin(script: &Script, id: Id) -> Option<(Id, Rational)> {
    let term = singleton(script, id)?;
    let Node::App(_, args) = script.arena.node(id) else {
        return None;
    };
    let number = if args[0] == term { args[1] } else { args[0] };
    Some((term, integer(script, number)?))
}

fn collect(script: &Script, budget: &mut Budget<'_>) -> Result<Option<Graph>, String> {
    let mut graph = Graph::default();
    let mut pending: Vec<_> = script.roots.iter().copied().enumerate().rev().collect();
    while let Some((source, id)) = pending.pop() {
        if !budget.spend(1)? {
            return Ok(None);
        }
        match script.arena.node(id) {
            Node::Bool(true) => (),
            Node::Bool(false) => graph.seed = Some(vec![source]),
            Node::App(name, args) if name == "and" => {
                if !budget.spend(args.len())? {
                    return Ok(None);
                }
                pending.extend(args.iter().rev().map(|&id| (source, id)));
            }
            Node::App(name, _) if name == "=" => {
                let Some((term, value)) = pin(script, id) else {
                    return Ok(None);
                };
                graph.restrict(script, term, BTreeSet::from([value]), source);
            }
            Node::App(name, args) if name == "or" => {
                if !budget.spend(args.len())? {
                    return Ok(None);
                }
                let mut term = None;
                let mut values = BTreeSet::new();
                for &arg in args {
                    if matches!(script.arena.node(arg), Node::Bool(false)) {
                        continue;
                    }
                    let Some((next, value)) = pin(script, arg) else {
                        return Ok(None);
                    };
                    if term.is_some_and(|term| term != next) {
                        return Ok(None);
                    }
                    term = Some(next);
                    values.insert(value);
                }
                if let Some(term) = term {
                    graph.restrict(script, term, values, source);
                } else {
                    graph.seed = Some(vec![source]);
                }
            }
            Node::App(name, args) if name == "distinct" && args.len() == 2 => {
                graph.edge(script, args[0], args[1], source);
            }
            Node::App(name, args) if name == "not" && args.len() == 1 => {
                let Node::App(equal, terms) = script.arena.node(args[0]) else {
                    return Ok(None);
                };
                if equal != "=" || terms.len() != 2 {
                    return Ok(None);
                }
                graph.edge(script, terms[0], terms[1], source);
            }
            _ => return Ok(None),
        }
        if graph.seed.is_some() {
            break;
        }
    }
    Ok(Some(graph))
}

fn propagate(graph: &mut Graph, budget: &mut Budget<'_>) -> Result<Option<Vec<usize>>, String> {
    let mut pending: Vec<_> = graph
        .vertices
        .iter()
        .enumerate()
        .filter(|(_, vertex)| {
            vertex
                .domain
                .as_ref()
                .is_some_and(|domain| domain.values.len() == 1)
        })
        .map(|(index, _)| index)
        .collect();
    let mut propagated = BTreeSet::new();
    while let Some(vertex) = pending.pop() {
        if !budget.spend(1)? {
            return Ok(None);
        }
        if !propagated.insert(vertex) {
            continue;
        }
        let Some(domain) = &graph.vertices[vertex].domain else {
            continue;
        };
        let Some(value) = domain.values.first().cloned() else {
            continue;
        };
        let sources = domain.sources.clone();
        let neighbours: Vec<_> = graph.vertices[vertex]
            .neighbours
            .iter()
            .map(|(&other, &source)| (other, source))
            .collect();
        for (other, edge) in neighbours {
            if !budget.spend(1 + sources.len())? {
                return Ok(None);
            }
            let Some(domain) = &mut graph.vertices[other].domain else {
                continue;
            };
            if !domain.values.remove(&value) {
                continue;
            }
            domain.sources.extend(&sources);
            domain.sources.insert(edge);
            if domain.values.is_empty() {
                return Ok(Some(domain.sources.iter().copied().collect()));
            }
            if domain.values.len() == 1 {
                pending.push(other)
            }
        }
    }
    Ok(None)
}

fn clique_seed(graph: &Graph, budget: &mut Budget<'_>) -> Result<Option<Vec<usize>>, String> {
    let mut starts: Vec<_> = graph
        .vertices
        .iter()
        .enumerate()
        .filter(|(_, vertex)| vertex.domain.is_some())
        .map(|(index, _)| index)
        .collect();
    starts.sort_by_key(|&index| {
        (
            std::cmp::Reverse(graph.vertices[index].neighbours.len()),
            index,
        )
    });
    for start in starts {
        let mut clique = vec![start];
        let mut values = graph.vertices[start]
            .domain
            .as_ref()
            .expect("a listed vertex")
            .values
            .clone();
        let mut candidates: BTreeSet<_> = graph.vertices[start]
            .neighbours
            .keys()
            .copied()
            .filter(|&other| graph.vertices[other].domain.is_some())
            .collect();
        loop {
            if !budget.spend(1)? {
                return Ok(None);
            }
            if clique.len() > values.len() {
                let mut sources = BTreeSet::new();
                for (index, &left) in clique.iter().enumerate() {
                    sources.extend(
                        &graph.vertices[left]
                            .domain
                            .as_ref()
                            .expect("a listed vertex")
                            .sources,
                    );
                    for right in &clique[index + 1..] {
                        if !budget.spend(1)? {
                            return Ok(None);
                        }
                        let Some(source) = graph.vertices[left].neighbours.get(right) else {
                            return Ok(None);
                        };
                        sources.insert(*source);
                    }
                }
                return Ok(Some(sources.into_iter().collect()));
            }
            let mut best = None;
            for &candidate in &candidates {
                let vertex = &graph.vertices[candidate];
                let domain = &vertex.domain.as_ref().expect("a listed vertex").values;
                if !budget.spend(vertex.neighbours.len() + values.len() + domain.len())? {
                    return Ok(None);
                }
                let retained = vertex
                    .neighbours
                    .keys()
                    .filter(|&&other| candidates.contains(&other))
                    .count();
                let colours = values.union(domain).count();
                let key = (std::cmp::Reverse(retained), colours, candidate);
                if best.is_none_or(|best| key < best) {
                    best = Some(key)
                }
            }
            let Some((_, _, next)) = best else { break };
            clique.push(next);
            values.extend(
                graph.vertices[next]
                    .domain
                    .as_ref()
                    .expect("a listed vertex")
                    .values
                    .iter()
                    .cloned(),
            );
            candidates.retain(|candidate| graph.vertices[next].neighbours.contains_key(candidate));
        }
    }
    Ok(None)
}

pub(super) fn select(
    script: &Script,
    control: &CheckControl,
) -> Result<Option<Vec<usize>>, String> {
    select_from(script, control, script.arena.len().max(1).saturating_pow(3))
}

/// Discovery with a first budget and, when that finds no seed, twice as much.
pub(super) fn select_from(
    script: &Script,
    control: &CheckControl,
    work: usize,
) -> Result<Option<Vec<usize>>, String> {
    if let Some(seed) = select_bounded(script, control, work)? {
        return Ok(Some(seed));
    }
    select_bounded(script, control, work.saturating_mul(2))
}

pub(super) fn select_bounded(
    script: &Script,
    control: &CheckControl,
    work: usize,
) -> Result<Option<Vec<usize>>, String> {
    let mut budget = Budget {
        remaining: work,
        control,
    };
    let Some(mut graph) = collect(script, &mut budget)? else {
        return Ok(None);
    };
    if graph.seed.is_some() {
        return Ok(graph.seed);
    }
    if let Some(seed) = propagate(&mut graph, &mut budget)? {
        return Ok(Some(seed));
    }
    clique_seed(&graph, &mut budget)
}
