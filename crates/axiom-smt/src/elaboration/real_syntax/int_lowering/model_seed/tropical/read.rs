//! Read gated integer sums and minima. Boolean OR propagates infinity
//! through a sum, Boolean AND through a minimum.
use super::*;
use crate::certify::real_eval::{RealNode, RealNodeKind as K, RealSort};
use std::collections::{BTreeMap, VecDeque};

struct Graph<'a>(&'a [RealNode]);

impl Graph<'_> {
    fn node(&self, id: u32) -> &RealNode {
        &self.0[id as usize]
    }
    fn var(&self, id: u32) -> Option<usize> {
        if let K::Variable(x) = self.node(id).kind {
            Some(x as usize)
        } else {
            None
        }
    }
    fn pair(&self, id: u32) -> Option<(u32, u32)> {
        let [a, b] = *self.node(id).args else {
            return None;
        };
        Some((a, b))
    }
    fn find(&self, id: u32, kind: K) -> Option<u32> {
        self.node(id)
            .args
            .iter()
            .copied()
            .find(|&x| self.node(x).kind == kind)
    }
    fn definition(&self, id: u32) -> Option<(usize, u32)> {
        let (a, b) = self.pair(id)?;
        self.var(a)
            .map(|x| (x, b))
            .or_else(|| self.var(b).map(|x| (x, a)))
    }
    fn comparison(&self, id: u32, strict: bool) -> Option<Pair> {
        let body = self.find(id, K::And)?;
        let &cmp = self
            .node(body)
            .args
            .iter()
            .find(|&&x| self.node(x).kind != K::Not)?;
        let (a, b) = self.pair(cmp)?;
        match (self.node(cmp).kind, strict) {
            (K::GreaterThan, true) | (K::GreaterEqual, false) => Some((self.var(a)?, self.var(b)?)),
            (K::LessThan, true) | (K::LessEqual, false) => Some((self.var(b)?, self.var(a)?)),
            _ => None,
        }
    }
    fn finite(&self, id: u32) -> Option<usize> {
        let cmp = self
            .find(id, K::GreaterEqual)
            .or_else(|| self.find(id, K::LessEqual))?;
        let (a, b) = self.pair(cmp)?;
        self.var(a).or_else(|| self.var(b))
    }

    fn minimum(&self, arms: &[u32]) -> Option<(usize, Vec<usize>)> {
        let pairs = arms
            .iter()
            .map(|&id| {
                let (a, b) = self.pair(self.find(id, K::Equal)?)?;
                Some((self.var(a)?, self.var(b)?))
            })
            .collect::<Option<Vec<_>>>()?;
        let (first, second) = pairs[0];
        let target = [first, second]
            .into_iter()
            .find(|x| pairs.iter().all(|(a, b)| a == x || b == x))?;
        Some((
            target,
            pairs
                .into_iter()
                .map(|(a, b)| if a == target { b } else { a })
                .collect(),
        ))
    }
}

struct Gate {
    flag: usize,
    target: usize,
    args: Vec<usize>,
    sum: bool,
}

impl Circuit {
    fn clause(
        &mut self,
        graph: &Graph<'_>,
        id: u32,
        gates: &mut Vec<Gate>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        let mut guards = Vec::new();
        let mut arms = Vec::new();
        for &x in &graph.node(id).args {
            if let Some(g) = graph.var(x) {
                guards.push(g)
            } else {
                arms.push(x)
            }
        }
        match (guards.as_slice(), arms.as_slice()) {
            ([flag], [eq]) if graph.node(*eq).kind == K::Equal => {
                let (target, add) = graph.definition(*eq)?;
                if graph.node(add).kind != K::Add {
                    return None;
                }
                let (a, b) = graph.pair(add)?;
                gates.push(Gate {
                    flag: *flag,
                    target,
                    args: vec![graph.var(a)?, graph.var(b)?],
                    sum: true,
                });
            }
            ([_], [_]) => self.weak.push(graph.comparison(id, false)?),
            ([flag], [_, _, ..]) if arms.len() <= 16 => {
                let (target, args) = graph.minimum(&arms)?;
                gates.push(Gate {
                    flag: *flag,
                    target,
                    args,
                    sum: false,
                });
            }
            // Pairwise upper bounds for the minimum are checked with
            // the complete original formula.
            ([_, _], [_]) => (),
            ([], [a, b]) if graph.finite(*a).is_some() => {
                self.finite.push((graph.finite(*a)?, graph.finite(*b)?));
            }
            ([], [_, _, ..]) => {
                for arm in arms {
                    let mut pending = vec![arm];
                    let mut group = Vec::new();
                    while let Some(x) = pending.pop() {
                        meter.take(1).ok()?;
                        if graph.node(x).kind == K::And {
                            pending.extend(&graph.node(x).args)
                        } else {
                            group.push(graph.comparison(x, true)?)
                        }
                    }
                    self.strict.push(group);
                }
            }
            _ => return None,
        }
        Some(())
    }
}

pub(super) fn circuit(originals: &Originals, meter: &mut Meter<'_>) -> Option<Circuit> {
    let graph = Graph(&originals.nodes);
    let n = originals.symbols.len();
    let mut circuit = Circuit {
        inputs: Vec::new(),
        flags: Vec::new(),
        gates: Vec::new(),
        finite: Vec::new(),
        weak: Vec::new(),
        strict: Vec::new(),
    };
    let mut pending: Vec<_> = originals.roots.iter().map(|r| r.node).collect();
    let mut definitions = vec![None; n];
    let mut gates = Vec::new();
    while let Some(id) = pending.pop() {
        let node = graph.node(id);
        meter.take(1 + node.args.len()).ok()?;
        match node.kind {
            K::And => pending.extend(&node.args),
            K::Equal => {
                let (flag, body) = graph.definition(id)?;
                if definitions[flag].replace(body).is_some() {
                    return None;
                }
            }
            K::Or => circuit.clause(&graph, id, &mut gates, meter)?,
            K::LessEqual | K::GreaterEqual => (),
            _ => return None,
        }
    }
    if gates.is_empty()
        || gates.len() >= n / 2
        || circuit.strict.is_empty()
        || circuit.weak.is_empty()
    {
        return None;
    }
    let mut consumers = vec![Vec::new(); n];
    let mut output = vec![false; n];
    let mut missing = Vec::new();
    for (index, g) in gates.iter().enumerate() {
        meter.take(g.args.len()).ok()?;
        let def = graph.node(definitions[g.flag]?);
        if def.kind != if g.sum { K::Or } else { K::And } || def.args.len() != g.args.len() {
            return None;
        }
        for &x in &g.args {
            consumers[x].push(index)
        }
        for &a in &def.args {
            consumers[graph.var(a)?].push(index)
        }
        if std::mem::replace(&mut output[g.target], true)
            || std::mem::replace(&mut output[g.flag], true)
        {
            return None;
        }
        missing.push(g.args.len());
        circuit.flags.push((g.flag, g.target));
    }
    // A primitive flag and its weight feed exactly the same gates.
    // Decline ambiguous matches. Use the integer edges for topological order.
    let mut signatures = BTreeMap::new();
    for (i, symbol) in originals.symbols.iter().enumerate() {
        if !output[i] && symbol.result_sort == RealSort::Int {
            if signatures.insert(&consumers[i], i).is_some() {
                return None;
            }
            circuit.inputs.push(i);
        }
    }
    for (i, symbol) in originals.symbols.iter().enumerate() {
        if !output[i] && symbol.result_sort == RealSort::Boolean {
            circuit.flags.push((i, signatures.remove(&consumers[i])?));
        }
    }
    if !signatures.is_empty() || circuit.inputs.is_empty() {
        return None;
    }
    let mut ready = VecDeque::from(circuit.inputs.clone());
    while let Some(x) = ready.pop_front() {
        meter.take(1 + consumers[x].len()).ok()?;
        for &index in &consumers[x] {
            missing[index] = missing[index].checked_sub(1)?;
            if missing[index] == 0 {
                let g = &gates[index];
                let op = if g.sum {
                    Operation::Sum(g.args[0], g.args[1])
                } else {
                    Operation::Minimum(g.args.clone().into())
                };
                circuit.gates.push((g.target, op));
                ready.push_back(g.target);
            }
        }
    }
    (circuit.gates.len() == gates.len()).then_some(circuit)
}
