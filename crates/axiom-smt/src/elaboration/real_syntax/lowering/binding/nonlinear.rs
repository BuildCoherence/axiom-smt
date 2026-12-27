use super::{Id, Interner, ReadSide, ReadStore, Unbound, Value};
use crate::certify::real_eval::{
    RealNode, RealNodeKind as K, RealRational, RealRoot, RealSort, RealSymbol,
};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::int_lowering::original::Originals;
use crate::elaboration::real_syntax::lowering::pipe::{self, Parsed};
use crate::elaboration::real_syntax::nonlinear_abstraction::interval::{Rule, State};
use crate::elaboration::real_syntax::{RealSyntaxLogic, RealSyntaxSort};
use crate::engine::hash::FxHashMap;
use crate::exact::ExactRational;

#[derive(Eq, Hash, PartialEq)]
struct Node {
    kind: K,
    sort: RealSort,
    args: Vec<Id>,
    constant: Option<ExactRational>,
}

struct Nodes<'a> {
    parsed: &'a Parsed,
    symbols: &'a [RealSymbol],
    symbol_ids: FxHashMap<&'a str, u32>,
    store: Interner<Node>,
    work: usize,
    integer: bool,
}

fn sort(sort: RealSyntaxSort) -> Result<RealSort, Unbound> {
    match sort {
        RealSyntaxSort::Integer => Ok(RealSort::Int),
        RealSyntaxSort::Real => Ok(RealSort::Real),
        RealSyntaxSort::Boolean => Ok(RealSort::Boolean),
        _ => Err(Unbound::Read("a declared sort".into())),
    }
}

impl Nodes<'_> {
    fn node(&mut self, node: Node) -> Result<Value, Unbound> {
        self.charge(1 + node.args.len())?;
        let boolean = node.sort == RealSort::Boolean;
        let id = self.store.intern(node)?;
        Ok(if boolean {
            Value::Form(id)
        } else {
            Value::Sum(id)
        })
    }

    fn id(value: Value) -> Id {
        match value {
            Value::Form(id) | Value::Sum(id) => id,
        }
    }

    fn operation(&mut self, kind: K, result: RealSort, args: &[Value]) -> Result<Value, Unbound> {
        self.node(Node {
            kind,
            sort: result,
            args: args.iter().copied().map(Self::id).collect(),
            constant: None,
        })
    }

    fn numeric(&self) -> RealSort {
        if self.integer {
            RealSort::Int
        } else {
            RealSort::Real
        }
    }
}

impl ReadStore for Nodes<'_> {
    fn charge(&mut self, units: usize) -> Result<(), Unbound> {
        self.work = self.work.saturating_add(units);
        if self.work > super::WORK_BUDGET {
            return Err(Unbound::Budget);
        }
        Ok(())
    }

    fn constant(&mut self, value: ExactRational) -> Result<Value, Unbound> {
        if value.numerator().to_rug().significant_bits() as usize
            + value.denominator().to_rug().significant_bits() as usize
            > crate::elaboration::real_syntax::int_lowering::Limits::corpus().bits
        {
            return Err(Unbound::Budget);
        }
        self.node(Node {
            kind: if self.integer {
                K::IntNumeral
            } else {
                K::RealNumeral
            },
            sort: self.numeric(),
            args: Vec::new(),
            constant: Some(value),
        })
    }

    fn boolean(&mut self, value: bool) -> Result<Value, Unbound> {
        self.operation(K::BoolLiteral(value), RealSort::Boolean, &[])
    }

    fn declared(
        &mut self,
        symbol: usize,
        expected: RealSyntaxSort,
    ) -> Result<Option<Value>, Unbound> {
        let declaration = &self.parsed.environment().symbols[symbol];
        let expected = sort(expected)?;
        let id = match self.symbol_ids.get(declaration.name.as_ref()) {
            Some(&id) => {
                let candidate = &self.symbols[id as usize];
                if candidate.result_sort != expected || !candidate.argument_sorts.is_empty() {
                    return Err(Unbound::Definitions);
                }
                id
            }
            None => u32::try_from(self.symbols.len().saturating_add(symbol))
                .map_err(|_| Unbound::Budget)?,
        };
        self.operation(K::Variable(id), expected, &[]).map(Some)
    }

    fn apply(&mut self, head: &str, args: &[Value]) -> Result<Option<Value>, Unbound> {
        let count = args.len();
        let numeric = args.iter().all(|value| matches!(value, Value::Sum(_)));
        let boolean = args.iter().all(|value| matches!(value, Value::Form(_)));
        let number = self.numeric();
        let (kind, result) = match head {
            "true" | "false" if count == 0 => return self.boolean(head == "true").map(Some),
            "+" if numeric && count >= 1 => (K::Add, number),
            "-" if numeric && count == 1 => (K::UnaryMinus, number),
            "-" if numeric && count >= 2 => (K::Sub, number),
            "*" if numeric && count >= 2 && !self.integer => (K::Mul, number),
            "*" | "/" | "div" if numeric && count >= 2 => {
                let kind = match head {
                    "*" => K::Mul,
                    "/" => K::Div,
                    _ => K::IntDiv,
                };
                let mut value = args[0];
                for &right in &args[1..] {
                    value = self.operation(kind, number, &[value, right])?;
                }
                return Ok(Some(value));
            }
            "mod" if numeric && count == 2 => (K::IntMod, number),
            "abs" if numeric && count == 1 => (K::IntAbs, number),
            "<" if numeric && count >= 2 => (K::LessThan, RealSort::Boolean),
            "<=" if numeric && count >= 2 => (K::LessEqual, RealSort::Boolean),
            ">" if numeric && count >= 2 => (K::GreaterThan, RealSort::Boolean),
            ">=" if numeric && count >= 2 => (K::GreaterEqual, RealSort::Boolean),
            "=" if (numeric || boolean) && count >= 2 => (K::Equal, RealSort::Boolean),
            "distinct" if (numeric || boolean) && count >= 2 => (K::Distinct, RealSort::Boolean),
            "not" if boolean && count == 1 => (K::Not, RealSort::Boolean),
            "and" if boolean && count >= 1 => (K::And, RealSort::Boolean),
            "or" if boolean && count >= 1 => (K::Or, RealSort::Boolean),
            "xor" if boolean && count >= 2 => (K::Xor, RealSort::Boolean),
            "=>" if boolean && count >= 2 => (K::Implies, RealSort::Boolean),
            "ite" if count == 3 && matches!(args[0], Value::Form(_)) => {
                let left = self.store[Self::id(args[1]) as usize].sort;
                let right = self.store[Self::id(args[2]) as usize].sort;
                if left != right {
                    return Ok(None);
                }
                (K::Itte, left)
            }
            _ => return Ok(None),
        };
        self.operation(kind, result, args).map(Some)
    }

    fn flatten_linear(&self) -> bool {
        false
    }
}

#[path = "nonlinear_positive.rs"]
mod positive;

#[cfg(test)]
#[path = "nonlinear_tests.rs"]
mod tests;

pub(in crate::elaboration::real_syntax) struct Source {
    pub(in crate::elaboration::real_syntax) originals: Originals,
    canonical: Interner<Node>,
    roots: Vec<RealRoot>,
}

impl Source {
    pub(in crate::elaboration::real_syntax) fn check_interval_proof(
        &mut self,
        original: &Originals,
        proof: &[crate::elaboration::real_syntax::nonlinear_abstraction::interval::Step],
        control: &CheckControl,
    ) -> bool {
        self.matches(original, control).is_ok()
            && crate::elaboration::real_syntax::nonlinear_abstraction::interval::check(
                &original.nodes,
                &original.roots,
                proof,
                control,
            )
    }

    pub(in crate::elaboration::real_syntax) fn read(
        script: &str,
        logic: RealSyntaxLogic,
        symbols: &[RealSymbol],
        control: &CheckControl,
    ) -> Result<Self, Unbound> {
        let parsed = pipe::read_nonlinear(&mut script.as_bytes(), control, logic)
            .map_err(|error| Unbound::Read(format!("{error:?}")))?;
        let mut nodes = Nodes {
            parsed: &parsed,
            symbols,
            symbol_ids: symbols
                .iter()
                .enumerate()
                .map(|(id, symbol)| (symbol.name.as_str(), id as u32))
                .collect(),
            store: Interner::default(),
            work: 0,
            integer: logic.is_integer(),
        };
        let mut reader = ReadSide::new(&parsed);
        let mut roots = Vec::new();
        for (position, form) in parsed.forms().iter().enumerate() {
            control.poll().map_err(|_| Unbound::Stopped)?;
            let Value::Form(node) = reader.read(&mut nodes, control, form)? else {
                return Err(Unbound::Read("non-Boolean assertion".into()));
            };
            roots.push(RealRoot { node, position });
        }
        let mut live = vec![false; nodes.store.items.len()];
        for root in &roots {
            live[root.node as usize] = true;
        }
        for id in (0..live.len()).rev() {
            control.poll().map_err(|_| Unbound::Stopped)?;
            if live[id] {
                for &child in &nodes.store.items[id].args {
                    live[child as usize] = true;
                }
            }
        }
        let mut graph = Vec::new();
        let mut mapped = vec![None; live.len()];
        for (id, node) in nodes.store.items.iter().enumerate() {
            if !live[id] {
                continue;
            }
            if matches!(node.kind, K::Variable(symbol) if symbol as usize >= symbols.len()) {
                return Err(Unbound::Read(
                    "a live source symbol missing from the preparation".into(),
                ));
            }
            mapped[id] = Some(graph.len() as u32);
            graph.push(RealNode {
                kind: node.kind,
                sort: node.sort,
                args: node
                    .args
                    .iter()
                    .map(|&child| mapped[child as usize].expect("a live earlier child"))
                    .collect(),
                constant: node.constant.as_ref().map(|value| {
                    RealRational::from_parts(
                        value.numerator().to_rug(),
                        value.denominator().to_rug(),
                    )
                }),
            });
        }
        let compact_roots = roots
            .iter()
            .map(|root| RealRoot {
                node: mapped[root.node as usize].expect("a live root"),
                position: root.position,
            })
            .collect();
        Ok(Self {
            originals: Originals {
                // Nonlinear consumers do not opt into owned-script rewriting.
                nodes: graph,
                roots: compact_roots,
                symbols: symbols.to_vec(),
                symbol_ids: Default::default(),
            },
            canonical: nodes.store,
            roots,
        })
    }

    pub(in crate::elaboration::real_syntax) fn matches(
        &mut self,
        originals: &Originals,
        control: &CheckControl,
    ) -> Result<(), Unbound> {
        if originals.roots.len() != self.roots.len() {
            return Err(Unbound::Count {
                read: self.roots.len(),
                lowered: originals.roots.len(),
            });
        }
        let mut mapped = Vec::with_capacity(originals.nodes.len());
        for node in &originals.nodes {
            control.poll().map_err(|_| Unbound::Stopped)?;
            let args = node
                .args
                .iter()
                .map(|&child| {
                    mapped
                        .get(child as usize)
                        .copied()
                        .ok_or(Unbound::Definitions)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let constant = node
                .constant
                .as_ref()
                .map(|value| {
                    ExactRational::new(
                        crate::exact::ExactInteger::from_rug(value.numerator().clone()),
                        crate::exact::ExactInteger::from_rug(value.denominator().clone()),
                    )
                    .map_err(|_| Unbound::Definitions)
                })
                .transpose()?;
            mapped.push(self.canonical.intern(Node {
                kind: node.kind,
                sort: node.sort,
                args,
                constant,
            })?);
        }
        for (position, (read, lowered)) in self.roots.iter().zip(&originals.roots).enumerate() {
            if mapped.get(lowered.node as usize) != Some(&read.node)
                || lowered.position != read.position
            {
                return Err(Unbound::Assertion(position));
            }
        }
        Ok(())
    }
}

const POSITIVE_SUM_COMPARISONS: usize = 32;

/// The attempt bound spans every contraction round of one proof search.
const POSITIVE_SUM_ATTEMPTS: usize = 128;
const POSITIVE_SUM_NUMERIC_WORK: usize = POSITIVE_SUM_COMPARISONS * POSITIVE_SUM_ATTEMPTS;

#[derive(Default)]
pub(in crate::elaboration::real_syntax) struct PositiveSumSearch {
    attempts: usize,
    numeric_control: Option<CheckControl>,
}

impl PositiveSumSearch {
    fn exhausted(&self) -> bool {
        self.attempts >= POSITIVE_SUM_ATTEMPTS
    }

    fn attempt(&mut self) {
        self.attempts = self.attempts.saturating_add(1);
    }

    fn numeric_candidate(
        &mut self,
        nodes: &[RealNode],
        comparisons: &[u32],
        state: &State,
        control: &CheckControl,
    ) -> Option<(u32, Rule)> {
        let mut targets = Vec::new();
        for (id, node) in nodes.iter().enumerate() {
            control.poll().ok()?;
            if matches!(node.sort, RealSort::Real | RealSort::Int)
                && !node.args.is_empty()
                && state.polynomial_degree(id) > 0
            {
                targets.push(id as u32);
                if targets.len() == POSITIVE_SUM_COMPARISONS {
                    break;
                }
            }
        }
        for (position, &first) in comparisons.iter().enumerate() {
            for &second in &comparisons[position..] {
                control.poll().ok()?;
                if self.exhausted() {
                    return None;
                }
                let Some(target) =
                    state.positive_sum_numeric_target(&targets, first, second, control)
                else {
                    continue;
                };
                self.attempt();
                let rule = Rule::PositiveSum { first, second };
                if state.propose(target, rule).is_some() {
                    return Some((target, rule));
                }
            }
        }
        None
    }
}

/// The checker re-derives each candidate's factor truth, orientation and identity.
pub(in crate::elaboration::real_syntax) fn positive_sum_candidate(
    nodes: &[RealNode],
    state: &State,
    search: &mut PositiveSumSearch,
    control: &CheckControl,
) -> Option<(u32, Rule)> {
    if search.exhausted() {
        return None;
    }
    let mut comparisons = Vec::new();
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if node.sort == RealSort::Boolean
            && node.args.len() == 2
            && matches!(
                node.kind,
                K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual
            )
        {
            comparisons.push(id as u32);
            if comparisons.len() == POSITIVE_SUM_COMPARISONS {
                break;
            }
        }
    }
    // This optional scan has a separate aggregate allowance, leaving the old
    // Boolean search available when numeric candidate selection is exhausted.
    let numeric_control = search
        .numeric_control
        .take()
        .unwrap_or_else(|| control.within_work(POSITIVE_SUM_NUMERIC_WORK));
    let numeric = search.numeric_candidate(nodes, &comparisons, state, &numeric_control);
    search.numeric_control = Some(numeric_control);
    if numeric.is_some() {
        return numeric;
    }
    let mut targets = comparisons.clone();
    targets.sort_by_key(|&id| std::cmp::Reverse(state.polynomial_degree(id as usize)));
    for &target in &targets {
        for &first in &comparisons {
            for &second in &comparisons {
                if second < first {
                    continue;
                }
                if control.poll().is_err() || search.exhausted() {
                    return None;
                }
                search.attempt();
                if state
                    .propose(target, Rule::PositiveSum { first, second })
                    .is_some()
                {
                    return Some((target, Rule::PositiveSum { first, second }));
                }
            }
        }
    }
    None
}

#[derive(Default)]
pub(in crate::elaboration::real_syntax) struct PolynomialInequalitySearch {
    attempts: usize,
}

pub(in crate::elaboration::real_syntax) fn polynomial_inequality_candidate(
    nodes: &[RealNode],
    state: &State,
    search: &mut PolynomialInequalitySearch,
    control: &CheckControl,
) -> Option<(u32, Rule)> {
    const ATTEMPTS: usize = 128;
    if search.attempts >= ATTEMPTS {
        return None;
    }
    let mut comparisons = Vec::new();
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if node.sort == RealSort::Boolean
            && node.args.len() == 2
            && matches!(
                node.kind,
                K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual
            )
        {
            comparisons.push(id as u32);
            if comparisons.len() == POSITIVE_SUM_COMPARISONS {
                break;
            }
        }
    }
    for &comparison in &comparisons {
        for variable in state.polynomial_variables(comparison as usize) {
            for &target in &comparisons {
                if target == comparison {
                    continue;
                }
                if control.poll().is_err() || search.attempts >= ATTEMPTS {
                    return None;
                }
                search.attempts += 1;
                let rule = Rule::PolynomialInequality {
                    comparison,
                    variable,
                };
                if state.propose(target, rule).is_some() {
                    return Some((target, rule));
                }
            }
        }
    }
    None
}
