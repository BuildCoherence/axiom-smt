//! Enclose each rounded operation and refute a bounded variable by covering
//! its domain with closed intervals. Unknown bounds include every FP value,
//! including NaNs. A known interval excludes NaNs and merges signed zeros.

use super::*;
use crate::certify::fp::Float;
use crate::term::floating_point::Format;

pub(crate) mod boundary;
mod congruence;
mod graph;
mod midpoint;
mod normalized;
mod product;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range(Float, Float);

impl Range {
    fn finite(self) -> bool {
        !self.0.inf() && !self.1.inf()
    }

    fn binary(self, op: &str, mode: u8, rhs: Self) -> Option<Self> {
        if (!self.finite() || !rhs.finite()) && !matches!(op, "fp.add" | "fp.sub") {
            return None;
        }
        if op == "fp.div" && (rhs.0.zero() || rhs.1.zero() || rhs.0.sign() != rhs.1.sign()) {
            return None;
        }
        // On a finite rectangle each supported real operation has extrema
        // at corners (division requires fixed nonzero denominator sign).
        // Addition and subtraction also allow infinite endpoints: any
        // invalid pair of infinities is a corner, so compare rejects it.
        // Rounding to the destination format is monotone for each mode.
        let mut low = self.0.arithmetic(op, mode, rhs.0).ok()?;
        let mut high = low;
        for (x, y) in [(self.0, rhs.1), (self.1, rhs.0), (self.1, rhs.1)] {
            let z = x.arithmetic(op, mode, y).ok()?;
            if z.compare(low)?.is_lt() {
                low = z;
            }
            if z.compare(high)?.is_gt() {
                high = z;
            }
        }
        Some(Self(low, high))
    }

    fn bisect(self) -> Option<(Self, Self)> {
        if !self.finite() {
            return None;
        }
        let mid = Float::round(
            self.0.format,
            0,
            (self.0.rational() + self.1.rational()) >> 1u32,
            false,
        )
        .ok()?;
        if !self.0.compare(mid)?.is_lt() || !mid.compare(self.1)?.is_lt() {
            return None;
        }
        Some((Self(self.0, mid), Self(mid, self.1)))
    }

    // For a bounded value, halve the number of representable values.
    // Finite encodings increase with magnitude. Give both signed zeros
    // rank zero, as every numeric interval here already contains both
    // whenever it contains either. Adjacent endpoints split into points.
    fn split_values(self) -> Option<(Self, Self)> {
        if !self.finite() {
            return None;
        }
        let format = self.0.format;
        let sign = 1u128 << (format.width() - 1);
        let rank = |x: Float| {
            let magnitude = (x.bits & !sign) as i128;
            if x.sign() {
                -magnitude
            } else {
                magnitude
            }
        };
        let point = |r: i128| Float {
            format,
            bits: r.unsigned_abs() | if r < 0 { sign } else { 0 },
        };
        let (lo, hi) = (rank(self.0), rank(self.1));
        if lo >= hi {
            return None;
        }
        let mid = (lo + hi) >> 1;
        Some((Self(self.0, point(mid)), Self(point(mid + 1), self.1)))
    }
}

type Id = usize;

#[derive(Clone, Copy)]
enum Expr<'a> {
    Input,
    Not(Id),
    IsNan(Id),
    And(Id, Id),
    Eq(Id, Id),
    FpEq(Id, Id),
    Le(Id, Id, bool),
    Neg(Id),
    Abs(Id),
    Choose(Id, Id, Id),
    Sqrt(Id),
    Convert(Format, u8, Id),
    Binary(&'a str, u8, Id, Id),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Domain {
    Bool(Option<bool>),
    Bits(u32, Option<Id>),
    Number(Format, Option<Range>),
    Mode(Option<u8>),
}

impl Domain {
    fn truth(self) -> Option<bool> {
        match self {
            Self::Bool(value) => value,
            _ => None,
        }
    }
    fn range(self) -> Option<Range> {
        match self {
            Self::Number(_, range) => range,
            _ => None,
        }
    }
    fn mode(self) -> Option<u8> {
        match self {
            Self::Mode(r) => r,
            _ => None,
        }
    }
    fn format(self) -> Option<Format> {
        match self {
            Self::Number(f, _) => Some(f),
            _ => None,
        }
    }
}

#[derive(Default)]
struct Graph<'a> {
    names: HashMap<&'a str, Id>,
    arrays: HashMap<&'a str, (u32, u32)>,
    reads: HashMap<(&'a str, Integer), Id>,
    concatenations: HashMap<(Id, Id), Id>,
    literals: HashMap<(Format, u128), Id>,
    predicates: HashMap<&'a str, (&'a str, Format, &'a SExpr)>,
    word_zeros: HashMap<Id, Id>,
    nodes: Vec<Expr<'a>>,
    domains: Vec<Domain>,
    roots: Vec<Id>,
    inputs: Vec<Id>,
}

// Boolean relations and exact widening can also constrain their inputs.
fn watchers(nodes: &[Expr<'_>]) -> Vec<Vec<Id>> {
    let mut uses = vec![Vec::new(); nodes.len()];
    for (id, &expr) in nodes.iter().enumerate() {
        match expr {
            Expr::Input => {}
            Expr::Neg(x) | Expr::Sqrt(x) | Expr::Abs(x) => uses[x].push(id),
            Expr::Choose(c, a, b) => {
                for i in [c, a, b] {
                    uses[i].push(id);
                }
            }
            Expr::Convert(_, _, x) => {
                uses[x].push(id);
                uses[id].push(id);
            }
            Expr::Binary(_, _, x, y) => {
                uses[x].push(id);
                uses[y].push(id);
            }
            Expr::Not(x) | Expr::IsNan(x) => {
                uses[id].push(id);
                uses[x].push(id);
            }
            Expr::And(x, y) | Expr::Le(x, y, _) | Expr::Eq(x, y) | Expr::FpEq(x, y) => {
                uses[id].push(id);
                uses[x].push(id);
                uses[y].push(id);
            }
        }
    }
    uses
}

#[derive(Clone)]
struct BoxState {
    values: Vec<Domain>,
    changed: Vec<Id>,
    conflict: bool,
}

impl BoxState {
    fn assign(&mut self, id: Id, truth: bool) {
        match self.values[id] {
            Domain::Bool(Some(v)) => self.conflict |= v != truth,
            Domain::Bool(None) => {
                self.values[id] = Domain::Bool(Some(truth));
                self.changed.push(id);
            }
            _ => {}
        }
    }

    fn restrict(&mut self, id: Id, mut range: Range) {
        let Domain::Number(f, old) = self.values[id] else {
            return;
        };
        if let Some(previous) = old {
            // Keep the first sign of zero. Propagation merges signed zeros
            // and switching between them would keep waking dependents.
            if previous.0.compare(range.0).is_some_and(|c| c.is_ge()) {
                range.0 = previous.0;
            }
            if previous.1.compare(range.1).is_some_and(|c| c.is_le()) {
                range.1 = previous.1;
            }
        }
        if range.0.compare(range.1).is_some_and(|c| c.is_gt()) {
            self.conflict = true;
        } else if old != Some(range) {
            self.values[id] = Domain::Number(f, Some(range));
            self.changed.push(id);
        }
    }

    // For nonnegative finite a and b, round(b - a) >= -a since
    // -a is exactly representable. Division by d >= 1 and rounding
    // preserve that lower bound, so adding a cannot give a negative
    // result. Each operation can use its own rounding mode.
    fn nonnegative_update(&self, nodes: &[Expr<'_>], a: Id, change: Id) -> bool {
        let Expr::Binary("fp.div", _, delta, d) = nodes[change] else {
            return false;
        };
        let Expr::Binary("fp.sub", _, b, base) = nodes[delta] else {
            return false;
        };
        base == a
            && [a, b].into_iter().all(|id| {
                self.values[id]
                    .range()
                    .is_some_and(|r| r.finite() && (!r.0.sign() || r.0.zero()))
            })
            && self.values[d]
                .range()
                .is_some_and(|r| r.finite() && r.0.rational() >= 1)
    }

    fn step(&mut self, id: Id, nodes: &[Expr<'_>]) {
        let truth = self.values[id].truth();
        match nodes[id] {
            Expr::Input => {}
            Expr::IsNan(x) => {
                if self.values[x].range().is_some() {
                    self.assign(id, false);
                } else if truth == Some(false) {
                    if let Some(f) = self.values[x].format() {
                        self.restrict(x, Range(Float::special(f, "-oo"), Float::special(f, "+oo")));
                    }
                }
            }
            Expr::Not(x) => {
                if let Some(b) = truth {
                    self.assign(x, !b);
                }
                if let Some(b) = self.values[x].truth() {
                    self.assign(id, !b);
                }
            }
            Expr::And(x, y) => {
                if truth == Some(true) {
                    self.assign(x, true);
                    self.assign(y, true);
                }
                let (a, b) = (self.values[x].truth(), self.values[y].truth());
                if a == Some(false) || b == Some(false) {
                    self.assign(id, false);
                }
                if a == Some(true) && b == Some(true) {
                    self.assign(id, true);
                }
            }
            Expr::Eq(x, y) | Expr::FpEq(x, y) if truth == Some(true) => {
                for (a, b) in [(x, y), (y, x)] {
                    if let Some(value) = self.values[a].truth() {
                        self.assign(b, value);
                    }
                    if let Some(range) = self.values[a].range() {
                        self.restrict(b, range);
                    }
                }
            }
            Expr::Eq(..) | Expr::FpEq(..) => {}
            Expr::Le(x, y, strict) => {
                let a = self.values[x].range();
                let b = self.values[y].range();
                if truth == Some(true) {
                    if let Some(Range(_, hi)) = b {
                        self.restrict(x, Range(Float::special(hi.format, "-oo"), hi));
                    }
                    if let Some(Range(lo, _)) = a {
                        self.restrict(y, Range(lo, Float::special(lo.format, "+oo")));
                    }
                }
                if let (Some(l), Some(r)) = (a, b) {
                    // Only ordered operands let a false comparison
                    // constrain the opposite direction.
                    if truth == Some(false) {
                        self.restrict(x, Range(r.0, l.1));
                        self.restrict(y, Range(r.0, l.1));
                    }
                    if l.1
                        .compare(r.0)
                        .is_some_and(|c| c.is_lt() || (!strict && c.is_eq()))
                    {
                        self.assign(id, true);
                    }
                    if l.0
                        .compare(r.1)
                        .is_some_and(|c| c.is_gt() || (strict && c.is_eq()))
                    {
                        self.assign(id, false);
                    }
                }
            }
            Expr::Choose(c, a, b) => {
                let value = match self.values[c].truth() {
                    Some(t) => self.values[if t { a } else { b }].range(),
                    None => self.values[a]
                        .range()
                        .zip(self.values[b].range())
                        .map(|(a, b)| {
                            Range(
                                if a.0.compare(b.0).unwrap().is_lt() {
                                    a.0
                                } else {
                                    b.0
                                },
                                if a.1.compare(b.1).unwrap().is_gt() {
                                    a.1
                                } else {
                                    b.1
                                },
                            )
                        }),
                };
                if let Some(range) = value {
                    self.restrict(id, range);
                }
            }
            Expr::Abs(x) => {
                if let Some(Range(a, b)) = self.values[x].range() {
                    let range = if !a.sign() {
                        Range(a, b)
                    } else if b.sign() {
                        Range(b.neg(), a.neg())
                    } else {
                        Range(
                            Float::special(a.format, "+zero"),
                            if a.neg().compare(b).unwrap().is_gt() {
                                a.neg()
                            } else {
                                b
                            },
                        )
                    };
                    self.restrict(id, range);
                }
            }
            Expr::Sqrt(x) => {
                if let Some(Range(lo, hi)) = self.values[x].range() {
                    if !lo.sign() || lo.zero() {
                        if let (Ok(a), Ok(b)) = (lo.sqrt(0), hi.sqrt(0)) {
                            self.restrict(id, Range(a, b));
                        }
                    }
                }
            }
            Expr::Neg(x) => {
                if let Some(Range(lo, hi)) = self.values[x].range() {
                    self.restrict(id, Range(hi.neg(), lo.neg()));
                }
            }
            Expr::Convert(f, m, x) => {
                // Binary32 to binary64 preserves every finite value exactly.
                // Round the interval endpoints outward when pulling it back.
                if let (Some(g), Some(Range(lo, hi))) =
                    (self.values[x].format(), self.values[id].range())
                {
                    if f.precision == 53 && g.precision == 24 {
                        if let (Ok(a), Ok(b)) = (lo.convert(g, 3), hi.convert(g, 2)) {
                            self.restrict(x, Range(a, b));
                        }
                    }
                }
                if let Some(Range(lo, hi)) = self.values[x].range() {
                    if let (Ok(a), Ok(b)) = (lo.convert(f, m), hi.convert(f, m)) {
                        self.restrict(id, Range(a, b));
                    }
                }
            }
            Expr::Binary(op, m, x, y) => {
                if let (Some(a), Some(b)) = (self.values[x].range(), self.values[y].range()) {
                    if let Some(mut out) = a.binary(op, m, b) {
                        // Retain the finite-rectangle checks above. The sign
                        // rule alone does not exclude exceptional operations.
                        if out.0.sign()
                            && ((op == "fp.mul" && normalized::same(nodes, x, y))
                                || (op == "fp.add"
                                    && (self.nonnegative_update(nodes, x, y)
                                        || self.nonnegative_update(nodes, y, x))))
                        {
                            out.0 = Float::special(out.0.format, "+zero");
                        }
                        self.restrict(id, out);
                    }
                }
            }
        }
    }
}

// Only a candidate. Numeric intervals do not distinguish signed zeros and
// some declarations may be unconstrained. The independent source evaluator
// must accept the printed assignments, including all definitions and guards.
fn witness(
    commands: &[&SExpr],
    names: &HashMap<&str, Id>,
    state: &BoxState,
    control: &CheckControl,
) -> Option<Outcome> {
    let mut model = HashMap::new();
    for command in commands {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        if !matches!(atom(head), Some("declare-fun" | "declare-const")) {
            continue;
        }
        let name = symbol(args.first()?).ok()?;
        let value = match state.values[*names.get(name)?] {
            Domain::Mode(mode) => Value::Rounding(mode.unwrap_or(0)),
            Domain::Bits(width, cast) => {
                let bits = cast
                    .and_then(|i| state.values[i].range())
                    .map_or(0, |r| r.0.bits);
                Value::Bits(width, Integer::from(bits))
            }
            Domain::Bool(truth) => Value::Boolean(truth.unwrap_or(false)),
            Domain::Number(f, range) => Value::Float(f, range.map_or(0, |r| r.0.bits)),
        };
        model.insert(name.to_owned(), value);
    }
    let text = super::super::printed_model(model);
    let checked = super::super::judge_flat(commands, &text, control).ok()?;
    Some(Outcome::Sat(text, Box::new(checked)))
}

fn next_up(x: Float) -> Float {
    let bits = if x.format.precision == 24 {
        u128::from(f32::from_bits(x.bits as u32).next_up().to_bits())
    } else {
        u128::from(f64::from_bits(x.bits as u64).next_up().to_bits())
    };
    Float { bits, ..x }
}

pub(crate) fn check(commands: &[&SExpr], parent: &CheckControl) -> Option<Outcome> {
    if commands.len() > 2048 {
        return None;
    }
    let control = parent.within_work(1 << 17);
    let graph = Graph::read(commands, &control)?;
    if graph.inputs.is_empty() || !graph.nodes.iter().any(|e| matches!(e, Expr::Binary(..))) {
        return None;
    }
    let uses = watchers(&graph.nodes);
    // Terms are inserted after their operands. Prefer earlier nodes so
    // both inputs of a shared expression can tighten before evaluation.
    use std::cmp::Reverse;
    let mut ready = std::collections::BinaryHeap::with_capacity(graph.nodes.len());
    let mut queued = vec![false; graph.nodes.len()];
    let mut initial = BoxState {
        values: graph.domains,
        changed: Vec::new(),
        conflict: false,
    };
    for &i in &graph.roots {
        initial.assign(i, true);
    }
    let mut pending = vec![(initial, 0)];
    let mut split = None;
    let mut shared = None;
    let mut propagate = |state: &mut BoxState, root: bool, split: &mut Option<Id>| -> Option<()> {
        // A child inherits its parent's fixed point except for the split.
        ready.clear();
        queued.fill(false);
        if root {
            for (id, expr) in graph.nodes.iter().enumerate() {
                if !matches!(expr, Expr::Input) {
                    ready.push(Reverse(id));
                    queued[id] = true;
                }
            }
        }
        while !state.conflict {
            for changed in state.changed.drain(..) {
                if split.is_none()
                    && graph.inputs.contains(&changed)
                    && state.values[changed]
                        .range()
                        .is_some_and(|r| r.finite() && r.0 != r.1)
                {
                    *split = Some(changed);
                }
                for &id in &uses[changed] {
                    if !queued[id] {
                        ready.push(Reverse(id));
                        queued[id] = true;
                    }
                }
            }
            let Some(Reverse(id)) = ready.pop() else {
                break;
            };
            control.poll().ok()?;
            queued[id] = false;
            state.step(id, &graph.nodes);
        }
        Some(())
    };
    while let Some((mut state, depth)) = pending.pop() {
        propagate(&mut state, depth == 0, &mut split)?;
        if depth == 0 && !state.conflict {
            if congruence::conflict(&graph.nodes, &mut state, &control)? {
                parent.poll().ok()?;
                return Some(Outcome::Unsat);
            }
            product::narrow(&graph.nodes, &mut state, &control)?;
            normalized::narrow(&graph.nodes, &mut state, &control)?;
            if !state.changed.is_empty() {
                propagate(&mut state, false, &mut split)?;
            }
        }
        if state.conflict {
            continue;
        }
        if depth == 0 {
            if graph.inputs.len() > 32 {
                return None;
            }
            // Try the nearest interior points of strict bounds in isolation.
            // Trial conflicts never prune a branch of the interval cover.
            let id = split?;
            let Range(lo, hi) = state.values[id].range()?;
            for point in [next_up(hi.neg()).neg(), next_up(lo)] {
                let mut trial = state.clone();
                trial.restrict(id, Range(point, point));
                propagate(&mut trial, false, &mut split)?;
                if !trial.conflict {
                    if let Some(model) = witness(commands, &graph.names, &trial, &control) {
                        parent.poll().ok()?;
                        return Some(model);
                    }
                }
            }
            // A rounded result reused by several operations can couple
            // their bounds more tightly than subdividing one input. Its
            // range excludes NaN. Cover every representable result,
            // including values that no input combination can produce.
            if graph.inputs.len() > 1 {
                let varies = |id: Id| {
                    state.values[id]
                        .range()
                        .is_some_and(|r| r.finite() && r.0.compare(r.1).is_some_and(|c| c.is_lt()))
                };
                let mut best = 1;
                for (id, node) in graph.nodes.iter().enumerate() {
                    control.poll().ok()?;
                    if let &Expr::Binary(_, _, x, y) = node {
                        if uses[id].len() > best && varies(x) && varies(y) && varies(id) {
                            best = uses[id].len();
                            shared = Some(id);
                        }
                    }
                }
            }
        }
        let count_values = graph.inputs.len() == 1 || shared.is_some();
        let max_depth = if count_values { 64 } else { 24 };
        if depth == max_depth {
            return None;
        }
        let id = shared.or(split)?;
        let range = state.values[id].range()?;
        let (a, b) = if count_values {
            range.split_values()?
        } else {
            range.bisect()?
        };
        let mut other = state.clone();
        state.restrict(id, a);
        other.restrict(id, b);
        pending.push((other, depth + 1));
        pending.push((state, depth + 1));
    }
    parent.poll().ok()?;
    Some(Outcome::Unsat)
}
