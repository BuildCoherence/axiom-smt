//! Propagation-based local search over a lowered bit-vector problem (Niemetz, Preiner and Biere,
//! "Propagation based local search for bit-precise reasoning", FMSD 2017).
//!
//! An assignment to the free constants starts at zero. Each move takes an unsatisfied assertion
//! and propagates its target value `true` down one path to a free constant: at each node it
//! prefers an essential operand, one whose current value alone keeps the node off its target,
//! and asks that operand for an inverse value, which reaches the target with the other operands
//! fixed, or else for a consistent value, which reaches it under some value of the others. The
//! constant takes the value the path delivers and every node above it is evaluated again.
//!
//! The search only proposes. Its evaluator is not trusted: SAT stands only when the original
//! evaluator finds every assertion true on the free constants' values.

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{BvComparison, BvKind, BvOverflow, BvProblem, IrId, IrKind};
use crate::term::Operator;

/// The widest node the search evaluates; a wider one leaves the problem to the other procedures.
const MAX_WIDTH: u32 = 64;
/// Moves between control polls.
const POLL_MOVES: u64 = 64;
/// Moves without a new fewest count of unsatisfied roots after which the search gives up.
const STALL_MOVES: u64 = 1 << 10;
/// Per mille chance to propagate into an essential operand when one exists.
const ESSENTIAL_PER_MILLE: u64 = 990;
/// Per mille chance to take an inverse value when the chosen operand has one.
const INVERSE_PER_MILLE: u64 = 990;
/// Per mille chance that an `ite` whose disabled branch already holds the target flips its
/// condition rather than propagating into the enabled branch.
const ITE_FLIP_PER_MILLE: u64 = 500;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Op {
    Input,
    Const,
    // Boolean connectives over width-1 values.
    Not,
    And,
    Or,
    Xor,
    Implies,
    // Any width.
    Ite,
    Equal,
    Distinct,
    // Bit-vector operations.
    BvNot,
    Negate,
    BvAnd,
    BvOr,
    BvXor,
    Nand,
    Nor,
    Xnor,
    Add,
    Sub,
    Mul,
    Udiv,
    Urem,
    Sdiv,
    Srem,
    Smod,
    Shl,
    Lshr,
    Ashr,
    Concat,
    Extract(u32),
    ZeroExtend,
    SignExtend,
    Repeat(u32),
    RotateLeft(u32),
    RotateRight(u32),
    Comp,
    Compare(BvComparison),
    Overflow(BvOverflow),
    BitSelect(u32),
}

/// Why the search cannot run on a problem.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Refusal {
    Width,
    Operator,
    Order,
}

/// The outcome of a bounded search.
pub(crate) enum Outcome {
    /// Every assertion evaluates true; the value of every node, by its position in the problem.
    Found(Vec<u64>),
    /// The budget ran out first.
    Exhausted,
}

struct Graph {
    ops: Vec<Op>,
    widths: Vec<u32>,
    arg_start: Vec<u32>,
    args: Vec<u32>,
    parent_start: Vec<u32>,
    parents: Vec<u32>,
    roots: Vec<u32>,
}

impl Graph {
    fn args(&self, node: usize) -> &[u32] {
        &self.args[self.arg_start[node] as usize..self.arg_start[node + 1] as usize]
    }
}

fn mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

fn sign_bit(width: u32) -> u64 {
    1u64 << (width - 1)
}

fn to_signed(value: u64, width: u32) -> i128 {
    if value & sign_bit(width) != 0 {
        value as i128 - (1i128 << width)
    } else {
        value as i128
    }
}

fn operator(kind: IrKind, arguments: usize) -> Option<Op> {
    Some(match kind {
        IrKind::Ground(operator) => match operator {
            Operator::Apply(_) if arguments == 0 => Op::Input,
            Operator::BoolConst(_) => Op::Const,
            Operator::Not => Op::Not,
            Operator::And => Op::And,
            Operator::Or => Op::Or,
            Operator::Xor => Op::Xor,
            Operator::Implies if arguments == 2 => Op::Implies,
            Operator::Ite if arguments == 3 => Op::Ite,
            Operator::Equal if arguments >= 2 => Op::Equal,
            Operator::Distinct if arguments >= 2 => Op::Distinct,
            _ => return None,
        },
        IrKind::BitVector(kind) => match kind {
            BvKind::Constant(_) => Op::Const,
            BvKind::Add => Op::Add,
            BvKind::Subtract => Op::Sub,
            BvKind::Multiply => Op::Mul,
            BvKind::Not => Op::BvNot,
            BvKind::And => Op::BvAnd,
            BvKind::Or => Op::BvOr,
            BvKind::Xor => Op::BvXor,
            BvKind::Nand => Op::Nand,
            BvKind::Nor => Op::Nor,
            BvKind::Xnor => Op::Xnor,
            BvKind::Comp => Op::Comp,
            BvKind::Concat => Op::Concat,
            BvKind::Extract(_, low) => Op::Extract(low),
            BvKind::Repeat(count) => Op::Repeat(count),
            BvKind::ZeroExtend(_) => Op::ZeroExtend,
            BvKind::SignExtend(_) => Op::SignExtend,
            BvKind::RotateLeft(count) => Op::RotateLeft(count),
            BvKind::RotateRight(count) => Op::RotateRight(count),
            BvKind::Shl => Op::Shl,
            BvKind::LShr => Op::Lshr,
            BvKind::AShr => Op::Ashr,
            BvKind::Udiv => Op::Udiv,
            BvKind::Urem => Op::Urem,
            BvKind::Sdiv => Op::Sdiv,
            BvKind::Srem => Op::Srem,
            BvKind::Smod => Op::Smod,
            BvKind::Negate => Op::Negate,
            BvKind::Compare(comparison) => Op::Compare(comparison),
            BvKind::Overflow(overflow) => Op::Overflow(overflow),
            BvKind::BitSelect(index) => Op::BitSelect(index),
        },
        _ => return None,
    })
}

fn arity_fits(op: Op, arguments: usize) -> bool {
    match op {
        Op::Input | Op::Const => arguments == 0,
        Op::Not
        | Op::BvNot
        | Op::Negate
        | Op::Extract(_)
        | Op::ZeroExtend
        | Op::SignExtend
        | Op::Repeat(_)
        | Op::RotateLeft(_)
        | Op::RotateRight(_)
        | Op::BitSelect(_) => arguments == 1,
        Op::Overflow(BvOverflow::Nego) => arguments == 1,
        Op::And | Op::Or | Op::Xor | Op::Equal | Op::Distinct => arguments >= 1,
        Op::Ite => arguments == 3,
        _ => arguments == 2,
    }
}

fn build(
    problem: &BvProblem,
    control: &CheckControl,
) -> Result<Result<Graph, Refusal>, StopReason> {
    let nodes = problem.nodes();
    let mut index: FxHashMap<IrId, u32> = FxHashMap::default();
    let mut ops = Vec::with_capacity(nodes.len());
    let mut widths = Vec::with_capacity(nodes.len());
    let mut arg_start = Vec::with_capacity(nodes.len() + 1);
    let mut args = Vec::new();
    let mut counts = vec![0u32; nodes.len() + 1];
    arg_start.push(0u32);
    for (position, node) in nodes.iter().enumerate() {
        if position % 4096 == 0 {
            control.poll()?;
        }
        let width = node.width.map_or(1, |width| width.get());
        if width > MAX_WIDTH {
            return Ok(Err(Refusal::Width));
        }
        let Some(op) = operator(node.kind, node.arguments.len()) else {
            return Ok(Err(Refusal::Operator));
        };
        if !arity_fits(op, node.arguments.len()) {
            return Ok(Err(Refusal::Operator));
        }
        for argument in node.arguments.iter() {
            let Some(&child) = index.get(argument) else {
                return Ok(Err(Refusal::Order));
            };
            args.push(child);
            counts[child as usize] += 1;
        }
        if index.insert(node.id, position as u32).is_some() {
            return Ok(Err(Refusal::Order));
        }
        ops.push(op);
        widths.push(width);
        arg_start.push(args.len() as u32);
    }
    let mut parent_start = Vec::with_capacity(nodes.len() + 1);
    let mut total = 0u32;
    for &count in &counts[..nodes.len()] {
        parent_start.push(total);
        total += count;
    }
    parent_start.push(total);
    let mut fill = parent_start.clone();
    let mut parents = vec![0u32; total as usize];
    for node in 0..nodes.len() {
        for &child in &args[arg_start[node] as usize..arg_start[node + 1] as usize] {
            parents[fill[child as usize] as usize] = node as u32;
            fill[child as usize] += 1;
        }
    }
    let mut roots = Vec::new();
    let mut seen = vec![false; nodes.len()];
    for root in problem.roots() {
        let Some(&position) = index.get(&root.node) else {
            return Ok(Err(Refusal::Order));
        };
        if !std::mem::replace(&mut seen[position as usize], true) {
            roots.push(position);
        }
    }
    Ok(Ok(Graph {
        ops,
        widths,
        arg_start,
        args,
        parent_start,
        parents,
        roots,
    }))
}

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            0
        } else {
            self.next() % bound
        }
    }

    fn per_mille(&mut self, chance: u64) -> bool {
        self.below(1000) < chance
    }

    /// A uniform value in `low..=high`.
    fn range(&mut self, low: u64, high: u64) -> u64 {
        debug_assert!(low <= high);
        let span = high - low;
        if span == u64::MAX {
            self.next()
        } else {
            low + self.below(span + 1)
        }
    }

    fn word(&mut self, width: u32) -> u64 {
        self.next() & mask(width)
    }
}

fn udiv(a: u64, b: u64, width: u32) -> u64 {
    if b == 0 {
        mask(width)
    } else {
        a / b
    }
}

fn urem(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        a % b
    }
}

fn negate(value: u64, width: u32) -> u64 {
    value.wrapping_neg() & mask(width)
}

fn signed_parts(a: u64, b: u64, width: u32) -> (bool, bool, u64, u64) {
    let sa = a & sign_bit(width) != 0;
    let sb = b & sign_bit(width) != 0;
    let ma = if sa { negate(a, width) } else { a };
    let mb = if sb { negate(b, width) } else { b };
    (sa, sb, ma, mb)
}

fn evaluate(op: Op, width: u32, argument_widths: &[u32], values: &[u64]) -> u64 {
    let m = mask(width);
    let a = values.first().copied().unwrap_or(0);
    let b = values.get(1).copied().unwrap_or(0);
    match op {
        Op::Input | Op::Const => unreachable!("leaves are not evaluated"),
        Op::Not => a ^ 1,
        Op::And => values.iter().all(|&v| v == 1) as u64,
        Op::Or => values.contains(&1) as u64,
        Op::Xor => values.iter().fold(0, |acc, &v| acc ^ v),
        Op::Implies => ((a == 0) || (b == 1)) as u64,
        Op::Ite => {
            if a == 1 {
                b
            } else {
                values[2]
            }
        }
        Op::Equal => values.windows(2).all(|pair| pair[0] == pair[1]) as u64,
        Op::Distinct => {
            for i in 0..values.len() {
                for j in i + 1..values.len() {
                    if values[i] == values[j] {
                        return 0;
                    }
                }
            }
            1
        }
        Op::BvNot => !a & m,
        Op::Negate => negate(a, width),
        Op::BvAnd => a & b,
        Op::BvOr => a | b,
        Op::BvXor => a ^ b,
        Op::Nand => !(a & b) & m,
        Op::Nor => !(a | b) & m,
        Op::Xnor => !(a ^ b) & m,
        Op::Add => a.wrapping_add(b) & m,
        Op::Sub => a.wrapping_sub(b) & m,
        Op::Mul => a.wrapping_mul(b) & m,
        Op::Udiv => udiv(a, b, width),
        Op::Urem => urem(a, b),
        Op::Sdiv => {
            let (sa, sb, ma, mb) = signed_parts(a, b, width);
            let q = udiv(ma, mb, width);
            if sa != sb {
                negate(q, width)
            } else {
                q
            }
        }
        Op::Srem => {
            let (sa, _, ma, mb) = signed_parts(a, b, width);
            let r = urem(ma, mb);
            if sa {
                negate(r, width)
            } else {
                r
            }
        }
        Op::Smod => {
            let (sa, sb, ma, mb) = signed_parts(a, b, width);
            let u = urem(ma, mb);
            if u == 0 || (!sa && !sb) {
                u
            } else if sa && !sb {
                negate(u, width).wrapping_add(b) & m
            } else if !sa && sb {
                u.wrapping_add(b) & m
            } else {
                negate(u, width)
            }
        }
        Op::Shl => {
            if b >= u64::from(width) {
                0
            } else {
                (a << b) & m
            }
        }
        Op::Lshr => {
            if b >= u64::from(width) {
                0
            } else {
                a >> b
            }
        }
        Op::Ashr => {
            let negative = a & sign_bit(width) != 0;
            if b >= u64::from(width) {
                if negative {
                    m
                } else {
                    0
                }
            } else if negative {
                ((a >> b) | !(m >> b)) & m
            } else {
                a >> b
            }
        }
        Op::Concat => (a << argument_widths[1]) | b,
        Op::Extract(low) => (a >> low) & m,
        Op::ZeroExtend => a,
        Op::SignExtend => {
            let inner = argument_widths[0];
            if a & sign_bit(inner) != 0 {
                (a | !mask(inner)) & m
            } else {
                a
            }
        }
        Op::Repeat(count) => {
            let inner = argument_widths[0];
            let mut result = 0u64;
            for _ in 0..count {
                result = (result << inner) | a;
            }
            result & m
        }
        Op::RotateLeft(count) => {
            let shift = count % width;
            if shift == 0 {
                a
            } else {
                ((a << shift) | (a >> (width - shift))) & m
            }
        }
        Op::RotateRight(count) => {
            let shift = count % width;
            if shift == 0 {
                a
            } else {
                ((a >> shift) | (a << (width - shift))) & m
            }
        }
        Op::Comp => (a == b) as u64,
        Op::Compare(comparison) => {
            let inner = argument_widths[0];
            let (ua, ub) = match comparison {
                BvComparison::Slt | BvComparison::Sle | BvComparison::Sgt | BvComparison::Sge => {
                    (a ^ sign_bit(inner), b ^ sign_bit(inner))
                }
                _ => (a, b),
            };
            (match comparison {
                BvComparison::Ult | BvComparison::Slt => ua < ub,
                BvComparison::Ule | BvComparison::Sle => ua <= ub,
                BvComparison::Ugt | BvComparison::Sgt => ua > ub,
                BvComparison::Uge | BvComparison::Sge => ua >= ub,
            }) as u64
        }
        Op::Overflow(overflow) => {
            let inner = argument_widths[0];
            let (ia, ib) = (to_signed(a, inner), to_signed(b, inner));
            let (min, max) = (-(1i128 << (inner - 1)), (1i128 << (inner - 1)) - 1);
            let unsigned_max = mask(inner) as u128;
            (match overflow {
                BvOverflow::Nego => ia == min,
                BvOverflow::Uaddo => a as u128 + b as u128 > unsigned_max,
                BvOverflow::Saddo => {
                    let sum = ia + ib;
                    sum < min || sum > max
                }
                BvOverflow::Usubo => a < b,
                BvOverflow::Ssubo => {
                    let difference = ia - ib;
                    difference < min || difference > max
                }
                BvOverflow::Umulo => a as u128 * b as u128 > unsigned_max,
                BvOverflow::Smulo => {
                    let product = ia * ib;
                    product < min || product > max
                }
                BvOverflow::Sdivo => ia == min && ib == -1,
            }) as u64
        }
        Op::BitSelect(index) => (a >> index) & 1,
    }
}

/// The multiplicative inverse of an odd value modulo `2^64`.
fn odd_inverse(value: u64) -> u64 {
    let mut inverse = value;
    for _ in 0..6 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(value.wrapping_mul(inverse)));
    }
    inverse
}

struct Search<'a> {
    graph: &'a Graph,
    values: Vec<u64>,
    /// Unsatisfied roots and each root's position among them.
    unsatisfied: Vec<u32>,
    slot: Vec<u32>,
    is_root: Vec<bool>,
    queued: Vec<bool>,
    heap: std::collections::BinaryHeap<std::cmp::Reverse<u32>>,
    scratch: Vec<u64>,
    widths_scratch: Vec<u32>,
    random: Random,
}

const NO_SLOT: u32 = u32::MAX;

impl<'a> Search<'a> {
    fn new(graph: &'a Graph, problem: &BvProblem) -> Self {
        let count = graph.ops.len();
        let mut values = vec![0u64; count];
        let nodes = problem.nodes();
        for node in 0..count {
            values[node] = match graph.ops[node] {
                Op::Input => 0,
                Op::Const => match nodes[node].kind {
                    IrKind::Ground(Operator::BoolConst(value)) => value as u64,
                    _ => nodes[node].constant.as_ref().map_or(0, |bits| {
                        bits.iter()
                            .enumerate()
                            .fold(0u64, |acc, (i, &bit)| acc | ((bit as u64) << i))
                    }),
                },
                op => {
                    let mut argument_values = Vec::new();
                    let mut argument_widths = Vec::new();
                    for &child in graph.args(node) {
                        argument_values.push(values[child as usize]);
                        argument_widths.push(graph.widths[child as usize]);
                    }
                    evaluate(op, graph.widths[node], &argument_widths, &argument_values)
                }
            };
        }
        let mut is_root = vec![false; count];
        for &root in &graph.roots {
            is_root[root as usize] = true;
        }
        let mut search = Self {
            graph,
            values,
            unsatisfied: Vec::new(),
            slot: vec![NO_SLOT; count],
            is_root,
            queued: vec![false; count],
            heap: std::collections::BinaryHeap::new(),
            scratch: Vec::new(),
            widths_scratch: Vec::new(),
            random: Random(0x9E37_79B9_7F4A_7C15),
        };
        for &root in &graph.roots {
            if search.values[root as usize] == 0 {
                search.mark_unsatisfied(root);
            }
        }
        search
    }

    fn mark_unsatisfied(&mut self, root: u32) {
        if self.slot[root as usize] == NO_SLOT {
            self.slot[root as usize] = self.unsatisfied.len() as u32;
            self.unsatisfied.push(root);
        }
    }

    fn mark_satisfied(&mut self, root: u32) {
        let position = self.slot[root as usize];
        if position == NO_SLOT {
            return;
        }
        let last = self
            .unsatisfied
            .pop()
            .expect("an unsatisfied root is listed");
        if last != root {
            self.unsatisfied[position as usize] = last;
            self.slot[last as usize] = position;
        }
        self.slot[root as usize] = NO_SLOT;
    }

    fn recompute(&mut self, node: usize) -> u64 {
        self.scratch.clear();
        self.widths_scratch.clear();
        for &child in self.graph.args(node) {
            self.scratch.push(self.values[child as usize]);
            self.widths_scratch.push(self.graph.widths[child as usize]);
        }
        evaluate(
            self.graph.ops[node],
            self.graph.widths[node],
            &self.widths_scratch,
            &self.scratch,
        )
    }

    /// Sets an input and evaluates every node above it again; returns the evaluations spent.
    fn assign(&mut self, input: usize, value: u64) -> u64 {
        self.values[input] = value;
        let mut work = 1;
        self.enqueue_parents(input);
        if self.is_root[input] {
            self.root_changed(input);
        }
        while let Some(std::cmp::Reverse(node)) = self.heap.pop() {
            let node = node as usize;
            self.queued[node] = false;
            work += 1;
            let value = self.recompute(node);
            if value != self.values[node] {
                self.values[node] = value;
                self.enqueue_parents(node);
                if self.is_root[node] {
                    self.root_changed(node);
                }
            }
        }
        work
    }

    fn enqueue_parents(&mut self, node: usize) {
        for index in self.graph.parent_start[node]..self.graph.parent_start[node + 1] {
            let parent = self.graph.parents[index as usize];
            if !self.queued[parent as usize] {
                self.queued[parent as usize] = true;
                self.heap.push(std::cmp::Reverse(parent));
            }
        }
    }

    fn root_changed(&mut self, root: usize) {
        if self.values[root] == 1 {
            self.mark_satisfied(root as u32);
        } else {
            self.mark_unsatisfied(root as u32);
        }
    }

    fn is_const(&self, node: u32) -> bool {
        self.graph.ops[node as usize] == Op::Const
    }

    /// One move: the input a path from an unsatisfied root reaches and the value it should take.
    fn select_move(&mut self) -> Option<(usize, u64)> {
        let root = self.unsatisfied[self.random.below(self.unsatisfied.len() as u64) as usize];
        let mut node = root as usize;
        let mut target = 1u64;
        for _ in 0..=self.graph.ops.len() {
            match self.graph.ops[node] {
                Op::Input => return Some((node, target)),
                Op::Const => return None,
                _ => {}
            }
            let (child, value) = self.propagate(node, target)?;
            node = child;
            target = value;
        }
        None
    }

    /// The operand of `node` to change and the value it should take toward `target`.
    fn propagate(&mut self, node: usize, target: u64) -> Option<(usize, u64)> {
        let op = self.graph.ops[node];
        let width = self.graph.widths[node];
        let args = self.graph.args(node);
        match op {
            Op::Not => Some((args[0] as usize, target ^ 1)),
            Op::And | Op::Or => {
                // And toward true and Or toward false need every operand at the target: each
                // operand off it is essential. The other way one operand suffices.
                let all_needed = (op == Op::And) == (target == 1);
                let candidates: Vec<u32> = args
                    .iter()
                    .copied()
                    .filter(|&child| !self.is_const(child))
                    .filter(|&child| !all_needed || self.values[child as usize] != target)
                    .filter(|&child| all_needed || self.values[child as usize] != target)
                    .collect();
                let child = *self.choose(&candidates)?;
                Some((child as usize, target))
            }
            Op::Xor => {
                let candidates: Vec<u32> = args
                    .iter()
                    .copied()
                    .filter(|&child| !self.is_const(child))
                    .collect();
                let child = *self.choose(&candidates)?;
                Some((child as usize, self.values[child as usize] ^ 1))
            }
            Op::Implies => {
                let (a, b) = (args[0], args[1]);
                // True needs `a` false or `b` true; false needs `a` true and `b` false.
                let mut options = Vec::new();
                if target == 1 {
                    if !self.is_const(a) {
                        options.push((a, 0));
                    }
                    if !self.is_const(b) {
                        options.push((b, 1));
                    }
                } else {
                    if !self.is_const(a) && self.values[a as usize] != 1 {
                        options.push((a, 1));
                    }
                    if !self.is_const(b) && self.values[b as usize] != 0 {
                        options.push((b, 0));
                    }
                }
                let &(child, value) = self.choose(&options)?;
                Some((child as usize, value))
            }
            Op::Ite => self.propagate_ite(args, target),
            Op::Equal => self.propagate_equal(args, target),
            Op::Distinct => self.propagate_distinct(args, target),
            Op::BitSelect(index) => {
                let child = args[0];
                if self.is_const(child) {
                    return None;
                }
                let current = self.values[child as usize];
                Some((
                    child as usize,
                    (current & !(1 << index)) | (target << index),
                ))
            }
            Op::BvNot | Op::Negate | Op::Extract(_) | Op::ZeroExtend | Op::SignExtend => {
                let child = args[0];
                if self.is_const(child) {
                    return None;
                }
                let inner = self.graph.widths[child as usize];
                let value =
                    self.unary_value(op, width, inner, self.values[child as usize], target)?;
                Some((child as usize, value))
            }
            Op::Repeat(_)
            | Op::RotateLeft(_)
            | Op::RotateRight(_)
            | Op::Overflow(BvOverflow::Nego) => {
                let child = args[0];
                if self.is_const(child) {
                    return None;
                }
                let inner = self.graph.widths[child as usize];
                let value =
                    self.unary_value(op, width, inner, self.values[child as usize], target)?;
                Some((child as usize, value))
            }
            _ => self.propagate_binary(node, op, args, target),
        }
    }

    fn choose<'b, T>(&mut self, items: &'b [T]) -> Option<&'b T> {
        if items.is_empty() {
            None
        } else {
            Some(&items[self.random.below(items.len() as u64) as usize])
        }
    }

    fn propagate_ite(&mut self, args: &[u32], target: u64) -> Option<(usize, u64)> {
        let (condition, then, otherwise) = (args[0], args[1], args[2]);
        let enabled = if self.values[condition as usize] == 1 {
            then
        } else {
            otherwise
        };
        let disabled = if enabled == then { otherwise } else { then };
        let flip = !self.is_const(condition);
        let into = !self.is_const(enabled);
        let disabled_fits = self.values[disabled as usize] == target;
        if flip && disabled_fits && (!into || self.random.per_mille(ITE_FLIP_PER_MILLE)) {
            return Some((condition as usize, self.values[condition as usize] ^ 1));
        }
        if into {
            return Some((enabled as usize, target));
        }
        if flip {
            return Some((condition as usize, self.values[condition as usize] ^ 1));
        }
        None
    }

    fn propagate_equal(&mut self, args: &[u32], target: u64) -> Option<(usize, u64)> {
        let width = self.graph.widths[args[0] as usize];
        let free: Vec<u32> = args
            .iter()
            .copied()
            .filter(|&child| !self.is_const(child))
            .collect();
        let child = *self.choose(&free)?;
        let others: Vec<u64> = args
            .iter()
            .copied()
            .filter(|&other| other != child)
            .map(|other| self.values[other as usize])
            .collect();
        if target == 1 {
            // Prefer the value of a constant operand, which the others must meet anyway.
            let constant = args
                .iter()
                .copied()
                .find(|&other| other != child && self.is_const(other))
                .map(|other| self.values[other as usize]);
            let value = match constant {
                Some(value) => value,
                None => *self.choose(&others)?,
            };
            Some((child as usize, value))
        } else {
            let value = self.different(width, &others)?;
            Some((child as usize, value))
        }
    }

    fn propagate_distinct(&mut self, args: &[u32], target: u64) -> Option<(usize, u64)> {
        let width = self.graph.widths[args[0] as usize];
        if target == 1 {
            let mut clashing = Vec::new();
            for (i, &left) in args.iter().enumerate() {
                for &right in &args[i + 1..] {
                    if self.values[left as usize] == self.values[right as usize] {
                        for side in [left, right] {
                            if !self.is_const(side) {
                                clashing.push(side);
                            }
                        }
                    }
                }
            }
            let child = *self.choose(&clashing)?;
            let others: Vec<u64> = args
                .iter()
                .copied()
                .filter(|&other| other != child)
                .map(|other| self.values[other as usize])
                .collect();
            let value = self.different(width, &others)?;
            Some((child as usize, value))
        } else {
            let free: Vec<u32> = args
                .iter()
                .copied()
                .filter(|&child| !self.is_const(child))
                .collect();
            let child = *self.choose(&free)?;
            let others: Vec<u64> = args
                .iter()
                .copied()
                .filter(|&other| other != child)
                .map(|other| self.values[other as usize])
                .collect();
            Some((child as usize, *self.choose(&others)?))
        }
    }

    /// A value of `width` bits equal to none of `others`, when one is found.
    fn different(&mut self, width: u32, others: &[u64]) -> Option<u64> {
        for _ in 0..16 {
            let value = self.random.word(width);
            if !others.contains(&value) {
                return Some(value);
            }
        }
        (0..=mask(width).min(others.len() as u64 + 1)).find(|value| !others.contains(value))
    }

    /// The operand value for a unary operation toward `target`, from its current value.
    fn unary_value(
        &mut self,
        op: Op,
        width: u32,
        inner: u32,
        current: u64,
        target: u64,
    ) -> Option<u64> {
        let m = mask(inner);
        match op {
            Op::BvNot => Some(!target & m),
            Op::Negate => Some(negate(target, inner)),
            Op::Extract(low) => {
                // The bits outside the field keep their values half the time, else turn random,
                // all zero or all one.
                let field = mask(width) << low;
                let rest = match self.random.below(8) {
                    0..=3 => current,
                    4 | 5 => self.random.word(inner),
                    6 => 0,
                    _ => m,
                };
                Some(((rest & !field) | (target << low)) & m)
            }
            Op::ZeroExtend => {
                if target & !m != 0 {
                    return None;
                }
                Some(target)
            }
            Op::SignExtend => {
                let low = target & m;
                let extended = evaluate(Op::SignExtend, width, &[inner], &[low]);
                if extended != target {
                    return None;
                }
                Some(low)
            }
            Op::Repeat(_) => {
                let low = target & m;
                if evaluate(op, width, &[inner], &[low]) != target {
                    return None;
                }
                Some(low)
            }
            Op::RotateLeft(count) => {
                Some(evaluate(Op::RotateRight(count), width, &[inner], &[target]))
            }
            Op::RotateRight(count) => {
                Some(evaluate(Op::RotateLeft(count), width, &[inner], &[target]))
            }
            Op::Overflow(BvOverflow::Nego) => {
                let minimum = sign_bit(inner);
                if target == 1 {
                    Some(minimum)
                } else {
                    let value = self.random.word(inner);
                    Some(if value == minimum { 0 } else { value })
                }
            }
            _ => None,
        }
    }

    fn propagate_binary(
        &mut self,
        node: usize,
        op: Op,
        args: &[u32],
        target: u64,
    ) -> Option<(usize, u64)> {
        let (left, right) = (args[0], args[1]);
        let free = [!self.is_const(left), !self.is_const(right)];
        if !free[0] && !free[1] {
            return None;
        }
        let width = self.graph.widths[node];
        let inners = [
            self.graph.widths[left as usize],
            self.graph.widths[right as usize],
        ];
        let values = [self.values[left as usize], self.values[right as usize]];
        // An operand is essential when the other one alone cannot reach the target.
        let invertible = [
            free[0]
                && self
                    .inverse(op, width, inners[0], 0, values[1], values[0], target, true)
                    .is_some(),
            free[1]
                && self
                    .inverse(op, width, inners[1], 1, values[0], values[1], target, true)
                    .is_some(),
        ];
        let essential: Vec<usize> = (0..2)
            .filter(|&position| free[position] && !invertible[1 - position])
            .collect();
        let single = free[0] != free[1];
        let position = if single {
            usize::from(free[1])
        } else if !essential.is_empty() && self.random.per_mille(ESSENTIAL_PER_MILLE) {
            *self.choose(&essential)?
        } else {
            let candidates: Vec<usize> = (0..2).filter(|&position| free[position]).collect();
            *self.choose(&candidates)?
        };
        let child = args[position] as usize;
        let other = values[1 - position];
        let current = values[position];
        let inner = inners[position];
        let value = if invertible[position] && (single || self.random.per_mille(INVERSE_PER_MILLE))
        {
            self.inverse(op, width, inner, position, other, current, target, false)
        } else {
            None
        };
        let value = match value {
            Some(value) => value,
            None => self.consistent(op, width, inner, position, current, target)?,
        };
        Some((child, value))
    }

    /// A value `x` for operand `position` such that the operation of `x` and `other` is `target`;
    /// `probe` only asks whether one exists.
    #[allow(clippy::too_many_arguments)]
    fn inverse(
        &mut self,
        op: Op,
        width: u32,
        inner: u32,
        position: usize,
        other: u64,
        current: u64,
        target: u64,
        probe: bool,
    ) -> Option<u64> {
        let m = mask(inner);
        let s = other;
        let t = target;
        let value = match op {
            Op::Add => t.wrapping_sub(s) & m,
            Op::Sub => {
                if position == 0 {
                    t.wrapping_add(s) & m
                } else {
                    s.wrapping_sub(t) & m
                }
            }
            Op::BvXor => t ^ s,
            Op::Xnor => !(t ^ s) & m,
            Op::BvAnd | Op::Nand => {
                let t = if op == Op::Nand { !t & m } else { t };
                if t & s != t {
                    return None;
                }
                if probe {
                    return Some(0);
                }
                (t | (self.random.word(inner) & !s)) & m
            }
            Op::BvOr | Op::Nor => {
                let t = if op == Op::Nor { !t & m } else { t };
                if s & t != s {
                    return None;
                }
                if probe {
                    return Some(0);
                }
                ((t & !s) | (self.random.word(inner) & s)) & m
            }
            Op::Mul => {
                if s == 0 {
                    if t != 0 {
                        return None;
                    }
                    if probe {
                        return Some(0);
                    }
                    self.random.word(inner)
                } else {
                    let shift = s.trailing_zeros();
                    if t != 0 && t.trailing_zeros() < shift {
                        return None;
                    }
                    if probe {
                        return Some(0);
                    }
                    let odd = s >> shift;
                    let low = ((t >> shift).wrapping_mul(odd_inverse(odd))) & mask(inner - shift);
                    let high = if shift == 0 {
                        0
                    } else {
                        self.random.word(shift) << (inner - shift)
                    };
                    (low | high) & m
                }
            }
            Op::Concat => {
                let low_width = if position == 0 { width - inner } else { inner };
                if position == 0 {
                    if t & mask(low_width) != s {
                        return None;
                    }
                    t >> low_width
                } else {
                    if t >> low_width != s {
                        return None;
                    }
                    t & mask(low_width)
                }
            }
            Op::Comp => {
                if t == 1 {
                    s
                } else {
                    let others = [s];
                    self.different(inner, &others)?
                }
            }
            Op::Compare(comparison) => {
                self.compare_inverse(comparison, inner, position, s, t, probe)?
            }
            Op::Shl | Op::Lshr | Op::Ashr => {
                if position == 0 {
                    self.shift_value_inverse(op, inner, s, t, probe)?
                } else {
                    self.shift_amount_inverse(op, inner, s, t)?
                }
            }
            Op::Udiv => {
                if position == 0 {
                    // x / s = t.
                    if s == 0 {
                        if t != m {
                            return None;
                        }
                        if probe {
                            return Some(0);
                        }
                        self.random.word(inner)
                    } else {
                        let low = (t as u128) * (s as u128);
                        if low > m as u128 {
                            return None;
                        }
                        let high = (low + s as u128 - 1).min(m as u128);
                        if probe {
                            return Some(0);
                        }
                        if self.random.per_mille(500) {
                            low as u64
                        } else {
                            self.random.range(low as u64, high as u64)
                        }
                    }
                } else {
                    // s / x = t.
                    if t == m {
                        // x = 0 always works; x = 1 works when s is all ones.
                        0
                    } else if t == 0 {
                        if s == m {
                            return None;
                        }
                        if probe {
                            return Some(0);
                        }
                        self.random.range(s + 1, m)
                    } else {
                        let x = s / t;
                        if x == 0 || s / x != t {
                            return None;
                        }
                        x
                    }
                }
            }
            Op::Urem => {
                if position == 0 {
                    // x % s = t.
                    if s == 0 {
                        t
                    } else {
                        if t >= s {
                            return None;
                        }
                        if probe {
                            return Some(0);
                        }
                        let steps = (m - t) / s;
                        t + self.random.range(0, steps) * s
                    }
                } else {
                    // s % x = t.
                    if t == s {
                        if probe {
                            return Some(0);
                        }
                        if s == m || self.random.per_mille(500) {
                            0
                        } else {
                            self.random.range(s + 1, m)
                        }
                    } else if t > s {
                        return None;
                    } else {
                        let difference = s - t;
                        if difference > t {
                            difference
                        } else {
                            return None;
                        }
                    }
                }
            }
            _ => return None,
        };
        if probe {
            return Some(value);
        }
        let _ = current;
        Some(value)
    }

    fn compare_inverse(
        &mut self,
        comparison: BvComparison,
        inner: u32,
        position: usize,
        s: u64,
        t: u64,
        probe: bool,
    ) -> Option<u64> {
        let signed = matches!(
            comparison,
            BvComparison::Slt | BvComparison::Sle | BvComparison::Sgt | BvComparison::Sge
        );
        let bias = if signed { sign_bit(inner) } else { 0 };
        let m = mask(inner);
        // Normalise to `left < right` or `left <= right` with `x` on one side.
        let (strict, swapped) = match comparison {
            BvComparison::Ult | BvComparison::Slt => (true, false),
            BvComparison::Ule | BvComparison::Sle => (false, false),
            BvComparison::Ugt | BvComparison::Sgt => (true, true),
            BvComparison::Uge | BvComparison::Sge => (false, true),
        };
        let x_left = (position == 0) != swapped;
        let s = s ^ bias;
        // Wanted: x < s, x <= s, s < x or s <= x (biased), negated when the target is false.
        let (low, high) = match (x_left, strict, t == 1) {
            (true, true, true) => {
                if s == 0 {
                    return None;
                }
                (0, s - 1)
            }
            (true, true, false) => (s, m),
            (true, false, true) => (0, s),
            (true, false, false) => {
                if s == m {
                    return None;
                }
                (s + 1, m)
            }
            (false, true, true) => {
                if s == m {
                    return None;
                }
                (s + 1, m)
            }
            (false, true, false) => (0, s),
            (false, false, true) => (s, m),
            (false, false, false) => {
                if s == 0 {
                    return None;
                }
                (0, s - 1)
            }
        };
        if probe {
            return Some(0);
        }
        Some(self.random.range(low, high) ^ bias)
    }

    fn shift_value_inverse(
        &mut self,
        op: Op,
        inner: u32,
        s: u64,
        t: u64,
        probe: bool,
    ) -> Option<u64> {
        let m = mask(inner);
        if s >= u64::from(inner) {
            let fill = match op {
                Op::Ashr => {
                    if t == 0 {
                        0
                    } else if t == m {
                        sign_bit(inner)
                    } else {
                        return None;
                    }
                }
                _ => {
                    if t != 0 {
                        return None;
                    }
                    0
                }
            };
            if probe {
                return Some(0);
            }
            let random = self.random.word(inner);
            return Some(if op == Op::Ashr {
                (random & !sign_bit(inner)) | fill
            } else {
                random
            });
        }
        let shift = s as u32;
        let value = match op {
            Op::Shl => {
                if (t >> shift) << shift != t {
                    return None;
                }
                if probe {
                    return Some(0);
                }
                let high = if shift == 0 {
                    0
                } else {
                    self.random.word(shift) << (inner - shift)
                };
                (t >> shift) | high
            }
            Op::Lshr => {
                if ((t << shift) & m) >> shift != t {
                    return None;
                }
                if probe {
                    return Some(0);
                }
                ((t << shift) | self.random.word(shift)) & m
            }
            _ => {
                let candidate = ((t << shift) & m) | self.random.word(shift);
                if evaluate(Op::Ashr, inner, &[inner, inner], &[candidate, s]) != t {
                    return None;
                }
                candidate
            }
        };
        Some(value)
    }

    fn shift_amount_inverse(&mut self, op: Op, inner: u32, s: u64, t: u64) -> Option<u64> {
        let mut options = Vec::new();
        for amount in 0..=u64::from(inner).min(mask(inner)) {
            if evaluate(op, inner, &[inner, inner], &[s, amount]) == t {
                options.push(amount);
            }
        }
        let chosen = *self.choose(&options)?;
        if chosen == u64::from(inner) && inner < 64 && mask(inner) > u64::from(inner) {
            // Every amount from the width up behaves alike.
            return Some(self.random.range(u64::from(inner), mask(inner)));
        }
        Some(chosen)
    }

    /// A value for operand `position` under which some value of the other operand reaches the
    /// target.
    fn consistent(
        &mut self,
        op: Op,
        width: u32,
        inner: u32,
        position: usize,
        current: u64,
        target: u64,
    ) -> Option<u64> {
        let m = mask(inner);
        let t = target;
        Some(match op {
            Op::BvAnd => (t | self.random.word(inner)) & m,
            Op::Nand => ((!t & m) | self.random.word(inner)) & m,
            Op::BvOr => t & self.random.word(inner),
            Op::Nor => (!t & m) & self.random.word(inner),
            Op::Mul => {
                if t == 0 {
                    self.random.word(inner)
                } else {
                    // Some multiple reaches t exactly when x has no more trailing zeros than t.
                    let zeros = t.trailing_zeros();
                    let mut value = self.random.word(inner) | 1;
                    let shift = self.random.range(0, u64::from(zeros)) as u32;
                    value = (value << shift) & m;
                    if value == 0 {
                        1 << zeros
                    } else {
                        value
                    }
                }
            }
            Op::Concat => {
                let low_width = if position == 0 { width - inner } else { inner };
                if position == 0 {
                    t >> low_width
                } else {
                    t & mask(low_width)
                }
            }
            Op::Shl | Op::Lshr | Op::Ashr if position == 0 => {
                if t == 0 {
                    self.random.word(inner)
                } else {
                    // Some shift of x reaches t: take t shifted the other way by a random amount
                    // that keeps its bits.
                    let amount = self.random.range(0, u64::from(inner) - 1) as u32;
                    match op {
                        Op::Shl => {
                            if t.trailing_zeros() >= amount {
                                t >> amount
                            } else {
                                t
                            }
                        }
                        Op::Lshr => {
                            if ((t << amount) & m) >> amount == t {
                                (t << amount) & m
                            } else {
                                t
                            }
                        }
                        _ => t,
                    }
                }
            }
            Op::Udiv if position == 0 => {
                if t == m {
                    self.random.word(inner)
                } else {
                    self.random.range(t, m)
                }
            }
            Op::Urem if position == 0 => {
                if t == m {
                    m
                } else {
                    self.random.range(t, m)
                }
            }
            Op::Urem => {
                // s % x = t needs x = 0 (then s = t) or x > t.
                if t == m || self.random.per_mille(100) {
                    0
                } else {
                    self.random.range(t + 1, m)
                }
            }
            _ => {
                let _ = current;
                self.random.word(inner)
            }
        })
    }
}

/// Searches `problem` for an assignment satisfying every root until `control` stops it, the move
/// budget runs out, or the evaluation budget does.
pub(crate) fn search(
    problem: &BvProblem,
    control: &CheckControl,
    moves: u64,
    evaluations: u64,
) -> Result<Result<Outcome, Refusal>, StopReason> {
    let graph = match build(problem, control)? {
        Ok(graph) => graph,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let mut search = Search::new(&graph, problem);
    let mut spent = 0u64;
    let mut moved = 0u64;
    let mut fewest = usize::MAX;
    let mut since_fewest = 0u64;
    loop {
        if search.unsatisfied.is_empty() {
            return Ok(Ok(Outcome::Found(search.values)));
        }
        if search.unsatisfied.len() < fewest {
            fewest = search.unsatisfied.len();
            since_fewest = 0;
        } else {
            since_fewest += 1;
        }
        if moved >= moves || spent >= evaluations || since_fewest > STALL_MOVES {
            return Ok(Ok(Outcome::Exhausted));
        }
        if moved.is_multiple_of(POLL_MOVES) {
            control.poll()?;
        }
        moved += 1;
        let Some((input, value)) = search.select_move() else {
            continue;
        };
        if search.values[input] != value & mask(graph.widths[input]) {
            spent += search.assign(input, value & mask(graph.widths[input]));
        }
    }
}

#[cfg(test)]
#[path = "bv_local_search_tests.rs"]
mod tests;
