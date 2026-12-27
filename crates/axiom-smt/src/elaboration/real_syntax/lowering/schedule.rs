//! Try a schedule as a model for disjunctive difference constraints.
//! Failed recognition, cycles and exhausted local search all defer to the join.

use crate::certify::real_eval::{RealModel, RealNode, RealNodeKind as Kind};
use crate::check_control::CheckControl;
use crate::engine::ir::{IrArena, IrId};
use crate::engine::theory::lra::{join::Declared, original::OriginalProblem};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::Sort;

pub(super) fn candidate(
    arena: &IrArena,
    boolean: Sort,
    roots: &[IrId],
    declared: &[Declared],
    control: &CheckControl,
) -> Option<RealModel> {
    // Bound both graph work per move and path sums (durations fit u32).
    if !(4..=1026).contains(&declared.len()) {
        return None;
    }
    super::candidate::checked(arena, boolean, roots, declared, control, |original| {
        let starts = Jobs::read(original, control)?.search(control)?;
        Some(
            starts
                .into_iter()
                .map(|t| ExactRational::from_integer(ExactInteger::from(t as i64)))
                .collect(),
        )
    })
}

// Normalize "(x - y) >= d" to an arc y -> x of length d.
fn arc(nodes: &[RealNode], id: u32, kind: Kind) -> Option<(usize, usize, u64)> {
    let node = &nodes[id as usize];
    let [diff, constant] = *node.args else {
        return None;
    };
    let diff = &nodes[diff as usize];
    if node.kind != kind || diff.kind != Kind::Sub {
        return None;
    }
    let [x, y] = *diff.args else { return None };
    let (Kind::Variable(x), Kind::Variable(y)) = (nodes[x as usize].kind, nodes[y as usize].kind)
    else {
        return None;
    };
    let d = nodes[constant as usize].constant.as_ref()?;
    if d.denominator() != &1 {
        return None;
    }
    Some((y as usize, x as usize, u64::from(d.numerator().to_u32()?)))
}

struct Jobs {
    // Each job is a chain of operations. Index n is the absent neighbor.
    symbols: Vec<usize>,
    sink: usize,
    limit: u64,
    duration: Vec<u64>,
    machine: Vec<usize>,
    before: Vec<usize>,
    after: Vec<usize>,
}

impl Jobs {
    fn read(original: &OriginalProblem, control: &CheckControl) -> Option<Self> {
        let nodes = original.nodes();
        let size = original.constants().len();
        let mut machine = (0..size).collect::<Vec<_>>();
        let mut edges = Vec::new();
        let mut bound = None;
        let mut todo = original
            .roots()
            .assertions
            .iter()
            .map(|root| root.node)
            .collect::<Vec<_>>();
        let mut seen = vec![false; nodes.len()];
        let mut durations = vec![None; size];
        while let Some(id) = todo.pop() {
            control.poll().ok()?;
            if std::mem::replace(&mut seen[id as usize], true) {
                continue;
            }
            let node = &nodes[id as usize];
            match node.kind {
                Kind::And => todo.extend_from_slice(&node.args),
                Kind::BoolLiteral(true) => {}
                Kind::LessEqual if bound.is_none() => {
                    bound = Some(arc(nodes, id, Kind::LessEqual)?)
                }
                Kind::GreaterEqual => edges.push(arc(nodes, id, Kind::GreaterEqual)?),
                Kind::Or => {
                    let [first, second] = *node.args else {
                        return None;
                    };
                    let (a, b, p) = arc(nodes, first, Kind::GreaterEqual)?;
                    let (c, d, q) = arc(nodes, second, Kind::GreaterEqual)?;
                    if (a, b) != (d, c) || a == b || p == 0 || q == 0 {
                        return None;
                    }
                    // For a clique of mutually exclusive operations, each
                    // operation sees the same least numbered neighbor or self.
                    machine[a] = machine[a].min(b);
                    machine[b] = machine[b].min(a);
                    for (op, time) in [(a, p), (b, q)] {
                        if durations[op].replace(time).is_some_and(|t| t != time) {
                            return None;
                        }
                    }
                }
                _ => return None,
            }
        }
        let (source, sink, limit) = bound?;
        if source == sink || durations[source].is_some() || durations[sink].is_some() {
            return None;
        }
        let mut first = Vec::new();
        let mut next = vec![None; size];
        for (a, b, p) in edges {
            if a == source && p == 0 {
                first.push(b);
            } else if durations[a] != Some(p) || next[a].replace(b).is_some() {
                return None;
            }
        }
        let n = size - 2;
        let mut jobs = Self {
            symbols: Vec::new(),
            sink,
            limit,
            duration: vec![0; n + 1],
            machine: Vec::new(),
            before: vec![n; n + 1],
            after: vec![n; n + 1],
        };
        for mut a in first {
            let mut last = n;
            while a != sink {
                let index = jobs.symbols.len();
                if index >= n {
                    return None;
                }
                jobs.symbols.push(a);
                jobs.duration[index] = durations[a].take()?;
                jobs.machine.push(machine[a]);
                jobs.before[index] = last;
                if last != n {
                    jobs.after[last] = index;
                }
                last = index;
                a = next[a]?;
            }
        }
        (jobs.symbols.len() == n).then_some(jobs)
    }

    // In our serial dispatch each machine runs one operation at a time.
    // A subset needs its earliest release, its total processing time and
    // its shortest remaining job tail. Skip search if this exceeds the
    // deadline. Only the join can refute the input.
    fn fits_window(&self, control: &CheckControl) -> Option<()> {
        let n = self.symbols.len();
        let mut release = vec![0; n + 1];
        let mut tail = vec![0; n + 1];
        let mut machines = vec![Vec::new(); n + 2];
        for i in 0..n {
            let prev = self.before[i];
            release[i] = release[prev] + self.duration[prev];
            machines[self.machine[i]].push(i);
        }
        for i in (0..n).rev() {
            let next = self.after[i];
            tail[i] = tail[next] + self.duration[next];
        }
        for ops in &mut machines {
            ops.sort_unstable_by_key(|&i| std::cmp::Reverse(tail[i]));
            for &first in ops.iter() {
                control.poll().ok()?;
                let mut finish = release[first];
                for &i in ops.iter() {
                    if release[i] >= release[first] {
                        finish += self.duration[i];
                        if finish + tail[i] > self.limit {
                            return None;
                        }
                    }
                }
            }
        }
        Some(())
    }

    // If jobs leave the pool of starting machines and never return,
    // favor jobs that can feed a lot of work into the second stage early.
    // Jobs::read stores each chain consecutively. Return one priority per job.
    fn stage_priorities(&self) -> Option<Vec<u64>> {
        let n = self.symbols.len();
        let mut initial = vec![false; n + 2];
        for i in 0..n {
            if self.before[i] == n {
                initial[self.machine[i]] = true;
            }
        }
        let mut priorities = Vec::new();
        let (mut first, mut second) = (0, 0);
        for i in 0..n {
            if initial[self.machine[i]] {
                if second != 0 {
                    return None;
                }
                first += self.duration[i];
            } else {
                second += self.duration[i];
            }
            if self.after[i] == n {
                if second == 0 {
                    return None;
                }
                priorities.push(1000 * first / (first + second));
                (first, second) = (0, 0);
            }
        }
        Some(priorities)
    }

    fn search(&self, control: &CheckControl) -> Option<Vec<u64>> {
        self.fits_window(control)?;
        let n = self.symbols.len();
        let mut rng = 123456789u64;
        let mut random = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut best = u64::MAX;
        let mut state = Schedule {
            left: vec![n; n + 1],
            right: vec![n; n + 1],
            finish: vec![0; n + 1],
            tail: vec![0; n + 1],
            degree: vec![0; n],
            order: Vec::with_capacity(n),
        };
        // Alternate fresh dispatches with short perturbations of the best
        // machine order. Bound the attempts independently of wall time.
        let mut best_left = Vec::new();
        let mut best_right = Vec::new();
        let priorities = self.stage_priorities();
        // More frequent dispatches explore alternative orders across stages.
        let (runs, period, shake) = if priorities.is_some() {
            (48, 6, 100)
        } else {
            (24, 8, 30)
        };
        for run in 0..runs {
            let restart = run % period != 0 && !best_left.is_empty();
            if restart {
                state.left.clone_from(&best_left);
                state.right.clone_from(&best_right);
            } else {
                state.dispatch(self, priorities.as_deref(), &mut random, control)?;
            }
            let mut tabu = [(n, n, 0); 18];
            for step in 0..480_000 / runs {
                control.poll().ok()?;
                let Some(end) = state.evaluate(self) else {
                    break;
                };
                let length = state.finish[end];
                if length <= self.limit {
                    let mut starts = vec![0; n + 2];
                    starts[self.sink] = length;
                    for (i, &symbol) in self.symbols.iter().enumerate() {
                        starts[symbol] = state.finish[i] - self.duration[i];
                    }
                    return Some(starts);
                }
                if length < best {
                    best = length;
                    best_left.clone_from(&state.left);
                    best_right.clone_from(&state.right);
                }
                let forbidden = |a, b| tabu.iter().any(|&(x, y, t)| x == a && y == b && step < t);
                let Some((a, b)) = state.choose(
                    self,
                    end,
                    best,
                    restart && step < shake,
                    forbidden,
                    &mut random,
                ) else {
                    break;
                };
                // Vary the tenure to avoid short cycles.
                tabu[step % 18] = (b, a, step + 6 + (random() % 10) as usize);
                let x = state.left[a];
                let y = state.right[b];
                if x != n {
                    state.right[x] = b;
                }
                if y != n {
                    state.left[y] = a;
                }
                state.right[b] = a;
                state.left[a] = b;
                state.left[b] = x;
                state.right[a] = y;
            }
        }
        None
    }
}

struct Schedule {
    left: Vec<usize>,
    right: Vec<usize>,
    finish: Vec<u64>,
    tail: Vec<u64>,
    degree: Vec<u8>,
    order: Vec<usize>,
}

impl Schedule {
    // Use earliest starts, or Giffler-Thompson dispatch for staged jobs.
    fn dispatch(
        &mut self,
        jobs: &Jobs,
        priorities: Option<&[u64]>,
        random: &mut impl FnMut() -> u64,
        control: &CheckControl,
    ) -> Option<()> {
        let n = jobs.symbols.len();
        self.left.fill(n);
        self.right.fill(n);
        self.finish.fill(0);
        let mut last = vec![n; n + 2];
        let mut ready = (0..n).filter(|&x| jobs.before[x] == n).collect::<Vec<_>>();
        let mut rank = vec![0; n];
        if let Some(priorities) = priorities {
            for (&i, &priority) in ready.iter().zip(priorities) {
                rank[i] = priority + random() % 60;
            }
        }
        while !ready.is_empty() {
            control.poll().ok()?;
            let time =
                |x: usize| self.finish[jobs.before[x]].max(self.finish[last[jobs.machine[x]]]);
            let index = if priorities.is_some() {
                // Resolve conflicts on the machine that could finish first.
                let &first = ready.iter().min_by_key(|&&x| time(x) + jobs.duration[x])?;
                let finish = time(first) + jobs.duration[first];
                ready
                    .iter()
                    .enumerate()
                    .filter(|&(_, &x)| jobs.machine[x] == jobs.machine[first] && time(x) < finish)
                    .min_by_key(|&(_, &x)| rank[x])?
                    .0
            } else {
                ready
                    .iter()
                    .enumerate()
                    .min_by_key(|&(_, &x)| time(x) + random() % 20)?
                    .0
            };
            let a = ready.swap_remove(index);
            self.finish[a] = time(a) + jobs.duration[a];
            let prev = last[jobs.machine[a]];
            self.left[a] = prev;
            if prev != n {
                self.right[prev] = a;
            }
            last[jobs.machine[a]] = a;
            if jobs.after[a] != n {
                rank[jobs.after[a]] = rank[a];
                ready.push(jobs.after[a]);
            }
        }
        Some(())
    }

    // Longest paths in the combined job and machine order, in both directions.
    fn evaluate(&mut self, jobs: &Jobs) -> Option<usize> {
        let n = jobs.symbols.len();
        self.order.clear();
        for x in 0..n {
            self.degree[x] = u8::from(jobs.before[x] != n) + u8::from(self.left[x] != n);
            if self.degree[x] == 0 {
                self.order.push(x);
            }
        }
        let mut end = n;
        for i in 0..n {
            let a = *self.order.get(i)?;
            self.finish[a] =
                self.finish[jobs.before[a]].max(self.finish[self.left[a]]) + jobs.duration[a];
            if self.finish[a] > self.finish[end] {
                end = a;
            }
            for y in [jobs.after[a], self.right[a]] {
                if y != n {
                    self.degree[y] -= 1;
                    if self.degree[y] == 0 {
                        self.order.push(y);
                    }
                }
            }
        }
        for &a in self.order.iter().rev() {
            self.tail[a] =
                self.tail[jobs.after[a]].max(self.tail[self.right[a]]) + jobs.duration[a];
        }
        Some(end)
    }

    // Walk a critical path backwards. At either end of a machine block,
    // estimate the longest path through the two operations after swapping.
    // The next topological pass checks feasibility and the actual makespan.
    fn choose(
        &self,
        jobs: &Jobs,
        mut v: usize,
        best: u64,
        perturb: bool,
        forbidden: impl Fn(usize, usize) -> bool,
        random: &mut impl FnMut() -> u64,
    ) -> Option<(usize, usize)> {
        let n = jobs.symbols.len();
        let h = &self.finish;
        let r = &self.tail;
        let mut choice = (u64::MAX, 0, n, n);
        let mut next_machine = false;
        let end = v;
        while v != n {
            let u = self.left[v];
            let w = jobs.before[v];
            if u != n && (h[u] > h[w] || h[u] == h[w] && random().is_multiple_of(2)) {
                if (!next_machine && v != end)
                    || (jobs.before[u] != n && h[self.left[u]] <= h[jobs.before[u]])
                {
                    let left = h[self.left[u]].max(h[w]) + jobs.duration[v];
                    let right = r[self.right[v]].max(r[jobs.after[u]]) + jobs.duration[u];
                    let cost = (left + r[jobs.after[v]])
                        .max(right + h[jobs.before[u]])
                        .max(left + right);
                    let penalty = if forbidden(u, v) && cost >= best {
                        best
                    } else {
                        0
                    };
                    let score = if perturb { 0 } else { cost };
                    choice = choice.min((score + penalty, random(), u, v));
                }
                v = u;
                next_machine = true;
            } else {
                v = w;
                next_machine = false;
            }
        }
        (choice.2 != n).then_some((choice.2, choice.3))
    }
}
