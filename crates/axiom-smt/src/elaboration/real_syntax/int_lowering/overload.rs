//! Replay a capacity conflict on the source-bound integer problem. Each
//! selected interval must fit in one common window, use a bounded integer
//! machine number, and be disjoint from every other interval on that machine.
use super::{model_seed, pipe::Limits, Input, Meter, Relation};
use crate::check_control::CheckControl;
use crate::engine::theory::lra::problem::{Node, Problem};

mod stages;

pub(super) struct Interval {
    pub(super) start: usize,
    pub(super) machine: usize,
    pub(super) duration: i64,
}

// Read exactly (x - y) op k. The scheduling heuristic's inferred durations,
// selector identities and precedence edges are not evidence.
fn difference(p: &Problem, node: usize) -> Option<(usize, usize, Relation, i64)> {
    let Node::Atom(i) = p.nodes[node] else {
        return None;
    };
    let a = &p.atoms[i];
    let [(x, u), (y, v)] = a.left.terms.as_slice() else {
        return None;
    };
    let (k, 1) = a.right.constant.as_small()? else {
        return None;
    };
    if !a.left.constant.is_zero() || !a.right.terms.is_empty() {
        return None;
    }
    let (x, y) = if u.is_integer(1) && v.is_integer(-1) {
        (*x, *y)
    } else if u.is_integer(-1) && v.is_integer(1) {
        (*y, *x)
    } else {
        return None;
    };
    Some((x as usize, y as usize, a.relation, k))
}

// Exactly three disjuncts: different machines, A before B, or B before A.
fn exclusion(
    p: &Problem,
    left: usize,
    right: usize,
    jobs: &[Option<&Interval>],
) -> Option<(usize, usize)> {
    let parts = match (&p.nodes[left], &p.nodes[right]) {
        (Node::Or(x, y), _) => [*x, *y, right],
        (_, Node::Or(x, y)) => [left, *x, *y],
        _ => return None,
    };
    let mut guard = None;
    let mut orders = Vec::new();
    for id in parts {
        if let Node::Not(i) = p.nodes[id] {
            let (x, y, Relation::Equal, 0) = difference(p, i)? else {
                return None;
            };
            guard = Some((x, y));
        } else {
            let (x, y, Relation::GreaterEqual, d) = difference(p, id)? else {
                return None;
            };
            if d < jobs[y]?.duration {
                return None;
            }
            orders.push((y, x));
        }
    }
    let [(a, b), (c, d)] = orders[..] else {
        return None;
    };
    let (x, y) = guard?;
    let keys = (jobs[a]?.machine, jobs[b]?.machine);
    ((a, b) == (d, c) && (keys == (x, y) || keys == (y, x))).then_some((a, b))
}

fn verify(p: &Problem, origin: usize, intervals: &[Interval], meter: &mut Meter<'_>) -> Option<()> {
    let n = p.variables as usize;
    if origin >= n || intervals.is_empty() {
        return None;
    }
    meter.take(n * n).ok()?;
    let mut jobs = vec![None; n];
    for job in intervals {
        if job.duration <= 0
            || job.start >= n
            || job.machine >= n
            || jobs[job.start].replace(job).is_some()
        {
            return None;
        }
    }
    let mut lower = vec![false; n];
    let mut upper = vec![None; n];
    let mut after = vec![Vec::new(); n];
    let mut disjoint = vec![vec![false; n]; n];
    let mut seen = vec![false; p.nodes.len()];
    let mut pending = p.assertions.clone();
    while let Some(id) = pending.pop() {
        meter.take(1).ok()?;
        if std::mem::replace(&mut seen[id], true) {
            continue;
        }
        match p.nodes[id] {
            Node::And(x, y) => pending.extend([x, y]),
            Node::Or(x, y) => {
                let (a, b) = exclusion(p, x, y, &jobs)?;
                disjoint[a][b] = true;
                disjoint[b][a] = true;
            }
            Node::Atom(_) => {
                let (x, y, op, k) = difference(p, id)?;
                if y == origin {
                    match op {
                        Relation::GreaterEqual if k >= 0 => lower[x] = true,
                        Relation::LessEqual if k >= 0 => upper[x] = Some(i128::from(k)),
                        _ => (),
                    }
                }
                if op == Relation::GreaterEqual
                    && jobs[y].is_some_and(|job| k >= job.duration)
                    && jobs[x].is_some()
                {
                    after[y].push(x);
                }
            }
            _ => return None,
        }
    }

    // Direct precedences transfer a lower bound to all successors and an
    // upper bound on completion to all predecessors. They also separate
    // those pairs without any condition on machine numbers.
    let mut released = lower.clone();
    let mut deadline = vec![false; n];
    let (mut machines, mut horizon, mut work) = (0i128, 0i128, 0i128);
    for job in intervals {
        let i = job.start;
        if !lower[job.machine] {
            return None;
        }
        machines = machines.max(upper[job.machine]? + 1);
        work += i128::from(job.duration);
        if let Some(bound) = upper[i] {
            horizon = horizon.max(bound + i128::from(job.duration));
        }
        let mut todo = vec![i];
        let mut visited = vec![false; n];
        while let Some(j) = todo.pop() {
            meter.take(1).ok()?;
            if std::mem::replace(&mut visited[j], true) {
                continue;
            }
            released[j] |= lower[i];
            deadline[i] |= upper[j].is_some();
            disjoint[i][j] = true;
            disjoint[j][i] = true;
            todo.extend(&after[j]);
        }
    }
    let mut one_pool = true;
    for a in intervals {
        meter.take(intervals.len()).ok()?;
        if !released[a.start] || !deadline[a.start] {
            return None;
        }
        one_pool &= intervals.iter().all(|b| disjoint[a.start][b.start]);
    }
    if !one_pool {
        return stages::verify(&jobs, &after, &disjoint, horizon, machines, meter);
    }
    // With the common origin subtracted, each machine has at most
    // 'horizon' units to spend on its pairwise disjoint half-open intervals.
    (work > machines.checked_mul(horizon)?).then_some(())
}

pub(super) fn checked(input: &Input, p: &Problem, limits: Limits, control: &CheckControl) -> bool {
    let n = p.variables as usize;
    if !(6..=1024).contains(&n)
        || input.boolean_variables != 0
        || p.atoms.len() < n
        || p.nodes.len() > limits.work.min(1 << 20)
        || control.has_work_slice()
    {
        return false;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work.min(1 << 22),
        bits: limits.bits,
    };
    let Some((origin, intervals)) = model_seed::parallel::intervals(input, &mut meter) else {
        return false;
    };
    verify(p, origin, &intervals, &mut meter).is_some()
}
