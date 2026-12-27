//! List scheduling for precedence chains with a choice of identical machines.
//! This is a model proposal only. The ordinary checks validate all constraints.
use super::super::{pipe, q, Boolean, Input, Lowered, Relation};
use super::{cyclic::difference, Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;
use std::cmp::Reverse;

#[derive(Default, Clone)]
struct Operation {
    duration: i64,
    possible_machines: Vec<usize>,
    competitors: Vec<usize>,
    next: Option<usize>,
    has_previous: bool,
}

impl Operation {
    // A disjunction names two start variables and two selector variables
    // without pairing them. Intersect across conflicts to recover each pair.
    fn conflict(&mut self, other: usize, duration: i64, keys: [usize; 2]) -> Option<()> {
        if duration <= 0 {
            return None;
        }
        if self.duration == 0 {
            self.duration = duration;
            self.possible_machines.extend(keys);
        } else {
            if self.duration != duration {
                return None;
            }
            self.possible_machines.retain(|k| keys.contains(k));
        }
        self.competitors.push(other);
        Some(())
    }

    fn selector(&self) -> Option<usize> {
        let [key] = self.possible_machines[..] else {
            return None;
        };
        Some(key)
    }
}

fn atom(input: &Input, id: usize) -> Option<(usize, usize, Relation, i64)> {
    let Boolean::Atom(i) = input.nodes[id] else {
        return None;
    };
    let (left, op, right) = &input.atoms[i];
    let (a, b, gap) = difference(left, right)?;
    Some((a, b, *op, gap))
}

// A and B cannot overlap unless they use different machines.
fn conflict(input: &Input, id: usize, tasks: &mut [Operation]) -> Option<()> {
    let mut pending = vec![id];
    let mut selectors = None;
    let mut orders = Vec::new();
    for _ in 0..5 {
        let i = pending.pop()?;
        match input.nodes[i] {
            Boolean::Or(x, y) => pending.extend([x, y]),
            Boolean::Not(x) => {
                let (a, b, Relation::Equal, 0) = atom(input, x)? else {
                    return None;
                };
                selectors = Some([a, b]);
            }
            _ => {
                let (a, b, Relation::GreaterEqual, d) = atom(input, i)? else {
                    return None;
                };
                orders.push((b, a, d));
            }
        }
    }
    let [(a, b, p), (x, y, r)] = orders[..] else {
        return None;
    };
    if (a, b) != (y, x) || a == b || !pending.is_empty() {
        return None;
    }
    tasks[a].conflict(b, p, selectors?)?;
    tasks[b].conflict(a, r, selectors?)
}

struct Instance {
    tasks: Vec<Operation>,
    upper: Vec<Option<i64>>,
    origin: usize,
}

fn read(input: &Input, meter: &mut Meter<'_>) -> Option<Instance> {
    let n = input.integer_variables as usize;
    let mut origin = None;
    let mut tasks = vec![Operation::default(); n];
    let mut upper = vec![None; n];
    let mut pending = input.assertions.clone();
    let mut seen = vec![false; input.nodes.len()];
    while let Some(id) = pending.pop() {
        meter.take(1).ok()?;
        if std::mem::replace(&mut seen[id], true) {
            continue;
        }
        match input.nodes[id] {
            Boolean::And(x, y) => pending.extend([x, y]),
            Boolean::Or(..) => conflict(input, id, &mut tasks)?,
            Boolean::Atom(_) => match atom(input, id)? {
                (x, base, Relation::LessEqual, k) => {
                    upper[x] = Some(k);
                    origin = Some(base);
                }
                (b, a, Relation::GreaterEqual, d) if d > 0 => {
                    if tasks[a].next.replace(b).is_some() || tasks[b].has_previous {
                        return None;
                    }
                    tasks[b].has_previous = true;
                }
                _ => (),
            },
            _ => return None,
        }
    }
    Some(Instance {
        tasks,
        upper,
        origin: origin?,
    })
}

fn schedule(instance: Instance, meter: &mut Meter<'_>) -> Option<Vec<i64>> {
    let Instance { tasks, upper, .. } = instance;
    let n = tasks.len();
    let mut pool = vec![n; n];
    let mut machines = Vec::new();
    let mut ready = Vec::new();
    let mut remaining = vec![0i64; n];
    let mut count = 0;
    for (i, task) in tasks.iter().enumerate() {
        if task.duration == 0 {
            continue;
        }
        count += 1;
        if pool[i] == n {
            let size = usize::try_from(upper[task.selector()?]?)
                .ok()?
                .checked_add(1)?;
            if size > n {
                return None;
            }
            let mut todo = vec![i];
            while let Some(j) = todo.pop() {
                meter.take(1).ok()?;
                if pool[j] != n {
                    continue;
                }
                pool[j] = machines.len();
                todo.extend(&tasks[j].competitors);
            }
            machines.push((0..size).map(|key| (0i64, key)).collect::<Vec<_>>());
        }
        if !task.has_previous {
            ready.push((i, 0i64));
            let mut j = Some(i);
            let mut total = 0i64;
            let mut chain = Vec::new();
            while let Some(k) = j {
                meter.take(1).ok()?;
                if tasks[k].duration == 0 || chain.len() == n {
                    return None;
                }
                chain.push(k);
                j = tasks[k].next;
            }
            for k in chain.into_iter().rev() {
                total = total.checked_add(tasks[k].duration)?;
                remaining[k] = total;
            }
        }
    }
    if count == 0 {
        return None;
    }
    let mut values = vec![0; n];
    for _ in 0..count {
        meter.take(ready.len() + n).ok()?;
        // The earliest available machine in each pool determines when its
        // ready jobs can run. Prefer a longer remaining chain on a tie.
        let mut best = None;
        for (idx, &(i, release)) in ready.iter().enumerate() {
            let &(time, key) = machines[pool[i]].first()?;
            let score = (release.max(time), Reverse(remaining[i]), idx, key);
            best = Some(best.map_or(score, |old| score.min(old)));
        }
        let (start, _, idx, key) = best?;
        let (i, _) = ready.swap_remove(idx);
        let end = start.checked_add(tasks[i].duration)?;
        values[i] = start;
        values[tasks[i].selector()?] = key as i64;
        let times = &mut machines[pool[i]];
        times[0] = (end, key);
        times.sort_unstable();
        if let Some(next) = tasks[i].next {
            ready.push((next, end));
        }
    }
    Some(values)
}

pub(in super::super) fn propose(
    originals: &Originals,
    lowered: &Lowered,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let input = &lowered.input;
    let n = input.integer_variables as usize;
    if !(6..=1024).contains(&n)
        || input.boolean_variables != 0
        || n != lowered.integer_symbols.len()
        || input.atoms.len() < n
        || input.nodes.len() > limits.work.min(1 << 20)
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work.min(1 << 20),
        bits: limits.bits,
    };
    let values = schedule(read(input, &mut meter)?, &mut meter)?;
    let integers = values.into_iter().map(q).collect::<Vec<_>>();
    pipe::candidate(originals, lowered, &integers, &[], &mut meter).ok()
}

// Supply an untrusted list of intervals. The overload checker re-reads all
// inequalities and conflicts from the independently bound backend problem.
pub(in super::super) fn intervals(
    input: &Input,
    meter: &mut Meter<'_>,
) -> Option<(usize, Vec<super::super::overload::Interval>)> {
    let instance = read(input, meter)?;
    let mut intervals = Vec::new();
    for (start, task) in instance.tasks.iter().enumerate() {
        if task.duration > 0 {
            intervals.push(super::super::overload::Interval {
                start,
                machine: task.selector()?,
                duration: task.duration,
            });
        }
    }
    Some((instance.origin, intervals))
}
