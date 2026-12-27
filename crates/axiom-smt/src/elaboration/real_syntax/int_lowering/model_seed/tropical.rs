//! Search nonnegative min-plus circuits. Each weight has an associated
//! Boolean marking infinity. A change to an input determines the values of
//! all sums and minima downstream. Only the full model judge can accept a
//! point, including any clauses not used to guide the search.
use super::super::{pipe, q, Lowered};
use super::{Limits, Meter, Originals, RealModel};
use crate::check_control::CheckControl;

mod read;

const INF: i32 = 1 << 28;

enum Operation {
    Sum(usize, usize),
    Minimum(Box<[usize]>),
}

impl Operation {
    fn evaluate(&self, values: &[i32]) -> i32 {
        match self {
            Self::Sum(a, b) => (values[*a] + values[*b]).min(INF),
            Self::Minimum(args) => args.iter().map(|&x| values[x]).min().unwrap_or(INF),
        }
    }
}

type Pair = (usize, usize);
struct Circuit {
    inputs: Vec<usize>,
    flags: Vec<Pair>,
    gates: Vec<(usize, Operation)>,
    finite: Vec<Pair>,
    weak: Vec<Pair>,
    strict: Vec<Vec<Pair>>,
}

impl Circuit {
    fn score(&self, values: &mut [i32]) -> i32 {
        for (x, gate) in &self.gates {
            values[*x] = gate.evaluate(values);
        }
        // For finite entries, use the distance to a satisfied comparison.
        // An infinite left side already satisfies either comparison.
        let penalty = |(a, b): Pair, margin: i32| {
            if values[a] == INF {
                0
            } else if values[b] == INF {
                20
            } else {
                (values[b] + margin - values[a]).clamp(0, 19)
            }
        };
        let invalid = self
            .finite
            .iter()
            .filter(|&&(a, b)| values[a] == INF && values[b] == INF)
            .count();
        let weak: i32 = self.weak.iter().map(|&p| penalty(p, 0)).sum();
        let strict = self
            .strict
            .iter()
            .map(|group| group.iter().map(|&p| penalty(p, 1)).sum::<i32>())
            .min()
            .unwrap_or(0);
        50 * invalid as i32 + weak + strict
    }

    fn search(&self, values: &mut [i32], meter: &mut Meter<'_>) -> Option<()> {
        // Bound the size of a scoring pass between cancellation polls,
        // including repeated comparisons in shared Boolean subgraphs.
        let comparisons =
            self.finite.len() + self.weak.len() + self.strict.iter().map(Vec::len).sum::<usize>();
        if comparisons > 8192 {
            return None;
        }
        let work = 1 + (self.gates.len() + comparisons) / 128;
        // Independent deterministic restarts with periodic reheating.
        let mut state = 0x9432356adcbee123u64;
        let mut pick = |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as usize % n
        };
        for _ in 0..96 {
            meter.take(work).ok()?;
            let bound = 1 + pick(10);
            let density = pick(101);
            for &x in &self.inputs {
                values[x] = if pick(100) < density {
                    INF
                } else {
                    pick(bound) as i32
                };
            }
            for &(a, b) in &self.finite {
                if values[a] == INF && values[b] == INF {
                    values[[a, b][pick(2)]] = 0;
                }
            }
            let mut score = self.score(values);
            if score == 0 {
                return Some(());
            }
            for step in 0..4000 {
                meter.take(work).ok()?;
                let x = self.inputs[pick(self.inputs.len())];
                let old = values[x];
                let new = match pick(8) {
                    0 | 1 => INF,
                    2 => 0,
                    3 | 4 => pick(bound + 1) as i32,
                    _ if old == INF => pick(6) as i32,
                    _ => (old + 2 * pick(2) as i32 - 1).max(0),
                };
                if old == new {
                    continue;
                }
                values[x] = new;
                let next = self.score(values);
                if next == 0 {
                    return Some(());
                }
                let temperature = 0.07 + 3.0 * (1.0 - f64::from(step % 1000) / 1000.0).powi(3);
                if next <= score
                    || (pick(10000) as f64)
                        < 10000.0 * (f64::from(score - next) / temperature).exp()
                {
                    score = next;
                } else {
                    values[x] = old;
                }
            }
        }
        None
    }
}

pub(in super::super) fn propose(
    originals: &Originals,
    lowered: &Lowered,
    limits: Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let count = originals.symbols.len();
    if control.has_work_slice()
        || lowered.integer_symbols.len() != lowered.boolean_symbols.len()
        || lowered.integer_symbols.len() * 2 != count
        || !(6..=16384).contains(&count)
    {
        return None;
    }
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let circuit = read::circuit(originals, &mut meter)?;
    let mut values = vec![0; count];
    circuit.search(&mut values, &mut meter)?;
    let mut integers = vec![q(0); lowered.input.integer_variables as usize];
    let mut booleans = vec![false; lowered.input.boolean_variables as usize];
    for (&symbol, &index) in &lowered.integer_symbols {
        let value = values[symbol as usize];
        if value != INF {
            integers[index as usize] = q(i64::from(value))
        }
    }
    for &(flag, weight) in &circuit.flags {
        let index = lowered.boolean_symbols.get(&(flag as u32))?;
        booleans[*index as usize] = values[weight] == INF;
    }
    pipe::candidate(originals, lowered, &integers, &booleans, &mut meter).ok()
}
