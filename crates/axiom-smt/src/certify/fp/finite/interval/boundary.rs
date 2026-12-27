//! Look for a point in a bounded plane satisfying a transition and violating
//! a postcondition. Scan rays from interior seeds to the rectangle edges,
//! bisecting where a positive constraint changes truth. Native arithmetic
//! only proposes candidates. Replay the printed model on all source commands.

use super::*;

type Point = [f32; 2];

struct Search<'a> {
    graph: Graph<'a>,
    free: [Id; 2],
    definitions: Vec<(Id, Id)>,
    guards: Vec<Id>,
    values: Vec<f32>,
    low: Point,
    high: Point,
}

impl<'a> Search<'a> {
    fn new(graph: Graph<'a>, control: &CheckControl) -> Option<Self> {
        let mut values = vec![0.0; graph.nodes.len()];
        for (id, &node) in graph.nodes.iter().enumerate() {
            match graph.domains[id] {
                Domain::Number(f, r) => {
                    if (f.exponent, f.precision) != (8, 24) {
                        return None;
                    }
                    if let Some(Range(x, _)) = r {
                        values[id] = f32::from_bits(x.bits as u32);
                    }
                }
                Domain::Bool(Some(true)) => values[id] = 1.0,
                _ => {}
            }
            if matches!(
                node,
                Expr::Binary(_, 1.., _, _)
                    | Expr::Convert(..)
                    | Expr::Sqrt(_)
                    | Expr::Choose(..)
                    | Expr::Abs(_)
            ) {
                return None;
            }
        }
        let mut pending = graph.roots.clone();
        let mut seen = HashSet::new();
        let mut definitions = Vec::new();
        let mut guards = Vec::new();
        let mut exclusion = false;
        while let Some(id) = pending.pop() {
            control.poll().ok()?;
            if !seen.insert(id) {
                continue;
            }
            match graph.nodes[id] {
                Expr::And(x, y) => pending.extend([x, y]),
                Expr::Eq(x, y) | Expr::FpEq(x, y) => {
                    let pair = if graph.inputs.contains(&x) {
                        (x, y)
                    } else if graph.inputs.contains(&y) {
                        (y, x)
                    } else {
                        continue;
                    };
                    definitions.push(pair);
                }
                Expr::Le(..) => guards.push(id),
                Expr::Not(_) => exclusion = true,
                _ => {}
            }
        }
        if definitions.is_empty() || !exclusion {
            return None;
        }
        let free: [Id; 2] = graph
            .inputs
            .iter()
            .copied()
            .filter(|i| !definitions.iter().any(|(x, _)| x == i))
            .collect::<Vec<_>>()
            .try_into()
            .ok()?;
        let mut low = [f32::NEG_INFINITY; 2];
        let mut high = [f32::INFINITY; 2];
        for &id in &guards {
            let Expr::Le(x, y, _) = graph.nodes[id] else {
                return None;
            };
            for (k, &var) in free.iter().enumerate() {
                if var == y && graph.domains[x].range().is_some() {
                    low[k] = low[k].max(values[x]);
                }
                if var == x && graph.domains[y].range().is_some() {
                    high[k] = high[k].min(values[y]);
                }
            }
        }
        if !(0..2).all(|i| low[i] < high[i] && (high[i] - low[i]).is_finite()) {
            return None;
        }
        Some(Self {
            graph,
            free,
            definitions,
            guards,
            values,
            low,
            high,
        })
    }

    // Boolean results occupy the same scratch slots as numbers, as 0 or 1.
    fn evaluate(&mut self) {
        let v = &mut self.values;
        for (id, &node) in self.graph.nodes.iter().enumerate() {
            v[id] = match node {
                Expr::Input => continue,
                Expr::And(x, y) => v[x] * v[y],
                Expr::Not(x) => 1.0 - v[x],
                Expr::IsNan(x) => v[x].is_nan() as u8 as f32,
                Expr::Eq(x, y) | Expr::FpEq(x, y) => (v[x] == v[y]) as u8 as f32,
                Expr::Le(x, y, strict) => {
                    (if strict { v[x] < v[y] } else { v[x] <= v[y] }) as u8 as f32
                }
                Expr::Neg(x) => -v[x],
                Expr::Binary(op, _, x, y) => match op {
                    "fp.mul" => v[x] * v[y],
                    "fp.add" => v[x] + v[y],
                    "fp.sub" => v[x] - v[y],
                    "fp.div" => v[x] / v[y],
                    _ => f32::NAN,
                },
                Expr::Convert(..) | Expr::Sqrt(_) | Expr::Choose(..) | Expr::Abs(_) => f32::NAN,
            };
        }
    }

    fn probe(&mut self, point: Point, control: &CheckControl) -> Option<bool> {
        control.poll().ok()?;
        for (i, x) in self.free.into_iter().zip(point) {
            self.values[i] = x;
        }
        self.evaluate();
        for &(var, expr) in &self.definitions {
            self.values[var] = self.values[expr];
        }
        self.evaluate();
        Some(self.guards.iter().all(|&i| self.values[i] == 1.0))
    }

    fn hit(&self) -> bool {
        self.graph.roots.iter().all(|&id| self.values[id] == 1.0)
    }

    fn scan(&mut self, control: &CheckControl) -> Option<()> {
        let center = [0, 1].map(|k| self.low[k] + (self.high[k] - self.low[k]) * 0.5);
        for start in [[0.0; 2], center] {
            if !self.probe(start, control)? {
                continue;
            }
            if self.hit() {
                return Some(());
            }
            for side in 0..4 {
                let axis = side / 2;
                let other = 1 - axis;
                for step in 0..=64 {
                    let mut outside = self.low;
                    outside[axis] = if side % 2 == 0 {
                        self.low[axis]
                    } else {
                        self.high[axis]
                    };
                    outside[other] += (self.high[other] - self.low[other]) * (step as f32 / 64.0);
                    if self.probe(outside, control)? {
                        if self.hit() {
                            return Some(());
                        }
                        continue;
                    }
                    let mut inside = start;
                    for _ in 0..24 {
                        let mid = [0, 1].map(|k| (inside[k] + outside[k]) * 0.5);
                        if mid == inside || mid == outside {
                            break;
                        }
                        if self.probe(mid, control)? {
                            if self.hit() {
                                return Some(());
                            }
                            inside = mid;
                        } else {
                            outside = mid;
                        }
                    }
                }
            }
        }
        None
    }
}

// For a sum of two free inputs try a nearest-even tie at 1. Rescaling
// both addends by 3/2 can make the smaller one visible after rounding.
// Vary a single additional unit coordinate for guards, leaving the
// other inputs at zero. The printed model is the only evidence.
fn rounded_sums(
    commands: &[&SExpr],
    inputs: &[(String, Format)],
    parent: &CheckControl,
) -> Option<Outcome> {
    let control = &parent.within_work(1 << 19);
    let f = inputs.first()?.1;
    if inputs.iter().any(|(_, g)| *g != f) || f.bias() <= f.precision as i32 {
        return None;
    }
    let one = (f.bias() as u128) << (f.precision - 1);
    let scale = one | (1u128 << (f.precision - 2));
    let tie = ((f.bias() as u128) - f.precision as u128) << (f.precision - 1);
    let variable = |term: &SExpr| {
        let name = symbol(term).ok()?;
        inputs.iter().position(|(input, _)| input == name)
    };
    for command in commands {
        control.poll().ok()?;
        let [head, _, _, _, body] = items(command).ok()? else {
            continue;
        };
        if atom(head) != Some("define-fun") {
            continue;
        }
        let Ok([op, _, x, y]) = items(body) else {
            continue;
        };
        if atom(op) != Some("fp.add") {
            continue;
        }
        let (Some(x), Some(y)) = (variable(x), variable(y)) else {
            continue;
        };
        if x == y {
            continue;
        }
        for (a, b) in [(x, y), (y, x)] {
            for i in 0..inputs.len() {
                if i == a || i == b {
                    continue;
                }
                for j in 0..=inputs.len() {
                    if j == a || j == b || j == i {
                        continue;
                    }
                    control.poll().ok()?;
                    let mut bits = vec![0; inputs.len()];
                    bits[a] = one;
                    bits[b] = tie;
                    bits[i] = scale;
                    if j < bits.len() {
                        bits[j] = one;
                    }
                    let values = inputs
                        .iter()
                        .zip(bits)
                        .map(|((name, _), value)| (name.clone(), Value::Float(f, value)))
                        .collect();
                    let printed = crate::certify::fp::printed_model(values);
                    if let Ok(env) = crate::certify::fp::judge_flat(commands, &printed, control) {
                        parent.poll().ok()?;
                        return Some(Outcome::Sat(printed, Box::new(env)));
                    }
                }
            }
        }
    }
    None
}

// At a power of two the spacing changes. A strict bound may exclude the
// endpoint while admitting its immediate neighbor. For straight-line
// programs, evaluate shared nullary definitions just once per proposal.
fn dyadic_points(commands: &[&SExpr], parent: &CheckControl) -> Option<Outcome> {
    let control = &parent.within_work(1 << 16);
    let mut inputs = Vec::new();
    let mut words = HashMap::new();
    let mut definitions = false;
    for &command in commands {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        match (atom(head)?, args) {
            ("declare-fun", [name, _, sort]) | ("declare-const", [name, sort]) => {
                if inputs.len() >= 12 || (args.len() == 3 && !items(&args[1]).ok()?.is_empty()) {
                    return None;
                }
                let name = symbol(name).ok()?.to_owned();
                match Environment::default().read_sort(sort).ok()? {
                    Sort::Float(f) => inputs.push((name, f)),
                    Sort::Bits(width) if words.len() < 2 => {
                        words.insert(name, Value::Bits(width, 1.into()));
                    }
                    _ => return None,
                }
            }
            ("define-fun", [_, params, _, _]) if items(params).ok()?.is_empty() => {
                definitions = true;
            }
            ("assert", [_]) => {}
            _ => return None,
        }
    }
    if !definitions {
        return None;
    }
    if inputs.len() > 2 && words.is_empty() {
        return rounded_sums(commands, &inputs, parent);
    }
    let [(a, f), (b, g)] = inputs.as_slice() else {
        return None;
    };
    if f != g || f.bias() <= 1 {
        return None;
    }
    let one = (f.bias() as u128) << (f.precision - 1);
    let half = one - (1u128 << (f.precision - 1));
    let points = [half, one, one - 1, one + 1, half - 1, half + 1];
    for y in points {
        for x in points {
            control.poll().ok()?;
            let mut values = words.clone();
            values.insert(a.clone(), Value::Float(*f, x));
            values.insert(b.clone(), Value::Float(*f, y));
            let text = crate::certify::fp::printed_model(values);
            if let Ok(env) = crate::certify::fp::judge_flat(commands, &text, control) {
                parent.poll().ok()?;
                return Some(Outcome::Sat(text, Box::new(env)));
            }
        }
    }
    None
}

pub(crate) fn search(commands: &[&SExpr], parent: &CheckControl) -> Option<Outcome> {
    if let Some(model) = dyadic_points(commands, parent) {
        return Some(model);
    }
    let control = parent.within_work(1 << 16);
    let mut search = Search::new(Graph::read(commands, &control)?, &control)?;
    search.scan(&control)?;
    let graph = search.graph;
    let mut state = BoxState {
        values: graph.domains,
        changed: Vec::new(),
        conflict: false,
    };
    for id in graph.inputs {
        let f = state.values[id].format()?;
        let x = Float {
            format: f,
            bits: search.values[id].to_bits().into(),
        };
        state.values[id] = Domain::Number(f, Some(Range(x, x)));
    }
    witness(commands, &graph.names, &state, parent)
}
