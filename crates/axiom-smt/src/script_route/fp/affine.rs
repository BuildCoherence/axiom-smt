//! Propose a point inside a conjunction of affine FP inequalities by cyclic
//! projection (Agmon, Motzkin and Schoenberg). Native arithmetic deliberately
//! ignores intermediate rounding. The evaluator checks a candidate model,
//! or the exact enclosure checker verifies a proposed contradiction.

use super::{fp, CheckControl, Environment, HashMap, SExpr, SExprKind, TokenKind, Value};
use crate::term::floating_point::{Format, Sort};
use fp::finite::Outcome;

const VARIABLES: usize = 32;

#[derive(Default)]
struct Form {
    weights: [f64; VARIABLES],
    bias: f64,
}

impl Form {
    fn scale(mut self, factor: f64) -> Self {
        for w in &mut self.weights {
            *w *= factor;
        }
        self.bias *= factor;
        self
    }

    fn add(mut self, other: Self) -> Self {
        for (w, v) in self.weights.iter_mut().zip(other.weights) {
            *w += v;
        }
        self.bias += other.bias;
        self
    }
}

#[derive(Default)]
struct Problem<'a> {
    variables: Vec<(&'a str, Format)>,
    definitions: HashMap<&'a str, &'a SExpr>,
    rows: Vec<(Form, f64)>,
}

impl<'a> Problem<'a> {
    fn form(&self, expr: &SExpr, depth: usize, control: &CheckControl) -> Option<Form> {
        control.poll().ok()?;
        if depth > 64 {
            return None;
        }
        let child = |term: &SExpr| self.form(term, depth + 1, control);
        if let Some(name) = fp::atom(expr) {
            if let Some(body) = self.definitions.get(name) {
                return child(body);
            }
            let index = self.variables.iter().position(|&(key, _)| key == name)?;
            let mut form = Form::default();
            form.weights[index] = 1.0;
            return Some(form);
        }
        let [head, mode, a, b] = fp::items(expr).ok()? else {
            return None;
        };
        let op = fp::atom(head)?;
        if op != "fp" {
            let mode = self
                .definitions
                .get(fp::atom(mode)?)
                .copied()
                .unwrap_or(mode);
            if self.definitions.contains_key(fp::atom(mode)?)
                || !matches!(fp::atom(mode)?, "RNE" | "RNA" | "RTN" | "RTP" | "RTZ")
            {
                return None;
            }
        }
        match op {
            "fp" => {
                if ![mode,a,b].iter().all(|e| matches!(&e.kind, SExprKind::Atom(t) if matches!(t.kind, TokenKind::Binary | TokenKind::Hexadecimal))) {
                    return None;
                }
                let Value::Float(format, bits) = Environment::default()
                    .eval(expr, &HashMap::new(), control)
                    .ok()?
                else {
                    return None;
                };
                let bias = match (format.exponent, format.precision) {
                    (8, 24) => f64::from(f32::from_bits(bits as u32)),
                    (11, 53) => f64::from_bits(bits as u64),
                    _ => return None,
                };
                bias.is_finite().then_some(Form {
                    bias,
                    ..Form::default()
                })
            }
            "fp.add" => Some(child(a)?.add(child(b)?)),
            "fp.sub" => Some(child(a)?.add(child(b)?.scale(-1.0))),
            "fp.mul" => {
                let (a, b) = (child(a)?, child(b)?);
                if a.weights == [0.0; VARIABLES] {
                    Some(b.scale(a.bias))
                } else if b.weights == [0.0; VARIABLES] {
                    Some(a.scale(b.bias))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn assertion(&mut self, expr: &'a SExpr, depth: usize, control: &CheckControl) -> Option<()> {
        control.poll().ok()?;
        if depth > 64 || self.rows.len() >= 256 {
            return None;
        }
        if let Some(name) = fp::atom(expr) {
            return self.assertion(*self.definitions.get(name)?, depth + 1, control);
        }
        let (head, args) = fp::items(expr).ok()?.split_first()?;
        let (left, right) = match (fp::atom(head)?, args) {
            ("and", terms) => {
                for term in terms {
                    self.assertion(term, depth + 1, control)?;
                }
                return Some(());
            }
            ("fp.leq" | "fp.lt", [a, b]) => (a, b),
            ("fp.geq" | "fp.gt", [a, b]) => (b, a),
            _ => return None,
        };
        // Normalize each inequality to dot(weights, point) + bias <= 0.
        let row = self
            .form(left, depth, control)?
            .add(self.form(right, depth, control)?.scale(-1.0));
        let norm = row.weights.iter().map(|w| w * w).sum::<f64>().sqrt();
        if norm == 0.0 || !norm.is_finite() || !row.bias.is_finite() {
            return None;
        }
        self.rows.push((row.scale(norm.recip()), norm));
        Some(())
    }

    fn solve(&self, control: &CheckControl) -> Option<(String, Vec<f64>)> {
        // Leave a small interior margin for conversion back to the source format.
        let mut point = vec![0.0_f64; self.variables.len()];
        let mut weights = vec![0.0; self.rows.len()];
        // Nearly parallel constraints can need many sweeps for either a
        // feasible point or a stable cycle. Keep the same worst-case number
        // of row projections as 256 sweeps over the largest accepted system.
        let sweeps = (256 * 256 / self.rows.len()).min(2048);
        let mut previous = [0.0; VARIABLES];
        for sweep in 0..sweeps {
            if sweep % 16 == 0 {
                previous[..point.len()].copy_from_slice(&point);
            }
            let mut worst = 0.0f64;
            for ((row, norm), weight) in self.rows.iter().zip(&mut weights) {
                control.poll().ok()?;
                let distance = row.bias
                    + 1e-4
                    + point
                        .iter()
                        .zip(&row.weights)
                        .map(|(x, w)| x * w)
                        .sum::<f64>();
                // At a repeating cycle the displacements sum to zero, so
                // their lengths suggest multipliers for the original rows.
                *weight = distance.max(0.0) / norm;
                if distance > 0.0 {
                    worst = worst.max(distance);
                    for (x, w) in point.iter_mut().zip(&row.weights) {
                        *x -= distance * w;
                    }
                }
            }
            // A repeating cycle already supplies the candidate multipliers.
            // Only the exact checker can turn them into a refutation.
            if worst < 1e-6
                || (sweep % 16 == 0
                    && point
                        .iter()
                        .zip(&previous)
                        .all(|(x, y)| (x - y).abs() < 1e-12))
            {
                break;
            }
        }
        let mut values = HashMap::new();
        for (&(name, format), x) in self.variables.iter().zip(point) {
            if !x.is_finite() {
                return None;
            }
            let bits = match (format.exponent, format.precision) {
                (8, 24) => u128::from((x as f32).to_bits()),
                (11, 53) => u128::from(x.to_bits()),
                _ => return None,
            };
            values.insert(name.to_owned(), Value::Float(format, bits));
        }
        Some((fp::printed_model(values), weights))
    }
}

pub(super) fn check(commands: &[&SExpr], control: &CheckControl) -> Option<Outcome> {
    if commands.len() > 4096 {
        return None;
    }
    let probe = control.within_work(1 << 17);
    let mut problem = Problem::default();
    let env = Environment::default();
    for command in commands {
        probe.poll().ok()?;
        let (head, args) = fp::items(command).ok()?.split_first()?;
        match (fp::atom(head)?, args) {
            ("declare-const", [name, sort]) | ("declare-fun", [name, _, sort]) => {
                if problem.variables.len() == VARIABLES
                    || (args.len() == 3 && !fp::items(&args[1]).ok()?.is_empty())
                {
                    return None;
                }
                let Sort::Float(format) = env.read_sort(sort).ok()? else {
                    return None;
                };
                problem.variables.push((fp::symbol(name).ok()?, format));
            }
            ("define-fun", [name, params, _, body]) if fp::items(params).ok()?.is_empty() => {
                // Keep even unused definitions shallow when the checker copies them.
                if let Ok(parts) = fp::items(body) {
                    if parts.len() > 256
                        || parts.iter().any(|p| !matches!(p.kind, SExprKind::Atom(_)))
                    {
                        return None;
                    }
                }
                if problem
                    .definitions
                    .insert(fp::symbol(name).ok()?, body)
                    .is_some()
                {
                    return None;
                }
            }
            ("assert", [term]) => problem.assertion(term, 0, &probe)?,
            _ => return None,
        }
    }
    if problem.rows.is_empty() || problem.variables.len() < 2 {
        return None;
    }
    let (text, weights) = problem.solve(&probe)?;
    if let Ok(env) = fp::judge(commands, &text, &probe) {
        control.poll().ok()?;
        return Some(Outcome::Sat(text, Box::new(env)));
    }
    let peak = weights.iter().copied().fold(0.0_f64, f64::max);
    if !peak.is_finite() || peak == 0.0 {
        return None;
    }
    let multipliers = weights
        .into_iter()
        .map(|v| (v / peak * f64::from(u32::MAX)).round() as u32)
        .collect::<Vec<_>>();
    fp::finite::affine::refuted(commands, &multipliers, &probe)?;
    control.poll().ok()?;
    Some(Outcome::Unsat)
}
