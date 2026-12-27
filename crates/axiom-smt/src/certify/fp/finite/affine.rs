//! Check a nonnegative combination of rounded floating-point inequalities.
//! Rebuild the rows from the source, independently of the searcher's forms.
//! All arithmetic here is exact. Each intermediate result is enclosed by a
//! linear expression plus a symmetric interval for accumulated rounding error.

use super::*;
use crate::certify::fp::Float;
use crate::reader::TokenKind;
use crate::term::floating_point::Format;
use rug::Rational;

#[derive(Default)]
struct Enclosure {
    weights: Vec<Rational>,
    bias: Rational,
    error: Rational,
}

impl Enclosure {
    fn scaled(mut self, factor: &Rational) -> Self {
        for w in &mut self.weights {
            *w *= factor;
        }
        self.bias *= factor;
        self.error *= factor.clone().abs();
        self
    }

    fn add(&mut self, other: Self) {
        for (w, v) in self.weights.iter_mut().zip(other.weights) {
            *w += v;
        }
        self.bias += other.bias;
        self.error += other.error;
    }

    fn radius(&self, bounds: &[Rational]) -> Rational {
        let mut radius = self.error.clone();
        for (w, b) in self.weights.iter().zip(bounds) {
            radius += w.clone().abs() * b;
        }
        radius
    }

    fn rounded(mut self, bounds: &[Rational], format: Format) -> Option<Self> {
        self.error += roundoff(self.bias.clone().abs() + self.radius(bounds), format)?;
        Some(self)
    }
}

pub(super) fn roundoff(mut magnitude: Rational, format: Format) -> Option<Rational> {
    // For binary32/64 this cutoff is far below overflow. In each normal
    // binade one spacing is at most |x| * 2^(1-p). Using at least 1 also
    // covers subnormals and zero. One spacing covers all five modes.
    if magnitude > (1_u64 << 63) {
        return None;
    }
    if magnitude < 1 {
        magnitude = Rational::from(1);
    }
    Some(magnitude >> (format.precision - 1))
}

struct Check<'a> {
    source: &'a Analysis<'a>,
    format: Format,
    bounds: Vec<Rational>,
}

impl<'a> Check<'a> {
    fn resolve(&self, mut term: &'a SExpr) -> Option<&'a SExpr> {
        for _ in 0..64 {
            self.source.control.poll().ok()?;
            let Some(def) = atom(term).and_then(|n| self.source.env.functions.get(n)) else {
                return Some(term);
            };
            if !def.parameters.is_empty() {
                return None;
            }
            term = &def.body;
        }
        None
    }

    fn variable(&self, term: &SExpr) -> Option<usize> {
        let name = symbol(term).ok()?;
        self.source.declarations.iter().position(|(n, _)| n == name)
    }

    fn constant(&self, term: &SExpr) -> Option<Rational> {
        let [op, s, e, m] = items(term).ok()? else {
            return None;
        };
        if atom(op)? != "fp" || ![s,e,m].iter().all(|part| {
            matches!(&part.kind, SExprKind::Atom(t) if matches!(t.kind,TokenKind::Binary | TokenKind::Hexadecimal))
        }) {
            return None;
        }
        let Value::Float(format, bits) = Environment::default()
            .eval(term, &HashMap::new(), self.source.control)
            .ok()?
        else {
            return None;
        };
        let number = Float { format, bits };
        (format == self.format && !number.nan() && !number.inf()).then(|| number.rational())
    }

    fn rows(
        &self,
        term: &'a SExpr,
        rows: &mut Vec<(&'a SExpr, &'a SExpr)>,
        depth: usize,
    ) -> Option<()> {
        if depth > 64 || rows.len() >= 256 {
            return None;
        }
        let (op, args) = items(self.resolve(term)?).ok()?.split_first()?;
        match (atom(op)?, args) {
            ("and", terms) => {
                for t in terms {
                    self.rows(t, rows, depth + 1)?;
                }
            }
            ("fp.leq" | "fp.lt", [x, y]) => rows.push((self.resolve(x)?, self.resolve(y)?)),
            ("fp.geq" | "fp.gt", [x, y]) => rows.push((self.resolve(y)?, self.resolve(x)?)),
            _ => return None,
        }
        Some(())
    }

    fn enclose(&self, term: &'a SExpr, depth: usize) -> Option<Enclosure> {
        if depth > 64 {
            return None;
        }
        let term = self.resolve(term)?;
        if let Some(i) = self.variable(term) {
            let mut result = self.zero();
            result.weights[i] = Rational::from(1);
            return Some(result);
        }
        if let Some(bias) = self.constant(term) {
            return Some(Enclosure {
                bias,
                ..self.zero()
            });
        }
        let [op, mode, a, b] = items(term).ok()? else {
            return None;
        };
        let mode = atom(self.resolve(mode)?)?;
        if self.source.env.values.contains_key(mode)
            || !matches!(mode, "RNE" | "RNA" | "RTP" | "RTN" | "RTZ")
        {
            return None;
        }
        let left = self.resolve(a)?;
        let right = self.resolve(b)?;
        let row = match atom(op)? {
            "fp.mul" => {
                if let Some(c) = self.constant(left) {
                    self.enclose(right, depth + 1)?.scaled(&c)
                } else {
                    self.enclose(left, depth + 1)?
                        .scaled(&self.constant(right)?)
                }
            }
            "fp.add" | "fp.sub" => {
                let mut x = self.enclose(left, depth + 1)?;
                let y = self.enclose(right, depth + 1)?;
                x.add(if atom(op)? == "fp.sub" {
                    y.scaled(&Rational::from(-1))
                } else {
                    y
                });
                x
            }
            _ => return None,
        };
        row.rounded(&self.bounds, self.format)
    }

    fn zero(&self) -> Enclosure {
        Enclosure {
            weights: vec![Rational::new(); self.bounds.len()],
            ..Enclosure::default()
        }
    }

    fn contradiction(mut self, multipliers: &[u32]) -> Option<()> {
        let mut rows = Vec::new();
        for term in &self.source.assertions {
            self.rows(term, &mut rows, 0)?;
        }
        if rows.len() != multipliers.len() {
            return None;
        }
        // Direct comparisons with finite literals rule out NaN. A lower
        // and upper bound together rule out infinities as well.
        let mut covered = vec![0u8; self.bounds.len()];
        for &(a, b) in &rows {
            for (x, c, side) in [(a, b, 1), (b, a, 2)] {
                if let (Some(i), Some(value)) = (self.variable(x), self.constant(c)) {
                    covered[i] |= side;
                    let absolute = value.abs();
                    if absolute > self.bounds[i] {
                        self.bounds[i] = absolute;
                    }
                }
            }
        }
        if covered.iter().any(|mask| *mask != 3) {
            return None;
        }
        let mut sum = self.zero();
        for ((a, b), &weight) in rows.into_iter().zip(multipliers) {
            if weight == 0 {
                continue;
            }
            let w = Rational::from(weight);
            sum.add(self.enclose(a, 0)?.scaled(&w));
            sum.add(self.enclose(b, 0)?.scaled(&-w));
        }
        // Every satisfying assignment makes the weighted left-minus-right
        // sum nonpositive. Even the worst-case lower bound must be positive.
        (sum.bias > sum.radius(&self.bounds)).then_some(())
    }
}

pub(crate) fn refuted(
    commands: &[&SExpr],
    multipliers: &[u32],
    control: &CheckControl,
) -> Option<()> {
    let source = Analysis::read(commands, control).ok()?;
    let Sort::Float(format) = source.declarations.first()?.1 else {
        return None;
    };
    if !matches!((format.exponent, format.precision), (8, 24) | (11, 53))
        || source.declarations.len() > 32
        || source
            .declarations
            .iter()
            .any(|(_, s)| *s != Sort::Float(format))
        || source
            .env
            .functions
            .values()
            .any(|f| !f.parameters.is_empty())
    {
        return None;
    }
    Check {
        source: &source,
        format,
        bounds: vec![Rational::new(); source.declarations.len()],
    }
    .contradiction(multipliers)?;
    control.poll().ok()
}
