//! Bounded sparse integer coefficients. Refuse non-integral coefficients or
//! overflow here. Model reconstruction uses exact rational arithmetic.

use rug::Rational;
use std::collections::BTreeMap;

#[derive(Clone, Default, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Form {
    pub terms: BTreeMap<u32, i64>,
    pub offset: i64,
}

impl Form {
    pub fn scale(&mut self, factor: i64) -> Option<()> {
        if factor == 0 {
            *self = Self::default();
            return Some(());
        }
        for c in self.terms.values_mut().chain([&mut self.offset]) {
            *c = c.checked_mul(factor)?;
        }
        Some(())
    }

    pub fn add(&mut self, other: &Form, factor: i64) -> Option<()> {
        self.offset = self.offset.checked_add(other.offset.checked_mul(factor)?)?;
        for (&x, &c) in &other.terms {
            let entry = self.terms.entry(x).or_default();
            *entry = entry.checked_add(c.checked_mul(factor)?)?;
            if *entry == 0 {
                self.terms.remove(&x);
            }
        }
        (self.terms.len() <= 64).then_some(())
    }

    fn value(&self, values: &[Rational]) -> Rational {
        let mut value = Rational::from(self.offset);
        for (&x, &c) in &self.terms {
            value += values[x as usize].clone() * c;
        }
        value
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Relation {
    Eq,
    Le,
    Lt,
}

/// The form is compared to zero.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Row(pub Relation, pub Form);

impl Row {
    pub fn holds(&self, values: &[Rational]) -> bool {
        let v = self.1.value(values);
        match self.0 {
            Relation::Eq => v == 0,
            Relation::Le => v <= 0,
            Relation::Lt => v < 0,
        }
    }

    pub fn cancel(&self, x: u32, pivot: &Self) -> Option<Self> {
        let mut form = self.1.clone();
        let a = form.terms[&x];
        let b = pivot.1.terms[&x];
        form.scale(b.checked_abs()?)?;
        form.add(&pivot.1, a.checked_mul(-b.signum())?)?;
        // Positive multiples preserve inequality direction. Only equations
        // can serve as pivots for coefficients with the same sign.
        let relation = if pivot.0 == Relation::Lt {
            Relation::Lt
        } else {
            self.0
        };
        let mut gcd = form.offset.checked_abs()?;
        for c in form.terms.values() {
            let mut d = c.checked_abs()?;
            while d != 0 {
                (gcd, d) = (d, gcd % d);
            }
        }
        if gcd > 1 {
            for c in form.terms.values_mut().chain([&mut form.offset]) {
                *c /= gcd;
            }
        }
        Some(Self(relation, form))
    }

    pub fn render(&self) -> String {
        fn number(c: i64) -> String {
            if c < 0 {
                format!("(- {})", c.unsigned_abs())
            } else {
                c.to_string()
            }
        }
        let mut terms = Vec::new();
        for (&x, &c) in &self.1.terms {
            terms.push(if c == 1 {
                format!("p{x}")
            } else {
                format!("(* {} p{x})", number(c))
            });
        }
        if self.1.offset != 0 {
            terms.push(number(self.1.offset));
        }
        let lhs = if terms.len() == 1 {
            terms.remove(0)
        } else {
            format!("(+ {})", terms.join(" "))
        };
        let op = match self.0 {
            Relation::Eq => "=",
            Relation::Le => "<=",
            Relation::Lt => "<",
        };
        format!("({op} {lhs} 0)")
    }
}

// Later eliminations have already been undone. Set x to zero to evaluate
// the constant part of each bound with all its other variables fixed.
pub(super) fn lift(x: u32, rows: &[Row], values: &mut [Rational]) -> Option<()> {
    values[x as usize] = Rational::new();
    let (mut lower, mut upper): (Option<Rational>, Option<Rational>) = (None, None);
    for Row(relation, form) in rows {
        let c = form.terms[&x];
        let v = -form.value(values) / c;
        if *relation == Relation::Eq {
            lower = Some(v.clone());
            upper = Some(v);
            break;
        }
        if c < 0 {
            lower = Some(lower.map_or(v.clone(), |b| b.max(v)));
        } else {
            upper = Some(upper.map_or(v.clone(), |b| b.min(v)));
        }
    }
    let v: Rational = match (lower, upper) {
        (Some(a), Some(b)) => (a + b) / 2,
        (Some(a), None) => a + 1,
        (None, Some(b)) => b - 1,
        _ => return None,
    };
    if v.numer()
        .significant_bits()
        .max(v.denom().significant_bits())
        > 4096
    {
        return None;
    }
    values[x as usize] = v;
    Some(())
}
