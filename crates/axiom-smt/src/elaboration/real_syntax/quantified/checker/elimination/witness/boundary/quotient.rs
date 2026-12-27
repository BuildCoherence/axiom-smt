//! Exact arithmetic for atoms with one common linear denominator.
//! A division remains conditional even if its numerator cancels.
use super::*;

pub(super) struct Quotient {
    pub(super) numerator: Poly,
    pub(super) denominator: Option<String>,
}

fn variable(name: &str) -> Poly {
    Poly {
        terms: BTreeMap::from([(name.to_owned(), 1.into())]),
        ..Poly::default()
    }
}

impl Quotient {
    pub(super) fn parse(e: &mut Elimination, arg: &Expression, depth: usize) -> Option<Self> {
        e.charge(depth).ok()?;
        let numerator = match arg {
            Expression::Variable(name, Ty::Real)
                if !name.is_empty() && !name.contains(['@', '*']) =>
            {
                variable(name)
            }
            Expression::Bound(0, Ty::Real) => variable(S),
            Expression::Bound(1, Ty::Real) => variable(T),
            Expression::Number(n, Ty::Real) => Poly::constant(n.clone()),
            Expression::Application(
                op @ (Op::Add | Op::Sub | Op::Mul | Op::Div),
                Ty::Real,
                args,
            ) => {
                let mut p = Self::parse(e, args.first()?, depth + 1)?;
                if *op == Op::Sub && args.len() == 1 {
                    p.numerator = negative(&p.numerator);
                }
                for child in &args[1..] {
                    let q = Self::parse(e, child, depth + 1)?;
                    match op {
                        Op::Add | Op::Sub => p.add(e, q, *op == Op::Sub)?,
                        Op::Mul if p.denominator.is_none() || q.denominator.is_none() => {
                            p.numerator = multiply(e, &p.numerator, &q.numerator)?;
                            p.denominator = p.denominator.or(q.denominator);
                        }
                        Op::Div if q.denominator.is_none() => p.divide(q.numerator)?,
                        _ => return None,
                    }
                }
                return Some(p);
            }
            _ => return None,
        };
        Some(Self {
            numerator,
            denominator: None,
        })
    }

    pub(super) fn add(
        &mut self,
        e: &mut Elimination,
        mut other: Self,
        subtract: bool,
    ) -> Option<()> {
        match (&self.denominator, &other.denominator) {
            (Some(a), Some(b)) if a != b => return None,
            (Some(a), None) => other.numerator = multiply(e, &other.numerator, &variable(a))?,
            (None, Some(b)) => {
                self.numerator = multiply(e, &self.numerator, &variable(b))?;
                self.denominator = Some(b.clone());
            }
            _ => {}
        }
        self.numerator.add(
            &other.numerator,
            &Rational::from(if subtract { -1 } else { 1 }),
        );
        Some(())
    }

    fn divide(&mut self, divisor: Poly) -> Option<()> {
        let c = if divisor.terms.is_empty() {
            divisor.constant
        } else {
            if self.denominator.is_some() || divisor.constant != 0 || divisor.terms.len() != 1 {
                return None;
            }
            let (name, coefficient) = divisor.terms.into_iter().next()?;
            if name.contains(['*', '@']) {
                return None;
            }
            self.denominator = Some(name);
            coefficient
        };
        if c == 0 {
            return None;
        }
        self.numerator = self.numerator.clone().scaled(&c.recip());
        Some(())
    }
}
