//! Additional necessary conditions on the linear relaxation of a real
//! instance. Every product variable can take the actual value of its
//! monomial. No sign or order premise is assumed without a guard.

use super::*;

#[derive(Default)]
struct Products {
    names: BTreeMap<Vec<String>, String>,
    factors: BTreeMap<String, Vec<String>>,
}

fn var(name: &str) -> Expression {
    Expression::Variable(name.to_owned(), Ty::Real)
}

fn le(a: Expression, b: Expression) -> Result<Expression, String> {
    application(Op::Leq, Ty::Boolean, vec![a, b])
}

fn implies(guards: Vec<Expression>, claim: Expression) -> Result<Expression, String> {
    application(
        Op::Implies,
        Ty::Boolean,
        vec![connect(Op::And, guards)?, claim],
    )
}

impl Products {
    fn factors(&self, name: &str) -> Vec<String> {
        self.factors
            .get(name)
            .cloned()
            .unwrap_or_else(|| vec![name.to_owned()])
    }

    // Extract scalar factors before interning a product. Associative
    // variants such as (xy)z and x(yz) must have the same interpretation.
    fn lift(
        &mut self,
        e: &mut Elimination,
        term: &mut Expression,
        depth: usize,
    ) -> Result<(), String> {
        e.charge(depth)?;
        let Expression::Application(op, _, args) = term else {
            return Ok(());
        };
        // Forget the whole quotient before descending into its numerator.
        // Every original model can assign this variable the actual quotient,
        // including the model's chosen result when the divisor is zero.
        if *op == Op::Div && !matches!(args.as_slice(), [_, Expression::Number(n, _)] if n != &0) {
            *term = e.variable(Ty::Real);
            return Ok(());
        }
        for child in args.iter_mut() {
            self.lift(e, child, depth + 1)?;
        }
        if *op != Op::Mul {
            return Ok(());
        }
        // A rational multiple of a sum remains linear once the inner
        // products have names. Keep it as a linear combination.
        if let Ok(linear) = e.numeric(term, depth) {
            *term = e.expression(&linear)?;
            return Ok(());
        }
        let Expression::Application(_, _, args) = term else {
            return Err("product expected".into());
        };
        let mut scale = Rational::from(1);
        let mut factors = Vec::new();
        for arg in args {
            let linear = e.numeric(arg, depth + 1)?;
            if linear.terms.is_empty() {
                scale *= linear.constant;
            } else if linear.terms.len() == 1 && linear.constant == 0 {
                let (name, coefficient) = linear.terms.first_key_value().unwrap();
                scale *= coefficient;
                factors.extend(self.factors(name));
            } else {
                return Err("non-monomial factor".into());
            }
            if factors.len() > 3 {
                return Err("product degree".into());
            }
        }
        if factors.len() < 2 {
            return Ok(());
        }
        factors.sort();
        let name = if let Some(name) = self.names.get(&factors) {
            name.clone()
        } else {
            if self.names.len() >= 8 {
                return Err("product count".into());
            }
            let name = e.variable(Ty::Real).print()?;
            self.names.insert(factors.clone(), name.clone());
            self.factors.insert(name.clone(), factors);
            name
        };
        let atom = e.atom(var(&name))?;
        *term = e.expression(&atom.scaled(&scale))?;
        Ok(())
    }

    fn order(&self, clauses: &mut Vec<Expression>) -> Result<(), String> {
        let zero = number(0.into(), Ty::Real)?;
        for (xs, x) in &self.names {
            let positive = xs
                .iter()
                .map(|s| le(zero.clone(), var(s)))
                .collect::<Result<_, _>>()?;
            clauses.push(implies(positive, le(zero.clone(), var(x))?)?);
            // Replace one factor at a time. All left factors except i
            // must be nonnegative. Change i first, so its old value may
            // be negative but its new value must be nonnegative.
            for (ys, y) in &self.names {
                if x == y || xs.len() != ys.len() {
                    continue;
                }
                for i in 0..xs.len() {
                    if i > 0 && xs[i] == xs[i - 1] {
                        continue;
                    }
                    for j in 0..ys.len() {
                        if j > 0 && ys[j] == ys[j - 1] {
                            continue;
                        }
                        let mut guards = vec![
                            le(var(&xs[i]), var(&ys[j]))?,
                            le(zero.clone(), var(&ys[j]))?,
                        ];
                        let left = xs.iter().enumerate().filter(|(k, _)| *k != i);
                        let right = ys.iter().enumerate().filter(|(k, _)| *k != j);
                        for ((_, a), (_, b)) in left.zip(right) {
                            guards.push(le(zero.clone(), var(a))?);
                            guards.push(le(var(a), var(b))?);
                        }
                        clauses.push(implies(guards, le(var(x), var(y))?)?);
                    }
                }
            }
        }
        Ok(())
    }

    // Multiply a comparison through by a nonnegative variable only
    // when the products needed by the result are already available.
    fn scaled(
        &self,
        e: &mut Elimination,
        input: &Expression,
        clauses: &mut Vec<Expression>,
    ) -> Result<(), String> {
        let mut pending = vec![input];
        let factors = self
            .names
            .keys()
            .flatten()
            .collect::<std::collections::BTreeSet<_>>();
        let zero = number(0.into(), Ty::Real)?;
        while let Some(term) = pending.pop() {
            e.charge(0)?;
            let Expression::Application(op, _, args) = term else {
                continue;
            };
            pending.extend(args);
            let [a, b] = args.as_slice() else { continue };
            let (lo, hi) = match op {
                Op::Leq | Op::Lt => (a, b),
                Op::Geq | Op::Gt => (b, a),
                _ => continue,
            };
            let mut delta = e.numeric(hi, 0)?;
            delta.add(&e.numeric(lo, 0)?, &Rational::from(-1));
            if delta.terms.len() < 2 {
                continue;
            }
            'factor: for &f in &factors {
                let mut scaled = e.atom(var(f))?.scaled(&delta.constant);
                for (name, c) in &delta.terms {
                    let mut key = self.factors(name);
                    key.push(f.clone());
                    key.sort();
                    let Some(product) = self.names.get(&key) else {
                        continue 'factor;
                    };
                    scaled.add(&e.atom(var(product))?, c);
                }
                let guards = vec![le(zero.clone(), var(f))?, le(lo.clone(), hi.clone())?];
                clauses.push(implies(guards, le(zero.clone(), e.expression(&scaled)?)?)?);
            }
        }
        Ok(())
    }
}

pub(super) fn refute(e: &mut Elimination, mut query: Expression) -> Option<()> {
    let mut products = Products::default();
    products.lift(e, &mut query, 0).ok()?;
    if products.names.is_empty() {
        return None;
    }
    let mut clauses = Vec::new();
    products.order(&mut clauses).ok()?;
    products.scaled(e, &query, &mut clauses).ok()?;
    clauses.push(query);
    e.refute(connect(Op::And, clauses).ok()?).ok()
}
