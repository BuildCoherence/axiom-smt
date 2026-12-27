//! One-sided real witnesses for a negated existential followed by a
//! universal. If the negation holds, every t has a counterexample s.
//! Some clause must recur as t approaches a proposed boundary from
//! below. Eliminate s before taking limits, since it may depend on t.
use super::*;

// Use Linear's exact coefficient arithmetic with one key per monomial.
// Only simple free variable names and these two local names enter a key.
const T: &str = "@t";
const S: &str = "@s";
type Poly = Linear;

fn negative(p: &Poly) -> Poly {
    p.clone().scaled(&(-1).into())
}

fn multiply(e: &mut Elimination, a: &Poly, b: &Poly) -> Option<Poly> {
    if a.terms.len() * b.terms.len() > 256 {
        return None;
    }
    let mut p = a.clone().scaled(&b.constant);
    for (x, c) in &b.terms {
        e.charge(0).ok()?;
        *p.terms.entry(x.clone()).or_default() += Rational::from(c * &a.constant);
        for (y, d) in &a.terms {
            let mut factors = x.split('*').chain(y.split('*')).collect::<Vec<_>>();
            if factors.len() > 6 {
                return None;
            }
            factors.sort_unstable();
            *p.terms.entry(factors.join("*")).or_default() += Rational::from(c * d);
        }
    }
    p.terms.retain(|_, c| c != &0);
    Some(p)
}

mod cancel;
mod quotient;
mod slack;
use quotient::Quotient;

// Keep the Boolean structure intact for the existing DNF converter.
// Each atomic comparison gets a separate name for its exact difference.
fn name_atoms(
    e: &mut Elimination,
    body: &mut Expression,
    atoms: &mut HashMap<String, Option<Quotient>>,
    depth: usize,
) -> Option<()> {
    e.charge(depth).ok()?;
    let Expression::Application(op, Ty::Boolean, args) = body else {
        return None;
    };
    match op {
        Op::And | Op::Or | Op::Implies | Op::Not | Op::True | Op::False => {
            for arg in args {
                name_atoms(e, arg, atoms, depth + 1)?;
            }
        }
        Op::Leq | Op::Geq | Op::Lt | Op::Gt | Op::Equal | Op::Distinct
            if args.len() == 2 && atoms.len() < 32 =>
        {
            let difference = (|| {
                let mut p = Quotient::parse(e, &args[0], depth + 1)?;
                let q = Quotient::parse(e, &args[1], depth + 1)?;
                p.add(e, q, true)?;
                Some(p)
            })();
            e.charge(depth).ok()?;
            let var = e.variable(Ty::Real);
            atoms.insert(var.print().ok()?, difference);
            *args = vec![var, number(0.into(), Ty::Real).ok()?];
        }
        _ => return None,
    }
    Some(())
}

fn coefficients(p: &Poly, var: &str) -> Option<[Poly; 3]> {
    let mut parts: [Poly; 3] = Default::default();
    parts[0].constant = p.constant.clone();
    for (name, c) in &p.terms {
        let mut power = 0;
        let mut factors = Vec::new();
        for x in name.split('*') {
            if x == var {
                power += 1;
            } else {
                factors.push(x);
            }
        }
        let part = parts.get_mut(power)?;
        if factors.is_empty() {
            part.constant += c;
        } else {
            *part.terms.entry(factors.join("*")).or_default() += c;
        }
    }
    Some(parts)
}

fn independent(p: &Poly, var: &str) -> bool {
    p.terms
        .keys()
        .all(|name| !name.split('*').any(|x| x == var))
}

// A row is p <= 0, or p < 0 when strict. Keep consequences independent
// of s, including sums of one row and a positive multiple of another.
fn remove_response(e: &mut Elimination, rows: &[Bound], b: &Poly) -> Option<Vec<Bound>> {
    let mut result = Vec::new();
    for row in rows {
        if independent(&row.value, S) {
            result.push(row.clone());
            continue;
        }
        let scaled = multiply(e, &row.value, b)?;
        for other in rows {
            if independent(&other.value, S) {
                continue;
            }
            let mut value = scaled.clone();
            value.add(&other.value, &1.into());
            if independent(&value, S) {
                result.push(Bound {
                    value,
                    strict: row.strict || other.strict,
                });
            }
        }
    }
    Some(result)
}

// At t = (a - h)/b, h > 0 tending to zero and b > 0, multiply
// by b^degree and take the limit. A linear row with negative slope
// cannot attain equality at the boundary while holding to its left.
fn limit(e: &mut Elimination, row: Bound, a: &Poly, b: &Poly) -> Option<Bound> {
    if independent(&row.value, T) {
        return Some(row);
    }
    let [c, d, f] = coefficients(&row.value, T)?;
    let mut value = multiply(e, &c, b)?;
    value.add(&multiply(e, &d, a)?, &1.into());
    let strict = if f == Poly::default() {
        d == negative(b) || (d.terms.is_empty() && d.constant < 0)
    } else {
        value = multiply(e, &value, b)?;
        let square = multiply(e, a, a)?;
        value.add(&multiply(e, &f, &square)?, &1.into());
        false
    };
    Some(Bound { value, strict })
}

// Opposite rows establish an equation. It remains zero when multiplied
// by any variable, even when that variable has unknown sign. Try
// factors of mixed terms in strict inequalities.
fn multiples(e: &mut Elimination, rows: &[Bound]) -> Option<Vec<Bound>> {
    let mut factors = std::collections::BTreeSet::new();
    for row in rows.iter().filter(|r| r.strict) {
        for key in row.value.terms.keys() {
            if let Some((x, y)) = key.split_once('*') {
                if x != y && !y.contains('*') {
                    factors.extend([x, y]);
                }
            }
        }
    }
    let mut extra = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        if !row.value.terms.keys().any(|k| !k.contains('*')) {
            continue;
        }
        let opposite = negative(&row.value);
        if !rows[..i].iter().any(|r| r.value == opposite) {
            continue;
        }
        for name in factors.iter().take(8) {
            let factor = Poly {
                terms: BTreeMap::from([(name.to_string(), 1.into())]),
                ..Poly::default()
            };
            let value = multiply(e, &row.value, &factor)?;
            extra.push(Bound {
                value: negative(&value),
                strict: false,
            });
            extra.push(Bound {
                value,
                strict: false,
            });
        }
    }
    Some(extra)
}

fn impossible(e: &mut Elimination, mut rows: Vec<Bound>) -> Option<()> {
    let count = rows.len();
    if count > 20 {
        return None;
    }
    // Products of nonpositive rows are nonnegative. Keep monomials
    // independent in the final Fourier-Motzkin relaxation.
    for i in 0..count {
        for j in 0..=i {
            let x = &rows[i];
            let y = &rows[j];
            let value = negative(&multiply(e, &x.value, &y.value)?);
            rows.push(Bound {
                value,
                strict: x.strict && y.strict,
            });
        }
    }
    project(e, rows)
}

fn project(e: &mut Elimination, rows: Vec<Bound>) -> Option<()> {
    let mut clause = Clause {
        bounds: rows,
        ..Clause::default()
    };
    if !e.simplify(&mut clause).ok()? {
        return Some(());
    }
    loop {
        if clause.bounds.len() > 256 {
            return None;
        }
        let mut cost = BTreeMap::<&str, [usize; 2]>::new();
        for row in &clause.bounds {
            for (name, coefficient) in &row.value.terms {
                cost.entry(name).or_default()[usize::from(coefficient > &0)] += 1;
            }
        }
        let key = cost
            .into_iter()
            .min_by_key(|(_, [a, b])| a * b)?
            .0
            .to_owned();
        match e.project_plain(clause, &key).ok()? {
            None => return Some(()),
            Some(next) => clause = next,
        }
    }
}

fn excludes(e: &mut Elimination, rows: &[Bound], a: &Poly, b: &Poly) -> Option<()> {
    let mut limits = Vec::new();
    for row in remove_response(e, rows, b)? {
        limits.push(limit(e, row, a, b)?);
    }
    impossible(e, limits)
}

fn clauses(e: &mut Elimination, mut matrix: Expression, positive: bool) -> Option<Dnf> {
    let mut atoms = HashMap::new();
    name_atoms(e, &mut matrix, &mut atoms, 0)?;
    if !positive && atoms.values().any(Option::is_none) {
        return None;
    }
    let clauses = e.dnf(&matrix, positive, 0).ok()?;
    if clauses.len() > 16 {
        return None;
    }
    let mut pending = Vec::new();
    for mut clause in clauses {
        // Discard an unsupported comparison only after its polarity
        // has been resolved. Removing a conjunct weakens this branch,
        // so refuting the remainder still rules out the original.
        clause.bounds.retain(|row| {
            !row.value
                .terms
                .keys()
                .any(|name| matches!(atoms.get(name), Some(None)))
        });
        if clause.bounds.len() > 24 {
            return None;
        }
        let mut required = std::collections::BTreeSet::new();
        let mut positive_vars = std::collections::BTreeSet::new();
        for row in &mut clause.bounds {
            let mut p = Poly::constant(row.value.constant.clone());
            let mut cleared = false;
            for (name, c) in &row.value.terms {
                let atom = atoms.get(name)?.as_ref()?;
                if let Some(d) = &atom.denominator {
                    // Only a single comparison to zero can be scaled in
                    // isolation. Keep the limit and tuple paths polynomial.
                    if !positive || row.value.terms.len() != 1 || row.value.constant != 0 {
                        return None;
                    }
                    required.insert(d.clone());
                    cleared = true;
                }
                p.add(&atom.numerator, c);
            }
            if !cleared && row.strict {
                if let Some(name) = nonnegative(&p) {
                    positive_vars.insert(name.to_string());
                }
            }
            row.value = p;
        }
        if !required.is_subset(&positive_vars) {
            return None;
        }
        if !required.is_empty() {
            let original = clause.bounds.len();
            signed_monomials(e, &mut clause.bounds)?;
            // A contradictory disjunct can be discarded. Use only
            // the original rows to search for slack substitutions.
            if project(e, clause.bounds.clone()).is_some()
                || slack::refute(e, &clause.bounds[..original], &required).is_some()
            {
                continue;
            }
        }
        pending.push(clause);
    }
    Some(pending)
}

// For a tuple proposed by affine equations, check the entire
// substituted body for all parameter values. Keep equation multiples
// separate from pairwise inequality products to bound projection cost.
pub(super) fn refute_tuple(e: &Elimination, instance: Expression) -> Option<()> {
    let mut local = Elimination::new(Rc::clone(&e.control), false);
    local.remaining = e.remaining.min(100_000);
    for clause in clauses(&mut local, instance, false)? {
        let mut rows = clause.bounds;
        rows.extend(multiples(&mut local, &rows)?);
        project(&mut local, rows)?;
    }
    Some(())
}

fn nonnegative(p: &Poly) -> Option<&str> {
    if p.constant != 0 || p.terms.len() != 1 {
        return None;
    }
    let (name, c) = p.terms.first_key_value()?;
    (c < &0 && !name.contains('*')).then_some(name)
}

fn signed_monomials(e: &mut Elimination, rows: &mut Vec<Bound>) -> Option<()> {
    let mut extra = std::collections::BTreeSet::new();
    let mut known: std::collections::BTreeSet<_> =
        rows.iter().filter_map(|r| nonnegative(&r.value)).collect();
    // In -a*x + b*y + c <= 0 with a,b > 0 and c >= 0, y >= 0
    // implies x >= 0. Follow chains before checking the products.
    loop {
        let before = known.len();
        for row in rows.iter() {
            e.charge(0).ok()?;
            let p = &row.value;
            if p.constant < 0 || p.terms.len() != 2 {
                continue;
            }
            if let Some((x, _)) = p.terms.iter().find(|(x, a)| !x.contains('*') && *a < &0) {
                if p.terms
                    .iter()
                    .any(|(y, b)| b > &0 && known.contains(y.as_str()))
                {
                    known.insert(x.as_str());
                }
            }
        }
        if before == known.len() {
            break;
        }
    }
    for name in rows.iter().flat_map(|row| row.value.terms.keys()) {
        e.charge(0).ok()?;
        if name.contains('*') && name.split('*').all(|x| known.contains(x)) {
            extra.insert(name.clone());
            if extra.len() > 128 {
                return None;
            }
        }
    }
    rows.extend(extra.into_iter().map(|name| Bound {
        value: Poly {
            terms: BTreeMap::from([(name, (-1).into())]),
            ..Poly::default()
        },
        strict: false,
    }));
    Some(())
}

// A ground instance already fixes the witness. Check the resulting
// inequalities by linear projection before trying pairwise products.
pub(super) fn ground(e: &Elimination, query: Expression) -> Option<()> {
    let mut local = Elimination::new(Rc::clone(&e.control), false);
    local.remaining = e.remaining.min(100_000);
    for clause in clauses(&mut local, query, true)? {
        if project(&mut local, clause.bounds.clone()).is_none()
            && cancel::refute(&mut local, &clause.bounds).is_none()
        {
            impossible(&mut local, clause.bounds)?;
        }
    }
    Some(())
}

// A parameter appearing in a response bound may itself be a witness.
// Fix only T. A refutation must still exclude every possible S.
fn fixed(e: &mut Elimination, clauses: &[Clause], name: &str) -> Option<()> {
    let value = Poly {
        terms: BTreeMap::from([(name.to_owned(), 1.into())]),
        ..Poly::default()
    };
    for clause in clauses {
        let mut rows = clause.bounds.clone();
        for row in &mut rows {
            if !independent(&row.value, T) {
                row.value = substitute(e, &row.value, T, &value)?;
            }
        }
        // The proposed value may multiply a linear bound in the goal.
        // Generate only those products when the value is nonnegative.
        if rows.iter().any(|r| nonnegative(&r.value) == Some(name)) {
            for i in 0..rows.len() {
                if rows[i].value.terms.keys().all(|key| !key.contains('*')) {
                    rows.push(Bound {
                        value: multiply(e, &rows[i].value, &value)?,
                        strict: false,
                    });
                }
            }
        }
        signed_monomials(e, &mut rows)?;
        project(e, rows)?;
    }
    Some(())
}

fn substitute(e: &mut Elimination, p: &Poly, variable: &str, value: &Poly) -> Option<Poly> {
    let [mut result, linear, quadratic] = coefficients(p, variable)?;
    let mut factor = multiply(e, &quadratic, value)?;
    factor.add(&linear, &1.into());
    result.add(&multiply(e, &factor, value)?, &1.into());
    Some(result)
}

// Every counterexample clause must entail b > 0. Otherwise the
// proposed approach to a/b need not even be defined.
pub(super) fn refute(e: &mut Elimination, body: &Expression) -> Option<()> {
    let clauses = clauses(e, body.clone(), false)?;
    let mut candidates = Vec::new();
    let mut parameters = std::collections::BTreeSet::new();
    for clause in &clauses {
        for row in &clause.bounds {
            let p = &row.value;
            if p.terms.contains_key(S) {
                parameters.extend(p.terms.keys().filter(|x| !x.contains(['@', '*'])));
            }
            if independent(p, S) && !independent(p, T) {
                let [a, d, f] = coefficients(p, T)?;
                if f == Poly::default() && !d.terms.is_empty() {
                    candidates.push((negative(&a), d.clone()));
                    candidates.push((a, negative(&d)));
                }
            }
        }
    }
    for (a, b) in candidates {
        let neg = negative(&b);
        if clauses
            .iter()
            .all(|c| c.bounds.iter().any(|r| r.strict && r.value == neg))
            && clauses
                .iter()
                .all(|c| excludes(e, &c.bounds, &a, &b).is_some())
        {
            return Some(());
        }
    }
    for x in parameters.into_iter().take(8) {
        if fixed(e, &clauses, x).is_some() {
            return Some(());
        }
    }
    None
}
