//! Search for a model of a conjunction of linear alternatives. A variable
//! private to a group can be eliminated independently in each branch once
//! its unconditional bounds are included. Only the original problem can
//! accept a model, and failed projections never imply unsatisfiability.
use crate::certify::real_eval::RealEvalValue;
use crate::check_control::CheckControl;
use crate::engine::theory::lra::original::OriginalProblem;
use crate::exact::ExactRational;
use rug::Rational;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::rc::Rc;

mod buckets;
mod eliminate;
mod linear;
mod read;
#[cfg(test)]
mod tests;
use eliminate::Branch;
use linear::{lift, Row};

struct Budget<'a> {
    control: &'a CheckControl,
    left: usize,
}
impl Budget<'_> {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.left = self.left.checked_sub(n)?;
        self.control.poll().ok()
    }
}

fn connective(op: &str, mut children: Vec<String>) -> String {
    match children.len() {
        0 => (op == "and").to_string(),
        1 => children.remove(0),
        _ => format!("({op} {})", children.join(" ")),
    }
}

pub(super) fn propose(
    problem: &OriginalProblem,
    control: &CheckControl,
    pivot_budget: usize,
) -> Option<Vec<ExactRational>> {
    let mut budget = Budget {
        control,
        left: 12_000_000,
    };
    let groups = read::groups(problem, &mut budget)?;
    let count = problem.constants().len();
    let mut bounds = BTreeMap::<u32, Vec<Row>>::new();
    let mut uses = vec![0usize; count];
    let mut choices = Vec::new();
    for mut group in groups {
        if group.len() == 1 && group[0].len() == 1 && group[0][0].1.terms.len() == 1 {
            let row = group.pop()?.pop()?;
            bounds
                .entry(*row.1.terms.keys().next()?)
                .or_default()
                .push(row);
            continue;
        }
        let vars = group
            .iter()
            .flatten()
            .flat_map(|row| row.1.terms.keys().copied())
            .collect::<BTreeSet<_>>();
        for &x in &vars {
            uses[x as usize] += 1;
        }
        choices.push((group, vars));
    }
    let local = choices
        .iter()
        .filter(|(group, _)| group.len() > 1)
        .flat_map(|(_, vars)| vars.iter().copied())
        .filter(|&x| uses[x as usize] == 1)
        .collect::<BTreeSet<_>>();
    if local.len() < count / 2 {
        return None;
    }
    // The same sparse rows are scanned again for each pivot. Give elimination
    // a separate work allowance without raising the limit on expanded input.
    budget.left = 36_000_000;
    let mut values = vec![Rational::new(); count];
    let mut projected = Vec::new();
    let mut assertions = String::new();
    let mut shared = BTreeSet::new();
    for (group, _) in choices {
        let mut branches = Vec::new();
        let mut seen = BTreeSet::new();
        let mut terms = Vec::new();
        for rows in group {
            let branch = Branch::project(rows, &local, &bounds, &mut budget)?;
            if branch.rows.iter().any(|r| r.1.terms.is_empty()) {
                continue;
            }
            if branch.rows.is_empty() {
                terms.clear();
                branches.clear();
                branches.push(branch);
                break;
            }
            let term = connective("and", branch.rows.iter().map(Row::render).collect());
            if seen.insert(term.clone()) {
                shared.extend(branch.rows.iter().flat_map(|r| r.1.terms.keys().copied()));
                terms.push(term);
                branches.push(branch);
            }
        }
        if branches.is_empty() {
            return None;
        }
        if !terms.is_empty() {
            writeln!(assertions, "(assert {})", connective("or", terms)).ok()?;
        }
        if assertions.len() > 4_000_000 {
            return None;
        }
        projected.push(branches);
    }
    for (x, rows) in bounds {
        if local.contains(&x) {
            lift(x, &rows, &mut values)?;
        } else {
            shared.insert(x);
            for row in &rows {
                writeln!(assertions, "(assert {})", row.render()).ok()?;
            }
            projected.push(vec![Branch {
                rows: rows.into_iter().collect(),
                steps: Vec::new(),
            }]);
        }
    }
    // A wide disjunction can spend the whole first search on alternative
    // choices. Try eliminating the links first in that case. Keep the
    // original groups for lifting if the joined search fails.
    let wide = projected.iter().any(|branches| branches.len() > 16);
    let initial = projected.len();
    if wide || solve(&assertions, &shared, &mut values, control, pivot_budget).is_none() {
        control.poll().ok()?;
        budget.left = 18_000_000;
        if buckets::solve_joined(&mut projected, &mut values, &mut budget, pivot_budget).is_none() {
            if !wide {
                return None;
            }
            control.poll().ok()?;
            projected.truncate(initial);
            solve(&assertions, &shared, &mut values, control, pivot_budget)?;
        }
    }
    for branches in projected.into_iter().rev() {
        control.poll().ok()?;
        let branch = branches
            .into_iter()
            .find(|b| b.rows.iter().all(|r| r.holds(&values)))?;
        for (x, rows) in branch.steps.into_iter().rev() {
            lift(x, &rows, &mut values)?;
        }
    }
    Some(values.into_iter().map(ExactRational::from_rug).collect())
}

fn solve(
    assertions: &str,
    shared: &BTreeSet<u32>,
    values: &mut [Rational],
    control: &CheckControl,
    pivot_budget: usize,
) -> Option<()> {
    if !assertions.is_empty() {
        let mut query = String::from("(set-logic QF_LRA)\n");
        for x in shared {
            writeln!(query, "(declare-fun p{x} () Real)").ok()?;
        }
        query.push_str(assertions);
        query.push_str("(check-sat)\n");
        // A join can leave very few variables but megabytes of branches.
        // Allow ten work units per byte on large queries, up to twice the
        // ordinary search allowance. The parent deadline still applies.
        let work = assertions
            .len()
            .saturating_mul(10)
            .clamp(10_000_000, 20_000_000);
        let (_, model) = super::driver::propose_model(
            &mut query.as_bytes(),
            Rc::new(control.within_work(work)),
            pivot_budget,
        );
        let model = model?;
        for (symbol, index) in model.symbols.iter().zip(&model.symbol_values) {
            let x = symbol.name.strip_prefix('p')?.parse::<usize>().ok()?;
            let RealEvalValue::Real(v) = &model.values[(*index)? as usize] else {
                return None;
            };
            *values.get_mut(x)? = Rational::from((v.numerator().clone(), v.denominator().clone()));
        }
    }
    Some(())
}
