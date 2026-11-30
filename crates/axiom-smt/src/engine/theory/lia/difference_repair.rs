use crate::check_control::{CheckControl, StopReason};
use crate::engine::lra::atoms::solver::AtomSolver;
use crate::engine::lra::atoms::Relation;
use crate::exact::{ExactInteger, ExactRational};

const MAX_DOMAIN_CELLS: usize = 16_384;
const MAX_WORK: usize = 16_000_000;
const POLL_INTERVAL: usize = 1024;
const STAGNANT_ROUNDS: usize = 4;
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;

struct Work<'a> {
    control: &'a CheckControl,
    remaining: usize,
    pending: usize,
}

impl Work<'_> {
    fn tick(&mut self) -> Result<bool, StopReason> {
        if self.remaining == 0 {
            return Ok(false);
        }
        self.remaining -= 1;
        self.pending += 1;
        if self.pending == POLL_INTERVAL {
            self.control.account_work(self.pending);
            self.pending = 0;
            self.control.poll()?;
        }
        Ok(true)
    }

    fn finish(&mut self) -> Result<(), StopReason> {
        self.control.account_work(self.pending);
        self.pending = 0;
        self.control.poll()
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_add(SEED);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^= value >> 31;
        usize::try_from(value % u64::try_from(limit).unwrap()).unwrap()
    }
}

#[derive(Clone, Copy)]
struct Constraint {
    left: usize,
    right: usize,
    relation: Relation,
    value: i64,
}

#[derive(Clone, Copy, Default)]
struct Bounds {
    lower: Option<i64>,
    upper: Option<i64>,
}

impl Bounds {
    fn include(&mut self, relation: Relation, value: i128) -> bool {
        let lower = match relation {
            Relation::Equal | Relation::GreaterEqual => Some(value),
            Relation::Greater => Some(value + 1),
            _ => None,
        };
        let upper = match relation {
            Relation::Equal | Relation::LessEqual => Some(value),
            Relation::Less => Some(value - 1),
            _ => None,
        };
        if let Some(value) = lower {
            let Ok(value) = i64::try_from(value) else {
                return false;
            };
            self.lower = Some(self.lower.map_or(value, |old| old.max(value)));
        }
        if let Some(value) = upper {
            let Ok(value) = i64::try_from(value) else {
                return false;
            };
            self.upper = Some(self.upper.map_or(value, |old| old.min(value)));
        }
        true
    }
}

#[derive(Clone, Copy)]
struct Domain {
    lower: i64,
    width: usize,
}

#[derive(Clone, Copy)]
struct Neighbor {
    variable: usize,
    offset: i128,
}

struct Problem {
    variables: usize,
    anchor: usize,
    domains: Vec<Option<Domain>>,
    movable: Vec<usize>,
    exclusions: Vec<Constraint>,
    neighbors: Vec<Vec<Neighbor>>,
}

fn integer(value: &ExactRational) -> Option<i64> {
    (value.denominator() == ExactInteger::from(1))
        .then(|| value.numerator().to_rug().to_i64())
        .flatten()
}

fn flipped(relation: Relation) -> Relation {
    match relation {
        Relation::LessEqual => Relation::GreaterEqual,
        Relation::Less => Relation::Greater,
        Relation::GreaterEqual => Relation::LessEqual,
        Relation::Greater => Relation::Less,
        other => other,
    }
}

fn prepare(
    solver: &AtomSolver,
    integers: &[bool],
    work: &mut Work<'_>,
) -> Result<Option<Problem>, StopReason> {
    let variables = usize::try_from(solver.table().problem_variables()).unwrap();
    if variables == 0 || integers.len() != variables || !solver.uses_difference() {
        return Ok(None);
    }
    for &flag in integers {
        if !work.tick()? || !flag {
            return Ok(None);
        }
    }
    let zero = ExactRational::from_integer(ExactInteger::from(0));
    let one = ExactRational::from_integer(ExactInteger::from(1));
    let minus_one = ExactRational::from_integer(ExactInteger::from(-1));
    let mut constraints = Vec::new();
    let mut candidates: Option<Vec<usize>> = None;
    let mut absolute = false;
    let mut used = vec![false; variables];
    for &literal in solver.assertion_order() {
        if !work.tick()? {
            return Ok(None);
        }
        let (terms, relation, value) = solver.table().normalized_parts(literal).unwrap();
        let Some(value) = integer(value) else {
            return Ok(None);
        };
        if terms.is_empty() {
            if !relation.holds(
                &zero,
                &ExactRational::from_integer(ExactInteger::from(value)),
            ) {
                return Ok(None);
            }
            continue;
        }
        if terms.len() > 2
            || terms[0].1 != one
            || terms
                .get(1)
                .is_some_and(|(_, coefficient)| *coefficient != minus_one)
        {
            return Ok(None);
        }
        let left = usize::try_from(terms[0].0).unwrap();
        let right = terms.get(1).map_or(variables, |(variable, _)| {
            usize::try_from(*variable).unwrap()
        });
        used[left] = true;
        if right == variables {
            absolute = true;
        } else {
            used[right] = true;
        }
        if relation != Relation::Distinct {
            match &mut candidates {
                Some(candidates) => candidates.retain(|&v| v == left || v == right),
                None => candidates = Some(vec![left, right]),
            }
        }
        constraints.push(Constraint {
            left,
            right,
            relation,
            value,
        });
    }
    let Some(candidates) = candidates else {
        return Ok(None);
    };
    let anchor = if absolute {
        if !candidates.contains(&variables) {
            return Ok(None);
        }
        variables
    } else {
        let Some(anchor) = candidates.into_iter().min() else {
            return Ok(None);
        };
        anchor
    };
    let mut bounds = vec![Bounds::default(); variables];
    let mut exclusions = Vec::new();
    for constraint in constraints {
        if !work.tick()? {
            return Ok(None);
        }
        if constraint.relation == Relation::Distinct {
            exclusions.push(constraint);
            continue;
        }
        let (variable, relation, value) = if constraint.right == anchor {
            (
                constraint.left,
                constraint.relation,
                i128::from(constraint.value),
            )
        } else if constraint.left == anchor {
            (
                constraint.right,
                flipped(constraint.relation),
                -i128::from(constraint.value),
            )
        } else {
            return Ok(None);
        };
        if !bounds[variable].include(relation, value) {
            return Ok(None);
        }
    }
    if exclusions.is_empty() {
        return Ok(None);
    }
    let mut domains = vec![None; variables];
    let mut movable = Vec::new();
    let mut cells = 0usize;
    for variable in 0..variables {
        if !work.tick()? {
            return Ok(None);
        }
        if !used[variable] || variable == anchor {
            continue;
        }
        let (Some(lower), Some(upper)) = (bounds[variable].lower, bounds[variable].upper) else {
            return Ok(None);
        };
        let Ok(width) = usize::try_from(i128::from(upper) - i128::from(lower) + 1) else {
            return Ok(None);
        };
        if width == 0 || width > MAX_DOMAIN_CELLS.saturating_sub(cells) {
            return Ok(None);
        }
        cells += width;
        domains[variable] = Some(Domain { lower, width });
        movable.push(variable);
    }
    let mut neighbors = vec![Vec::new(); variables];
    for exclusion in &exclusions {
        if !work.tick()? {
            return Ok(None);
        }
        if exclusion.left != anchor {
            neighbors[exclusion.left].push(Neighbor {
                variable: exclusion.right,
                offset: i128::from(exclusion.value),
            });
        }
        if exclusion.right != anchor && exclusion.right != variables {
            neighbors[exclusion.right].push(Neighbor {
                variable: exclusion.left,
                offset: -i128::from(exclusion.value),
            });
        }
    }
    Ok(Some(Problem {
        variables,
        anchor,
        domains,
        movable,
        exclusions,
        neighbors,
    }))
}

impl Problem {
    fn best_value(
        &self,
        variable: usize,
        values: &[i64],
        assigned: Option<&[bool]>,
        random: &mut Random,
        work: &mut Work<'_>,
    ) -> Result<Option<i64>, StopReason> {
        let domain = self.domains[variable].unwrap();
        let mut scores = vec![0usize; domain.width];
        for neighbor in &self.neighbors[variable] {
            if !work.tick()? {
                return Ok(None);
            }
            if assigned.is_some_and(|assigned| !assigned[neighbor.variable]) {
                continue;
            }
            let offset =
                i128::from(values[neighbor.variable]) + neighbor.offset - i128::from(domain.lower);
            if let Ok(offset) = usize::try_from(offset) {
                if let Some(score) = scores.get_mut(offset) {
                    *score += 1;
                }
            }
        }
        let mut best = usize::MAX;
        let mut selected = 0;
        let mut ties = 0;
        for (offset, score) in scores.into_iter().enumerate() {
            if !work.tick()? {
                return Ok(None);
            }
            if score < best {
                best = score;
                selected = offset;
                ties = 1;
            } else if score == best {
                ties += 1;
                if random.below(ties) == 0 {
                    selected = offset;
                }
            }
        }
        Ok(Some(
            i64::try_from(i128::from(domain.lower) + i128::try_from(selected).unwrap())
                .expect("selected value lies in the admitted domain"),
        ))
    }

    fn initialize(
        &self,
        values: &mut [i64],
        conflicts: &mut [usize],
        random: &mut Random,
        work: &mut Work<'_>,
    ) -> Result<Option<usize>, StopReason> {
        let mut assigned = vec![false; self.variables + 1];
        assigned[self.anchor] = true;
        assigned[self.variables] = true;
        for &variable in &self.movable {
            let Some(value) = self.best_value(variable, values, Some(&assigned), random, work)?
            else {
                return Ok(None);
            };
            values[variable] = value;
            assigned[variable] = true;
        }
        conflicts.fill(0);
        let mut total = 0;
        for exclusion in &self.exclusions {
            if !work.tick()? {
                return Ok(None);
            }
            if i128::from(values[exclusion.left]) - i128::from(values[exclusion.right])
                == i128::from(exclusion.value)
            {
                total += 1;
                if exclusion.left != self.anchor {
                    conflicts[exclusion.left] += 1;
                }
                if exclusion.right != self.anchor && exclusion.right != self.variables {
                    conflicts[exclusion.right] += 1;
                }
            }
        }
        Ok(Some(total))
    }

    fn solve(&self, work: &mut Work<'_>) -> Result<Option<Vec<ExactRational>>, StopReason> {
        let mut values = vec![0i64; self.variables + 1];
        let mut conflicts = vec![0usize; self.variables];
        let mut random = Random(
            SEED ^ u64::try_from(self.variables).unwrap()
                ^ u64::try_from(self.exclusions.len())
                    .unwrap()
                    .rotate_left(32),
        );
        let Some(mut total) = self.initialize(&mut values, &mut conflicts, &mut random, work)?
        else {
            return Ok(None);
        };
        let mut best = total;
        let mut stagnant = 0usize;
        loop {
            if !work.tick()? {
                return Ok(None);
            }
            if total == 0 {
                let mut point = Vec::with_capacity(self.variables);
                for &value in &values[..self.variables] {
                    if !work.tick()? {
                        return Ok(None);
                    }
                    point.push(ExactRational::from_integer(ExactInteger::from(value)));
                }
                return Ok(Some(point));
            }
            let mut choice = None;
            let mut count = 0usize;
            for &variable in &self.movable {
                if !work.tick()? {
                    return Ok(None);
                }
                if conflicts[variable] != 0 && self.domains[variable].unwrap().width > 1 {
                    count += 1;
                    if random.below(count) == 0 {
                        choice = Some(variable);
                    }
                }
            }
            let Some(variable) = choice else {
                return Ok(None);
            };
            let Some(value) = self.best_value(variable, &values, None, &mut random, work)? else {
                return Ok(None);
            };
            let previous = values[variable];
            for neighbor in &self.neighbors[variable] {
                if !work.tick()? {
                    return Ok(None);
                }
                let forbidden = i128::from(values[neighbor.variable]) + neighbor.offset;
                let before = i128::from(previous) == forbidden;
                let after = i128::from(value) == forbidden;
                if before == after {
                    continue;
                }
                if after {
                    total += 1;
                    conflicts[variable] += 1;
                    if neighbor.variable != self.anchor && neighbor.variable != self.variables {
                        conflicts[neighbor.variable] += 1;
                    }
                } else {
                    total -= 1;
                    conflicts[variable] -= 1;
                    if neighbor.variable != self.anchor && neighbor.variable != self.variables {
                        conflicts[neighbor.variable] -= 1;
                    }
                }
            }
            values[variable] = value;
            if total < best {
                best = total;
                stagnant = 0;
            } else {
                stagnant += 1;
            }
            if stagnant >= self.movable.len().saturating_mul(STAGNANT_ROUNDS).max(1) {
                let Some(restarted) =
                    self.initialize(&mut values, &mut conflicts, &mut random, work)?
                else {
                    return Ok(None);
                };
                total = restarted;
                best = total;
                stagnant = 0;
            }
        }
    }
}

pub(super) fn propose(
    solver: &AtomSolver,
    integers: &[bool],
    control: &CheckControl,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    propose_with_budget(solver, integers, control, MAX_WORK)
}

fn propose_with_budget(
    solver: &AtomSolver,
    integers: &[bool],
    control: &CheckControl,
    budget: usize,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    control.poll()?;
    let mut work = Work {
        control,
        remaining: budget.min(MAX_WORK),
        pending: 0,
    };
    let result = match prepare(solver, integers, &mut work) {
        Ok(Some(problem)) => problem.solve(&mut work),
        Ok(None) => Ok(None),
        Err(reason) => Err(reason),
    };
    work.finish()?;
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lra::atoms::{AtomTable, Expression, Literal};
    use crate::query::{CancellationToken, CheckLimits};

    fn q(value: &str) -> ExactRational {
        ExactRational::parse(value).unwrap()
    }

    fn control() -> CheckControl {
        CheckControl::new(&CheckLimits::default())
    }

    fn atom(
        table: &mut AtomTable,
        terms: &[(u32, i64)],
        relation: Relation,
        value: &str,
    ) -> Literal {
        table
            .intern(
                &Expression {
                    terms: terms
                        .iter()
                        .map(|&(v, c)| (v, ExactRational::from_integer(ExactInteger::from(c))))
                        .collect(),
                    constant: q("0"),
                },
                relation,
                &Expression {
                    terms: Vec::new(),
                    constant: q(value),
                },
            )
            .unwrap()
    }

    fn solver(table: AtomTable, literals: &[Literal]) -> AtomSolver {
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        for &literal in literals {
            solver.assert(literal).unwrap();
        }
        solver
    }

    fn satisfies(solver: &AtomSolver, point: &[ExactRational]) -> bool {
        solver.assertion_order().iter().all(|&literal| {
            let (terms, relation, bound) = solver.table().normalized_parts(literal).unwrap();
            let value = terms.iter().fold(q("0"), |value, (v, c)| {
                value.add(&c.mul(&point[usize::try_from(*v).unwrap()]))
            });
            relation.holds(&value, bound)
        })
    }

    fn board(size: u32, anchor: Option<u32>, reverse: bool) -> AtomSolver {
        let count = size + u32::from(anchor.is_some());
        let mut variables: Vec<_> = (0..count).filter(|v| Some(*v) != anchor).collect();
        if reverse {
            variables.reverse();
        }
        let mut table = AtomTable::new(count).unwrap();
        let mut literals = Vec::new();
        for &variable in &variables {
            let mut terms = vec![(variable, 1)];
            if let Some(anchor) = anchor {
                terms.push((anchor, -1));
            }
            literals.push(atom(&mut table, &terms, Relation::GreaterEqual, "0"));
            literals.push(atom(
                &mut table,
                &terms,
                Relation::LessEqual,
                &(size - 1).to_string(),
            ));
        }
        for (i, &a) in variables.iter().enumerate() {
            for (j, &b) in variables.iter().enumerate().skip(i + 1) {
                let offset = i64::try_from(j - i).unwrap();
                for value in [0, offset, -offset] {
                    literals.push(atom(
                        &mut table,
                        &[(a, 1), (b, -1)],
                        Relation::Distinct,
                        &value.to_string(),
                    ));
                }
            }
        }
        solver(table, &literals)
    }

    #[test]
    fn repair_solves_finite_offset_constraints_with_free_permuted_anchors() {
        for (size, anchor, reverse) in [
            (8, Some(0), false),
            (8, Some(4), true),
            (48, Some(48), false),
            (90, Some(17), true),
        ] {
            let solver = board(size, anchor, reverse);
            let original = solver.assertion_order().to_vec();
            let flags = vec![true; usize::try_from(size).unwrap() + 1];
            let point = propose(&solver, &flags, &control()).unwrap().unwrap();
            assert!(satisfies(&solver, &point));
            assert_eq!(point[usize::try_from(anchor.unwrap()).unwrap()], q("0"));
            assert_eq!(solver.assertion_order(), original);
            assert!(solver.model().is_err());
        }
    }

    #[test]
    fn repair_supports_absolute_bounds_and_unused_columns() {
        let board_solver = board(16, None, true);
        let point = propose(&board_solver, &[true; 16], &control())
            .unwrap()
            .unwrap();
        assert!(satisfies(&board_solver, &point));
        let mut table = AtomTable::new(2).unwrap();
        let literals = [
            atom(&mut table, &[(0, 1)], Relation::GreaterEqual, "-3"),
            atom(&mut table, &[(0, 1)], Relation::LessEqual, "-2"),
            atom(&mut table, &[(0, 1)], Relation::Distinct, "-3"),
        ];
        let solver = solver(table, &literals);
        assert_eq!(
            propose(&solver, &[true; 2], &control()).unwrap(),
            Some(vec![q("-2"), q("0")])
        );
    }

    #[test]
    fn repair_handles_strict_signed_extreme_domains_without_narrow_arithmetic() {
        let mut table = AtomTable::new(2).unwrap();
        let literals = [
            atom(
                &mut table,
                &[(0, 1)],
                Relation::Greater,
                "-9223372036854775808",
            ),
            atom(
                &mut table,
                &[(0, 1)],
                Relation::LessEqual,
                "-9223372036854775806",
            ),
            atom(
                &mut table,
                &[(0, 1)],
                Relation::Distinct,
                "-9223372036854775807",
            ),
            atom(
                &mut table,
                &[(1, 1)],
                Relation::GreaterEqual,
                "9223372036854775805",
            ),
            atom(&mut table, &[(1, 1)], Relation::Less, "9223372036854775807"),
            atom(
                &mut table,
                &[(1, 1)],
                Relation::Distinct,
                "9223372036854775805",
            ),
            atom(&mut table, &[(0, 1), (1, -1)], Relation::Distinct, "0"),
        ];
        let solver = solver(table, &literals);
        let point = propose(&solver, &[true; 2], &control()).unwrap().unwrap();
        assert_eq!(
            point,
            vec![q("-9223372036854775806"), q("9223372036854775806")]
        );
        assert!(satisfies(&solver, &point));
    }

    #[test]
    fn failed_repairs_and_unsupported_inputs_supply_no_candidate() {
        let mut table = AtomTable::new(2).unwrap();
        let literals = [
            atom(&mut table, &[(0, 1)], Relation::Equal, "0"),
            atom(&mut table, &[(1, 1)], Relation::Equal, "0"),
            atom(&mut table, &[(0, 1), (1, -1)], Relation::Distinct, "0"),
        ];
        let unsat = solver(table, &literals);
        assert_eq!(propose(&unsat, &[true; 2], &control()).unwrap(), None);
        assert_eq!(propose(&unsat, &[true, false], &control()).unwrap(), None);
        assert_eq!(propose(&unsat, &[true], &control()).unwrap(), None);

        let mut table = AtomTable::new(3).unwrap();
        let mut literals = Vec::new();
        for (a, b) in [(0, 1), (1, 2), (2, 0)] {
            literals.push(atom(
                &mut table,
                &[(a, 1), (b, -1)],
                Relation::LessEqual,
                "2",
            ));
        }
        literals.push(atom(
            &mut table,
            &[(0, 1), (1, -1)],
            Relation::Distinct,
            "0",
        ));
        assert_eq!(
            propose(&solver(table, &literals), &[true; 3], &control()).unwrap(),
            None
        );
    }

    #[test]
    fn fractional_wide_overflowing_and_unbounded_domains_are_declined() {
        for (lower, upper, strict) in [
            ("0", "1/2", false),
            ("9223372036854775808", "9223372036854775808", false),
            ("9223372036854775807", "9223372036854775807", true),
            ("0", "16384", false),
        ] {
            let mut table = AtomTable::new(1).unwrap();
            let literals = [
                atom(
                    &mut table,
                    &[(0, 1)],
                    if strict {
                        Relation::Greater
                    } else {
                        Relation::GreaterEqual
                    },
                    lower,
                ),
                atom(&mut table, &[(0, 1)], Relation::LessEqual, upper),
                atom(&mut table, &[(0, 1)], Relation::Distinct, "0"),
            ];
            assert_eq!(
                propose(&solver(table, &literals), &[true], &control()).unwrap(),
                None
            );
        }
        let mut table = AtomTable::new(1).unwrap();
        let literals = [
            atom(&mut table, &[(0, 1)], Relation::GreaterEqual, "0"),
            atom(&mut table, &[(0, 1)], Relation::Distinct, "1"),
        ];
        assert_eq!(
            propose(&solver(table, &literals), &[true], &control()).unwrap(),
            None
        );
    }

    #[test]
    fn proposal_budget_and_cancellation_preserve_the_asserted_problem() {
        let solver = board(16, Some(8), false);
        let before = solver.assertion_order().to_vec();
        for budget in [0, 1, 1024] {
            assert_eq!(
                propose_with_budget(&solver, &[true; 17], &control(), budget).unwrap(),
                None
            );
            assert_eq!(solver.assertion_order(), before);
        }
        let token = CancellationToken::new();
        token.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert_eq!(
            propose(&solver, &[true; 17], &stopped),
            Err(StopReason::Cancelled)
        );
        assert_eq!(solver.assertion_order(), before);
    }

    #[test]
    fn proposals_follow_current_assertions_after_backtracking() {
        let mut table = AtomTable::new(1).unwrap();
        let lower = atom(&mut table, &[(0, 1)], Relation::GreaterEqual, "0");
        let upper = atom(&mut table, &[(0, 1)], Relation::LessEqual, "2");
        let excluded = atom(&mut table, &[(0, 1)], Relation::Distinct, "0");
        let fixed = atom(&mut table, &[(0, 1)], Relation::Equal, "0");
        let mut solver = solver(table, &[lower, upper, excluded]);
        assert!(propose(&solver, &[true], &control()).unwrap().is_some());
        solver.push();
        solver.assert(fixed).unwrap();
        assert_eq!(propose(&solver, &[true], &control()).unwrap(), None);
        solver.pop(1).unwrap();
        let point = propose(&solver, &[true], &control()).unwrap().unwrap();
        assert!(satisfies(&solver, &point));
    }
}
