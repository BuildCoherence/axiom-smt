//! Integer branch and bound over the LRA plugin: all-integer atom
//! normalization, the branch-and-bound split rule, the shape every split
//! and bound clause must have, and the decision the final integrality step
//! makes on a feasible model.
//!
//! An all-integer atom reaches the solver with coprime integer
//! coefficients, an integer constant, and a non-strict relation, so the
//! positive bounds are non-strict. An all-integer atom table also stores each
//! complement as its integer rounding, so no bound on an integer row is strict.
//! Proposed integer points satisfy every asserted literal before use.
//! Model proposals carry no refutation authority.
//! Fractional final models are refined through guarded bound-pair clauses.

use std::collections::BTreeSet;

use crate::check_control::{CheckControl, StopReason};
#[cfg(test)]
pub(super) use crate::engine::lra::atoms::AtomTable;
use crate::engine::lra::atoms::{
    normalize,
    solver::{AtomSolver, Check, Model},
    Literal,
};
pub(super) use crate::engine::lra::atoms::{Expression, Relation};
use crate::exact::{ExactInteger, ExactRational};

mod bounds;
pub(super) use bounds::DirectBounds;

mod difference_repair;

pub(super) mod cuts;
pub(super) mod gomory;
mod work_poll;
pub(super) use work_poll::WorkPoll;

/// An all-integer atom in the form the solver should see.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum IntegerAtom {
    /// Coprime integer coefficients, an integer constant, a non-strict
    /// relation, first coefficient positive. Every variable is integer.
    Atom {
        terms: Vec<(u32, ExactRational)>,
        value: ExactRational,
        relation: Relation,
    },
    /// A constant comparison true at every point.
    True,
    /// A constant comparison false at every point.
    False,
    /// An atom with a real variable; the solver's own normalization applies.
    Mixed,
}

/// The other side of the split an integer bound atom defines: the same
/// terms, one apart in value, relation flipped.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CompanionBound {
    pub(super) terms: Vec<(u32, ExactRational)>,
    pub(super) value: ExactRational,
    pub(super) relation: Relation,
}

fn rational(value: i64) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(value))
}

fn rational_of(value: &ExactInteger) -> ExactRational {
    ExactRational::from_integer(value.clone())
}

/// The numerator and a positive `i64` denominator of an inline rational.
fn small_parts(value: &ExactRational) -> Option<(i64, i64)> {
    let (numerator, denominator) = value.as_small()?;
    Some((numerator, i64::try_from(denominator).ok()?))
}

fn floor_of(value: &ExactRational) -> ExactInteger {
    // Euclidean division by a positive denominator rounds toward negative infinity.
    if let Some((numerator, denominator)) = small_parts(value) {
        return ExactInteger::from(numerator.div_euclid(denominator));
    }
    ExactRational::from_rug(value.to_rug().floor()).numerator()
}

fn ceil_of(value: &ExactRational) -> ExactInteger {
    if let Some((numerator, denominator)) = small_parts(value) {
        let floor = numerator.div_euclid(denominator);
        // A fractional value lies below `i64::MAX`, so its floor plus one does not overflow.
        let exact = numerator.rem_euclid(denominator) == 0;
        return ExactInteger::from(if exact { floor } else { floor + 1 });
    }
    ExactRational::from_rug(value.to_rug().ceil()).numerator()
}

fn least_common_multiple(a: &ExactInteger, b: &ExactInteger) -> ExactInteger {
    let shared = a.gcd(b);
    a.div_exact(&shared).expect("the gcd divides").mul(b)
}

enum Rounded {
    Atom(Relation, ExactInteger),
    Constant(bool),
}

/// The rounding of an integer constant to the non-strict bound the
/// integers satisfy: `t <= c` keeps `floor(c)`, `t >= c` keeps `ceil(c)`,
/// `t < c` becomes `t <= ceil(c) - 1`, `t > c` becomes `t >= floor(c) + 1`,
/// and an equality or disequality with a non-integer constant is a
/// constant.
fn round(relation: Relation, constant: &ExactRational) -> Rounded {
    match relation {
        Relation::LessEqual => Rounded::Atom(Relation::LessEqual, floor_of(constant)),
        Relation::GreaterEqual => Rounded::Atom(Relation::GreaterEqual, ceil_of(constant)),
        Relation::Less => Rounded::Atom(
            Relation::LessEqual,
            ceil_of(constant).sub(&ExactInteger::from(1_i64)),
        ),
        Relation::Greater => Rounded::Atom(
            Relation::GreaterEqual,
            floor_of(constant).add(&ExactInteger::from(1_i64)),
        ),
        Relation::Equal | Relation::Distinct => {
            if constant.denominator() == ExactInteger::from(1_i64) {
                Rounded::Atom(relation, constant.numerator())
            } else if relation == Relation::Equal {
                Rounded::Constant(false)
            } else {
                Rounded::Constant(true)
            }
        }
    }
}

/// The solver form of an all-integer atom: scaled to integers, divided by
/// the common divisor of the coefficients, and rounded so the constant is
/// an integer and the relation non-strict.
pub(super) fn normalize_all_integer_atom(
    left: &Expression,
    relation: Relation,
    right: &Expression,
    problem_variables: u32,
    integer: &BTreeSet<u32>,
) -> IntegerAtom {
    normalize_with_poll(
        left,
        relation,
        right,
        problem_variables,
        integer,
        &mut || Ok(()),
    )
    .expect("uncontrolled normalization cannot stop")
}

pub(super) fn normalize_all_integer_atom_controlled(
    left: &Expression,
    relation: Relation,
    right: &Expression,
    problem_variables: u32,
    integer: &BTreeSet<u32>,
    control: &CheckControl,
) -> Result<IntegerAtom, StopReason> {
    let mut work = WorkPoll::new(control)?;
    normalize_with_poll(
        left,
        relation,
        right,
        problem_variables,
        integer,
        &mut || work.tick(),
    )
}

fn normalize_with_poll(
    left: &Expression,
    relation: Relation,
    right: &Expression,
    problem_variables: u32,
    integer: &BTreeSet<u32>,
    poll: &mut impl FnMut() -> Result<(), StopReason>,
) -> Result<IntegerAtom, StopReason> {
    for _ in left.terms.iter().chain(&right.terms) {
        poll()?;
    }
    let normalized = normalize(left, relation, right, problem_variables)
        .expect("the atom names problem variables only");
    if normalized.terms.is_empty() {
        return Ok(
            if normalized.relation.holds(&rational(0), &normalized.value) {
                IntegerAtom::True
            } else {
                IntegerAtom::False
            },
        );
    }
    for (variable, _) in &normalized.terms {
        poll()?;
        if !integer.contains(variable) {
            return Ok(IntegerAtom::Mixed);
        }
    }
    let mut scale = ExactInteger::from(1_i64);
    for denominator in normalized
        .terms
        .iter()
        .map(|(_, coefficient)| coefficient.denominator())
        .chain(std::iter::once(normalized.value.denominator()))
    {
        poll()?;
        scale = least_common_multiple(&scale, &denominator);
    }
    let scaled = |value: &ExactRational| value.mul(&rational_of(&scale)).numerator();
    let mut coefficients = Vec::with_capacity(normalized.terms.len());
    let mut gcd = ExactInteger::from(0_i64);
    for (_, coefficient) in &normalized.terms {
        poll()?;
        let coefficient = scaled(coefficient);
        gcd = gcd.gcd(&coefficient);
        coefficients.push(coefficient);
    }
    let mut terms = Vec::with_capacity(normalized.terms.len());
    for ((variable, _), coefficient) in normalized.terms.iter().zip(coefficients) {
        poll()?;
        terms.push((
            *variable,
            rational_of(
                &coefficient
                    .div_exact(&gcd)
                    .expect("the gcd divides the coefficient"),
            ),
        ));
    }
    let constant = rational_of(&scaled(&normalized.value))
        .div(&rational_of(&gcd))
        .expect("the gcd is nonzero");
    Ok(match round(normalized.relation, &constant) {
        Rounded::Atom(relation, value) => IntegerAtom::Atom {
            terms,
            value: rational_of(&value),
            relation,
        },
        Rounded::Constant(true) => IntegerAtom::True,
        Rounded::Constant(false) => IntegerAtom::False,
    })
}

/// The companion bound of an integer bound atom, if it is one.
pub(super) fn companion_bound(atom: &IntegerAtom) -> Option<CompanionBound> {
    let IntegerAtom::Atom {
        terms,
        value,
        relation,
    } = atom
    else {
        return None;
    };
    if terms.is_empty() {
        return None;
    }
    match relation {
        Relation::LessEqual => Some(CompanionBound {
            terms: terms.clone(),
            value: value.add(&rational(1)),
            relation: Relation::GreaterEqual,
        }),
        Relation::GreaterEqual => Some(CompanionBound {
            terms: terms.clone(),
            value: value.sub(&rational(1)),
            relation: Relation::LessEqual,
        }),
        _ => None,
    }
}

/// The unbounded splits of one search that take the most fractional variable before draws take over. Sized
/// above the 256 to 511 splits with which that rule finds unbd-sage6 (Bromberger), and far below the more
/// than 131,000 it took without an answer on a termination-template factor cover (VeryMax walk.t2). Draws
/// from 2048 or 4096 splits on came too late for that cover's time slice.
const FRACTIONAL_SPLITS: usize = 1024;

/// How one search chooses among unbounded split candidates: the most fractional for its first
/// `FRACTIONAL_SPLITS`, then the more fractional of two draws from xorshift64 with a fixed seed, so a search
/// repeats exactly.
#[derive(Clone, Debug)]
pub(super) struct SplitDraws {
    state: u64,
    unbounded: usize,
}

impl SplitDraws {
    pub(super) fn new() -> Self {
        Self {
            state: 0x9E37_79B9_7F4A_7C15,
            unbounded: 0,
        }
    }

    /// A draw below `count`, which is positive.
    fn below(&mut self, count: usize) -> usize {
        let mut state = self.state;
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        self.state = state;
        let count = u64::try_from(count).expect("a candidate count fits in u64");
        usize::try_from(state % count).expect("a draw below a usize count")
    }
}

/// The branch-and-bound split variable: the integer variable with the
/// smallest finite span between its current bounds, ties by the smaller
/// variable number; when no fractional variable has both bounds, an
/// unbounded one chosen by `draws`.
pub(super) fn choose_split_variable(
    model: &[ExactRational],
    integer: &[bool],
    lower: &[Option<ExactRational>],
    upper: &[Option<ExactRational>],
    draws: &mut SplitDraws,
) -> Option<usize> {
    choose_split_with_poll(model, integer, lower, upper, draws, &mut || Ok(()))
        .expect("uncontrolled selection cannot stop")
}

fn choose_split_with_poll(
    model: &[ExactRational],
    integer: &[bool],
    lower: &[Option<ExactRational>],
    upper: &[Option<ExactRational>],
    draws: &mut SplitDraws,
    poll: &mut impl FnMut() -> Result<(), StopReason>,
) -> Result<Option<usize>, StopReason> {
    let fractional = |index: usize, value: &ExactRational| {
        integer[index] && value.denominator() != ExactInteger::from(1_i64)
    };
    let fixed = draws.unbounded < FRACTIONAL_SPLITS;
    let mut bounded: Option<(ExactRational, usize)> = None;
    // The unbounded variable whose value lies nearest a half: branching on it moves the relaxation the most.
    let mut nearest: Option<(ExactRational, usize)> = None;
    let mut unbounded = 0usize;
    let half = rational(1).div(&rational(2)).expect("two is nonzero");
    for (index, value) in model.iter().enumerate().take(integer.len()) {
        poll()?;
        if !fractional(index, value) {
            continue;
        }
        match (&lower[index], &upper[index]) {
            (Some(bound), Some(other)) => {
                let span = if bound <= other {
                    other.sub(bound)
                } else {
                    bound.sub(other)
                };
                if bounded.as_ref().is_none_or(|(best, _)| span < *best) {
                    bounded = Some((span, index));
                }
            }
            _ if bounded.is_none() => {
                unbounded += 1;
                if fixed {
                    let distance = value.sub(&rational_of(&floor_of(value))).sub(&half).abs();
                    if nearest.as_ref().is_none_or(|(best, _)| distance < *best) {
                        nearest = Some((distance, index));
                    }
                }
            }
            _ => {}
        }
    }
    if let Some((_, index)) = bounded {
        return Ok(Some(index));
    }
    if unbounded == 0 {
        return Ok(None);
    }
    draws.unbounded += 1;
    if let Some((_, index)) = nearest {
        return Ok(Some(index));
    }
    // A search past its most fractional splits keeps re-splitting the variables that rule favors while the
    // relaxation drifts away from an integer point along the others; draws among every unbounded candidate
    // cannot. Z3 branches on a random fractional column when none is bounded
    // (`int_branch::find_inf_int_base_column`). Of two drawn candidates the more fractional is split, which
    // keeps most of the rule's pull on the relaxation.
    let drawn = [draws.below(unbounded), draws.below(unbounded)];
    let mut picked = [None, None];
    let mut position = 0usize;
    for (index, value) in model.iter().enumerate().take(integer.len()) {
        poll()?;
        if !fractional(index, value) {
            continue;
        }
        for (pick, &draw) in picked.iter_mut().zip(&drawn) {
            if draw == position {
                *pick = Some(index);
            }
        }
        position += 1;
    }
    let [Some(first), Some(second)] = picked else {
        unreachable!("the draws name counted unbounded variables")
    };
    let distance = |index: usize| {
        let value = &model[index];
        value.sub(&rational_of(&floor_of(value))).sub(&half).abs()
    };
    Ok(Some(if distance(second) < distance(first) {
        second
    } else {
        first
    }))
}

/// The shape every split and bound clause must have: exactly two
/// literals, `t <= k` and `t >= k + gap`, with `t` integer coefficients
/// over integer variables and `k` an integer. A bound clause splits one
/// integer point (gap one); the replacement of a disequality skips its
/// point (gap two).
pub(super) fn split_clause_is_valid(
    first: &IntegerAtom,
    second: &IntegerAtom,
    gap: &ExactRational,
) -> bool {
    let (upper_terms, upper_value, lower_terms, lower_value) = match (first, second) {
        (
            IntegerAtom::Atom {
                terms,
                value,
                relation: Relation::LessEqual,
            },
            IntegerAtom::Atom {
                terms: other_terms,
                value: other_value,
                relation: Relation::GreaterEqual,
            },
        ) => (terms, value, other_terms, other_value),
        (
            IntegerAtom::Atom {
                terms,
                value,
                relation: Relation::GreaterEqual,
            },
            IntegerAtom::Atom {
                terms: other_terms,
                value: other_value,
                relation: Relation::LessEqual,
            },
        ) => (other_terms, other_value, terms, value),
        _ => return false,
    };
    !upper_terms.is_empty()
        && upper_terms == lower_terms
        && upper_terms
            .iter()
            .all(|(_, coefficient)| coefficient.denominator() == ExactInteger::from(1_i64))
        && upper_value.denominator() == ExactInteger::from(1_i64)
        && lower_value.denominator() == ExactInteger::from(1_i64)
        && *lower_value == upper_value.add(gap)
}

pub(super) fn one() -> ExactRational {
    rational(1)
}

pub(super) fn two() -> ExactRational {
    rational(2)
}

/// A test convenience: an all-integer atom form from coefficient text.
#[cfg(test)]
pub(super) fn atom_form(terms: &[(u32, &str)], value: &str, relation: Relation) -> IntegerAtom {
    IntegerAtom::Atom {
        terms: terms
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        value: q(value),
        relation,
    }
}

/// The decision the final integrality step makes on a feasible model: the
/// integer model, a branch cut at the split variable's floor, or the
/// exhausted branch budget.
pub(super) enum LiaStep {
    /// Every integer variable is integral: the model is the integer model.
    IntegerModel(Model),
    /// A fractional integer variable: cut at its floor. The step's model rides along for the near-integer
    /// point searches the branch tries first.
    Branch {
        variable: u32,
        value: ExactRational,
        model: Model,
    },
    /// The branch budget is exhausted: a typed unknown, never sat, never
    /// unsat.
    Budget,
    Stopped(StopReason),
}

#[cfg(test)]
pub(super) fn step(
    solver: &AtomSolver,
    integer: &[bool],
    branch_budget: usize,
    control: &CheckControl,
) -> LiaStep {
    let mut bounds =
        DirectBounds::new(usize::try_from(solver.table().problem_variables()).unwrap());
    for &literal in solver.assertion_order() {
        bounds.assert(solver.table(), literal);
    }
    step_with_bounds(
        solver,
        integer,
        branch_budget,
        control,
        &bounds,
        &mut SplitDraws::new(),
    )
}

/// The final integrality step: the split variable of the feasible model, if
/// any, against the branch budget.
pub(super) fn step_with_bounds(
    solver: &AtomSolver,
    integer: &[bool],
    branch_budget: usize,
    control: &CheckControl,
    bounds: &DirectBounds,
    draws: &mut SplitDraws,
) -> LiaStep {
    let result = (|| {
        let mut work = WorkPoll::new(control)?;
        let model = solver.model().expect("a feasible model");
        work.advance(solver.assertion_order().len())?;
        let (lower, upper) = (bounds.lower(), bounds.upper());
        #[cfg(test)]
        crate::check_control::test_allocations::without_counting(|| {
            let scanned = current_bounds(solver);
            assert_eq!(lower, scanned.0);
            assert_eq!(upper, scanned.1);
        });
        let variable =
            choose_split_with_poll(&model.values, integer, lower, upper, draws, &mut || {
                work.tick()
            })?;
        Ok(match variable {
            None => LiaStep::IntegerModel(model),
            Some(_) if branch_budget == 0 => LiaStep::Budget,
            Some(variable) => LiaStep::Branch {
                variable: u32::try_from(variable).expect("variable capacity"),
                value: model.values[variable].clone(),
                model,
            },
        })
    })();
    result.unwrap_or_else(LiaStep::Stopped)
}

/// The feasible model with every integer variable rounded to its nearest
/// integer (halves upward), when that point satisfies every asserted literal
/// exactly. On a large or unbounded polyhedron the relaxation's vertex can
/// drift away from integrality branch after branch while an integer point
/// lies next to it; cvc5's default branching tries the nearest integer
/// first, and Yices searches near the relaxation's point when the problem is
/// underconstrained.
#[cfg(test)]
pub(super) fn rounded_point(
    solver: &AtomSolver,
    integer: &[bool],
    control: &CheckControl,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    let values = solver.model().expect("a feasible model").values;
    rounded_model_point(values, solver, integer, control, &mut None)
}

/// `rounded_point` from the solver's current model `values`. `violated` carries the asserted literal the
/// last rounded point broke: it is tried first, and the full scan records the literal it stops at.
pub(super) fn rounded_model_point(
    values: Vec<ExactRational>,
    solver: &AtomSolver,
    integer: &[bool],
    control: &CheckControl,
    violated: &mut Option<Literal>,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    let mut work = WorkPoll::new(control)?;
    round_and_check(values, solver, integer, &mut work, violated)
}

#[cfg(test)]
pub(super) mod patch_test {
    use std::cell::Cell;

    thread_local! {
        pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
    }

    pub(crate) struct WithoutPatching(bool);

    impl Drop for WithoutPatching {
        fn drop(&mut self) {
            DISABLED.with(|flag| flag.set(self.0));
        }
    }

    /// Keeps branch and continuation fixtures on the split path.
    pub(crate) fn without_patching() -> WithoutPatching {
        WithoutPatching(DISABLED.with(|flag| flag.replace(true)))
    }
}

pub(super) fn patched_point(
    solver: &AtomSolver,
    integer: &[bool],
    control: &CheckControl,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    #[cfg(test)]
    if patch_test::DISABLED.with(std::cell::Cell::get) {
        return Ok(None);
    }
    let mut work = WorkPoll::new(control)?;
    let proposal = if solver.uses_difference() {
        difference_repair::propose(solver, integer, control)?
    } else {
        solver.integer_patch(integer, control)?
    };
    let Some(values) = proposal else {
        return Ok(None);
    };
    checked_point(values, solver, &mut work, &mut None)
}

pub(super) fn rechecked_point(
    values: Vec<ExactRational>,
    solver: &AtomSolver,
    integer: &[bool],
    control: &CheckControl,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    let mut work = WorkPoll::new(control)?;
    if values.len() != integer.len()
        || values
            .iter()
            .zip(integer)
            .any(|(value, integer)| *integer && value.denominator() != ExactInteger::from(1))
    {
        return Ok(None);
    }
    checked_point(values, solver, &mut work, &mut None)
}

/// The unit cube test (Bromberger and Weidenbach, IJCAR 2016): every
/// asserted inequality `a.x <= b` is tightened to `a.x <= b - |a_Z|/2`,
/// where `|a_Z|` sums the absolute coefficients of its integer variables.
/// Rounding any point of the tightened polyhedron moves `a.x` by at most
/// `|a_Z|/2`, so the rounded point satisfies the original inequality; a
/// feasible tightened problem therefore holds an integer point next to its
/// model, even where the relaxation's own vertex drifts. An asserted
/// equality over integer variables leaves no room for a cube, so the test
/// declines. The tightened problem is a copy of the solver, and the rounded
/// point is still checked exactly against the original literals.
pub(super) fn cube_point(
    solver: &AtomSolver,
    integer: &[bool],
    control: &CheckControl,
    pivot_budget: usize,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    let mut work = WorkPoll::new(control)?;
    let half = rational(1).div(&rational(2)).expect("two is nonzero");
    let mut cube = solver.clone();
    for literal in solver.assertion_order() {
        work.tick()?;
        let (terms, relation, constant) = solver
            .table()
            .normalized_parts(*literal)
            .expect("an asserted literal");
        let width = terms
            .iter()
            .filter(|(variable, _)| {
                integer
                    .get(usize::try_from(*variable).unwrap())
                    .copied()
                    .unwrap_or(false)
            })
            .fold(rational(0), |sum, (_, coefficient)| {
                sum.add(&coefficient.abs())
            })
            .mul(&half);
        if width == rational(0) {
            continue;
        }
        let value = match relation {
            Relation::LessEqual | Relation::Less => constant.sub(&width),
            Relation::GreaterEqual | Relation::Greater => constant.add(&width),
            Relation::Equal => return Ok(None),
            Relation::Distinct => continue,
        };
        let left = Expression {
            terms: terms.to_vec(),
            constant: rational(0),
        };
        let right = Expression {
            terms: Vec::new(),
            constant: value,
        };
        let Ok(tightened) = cube.intern(&left, relation, &right) else {
            return Ok(None);
        };
        cube.assert(tightened).expect("an interned literal");
    }
    match cube
        .check(control, pivot_budget)
        .expect("a check of interned literals")
    {
        Check::Feasible => {}
        Check::Stopped(reason) => return Err(reason),
        _ => return Ok(None),
    }
    let values = cube.model().expect("a feasible model").values;
    round_and_check(values, solver, integer, &mut work, &mut None)
}

/// `values` with every integer variable rounded to its nearest integer
/// (halves upward), when that point satisfies every literal asserted in
/// `solver` exactly.
fn round_and_check(
    mut values: Vec<ExactRational>,
    solver: &AtomSolver,
    integer: &[bool],
    work: &mut WorkPoll<'_>,
    violated: &mut Option<Literal>,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    let half = rational(1).div(&rational(2)).expect("two is nonzero");
    for (value, is_integer) in values.iter_mut().zip(integer) {
        work.tick()?;
        if *is_integer {
            *value = rational_of(&floor_of(&value.add(&half)));
        }
    }
    checked_point(values, solver, work, violated)
}

/// `values` when it satisfies every literal asserted in `solver` exactly. A literal in `violated` that is
/// still asserted is checked first; a scan that finds a broken literal records it there.
fn checked_point(
    values: Vec<ExactRational>,
    solver: &AtomSolver,
    work: &mut WorkPoll<'_>,
    violated: &mut Option<Literal>,
) -> Result<Option<Vec<ExactRational>>, StopReason> {
    if values.len() != usize::try_from(solver.table().problem_variables()).unwrap() {
        return Ok(None);
    }
    let breaks = |literal: Literal| {
        let (terms, relation, value) = solver
            .table()
            .normalized_parts(literal)
            .expect("an asserted literal");
        !holds(terms, relation, value, &values)
    };
    if let Some(literal) = *violated {
        if solver.asserted().contains(&literal) {
            work.tick()?;
            if breaks(literal) {
                return Ok(None);
            }
        }
    }
    for &literal in solver.assertion_order() {
        work.tick()?;
        if breaks(literal) {
            *violated = Some(literal);
            return Ok(None);
        }
    }
    Ok(Some(values))
}

/// Whether a normalized literal holds at a point, evaluated exactly.
fn holds(
    terms: &[(u32, ExactRational)],
    relation: Relation,
    right: &ExactRational,
    values: &[ExactRational],
) -> bool {
    let left = terms
        .iter()
        .fold(rational(0), |sum, (variable, coefficient)| {
            sum.add(&coefficient.mul(&values[usize::try_from(*variable).unwrap()]))
        });
    relation.holds(&left, right)
}

/// The bound pair the branch cut emits: `t <= floor(v)` with companion
/// `t >= floor(v) + 1`.
pub(super) fn branch_cut(variable: u32, value: &ExactRational) -> (IntegerAtom, IntegerAtom) {
    form_branch_cut(vec![(variable, rational(1))], value)
}

pub(super) fn form_branch_cut(
    terms: Vec<(u32, ExactRational)>,
    value: &ExactRational,
) -> (IntegerAtom, IntegerAtom) {
    let floor = floor_of(value);
    (
        IntegerAtom::Atom {
            terms: terms.clone(),
            value: rational_of(&floor),
            relation: Relation::LessEqual,
        },
        IntegerAtom::Atom {
            terms,
            value: rational_of(&floor.add(&ExactInteger::from(1_i64))),
            relation: Relation::GreaterEqual,
        },
    )
}

/// The trichotomy pair replacing a strict split on an all-integer equality
/// at `value`: `t <= value - 1` and `t >= value + 1`, the equal literal
/// staying the solver's.
pub(super) fn trichotomy(
    terms: Vec<(u32, ExactRational)>,
    value: ExactRational,
) -> (IntegerAtom, IntegerAtom) {
    (
        IntegerAtom::Atom {
            terms: terms.clone(),
            value: value.sub(&rational(1)),
            relation: Relation::LessEqual,
        },
        IntegerAtom::Atom {
            terms,
            value: value.add(&rational(1)),
            relation: Relation::GreaterEqual,
        },
    )
}

/// The solver form of an integer atom: the normalized left, the non-strict
/// relation, the constant right.
pub(super) fn atom_solver_form(atom: &IntegerAtom) -> (Expression, Relation, Expression) {
    let constant = |value: &ExactRational| Expression {
        terms: Vec::new(),
        constant: value.clone(),
    };
    match atom {
        IntegerAtom::Atom {
            terms,
            value,
            relation,
        } => (
            Expression {
                terms: terms.clone(),
                constant: rational(0),
            },
            *relation,
            constant(value),
        ),
        IntegerAtom::True => (
            Expression::zero(),
            Relation::LessEqual,
            constant(&rational(1)),
        ),
        IntegerAtom::False => (
            Expression::zero(),
            Relation::GreaterEqual,
            constant(&rational(1)),
        ),
        IntegerAtom::Mixed => unreachable!("mixed atoms keep their original form"),
    }
}

#[cfg(test)]
type Bounds = (Vec<Option<ExactRational>>, Vec<Option<ExactRational>>);

/// The current per-variable bounds from the asserted literals: the
/// tightest direct bound on each variable.
#[cfg(test)]
pub(super) fn current_bounds(solver: &AtomSolver) -> Bounds {
    current_bounds_with_poll(solver, &mut || Ok(())).expect("uncontrolled bound scan cannot stop")
}

#[cfg(test)]
fn current_bounds_with_poll(
    solver: &AtomSolver,
    poll: &mut impl FnMut() -> Result<(), StopReason>,
) -> Result<Bounds, StopReason> {
    let variables = usize::try_from(solver.table().problem_variables()).unwrap();
    let mut lower = vec![None; variables];
    let mut upper = vec![None; variables];
    for literal in solver.assertion_order() {
        poll()?;
        let (terms, relation, value) = solver
            .table()
            .normalized_parts(*literal)
            .expect("an asserted literal");
        if terms.len() != 1 {
            continue;
        }
        let index = usize::try_from(terms[0].0).unwrap();
        let tighten = |slot: &mut Option<ExactRational>, value: &ExactRational, above: bool| {
            let current = slot.as_ref().expect("a side was set");
            let better = if above {
                value < current
            } else {
                value > current
            };
            if better {
                *slot = Some(value.clone());
            }
        };
        match relation {
            Relation::LessEqual | Relation::Less => {
                if upper[index].is_none() {
                    upper[index] = Some(value.clone());
                } else {
                    tighten(&mut upper[index], value, true);
                }
            }
            Relation::GreaterEqual | Relation::Greater => {
                if lower[index].is_none() {
                    lower[index] = Some(value.clone());
                } else {
                    tighten(&mut lower[index], value, false);
                }
            }
            Relation::Equal => {
                if upper[index].is_none() {
                    upper[index] = Some(value.clone());
                } else {
                    tighten(&mut upper[index], value, true);
                }
                if lower[index].is_none() {
                    lower[index] = Some(value.clone());
                } else {
                    tighten(&mut lower[index], value, false);
                }
            }
            Relation::Distinct => {}
        }
    }
    Ok((lower, upper))
}

#[cfg(test)]
mod fixtures;
#[cfg(test)]
pub(super) use fixtures::{
    fixture_rows, original_assertions_hold, parse_row, q, Evidence, InputAtom, Node, Row, GROUPS,
};

#[cfg(test)]
mod fixture_tests;
pub(crate) mod integer_problem;
#[cfg(test)]
mod point_tests;
#[cfg(test)]
mod table_tests;
#[cfg(test)]
mod tests;

#[cfg(test)]
mod runtime_tests;

#[cfg(test)]
mod bound_tests;
