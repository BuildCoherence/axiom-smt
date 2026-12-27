use std::collections::{hash_map::Entry, BTreeSet};

use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::exact::ExactRational;

use super::delta::{rational, reciprocal, Delta};

mod integer_patch {
    use crate::check_control::{CheckControl, StopReason};
    use crate::exact::{ExactInteger, ExactRational};

    use super::{index, rational, Delta, Simplex, Variable};

    const MAX_CELLS: usize = 8192;
    const MAX_BITS: u64 = 2048;
    const MAX_VARIABLES: usize = 4096;

    struct Work<'a> {
        control: &'a CheckControl,
        remaining: usize,
    }

    impl Work<'_> {
        fn tick(&mut self) -> Result<bool, StopReason> {
            self.control.poll()?;
            if self.remaining == 0 {
                return Ok(false);
            }
            self.remaining -= 1;
            Ok(true)
        }
    }

    fn integral(value: &Delta) -> bool {
        value.infinitesimal == rational(0) && value.real.denominator() == ExactInteger::from(1)
    }

    /// Two nearest integral shifts making `value + coefficient * shift` integral.
    fn shifts(value: &ExactRational, coefficient: &ExactRational) -> Option<[ExactRational; 2]> {
        if value.significant_bits() > MAX_BITS || coefficient.significant_bits() > MAX_BITS {
            return None;
        }
        let modulus = coefficient.denominator();
        let scale = modulus.div_exact(&value.denominator()).ok()?;
        let inverse = coefficient
            .numerator()
            .to_rug()
            .invert(&modulus.to_rug())
            .ok()?;
        let residue =
            (-value.numerator().to_rug() * scale.to_rug() * inverse).modulo(&modulus.to_rug());
        let positive = ExactRational::from_integer(ExactInteger::from_rug(residue));
        let negative = positive.sub(&ExactRational::from_integer(modulus));
        Some(if positive.abs() <= negative.abs() {
            [positive, negative]
        } else {
            [negative, positive]
        })
    }

    impl Simplex {
        /// A private feasible-basis model proposal; neither bounds nor proof state escape the copy.
        pub(crate) fn integer_patch(
            &self,
            integer: &[bool],
            control: &CheckControl,
        ) -> Result<Option<Vec<ExactRational>>, StopReason> {
            control.poll()?;
            if !self.feasible
                || integer.len() > MAX_VARIABLES
                || integer.len() > self.variables.len()
                || self.variables.len() > MAX_CELLS
            {
                return Ok(None);
            }
            let mut work = Work {
                control,
                remaining: MAX_CELLS,
            };
            for flag in integer {
                if !work.tick()? || !flag {
                    return Ok(None);
                }
            }
            let Some(mut copy) = self.patch_snapshot(&mut work)? else {
                return Ok(None);
            };
            let epsilon = copy.epsilon();
            for variable in &mut copy.variables {
                if !work.tick()?
                    || variable.value.real.significant_bits() > MAX_BITS
                    || variable.value.infinitesimal.significant_bits() > MAX_BITS
                {
                    return Ok(None);
                }
                variable.value = Delta {
                    real: variable.value.concrete(&epsilon),
                    infinitesimal: rational(0),
                };
            }
            for variable in 0..integer.len() {
                if !work.tick()? {
                    return Ok(None);
                }
                if copy.rows[variable].is_none() && !integral(&copy.variables[variable].value) {
                    let value = &copy.variables[variable].value.real;
                    let floor = ExactRational::from_rug(value.to_rug().floor());
                    for target in [floor.clone(), floor.add(&rational(1))] {
                        let delta = target.sub(&copy.variables[variable].value.real);
                        if copy.patch_shift(
                            u32::try_from(variable).unwrap(),
                            &delta,
                            integer.len(),
                            &mut work,
                        )? {
                            break;
                        }
                    }
                }
            }
            for variable in 0..integer.len() {
                if !work.tick()? {
                    return Ok(None);
                }
                if !integral(&copy.variables[variable].value) {
                    copy.patch_basic(u32::try_from(variable).unwrap(), integer.len(), &mut work)?;
                }
            }
            let mut values = Vec::with_capacity(integer.len());
            for entry in &copy.variables[..integer.len()] {
                if !work.tick()? || !integral(&entry.value) {
                    return Ok(None);
                }
                values.push(entry.value.real.clone());
            }
            Ok(Some(values))
        }

        fn patch_snapshot(&self, work: &mut Work<'_>) -> Result<Option<Self>, StopReason> {
            let mut copy = Self {
                feasible: self.feasible,
                ..Self::default()
            };
            for entry in &self.variables {
                if !work.tick()? {
                    return Ok(None);
                }
                for value in std::iter::once(&entry.value)
                    .chain(entry.bounds.lower.iter().map(|bound| &bound.value))
                    .chain(entry.bounds.upper.iter().map(|bound| &bound.value))
                {
                    if value.real.significant_bits() > MAX_BITS
                        || value.infinitesimal.significant_bits() > MAX_BITS
                    {
                        return Ok(None);
                    }
                }
                copy.variables.push(Variable {
                    definition: None,
                    value: entry.value.clone(),
                    bounds: entry.bounds.clone(),
                });
            }
            for row in &self.rows {
                if !work.tick()? {
                    return Ok(None);
                }
                if let Some(row) = row {
                    if row.len() > work.remaining {
                        return Ok(None);
                    }
                    for coefficient in row.values() {
                        if !work.tick()? || coefficient.significant_bits() > MAX_BITS {
                            return Ok(None);
                        }
                    }
                }
                copy.rows.push(row.clone());
            }
            for column in &self.columns {
                if !work.tick()? || column.len() > work.remaining {
                    return Ok(None);
                }
                work.remaining -= column.len();
                copy.columns.push(column.clone());
            }
            Ok(Some(copy))
        }

        fn patch_basic(
            &mut self,
            variable: u32,
            originals: usize,
            work: &mut Work<'_>,
        ) -> Result<(), StopReason> {
            let Some(row) = &self.rows[index(variable)] else {
                return Ok(());
            };
            if row.len() > work.remaining {
                return Ok(());
            }
            let mut candidates: Vec<_> = row.iter().map(|(&v, a)| (v, a.clone())).collect();
            candidates.sort_unstable_by_key(|(v, _)| *v);
            for (nonbasic, coefficient) in candidates {
                if !work.tick()? {
                    return Ok(());
                }
                if index(nonbasic) >= originals || !integral(&self.variables[index(nonbasic)].value)
                {
                    continue;
                }
                let Some(deltas) =
                    shifts(&self.variables[index(variable)].value.real, &coefficient)
                else {
                    continue;
                };
                for delta in deltas {
                    if self.patch_shift(nonbasic, &delta, originals, work)? {
                        return Ok(());
                    }
                }
            }
            Ok(())
        }

        fn patch_shift(
            &mut self,
            variable: u32,
            delta: &ExactRational,
            originals: usize,
            work: &mut Work<'_>,
        ) -> Result<bool, StopReason> {
            let target = self.variables[index(variable)].value.add(&Delta {
                real: delta.clone(),
                infinitesimal: rational(0),
            });
            if !self.patch_value_fits(variable, &target, originals) {
                return Ok(false);
            }
            let mut basics: Vec<_> = self.columns[index(variable)].iter().copied().collect();
            basics.sort_unstable();
            for basic in basics {
                if !work.tick()? {
                    return Ok(false);
                }
                let coefficient = &self.rows[index(basic)].as_ref().unwrap()[&variable];
                if coefficient.significant_bits() > MAX_BITS {
                    return Ok(false);
                }
                let next = self.variables[index(basic)].value.add(&Delta {
                    real: coefficient.mul(delta),
                    infinitesimal: rational(0),
                });
                if !self.patch_value_fits(basic, &next, originals) {
                    return Ok(false);
                }
            }
            self.update(variable, target);
            Ok(true)
        }

        fn patch_value_fits(&self, variable: u32, value: &Delta, originals: usize) -> bool {
            let entry = &self.variables[index(variable)];
            value.real.significant_bits() <= MAX_BITS
                && entry
                    .bounds
                    .lower
                    .as_ref()
                    .is_none_or(|bound| *value >= bound.value)
                && entry
                    .bounds
                    .upper
                    .as_ref()
                    .is_none_or(|bound| *value <= bound.value)
                && (index(variable) >= originals || !integral(&entry.value) || integral(value))
        }
    }

    #[cfg(test)]
    mod tests {
        use crate::check_control::{CheckControl, StopReason};
        use crate::query::{CancellationToken, CheckLimits};

        use super::super::{BoundResult, CheckResult, Side, Simplex};
        use super::{shifts, ExactInteger, ExactRational};

        fn q(text: &str) -> ExactRational {
            ExactRational::parse(text).unwrap()
        }

        fn control() -> CheckControl {
            CheckControl::new(&CheckLimits::default())
        }

        fn row(solver: &mut Simplex, terms: &[(u32, &str)], value: &str, tag: u32) {
            let variable = solver
                .new_row(terms.iter().map(|(v, a)| (*v, q(a))))
                .unwrap();
            for (side, key) in [(Side::Lower, tag), (Side::Upper, tag + 1)] {
                assert!(matches!(
                    solver
                        .assert_bound(variable, side, q(value), false, key)
                        .unwrap(),
                    BoundResult::Tightened
                ));
            }
        }

        fn parity() -> Simplex {
            let mut solver = Simplex::new();
            solver.new_variable().unwrap();
            solver.new_variable().unwrap();
            row(&mut solver, &[(0, "2"), (1, "-1")], "1", 0);
            assert_eq!(solver.check(&control(), 100), CheckResult::Feasible);
            solver
        }

        #[test]
        fn modular_shifts_use_both_signs_and_decline_incompatible_denominators() {
            for (value, coefficient, expected) in [
                ("1/2", "1/2", ["1", "-1"]),
                ("-1/3", "2/3", ["-1", "2"]),
                ("1/3", "-2/3", ["-1", "2"]),
            ] {
                let actual = shifts(&q(value), &q(coefficient)).unwrap();
                assert_eq!(actual, expected.map(q));
                for delta in actual {
                    assert_eq!(
                        q(value).add(&q(coefficient).mul(&delta)).denominator(),
                        ExactInteger::from(1)
                    );
                }
            }
            assert_eq!(shifts(&q("5/6"), &q("1/3")), None);
            assert_eq!(shifts(&q("1/2"), &q("1")), None);
            let huge =
                ExactRational::from_integer(ExactInteger::from_rug(rug::Integer::from(1) << 2049));
            assert_eq!(shifts(&huge, &q("1/2")), None);
            assert_eq!(shifts(&q("1/2"), &huge), None);
        }

        #[test]
        fn patching_preserves_the_original_basis_and_synthetic_rational_values() {
            let solver = parity();
            let before = solver.model().unwrap();
            let point = solver
                .integer_patch(&[true, true], &control())
                .unwrap()
                .unwrap();
            assert_eq!(point[0].mul(&q("2")).sub(&point[1]), q("1"));
            assert_eq!(solver.model().unwrap(), before);
            let mut rational = Simplex::new();
            rational.new_variable().unwrap();
            rational.new_variable().unwrap();
            row(&mut rational, &[(0, "1"), (1, "1/2")], "1/2", 0);
            assert_eq!(rational.check(&control(), 100), CheckResult::Feasible);
            let point = rational
                .integer_patch(&[true, true], &control())
                .unwrap()
                .unwrap();
            assert_eq!(point[0].add(&point[1].mul(&q("1/2"))), q("1/2"));
            assert!(point
                .iter()
                .all(|v| v.denominator() == ExactInteger::from(1)));
        }

        #[test]
        fn a_patch_cannot_break_bounds_or_an_already_integral_original() {
            let mut fixed = parity();
            fixed
                .assert_bound(1, Side::Lower, q("0"), false, 2)
                .unwrap();
            fixed
                .assert_bound(1, Side::Upper, q("0"), false, 3)
                .unwrap();
            assert_eq!(fixed.check(&control(), 100), CheckResult::Feasible);
            assert_eq!(fixed.integer_patch(&[true, true], &control()), Ok(None));
            let mut coupled = Simplex::new();
            for _ in 0..3 {
                coupled.new_variable().unwrap();
            }
            row(&mut coupled, &[(0, "2"), (1, "-1")], "1", 0);
            row(&mut coupled, &[(2, "2"), (1, "-1")], "0", 2);
            assert_eq!(coupled.check(&control(), 100), CheckResult::Feasible);
            assert_eq!(
                coupled.integer_patch(&[true, true, true], &control()),
                Ok(None)
            );
        }

        #[test]
        fn strict_bounds_and_fractional_nonbasic_values_are_checked_exactly() {
            let mut solver = parity();
            solver
                .assert_bound(1, Side::Lower, q("0"), true, 2)
                .unwrap();
            assert_eq!(solver.check(&control(), 100), CheckResult::Feasible);
            let point = solver
                .integer_patch(&[true, true], &control())
                .unwrap()
                .unwrap();
            assert!(point[1] > q("0"));
            solver
                .assert_bound(1, Side::Upper, q("1"), true, 3)
                .unwrap();
            assert_eq!(solver.check(&control(), 100), CheckResult::Feasible);
            assert_eq!(solver.integer_patch(&[true, true], &control()), Ok(None));
        }

        #[test]
        fn refused_shapes_work_exhaustion_and_cancellation_leave_no_candidate() {
            assert_eq!(Simplex::new().integer_patch(&[], &control()), Ok(None));
            let solver = parity();
            assert_eq!(solver.integer_patch(&[true, false], &control()), Ok(None));
            assert_eq!(solver.integer_patch(&[true; 4097], &control()), Ok(None));
            let mut large = Simplex::new();
            for _ in 0..8193 {
                large.new_variable().unwrap();
            }
            assert_eq!(large.check(&control(), 100), CheckResult::Feasible);
            assert_eq!(large.integer_patch(&[true], &control()), Ok(None));
            let cancellation = CancellationToken::new();
            cancellation.cancel();
            let stopped = CheckControl::new(&CheckLimits {
                cancellation: Some(cancellation),
                ..CheckLimits::default()
            });
            assert_eq!(
                solver.integer_patch(&[true, true], &stopped),
                Err(StopReason::Cancelled)
            );
        }

        #[test]
        fn a_patch_snapshot_omits_history_and_bounds_all_copied_numbers() {
            let mut solver = parity();
            for value in -9000..0 {
                solver
                    .assert_bound(
                        1,
                        Side::Lower,
                        super::rational(value),
                        false,
                        u32::try_from(value + 10000).unwrap(),
                    )
                    .unwrap();
            }
            assert!(solver.trail.len() > super::MAX_CELLS);
            assert_eq!(solver.check(&control(), 100), CheckResult::Feasible);
            let control = control();
            let mut work = super::Work {
                control: &control,
                remaining: super::MAX_CELLS,
            };
            let snapshot = solver.patch_snapshot(&mut work).unwrap().unwrap();
            assert!(snapshot.trail.is_empty());
            assert!(snapshot.used_tags.is_empty());
            assert!(snapshot
                .variables
                .iter()
                .all(|entry| entry.definition.is_none()));
            assert!(solver
                .integer_patch(&[true, true], &control)
                .unwrap()
                .is_some());

            let mut work = super::Work {
                control: &control,
                remaining: 1,
            };
            assert!(solver.patch_snapshot(&mut work).unwrap().is_none());
            let huge =
                ExactRational::from_integer(ExactInteger::from_rug(rug::Integer::from(1) << 2049));
            solver.variables[1]
                .bounds
                .lower
                .as_mut()
                .unwrap()
                .value
                .real = huge.neg();
            assert!(solver
                .integer_patch(&[true, true], &control)
                .unwrap()
                .is_none());
        }
    }
}

type Row = FxHashMap<u32, ExactRational>;

/// Repeated leavings in one check after which the entering variable is the row's first eligible one: Bland's rule,
/// which cannot cycle, in place of the fewest-entries choice. A pivot repeats when its leaving variable already left
/// the basis in the check. Each variable leaves once without repeating, so a check reaches Bland's rule after at most
/// as many pivots as variables plus this threshold. Z3 and Yices count repeated leavings the same way; counting every
/// pivot instead hands a large first check to Bland's rule while it is still far from feasible.
const BLAND_AFTER: usize = 1000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Side {
    Lower,
    Upper,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Conflict {
    pub(crate) premises: Vec<(u32, ExactRational)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BoundResult {
    Unchanged,
    Tightened,
    Infeasible(Conflict),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckResult {
    Feasible,
    Infeasible(Conflict),
    Stopped(StopReason),
    Incomplete { pivot_budget: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    VariableCapacity,
    UnknownVariable(u32),
    RowUsesSlack(u32),
    DuplicateTag(u32),
    InvalidMark,
    ModelUnavailable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Mark {
    depth: usize,
    boundary: u64,
}

#[derive(Clone, Debug)]
struct Bound {
    value: Delta,
    tag: u32,
}

#[derive(Clone, Debug, Default)]
struct Bounds {
    lower: Option<Bound>,
    upper: Option<Bound>,
}

impl Bounds {
    fn get(&self, side: Side) -> Option<&Bound> {
        match side {
            Side::Lower => self.lower.as_ref(),
            Side::Upper => self.upper.as_ref(),
        }
    }

    fn get_mut(&mut self, side: Side) -> &mut Option<Bound> {
        match side {
            Side::Lower => &mut self.lower,
            Side::Upper => &mut self.upper,
        }
    }

    fn crossing(&self) -> Option<Conflict> {
        let lower = self.lower.as_ref()?;
        let upper = self.upper.as_ref()?;
        (lower.value > upper.value).then(|| Conflict {
            premises: vec![(lower.tag, rational(1)), (upper.tag, rational(1))],
        })
    }
}

#[derive(Clone, Debug)]
struct Variable {
    definition: Option<Row>,
    value: Delta,
    bounds: Bounds,
}

#[derive(Clone, Debug)]
struct TrailEntry {
    variable: u32,
    side: Side,
    previous: Option<Bound>,
    boundary: u64,
}

/// Variable IDs are dense. Keep only the indices of nonempty words in the
/// tree so repeated updates to nearby rows usually touch just a single word.
#[derive(Clone, Debug, Default)]
struct PendingBasics {
    words: Vec<u64>,
    nonempty: BTreeSet<u32>,
}

impl PendingBasics {
    fn insert(&mut self, variable: u32) {
        let word = variable / u64::BITS;
        if index(word) >= self.words.len() {
            self.words.resize(index(word) + 1, 0);
        }
        let bits = &mut self.words[index(word)];
        if *bits == 0 {
            self.nonempty.insert(word);
        }
        *bits |= 1 << (variable % u64::BITS);
    }

    fn first(&self) -> Option<u32> {
        let &word = self.nonempty.first()?;
        Some(word * u64::BITS + self.words[index(word)].trailing_zeros())
    }

    fn remove(&mut self, variable: u32) {
        let word = variable / u64::BITS;
        let bits = &mut self.words[index(word)];
        *bits &= !(1 << (variable % u64::BITS));
        if *bits == 0 {
            self.nonempty.remove(&word);
        }
    }

    #[cfg(test)]
    fn contains(&self, variable: u32) -> bool {
        self.words
            .get(index(variable / u64::BITS))
            .is_some_and(|bits| bits & (1 << (variable % u64::BITS)) != 0)
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Simplex {
    variables: Vec<Variable>,
    rows: Vec<Option<Row>>,
    /// For each variable, the basic variables whose rows hold it.
    columns: Vec<FxHashSet<u32>>,
    trail: Vec<TrailEntry>,
    used_tags: FxHashSet<u32>,
    next_boundary: u64,
    feasible: bool,
    pivots: usize,
    /// The variables that left the basis in the current check, and how many pivots had a leaving variable already in
    /// it.
    left_basis: FxHashSet<u32>,
    repeated: usize,
    first_eligible: bool,
    /// Exactly the variables whose bounds cross: a bound assertion adds a variable whose bounds it crosses, and a
    /// backtrack removes each variable whose bounds it uncrosses.
    crossed: BTreeSet<u32>,
    /// Holds every basic variable outside its bounds, and possibly variables that no longer are: a bound assertion on
    /// a basic variable adds it, and an update of a non-basic value adds each basic variable whose row holds it. A
    /// pivot changes no value and a backtrack only loosens bounds; the variable a pivot makes basic has a row holding
    /// the leaving variable, whose update follows.
    violated: PendingBasics,
    #[cfg(test)]
    peak_bits: u32,
    /// Whether this table selects by scanning every variable and row, as the reference run beside a check does.
    #[cfg(test)]
    reference: bool,
    /// Models computed so far.
    #[cfg(test)]
    models: std::cell::Cell<usize>,
}

fn index(variable: u32) -> usize {
    usize::try_from(variable).expect("kernel variable fits the platform index")
}

/// Adds `coefficient` to `variable`'s entry in the row of `basic`, keeping `columns` in step.
fn accumulate_entry(
    row: &mut Row,
    columns: &mut [FxHashSet<u32>],
    basic: u32,
    variable: u32,
    coefficient: ExactRational,
) {
    match row.entry(variable) {
        Entry::Occupied(mut entry) => {
            let sum = entry.get().add(&coefficient);
            if sum.is_zero() {
                entry.remove();
                columns[index(variable)].remove(&basic);
            } else {
                *entry.get_mut() = sum;
            }
        }
        Entry::Vacant(entry) => {
            if !coefficient.is_zero() {
                entry.insert(coefficient);
                columns[index(variable)].insert(basic);
            }
        }
    }
}

fn accumulate(row: &mut Row, variable: u32, coefficient: ExactRational) {
    match row.entry(variable) {
        Entry::Occupied(mut entry) => {
            let sum = entry.get().add(&coefficient);
            if sum.is_zero() {
                entry.remove();
            } else {
                *entry.get_mut() = sum;
            }
        }
        Entry::Vacant(entry) => {
            if !coefficient.is_zero() {
                entry.insert(coefficient);
            }
        }
    }
}

impl Simplex {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn use_blands_rule(&mut self) {
        self.first_eligible = true;
    }

    fn allocate(&mut self, definition: Option<Row>, value: Delta) -> Result<u32, Error> {
        let variable = u32::try_from(self.variables.len()).map_err(|_| Error::VariableCapacity)?;
        self.variables.push(Variable {
            definition,
            value,
            bounds: Bounds::default(),
        });
        self.columns.push(FxHashSet::default());
        self.rows.push(None);
        self.feasible = false;
        Ok(variable)
    }

    pub(crate) fn new_variable(&mut self) -> Result<u32, Error> {
        self.allocate(None, Delta::zero())
    }

    /// Duplicate terms are summed and zero coefficients are removed.
    pub(crate) fn new_row(
        &mut self,
        terms: impl IntoIterator<Item = (u32, ExactRational)>,
    ) -> Result<u32, Error> {
        let mut definition = Row::default();
        for (variable, coefficient) in terms {
            let entry = self
                .variables
                .get(index(variable))
                .ok_or(Error::UnknownVariable(variable))?;
            if entry.definition.is_some() {
                return Err(Error::RowUsesSlack(variable));
            }
            accumulate(&mut definition, variable, coefficient);
        }
        let mut row = Row::default();
        let mut value = Delta::zero();
        for (&variable, coefficient) in &definition {
            value = value.add(&self.variables[index(variable)].value.scale(coefficient));
            if let Some(basic_row) = self.rows[index(variable)].as_ref() {
                for (&nonbasic, factor) in basic_row {
                    accumulate(&mut row, nonbasic, coefficient.mul(factor));
                }
            } else {
                accumulate(&mut row, variable, coefficient.clone());
            }
        }
        let slack = self.allocate(Some(definition), value)?;
        for &variable in row.keys() {
            self.columns[index(variable)].insert(slack);
        }
        self.rows[index(slack)] = Some(row);
        Ok(slack)
    }

    pub(crate) fn assert_bound(
        &mut self,
        variable: u32,
        side: Side,
        value: ExactRational,
        strict: bool,
        tag: u32,
    ) -> Result<BoundResult, Error> {
        let entry = self
            .variables
            .get(index(variable))
            .ok_or(Error::UnknownVariable(variable))?;
        let value = Delta::bound(value, side == Side::Lower, strict);
        if self.used_tags.contains(&tag) {
            return Err(Error::DuplicateTag(tag));
        }
        if let Some(present) = entry.bounds.get(side) {
            let weaker = match side {
                Side::Lower => value <= present.value,
                Side::Upper => value >= present.value,
            };
            if weaker {
                return Ok(BoundResult::Unchanged);
            }
        }
        let boundary = self
            .next_boundary
            .checked_add(1)
            .ok_or(Error::InvalidMark)?;
        self.next_boundary = boundary;
        self.used_tags.insert(tag);
        let entry = &mut self.variables[index(variable)];
        let previous = entry.bounds.get_mut(side).replace(Bound {
            value: value.clone(),
            tag,
        });
        self.trail.push(TrailEntry {
            variable,
            side,
            previous,
            boundary,
        });
        self.feasible = false;
        let basic = self.rows[index(variable)].is_some();
        if basic {
            self.violated.insert(variable);
        }
        if let Some(conflict) = entry.bounds.crossing() {
            self.crossed.insert(variable);
            return Ok(BoundResult::Infeasible(conflict));
        }
        if !basic {
            let outside = match side {
                Side::Lower => entry.value < value,
                Side::Upper => entry.value > value,
            };
            if outside {
                self.update(variable, value);
            }
        }
        Ok(BoundResult::Tightened)
    }

    fn update(&mut self, nonbasic: u32, target: Delta) {
        let difference = target.sub(&self.variables[index(nonbasic)].value);
        self.variables[index(nonbasic)].value = target;
        for &basic in &self.columns[index(nonbasic)] {
            let coefficient = &self.rows[index(basic)].as_ref().expect("basic row")[&nonbasic];
            let value = &self.variables[index(basic)].value;
            self.variables[index(basic)].value = value.add(&difference.scale(coefficient));
            self.violated.insert(basic);
        }
    }

    fn violation(&self, variable: u32) -> Option<Side> {
        let entry = &self.variables[index(variable)];
        if entry
            .bounds
            .lower
            .as_ref()
            .is_some_and(|bound| entry.value < bound.value)
        {
            return Some(Side::Lower);
        }
        if entry
            .bounds
            .upper
            .as_ref()
            .is_some_and(|bound| entry.value > bound.value)
        {
            return Some(Side::Upper);
        }
        None
    }

    /// The smallest variable whose bounds cross.
    fn crossed_variable(&mut self) -> Option<u32> {
        #[cfg(test)]
        if self.reference {
            return self.crossed_by_scan();
        }
        let crossed = self.crossed.first().copied();
        #[cfg(test)]
        assert_eq!(crossed, self.crossed_by_scan(), "crossed bounds");
        crossed
    }

    /// The smallest basic variable outside its bounds, and the bound it violates; the candidates before it are
    /// dropped.
    fn violated_basic(&mut self) -> Option<(u32, Side)> {
        #[cfg(test)]
        if self.reference {
            return self.violated_by_scan();
        }
        let mut violated = None;
        while let Some(variable) = self.violated.first() {
            if self.rows[index(variable)].is_some() {
                if let Some(side) = self.violation(variable) {
                    violated = Some((variable, side));
                    break;
                }
            }
            self.violated.remove(variable);
        }
        #[cfg(test)]
        assert_eq!(violated, self.violated_by_scan(), "violated basic variable");
        violated
    }

    fn blocking_side(side: Side, coefficient: &ExactRational) -> Side {
        match (side, coefficient > &rational(0)) {
            (Side::Lower, true) | (Side::Upper, false) => Side::Upper,
            _ => Side::Lower,
        }
    }

    fn eligible(&self, variable: u32, side: Side) -> bool {
        let entry = &self.variables[index(variable)];
        match entry.bounds.get(side) {
            None => true,
            Some(bound) => match side {
                Side::Lower => entry.value > bound.value,
                Side::Upper => entry.value < bound.value,
            },
        }
    }

    fn conflict(&self, basic: u32, side: Side) -> Conflict {
        let violated = self.variables[index(basic)]
            .bounds
            .get(side)
            .expect("violated bound");
        let mut premises = vec![(violated.tag, rational(1))];
        let mut entries: Vec<_> = self.rows[index(basic)]
            .as_ref()
            .expect("basic row")
            .iter()
            .collect();
        entries.sort_unstable_by_key(|&(variable, _)| *variable);
        for (&variable, coefficient) in entries {
            let blocking_side = Self::blocking_side(side, coefficient);
            let bound = self.variables[index(variable)]
                .bounds
                .get(blocking_side)
                .expect("ineligible variable has a blocking bound");
            premises.push((bound.tag, coefficient.abs()));
        }
        Conflict { premises }
    }

    /// The variable to enter for `basic`, which violates its `side` bound: among the row's eligible variables, the
    /// one in the fewest rows (the least fill-in), the first on a tie; after `BLAND_AFTER` repeated leavings in the
    /// check, the first eligible. A table configured with `use_blands_rule` always takes the first eligible.
    fn entering(&self, basic: u32, side: Side) -> Option<u32> {
        let eligible = self.rows[index(basic)]
            .as_ref()
            .expect("basic row")
            .iter()
            .filter_map(|(&variable, coefficient)| {
                self.eligible(variable, Self::blocking_side(side, coefficient))
                    .then_some(variable)
            });
        if self.first_eligible || self.repeated >= BLAND_AFTER {
            eligible.min()
        } else {
            eligible.min_by_key(|&variable| (self.columns[index(variable)].len(), variable))
        }
    }

    fn pivot(&mut self, leaving: u32, entering: u32) {
        let mut replacement = self.rows[index(leaving)].take().expect("basic row");
        let inverse = reciprocal(&replacement.remove(&entering).expect("eligible coefficient"));
        let positive_unit = inverse.is_integer(1);
        let negative_unit = inverse.is_integer(-1);
        for (&variable, coefficient) in &mut replacement {
            let column = &mut self.columns[index(variable)];
            column.remove(&leaving);
            column.insert(entering);
            if positive_unit {
                *coefficient = coefficient.neg();
            } else if !negative_unit {
                *coefficient = coefficient.mul(&inverse).neg();
            }
        }
        // No row contained the old basic. Its new coefficient in each
        // affected row is a product of two nonzero factors, so the column
        // transfers intact except for the pivot row itself.
        let mut affected = std::mem::take(&mut self.columns[index(entering)]);
        affected.remove(&leaving);
        for &basic in &affected {
            let row = self.rows[index(basic)]
                .as_mut()
                .expect("a column's basic row");
            let coefficient = row.remove(&entering).expect("a column's entry");
            let positive_unit = coefficient.is_integer(1);
            let negative_unit = coefficient.is_integer(-1);
            for (&variable, factor) in &replacement {
                let product = if positive_unit {
                    factor.clone()
                } else if negative_unit {
                    factor.neg()
                } else {
                    coefficient.mul(factor)
                };
                accumulate_entry(row, &mut self.columns, basic, variable, product);
            }
            row.insert(leaving, coefficient.mul(&inverse));
        }
        affected.insert(entering);
        self.columns[index(leaving)] = affected;
        replacement.insert(leaving, inverse);
        self.rows[index(entering)] = Some(replacement);
    }

    pub(crate) fn check(&mut self, control: &CheckControl, pivot_budget: usize) -> CheckResult {
        // Beside each check, a copy of the table selects by scanning under an unlimited control, and both must reach
        // the same result, basis and assignment.
        #[cfg(test)]
        let mut reference = (!self.reference).then(|| {
            let mut copy = self.clone();
            copy.reference = true;
            copy
        });
        let result = self.search(control, pivot_budget);
        #[cfg(test)]
        if let Some(copy) = reference.as_mut() {
            let unlimited = CheckControl::new(&crate::query::CheckLimits::default());
            let expected = copy.search(&unlimited, pivot_budget);
            if !matches!(result, CheckResult::Stopped(_)) {
                assert_eq!(result, expected, "reference check result");
                assert_eq!(self.pivots, copy.pivots, "reference pivots");
                assert_eq!(self.rows, copy.rows, "reference basis");
                for (variable, entry) in self.variables.iter().enumerate() {
                    assert_eq!(
                        entry.value, copy.variables[variable].value,
                        "reference value of variable {variable}"
                    );
                }
            }
        }
        result
    }

    fn search(&mut self, control: &CheckControl, pivot_budget: usize) -> CheckResult {
        self.feasible = false;
        self.pivots = 0;
        self.left_basis.clear();
        self.repeated = 0;
        #[cfg(test)]
        if !self.reference && crate::engine::recompute_switch::gate_numerator_scan() {
            self.peak_bits = self.current_numerator_bits();
        }
        loop {
            if let Err(reason) = control.poll() {
                return CheckResult::Stopped(reason);
            }
            if self.pivots == pivot_budget {
                return CheckResult::Incomplete { pivot_budget };
            }
            if let Some(variable) = self.crossed_variable() {
                let conflict = self.variables[index(variable)]
                    .bounds
                    .crossing()
                    .expect("crossed bounds");
                return CheckResult::Infeasible(conflict);
            }
            let Some((basic, side)) = self.violated_basic() else {
                self.feasible = true;
                return CheckResult::Feasible;
            };
            let Some(entering) = self.entering(basic, side) else {
                return CheckResult::Infeasible(self.conflict(basic, side));
            };
            let target = self.variables[index(basic)]
                .bounds
                .get(side)
                .expect("violated bound")
                .value
                .clone();
            if !self.left_basis.insert(basic) {
                self.repeated += 1;
            }
            self.pivot(basic, entering);
            self.update(basic, target);
            self.pivots += 1;
            // The size statistic scans the whole table after each pivot.
            #[cfg(test)]
            if !self.reference && crate::engine::recompute_switch::gate_numerator_scan() {
                self.peak_bits = self.peak_bits.max(self.current_numerator_bits());
            }
        }
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            depth: self.trail.len(),
            boundary: self.trail.last().map_or(0, |entry| entry.boundary),
        }
    }

    /// Only bounds are restored; the current assignment and basis are retained.
    pub(crate) fn backtrack_to(&mut self, mark: Mark) -> Result<(), Error> {
        let boundary = if mark.depth == 0 {
            Some(0)
        } else {
            self.trail.get(mark.depth - 1).map(|entry| entry.boundary)
        };
        if boundary != Some(mark.boundary) {
            return Err(Error::InvalidMark);
        }
        while self.trail.len() > mark.depth {
            let entry = self.trail.pop().expect("trail above mark");
            let slot = self.variables[index(entry.variable)]
                .bounds
                .get_mut(entry.side);
            let removed = slot.take().expect("trailed bound remains present");
            self.used_tags.remove(&removed.tag);
            *slot = entry.previous;
            if self.variables[index(entry.variable)]
                .bounds
                .crossing()
                .is_none()
            {
                self.crossed.remove(&entry.variable);
            }
        }
        self.feasible = false;
        Ok(())
    }

    pub(crate) fn bound_holds(
        &self,
        variable: u32,
        side: Side,
        value: &ExactRational,
        strict: bool,
    ) -> Option<bool> {
        if !self.feasible {
            return None;
        }
        let entry = self.variables.get(usize::try_from(variable).ok()?)?;
        let bound = Delta::bound(value.clone(), side == Side::Lower, strict);
        Some(match side {
            Side::Lower => entry.value >= bound,
            Side::Upper => entry.value <= bound,
        })
    }

    pub(crate) fn model(&self) -> Result<Vec<ExactRational>, Error> {
        if !self.feasible {
            return Err(Error::ModelUnavailable);
        }
        #[cfg(test)]
        self.models.set(self.models.get() + 1);
        let epsilon = self.epsilon();
        Ok(self
            .variables
            .iter()
            .map(|entry| entry.value.concrete(&epsilon))
            .collect())
    }

    /// Whether `model` gives the linear term `terms` the value `value`, decided from the term's own variables: its
    /// delta value is `real + infinitesimal * delta`, and the model sets delta to the epsilon. `epsilon` caches the
    /// epsilon for the check; it is computed only when the infinitesimal part is nonzero and the epsilon could matter.
    pub(crate) fn takes_value(
        &self,
        terms: &[(u32, ExactRational)],
        value: &ExactRational,
        epsilon: &mut Option<ExactRational>,
    ) -> Result<bool, Error> {
        if !self.feasible {
            return Err(Error::ModelUnavailable);
        }
        let mut term = Delta::zero();
        for (variable, coefficient) in terms {
            let entry =
                &self.variables[usize::try_from(*variable).expect("problem variable index")];
            term = term.add(&entry.value.scale(coefficient));
        }
        if term.infinitesimal == rational(0) {
            return Ok(term.real == *value);
        }
        // real + infinitesimal * e = value exactly when e = (value - real) / infinitesimal; the epsilon lies in
        // (0, 1].
        let needed = value
            .sub(&term.real)
            .div(&term.infinitesimal)
            .expect("nonzero infinitesimal part");
        if needed <= rational(0) || needed > rational(1) {
            return Ok(false);
        }
        Ok(needed == *epsilon.get_or_insert_with(|| self.epsilon()))
    }

    /// The model's value of delta: 1, or less where a bound's gap needs it, so every strict bound holds.
    fn epsilon(&self) -> ExactRational {
        let mut epsilon = rational(1);
        for entry in &self.variables {
            for side in [Side::Lower, Side::Upper] {
                if let Some(bound) = entry.bounds.get(side) {
                    let restricts = match side {
                        Side::Lower => entry.value.infinitesimal < bound.value.infinitesimal,
                        Side::Upper => bound.value.infinitesimal < entry.value.infinitesimal,
                    };
                    if !restricts {
                        continue;
                    }
                    let gap = match side {
                        Side::Lower => entry.value.sub(&bound.value),
                        Side::Upper => bound.value.sub(&entry.value),
                    };
                    if gap.real > rational(0) && gap.infinitesimal < rational(0) {
                        let candidate = gap
                            .real
                            .div(&gap.infinitesimal.neg().mul(&rational(2)))
                            .expect("positive gap divisor");
                        epsilon = epsilon.min(candidate);
                    }
                }
            }
        }
        epsilon
    }

    pub(crate) fn pivots(&self) -> usize {
        self.pivots
    }

    /// The number of variables, problem variables and slacks.
    pub(crate) fn variable_count(&self) -> usize {
        self.variables.len()
    }

    /// The basic variables whose values have no infinitesimal part, each with that value.
    pub(crate) fn real_basic_values(&self) -> impl Iterator<Item = (u32, &ExactRational)> + '_ {
        self.rows
            .iter()
            .zip(&self.variables)
            .enumerate()
            .filter_map(|(position, (row, entry))| {
                row.as_ref()?;
                entry.value.infinitesimal.is_zero().then(|| {
                    let variable = u32::try_from(position).expect("kernel variable fits u32");
                    (variable, &entry.value.real)
                })
            })
    }

    /// A basic variable's row: each non-basic variable with its coefficient.
    pub(crate) fn row_entries(
        &self,
        basic: u32,
    ) -> Option<impl Iterator<Item = (u32, &ExactRational)> + '_> {
        let row = self.rows.get(index(basic))?.as_ref()?;
        Some(
            row.iter()
                .map(|(&variable, coefficient)| (variable, coefficient)),
        )
    }

    /// The side and tag of a non-strict bound whose value a variable takes, the lower one first.
    pub(crate) fn tight_bound(&self, variable: u32) -> Option<(Side, u32)> {
        let entry = self.variables.get(index(variable))?;
        [Side::Lower, Side::Upper].into_iter().find_map(|side| {
            let bound = entry.bounds.get(side)?;
            (bound.value == entry.value && bound.value.infinitesimal.is_zero())
                .then_some((side, bound.tag))
        })
    }

    /// A slack's definition over the problem variables; `None` for a problem variable.
    pub(crate) fn definition(
        &self,
        variable: u32,
    ) -> Option<impl Iterator<Item = (u32, &ExactRational)> + '_> {
        let definition = self.variables.get(index(variable))?.definition.as_ref()?;
        Some(
            definition
                .iter()
                .map(|(&term, coefficient)| (term, coefficient)),
        )
    }

    /// The selection a check made before the crossed set: the first variable whose bounds cross.
    #[cfg(test)]
    fn crossed_by_scan(&self) -> Option<u32> {
        (0..self.variables.len())
            .find(|&position| self.variables[position].bounds.crossing().is_some())
            .map(|position| u32::try_from(position).expect("kernel variable fits u32"))
    }

    /// The selection a check made before the violated set: the first basic variable outside its bounds.
    #[cfg(test)]
    fn violated_by_scan(&self) -> Option<(u32, Side)> {
        self.rows.iter().enumerate().find_map(|(position, row)| {
            let variable = u32::try_from(position).expect("kernel variable fits u32");
            row.as_ref()?;
            self.violation(variable).map(|side| (variable, side))
        })
    }

    #[cfg(test)]
    pub(super) fn basic_variables(&self) -> Vec<u32> {
        self.rows
            .iter()
            .enumerate()
            .filter_map(|(position, row)| row.as_ref().map(|_| u32::try_from(position).unwrap()))
            .collect()
    }

    #[cfg(test)]
    pub(super) fn models_computed(&self) -> usize {
        self.models.get()
    }

    #[cfg(test)]
    pub(super) fn largest_numerator_bits(&self) -> u32 {
        self.peak_bits.max(self.current_numerator_bits())
    }

    #[cfg(test)]
    fn current_numerator_bits(&self) -> u32 {
        let rows = self.rows.iter().flatten().flat_map(|row| row.values());
        let values = self
            .variables
            .iter()
            .flat_map(|entry| [&entry.value.real, &entry.value.infinitesimal]);
        let bounds = self
            .variables
            .iter()
            .flat_map(|entry| [&entry.bounds.lower, &entry.bounds.upper])
            .filter_map(Option::as_ref)
            .flat_map(|bound| [&bound.value.real, &bound.value.infinitesimal]);
        rows.chain(values)
            .chain(bounds)
            .map(|value| value.numerator().to_rug().significant_bits())
            .max()
            .unwrap_or(0)
    }

    #[cfg(test)]
    pub(super) fn assert_invariants(&self) {
        assert_eq!(self.rows.len(), self.variables.len());
        let mut holders = vec![FxHashSet::default(); self.variables.len()];
        for (position, row) in self.rows.iter().enumerate() {
            let Some(row) = row else { continue };
            let basic = u32::try_from(position).unwrap();
            for &variable in row.keys() {
                holders[index(variable)].insert(basic);
            }
        }
        assert_eq!(self.columns, holders, "columns");
        for (position, row) in self.rows.iter().enumerate() {
            let Some(row) = row else { continue };
            let basic = u32::try_from(position).unwrap();
            let mut value = Delta::zero();
            for (&variable, coefficient) in row {
                assert!(self.rows[index(variable)].is_none());
                assert_ne!(coefficient, &rational(0));
                value = value.add(&self.variables[index(variable)].value.scale(coefficient));
            }
            assert_eq!(value, self.variables[index(basic)].value);
        }
        for (position, entry) in self.variables.iter().enumerate() {
            let variable = u32::try_from(position).unwrap();
            if self.rows[index(variable)].is_none() && entry.bounds.crossing().is_none() {
                assert_eq!(self.violation(variable), None);
            }
            assert_eq!(
                self.crossed.contains(&variable),
                entry.bounds.crossing().is_some(),
                "crossed set membership of variable {variable}"
            );
            if self.rows[index(variable)].is_some() && self.violation(variable).is_some() {
                assert!(
                    self.violated.contains(variable),
                    "violated basic variable {variable}"
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pending_basics_preserve_order_across_empty_words_and_reinsertions() {
        let mut pending = PendingBasics::default();
        for variable in [4096, 64, 63, 0, 63, 127, 129] {
            pending.insert(variable);
        }
        for variable in [0, 63, 64, 127] {
            assert_eq!(pending.first(), Some(variable));
            pending.remove(variable);
        }
        assert_eq!(pending.first(), Some(129));
        pending.insert(64);
        for variable in [64, 129, 4096] {
            assert_eq!(pending.first(), Some(variable));
            pending.remove(variable);
        }
        assert_eq!(pending.first(), None);
    }

    #[test]
    fn concrete_models_respect_both_epsilon_restricting_sides_after_backtracking() {
        let mut simplex = Simplex::new();
        let x = simplex.new_variable().unwrap();
        let y = simplex.new_variable().unwrap();
        let z = simplex.new_variable().unwrap();
        for (variable, side, value, strict, tag) in [
            (x, Side::Lower, "0", true, 0),
            (x, Side::Upper, "1/10", false, 1),
            (y, Side::Upper, "0", true, 2),
            (z, Side::Lower, "-1", false, 3),
            (z, Side::Upper, "1", false, 4),
        ] {
            simplex
                .assert_bound(
                    variable,
                    side,
                    ExactRational::parse(value).unwrap(),
                    strict,
                    tag,
                )
                .unwrap();
        }
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        let initial = simplex.model().unwrap();
        assert_eq!(initial[0], ExactRational::parse("1/20").unwrap());
        assert_eq!(initial[1], ExactRational::parse("-1/20").unwrap());
        assert_eq!(initial[2], rational(0));
        let mark = simplex.mark();
        simplex
            .assert_bound(
                y,
                Side::Lower,
                ExactRational::parse("-1/100").unwrap(),
                false,
                5,
            )
            .unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        let tightened = simplex.model().unwrap();
        assert_eq!(tightened[0], ExactRational::parse("1/200").unwrap());
        assert_eq!(tightened[1], ExactRational::parse("-1/200").unwrap());
        assert_eq!(tightened[2], rational(0));
        simplex.backtrack_to(mark).unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.model().unwrap(), initial);
    }

    #[test]
    fn an_empty_basic_row_refutes_a_positive_lower_bound() {
        let mut simplex = Simplex::new();
        let zero = simplex.new_row([]).unwrap();
        simplex
            .assert_bound(zero, Side::Lower, rational(1), false, 0)
            .unwrap();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            simplex.check(&control, 100),
            CheckResult::Infeasible(Conflict {
                premises: vec![(0, rational(1))],
            })
        );
        simplex.assert_invariants();
    }

    #[test]
    fn rows_added_after_backtracking_keep_the_retained_basis() {
        let (mut simplex, _, x, y) = two_candidates();
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        let mark = simplex.mark();
        simplex
            .assert_bound(y, Side::Upper, rational(0), false, 1)
            .unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.model().unwrap()[index(x)], rational(1));
        assert_eq!(simplex.model().unwrap()[index(y)], rational(0));
        let basis = simplex.basic_variables();
        simplex.backtrack_to(mark).unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.pivots(), 0);
        assert_eq!(simplex.basic_variables(), basis);
        let z = simplex.new_variable().unwrap();
        let sum = simplex
            .new_row([(x, rational(1)), (z, rational(1))])
            .unwrap();
        simplex
            .assert_bound(sum, Side::Upper, rational(0), false, 2)
            .unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        simplex.assert_invariants();
        let model = simplex.model().unwrap();
        assert_eq!(model[index(x)].add(&model[index(z)]), rational(0));
        assert_eq!(model[index(sum)], rational(0));
    }

    #[test]
    fn sparse_row_additions_preserve_other_column_memberships() {
        let mut row = Row::from_iter([(1, rational(3))]);
        let mut columns = vec![FxHashSet::from_iter([8]), FxHashSet::from_iter([7])];
        let large = ExactRational::parse("18446744073709551617/3").unwrap();
        for (variable, coefficient) in [
            (0, rational(0)),
            (0, large.clone()),
            (0, large.neg()),
            (1, rational(-1)),
            (1, rational(-2)),
            (1, rational(0)),
            (0, rational(1)),
        ] {
            accumulate_entry(&mut row, &mut columns, 7, variable, coefficient);
        }
        assert_eq!(row, Row::from_iter([(0, rational(1))]));
        assert_eq!(
            columns,
            vec![FxHashSet::from_iter([7, 8]), FxHashSet::default()]
        );
    }

    #[test]
    fn equal_fill_in_chooses_the_lowest_variable_and_preserves_the_model() {
        let mut simplex = Simplex::new();
        let variables: Vec<_> = (0..8).map(|_| simplex.new_variable().unwrap()).collect();
        let sum = simplex
            .new_row(
                variables
                    .iter()
                    .rev()
                    .map(|&variable| (variable, rational(1))),
            )
            .unwrap();
        simplex
            .assert_bound(sum, Side::Lower, rational(1), false, 0)
            .unwrap();
        assert_eq!(simplex.entering(sum, Side::Lower), Some(variables[0]));
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        let model = simplex.model().unwrap();
        assert_eq!(model[index(variables[0])], rational(1));
        for &variable in &variables[1..] {
            assert_eq!(model[index(variable)], rational(0));
        }
    }

    #[test]
    fn a_row_conflict_keeps_premises_in_variable_order() {
        let mut simplex = Simplex::new();
        let variables: Vec<_> = (0..8).map(|_| simplex.new_variable().unwrap()).collect();
        let sum = simplex
            .new_row(
                variables
                    .iter()
                    .rev()
                    .map(|&variable| (variable, rational(i64::from(variable) + 1))),
            )
            .unwrap();
        for &variable in &variables {
            simplex
                .assert_bound(variable, Side::Upper, rational(0), false, variable + 10)
                .unwrap();
        }
        simplex
            .assert_bound(sum, Side::Lower, rational(1), false, 100)
            .unwrap();
        let mut premises = vec![(100, rational(1))];
        premises.extend(
            variables
                .iter()
                .map(|&variable| (variable + 10, rational(i64::from(variable) + 1))),
        );
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(
            simplex.check(&control, 100),
            CheckResult::Infeasible(Conflict { premises })
        );
    }

    /// A table whose row `x + y` has both variables eligible to enter, `x` first by index and in three rows, `y` in one.
    fn two_candidates() -> (Simplex, u32, u32, u32) {
        let mut simplex = Simplex::new();
        let x = simplex.new_variable().unwrap();
        let y = simplex.new_variable().unwrap();
        let sum = simplex
            .new_row([(x, rational(1)), (y, rational(1))])
            .unwrap();
        simplex.new_row([(x, rational(1))]).unwrap();
        simplex.new_row([(x, rational(2))]).unwrap();
        simplex
            .assert_bound(sum, Side::Lower, rational(1), false, 0)
            .unwrap();
        (simplex, sum, x, y)
    }

    #[test]
    fn the_entering_variable_is_the_one_in_the_fewest_rows() {
        let (simplex, sum, _, y) = two_candidates();
        assert_eq!(simplex.entering(sum, Side::Lower), Some(y));
    }

    #[test]
    fn blands_rule_chooses_after_the_repeated_leaving_threshold() {
        let (mut simplex, sum, x, y) = two_candidates();
        simplex.pivots = BLAND_AFTER;
        assert_eq!(simplex.entering(sum, Side::Lower), Some(y));
        simplex.repeated = BLAND_AFTER;
        assert_eq!(simplex.entering(sum, Side::Lower), Some(x));
    }

    #[test]
    fn a_selected_bland_policy_keeps_the_first_eligible_vertex_across_checks() {
        let (mut simplex, sum, x, y) = two_candidates();
        simplex.use_blands_rule();
        assert_eq!(simplex.entering(sum, Side::Lower), Some(x));
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.model().unwrap()[index(x)], rational(1));
        assert_eq!(simplex.model().unwrap()[index(y)], rational(0));
        simplex
            .assert_bound(sum, Side::Lower, rational(2), false, 1)
            .unwrap();
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.model().unwrap()[index(x)], rational(2));
        assert_eq!(simplex.model().unwrap()[index(y)], rational(0));
    }

    #[test]
    fn a_selected_bland_policy_skips_a_blocked_first_variable() {
        let (mut simplex, sum, x, y) = two_candidates();
        simplex.use_blands_rule();
        simplex
            .assert_bound(x, Side::Upper, rational(0), false, 1)
            .unwrap();
        assert_eq!(simplex.entering(sum, Side::Lower), Some(y));
        let control = CheckControl::new(&crate::query::CheckLimits::default());
        assert_eq!(simplex.check(&control, 100), CheckResult::Feasible);
        assert_eq!(simplex.model().unwrap()[index(x)], rational(0));
        assert_eq!(simplex.model().unwrap()[index(y)], rational(1));
    }
}
