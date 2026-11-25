//! One assignment of the extended skeleton that states integers: the
//! lengths, then the words. The query's integer literals, each equation's
//! two side lengths and each variable's membership lengths form one
//! linear integer problem, which the length kernel solves; words of the
//! chosen lengths are then laid out under the equations and memberships.
//! The words and integers are a candidate only, checked on the original
//! assertions by the caller.
//!
//! An assignment without an integer solution is blocked by a smaller set
//! of its literals without one, found by deletion: among the integer
//! literals alone when they have none, among all of them otherwise. A few
//! more such sets are searched with one literal of a set found left out,
//! within a share of the first set's solves, each blocked too.
//!
//! A failure to lay out words is retried on other lengths, a bounded
//! number of times. When the equations had no words of the first lengths
//! tried, the alignments that carry two different letters into one class
//! of positions explain it; if no retry finds words, the round returns
//! them as length conditions, which the caller learns as a clause over the
//! equations' literals and those conditions. Every clause this step blocks
//! with is unjustified: no integer or length step here is checked.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use super::super::driver::{LengthSearch, Recovery, LENGTH_BUDGETS};
use super::super::form::Form;
use super::super::length::fixed::{
    explained_conflict, fixed_words, FixedFailure, FixedInput, Step,
};
use super::super::length::lowered::script_of;
use super::super::length::{
    length_model, IntegerPolicy, LengthBudgets, LengthCache, LengthModel, LengthVerdict, Piece,
};
use super::super::original::{ConstantValue, OriginalVerdict};
use super::super::script::{Declaration, Lowered};
use super::boolean_terms::{comparison_value, Ground};
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::lit::Lit;
use crate::exact::ExactInteger;
use crate::regular_language::{CodePoint, Nfa, NfaStateId};

#[path = "boolean_positions.rs"]
mod positions;

#[path = "boolean_local.rs"]
mod local;
pub(super) use local::{local_conflict, LocalConflict};

/// The lengths one assignment is retried on after words fail.
const LENGTH_RETRIES: usize = 3;

/// The integer solves the further conflicts may spend together before
/// another starts, as a share of those the first one took: numerator over
/// denominator.
const MORE_CORE_SHARE: (usize, usize) = (1, 2);

/// Polling work shared by all optional conflict shrinking in one round.
const CORE_WORK: usize = 262_144;

/// The bounds of one deletion check. A check past them keeps the items it
/// tried to delete, so the set stays without an integer solution.
const CORE_BUDGETS: LengthBudgets = LengthBudgets {
    branches: 2_000,
    ..LENGTH_BUDGETS
};

/// One item of the query: its form, whether it is an integer form, and
/// the literals it stands for: an atom's own literal, or the literals that
/// fixed a folded term's arguments.
pub(super) struct Queried {
    pub(super) literals: Vec<Lit>,
    pub(super) form: Form,
    pub(super) integer: bool,
}

/// The outcome of one assignment.
pub(super) enum Round {
    Recovered(Recovery),
    /// A word per String declaration and an integer per Int declaration of
    /// the query, in order.
    Model {
        words: Vec<Vec<CodePoint>>,
        integers: Vec<ExactInteger>,
    },
    /// Sets of literals of the query that each have no model together,
    /// the first found first.
    Conflict(Vec<Vec<Lit>>),
    /// Equation literals of the query that have no words under integer
    /// conditions on the lengths, which the chosen lengths meet.
    Exclusion {
        literals: Vec<Lit>,
        conditions: Vec<Form>,
    },
    Declined(String),
    Stopped,
}

pub(in crate::engine::strings) struct Deferred {
    strings: Vec<Declaration>,
    ints: Vec<Declaration>,
    forms: Vec<Form>,
    equations: Vec<(Vec<Piece>, Vec<Piece>)>,
    constrained: Vec<bool>,
    fresh: Vec<CodePoint>,
    policy: IntegerPolicy,
    failed: (u32, u64),
}

impl Deferred {
    pub(in crate::engine::strings) fn recover(
        self,
        control: &Rc<CheckControl>,
        mut judge: impl FnMut(Vec<(String, ConstantValue)>) -> OriginalVerdict,
    ) -> Option<Recovery> {
        if let Some(recovery) = self.recover_lengths(control, &mut judge) {
            return Some(recovery);
        }
        let local = Rc::new(control.within_work(positions::WORK));
        let recovery = positions::recover(&self, &local, &mut judge);
        if let Err(reason) = control.propagate_stop(&local) {
            return Some(Recovery::Stopped(reason));
        }
        if local.work_exhausted() {
            return None;
        }
        recovery
    }

    fn recover_lengths(
        &self,
        control: &Rc<CheckControl>,
        judge: &mut impl FnMut(Vec<(String, ConstantValue)>) -> OriginalVerdict,
    ) -> Option<Recovery> {
        let mut declarations = self.strings.clone();
        declarations.extend_from_slice(&self.ints);
        let cache = RefCell::new(LengthCache::default());
        let last = RefCell::new(None);
        let problem = Problem {
            policy: self.policy,
            declarations,
            strings: self.strings.len(),
            ints: self.ints.len(),
            control,
            cache: &cache,
            last: &last,
        };
        let mut forms = self.forms.clone();
        let mut failed = self.failed;
        for _ in 0..=LENGTH_RETRIES {
            if let Err(reason) = control.poll() {
                return Some(Recovery::Stopped(reason));
            }
            let declaration = self.strings.get(failed.0 as usize)?;
            forms.push(Form::List(vec![
                Form::Sym("not".into()),
                length_value(declaration, failed.1),
            ]));
            let model = match problem.solve(forms.clone(), &LENGTH_BUDGETS) {
                Solve::Model(model) => model,
                Solve::Unsat | Solve::Other(_) => {
                    return control.poll().err().map(Recovery::Stopped);
                }
            };
            let lengths: Option<Vec<u64>> = model
                .values
                .get(..self.strings.len())?
                .iter()
                .map(|n| n.as_small().and_then(|n| u64::try_from(n).ok()))
                .collect();
            let lengths = lengths?;
            let fresh = match preferred_letters(
                &model.automata,
                &lengths,
                &self.constrained,
                &self.fresh,
                control,
            ) {
                Ok(Some(fresh)) => fresh,
                Ok(None) => return None,
                Err(reason) => return Some(Recovery::Stopped(reason)),
            };
            let input = FixedInput {
                lengths: &lengths,
                automata: &model.automata,
                constrained: &self.constrained,
                equations: &self.equations,
                fresh: &fresh,
            };
            match fixed_words(&input, &LENGTH_BUDGETS, control) {
                Ok(words) => {
                    let first = self.strings.len();
                    let integers = model.values.get(first..first + self.ints.len())?;
                    let values = self
                        .strings
                        .iter()
                        .zip(words)
                        .map(|(d, word)| (d.name.clone(), ConstantValue::Word(word)))
                        .chain(
                            self.ints
                                .iter()
                                .zip(integers)
                                .map(|(d, n)| (d.name.clone(), ConstantValue::Int(n.clone()))),
                        )
                        .collect();
                    match judge(values) {
                        OriginalVerdict::True => return Some(Recovery::Sat),
                        OriginalVerdict::Stopped(reason) => return Some(Recovery::Stopped(reason)),
                        OriginalVerdict::Vetoed(_) => {}
                    }
                }
                Err(FixedFailure::NoWord { var }) => failed.0 = var,
                Err(FixedFailure::Conflict) => {}
                Err(_) => return control.poll().err().map(Recovery::Stopped),
            }
            failed.1 = *lengths.get(failed.0 as usize)?;
            forms.push(excluded_lengths(&self.strings, &lengths));
        }
        None
    }
}

fn length_value(declaration: &Declaration, length: u64) -> Form {
    Form::List(vec![
        Form::Sym("=".into()),
        Form::List(vec![
            Form::Sym("str.len".into()),
            Form::Sym(declaration.name.clone()),
        ]),
        Form::Num(length.to_string()),
    ])
}

fn preferred_letters(
    automata: &[Nfa],
    lengths: &[u64],
    constrained: &[bool],
    fallback: &[CodePoint],
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, crate::check_control::StopReason> {
    let Some(total) = lengths
        .iter()
        .try_fold(0u64, |sum, &n| sum.checked_add(n))
        .filter(|&n| n <= super::super::length::fixed::POSITION_BOUND)
    else {
        return Ok(None);
    };
    let mut fresh = Vec::with_capacity(total as usize);
    for (v, (&length, nfa)) in lengths.iter().zip(automata).enumerate() {
        control.poll()?;
        let default = if fallback.is_empty() {
            CodePoint::new(0).expect("zero is a code point")
        } else {
            fallback[v % fallback.len()]
        };
        let mut alphabet = std::collections::BTreeSet::new();
        if constrained.get(v).copied().unwrap_or(false) {
            let contents = nfa.contents();
            for s in 0..contents.state_count() {
                control.poll()?;
                for &(label, _) in contents.labelled(NfaStateId::from_index(s)) {
                    control.poll()?;
                    alphabet.insert(label.lo());
                }
            }
        }
        let preferred = if alphabet.is_empty() {
            default
        } else {
            *alphabet
                .iter()
                .nth(v % alphabet.len())
                .expect("a nonempty alphabet")
        };
        for _ in 0..length {
            control.poll()?;
            fresh.push(preferred);
        }
    }
    Ok((fresh.len() == total as usize).then_some(fresh))
}

fn excluded_lengths(strings: &[Declaration], lengths: &[u64]) -> Form {
    let mut chosen = vec![Form::Sym("and".into()), Form::Sym("true".into())];
    chosen.extend(
        strings
            .iter()
            .zip(lengths)
            .map(|(d, &n)| length_value(d, n)),
    );
    Form::List(vec![Form::Sym("not".into()), Form::List(chosen)])
}

/// The values of a model by unknown: a length per String declaration of
/// `strings`, then a value per Int declaration of `ints`.
fn known_values(
    strings: &[Declaration],
    ints: &[Declaration],
    values: &[ExactInteger],
) -> FxHashMap<Form, Form> {
    let mut known = FxHashMap::default();
    for (position, (declaration, value)) in strings.iter().chain(ints).zip(values).enumerate() {
        let name = Form::Sym(declaration.name.clone());
        let key = if position < strings.len() {
            Form::List(vec![Form::Sym("str.len".into()), name])
        } else {
            name
        };
        known.insert(key, Ground::Int(value.clone()).form());
    }
    known
}

/// Whether a query form is an integer disequality, the negation of an
/// integer equality.
fn disequality(form: &Form) -> bool {
    form.head() == Some("not")
        && form
            .args()
            .and_then(|a| a.first())
            .is_some_and(|eq| eq.head() == Some("="))
}

/// The two sides of an equation form.
fn sides(form: &Form) -> Option<(&Form, &Form)> {
    match (form.head(), form.args()) {
        (Some("="), Some([a, b])) => Some((a, b)),
        _ => None,
    }
}

/// The pieces of a concatenation, nested ones flattened.
fn pieces(form: &Form, index: &FxHashMap<&str, u32>, out: &mut Vec<Piece>) -> Option<()> {
    match form {
        Form::Str(word) => {
            if !word.is_empty() {
                out.push(Piece::Word(word.clone()));
            }
        }
        Form::Sym(name) => out.push(Piece::Var(*index.get(name.as_str())?)),
        Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => return None,
        Form::List(_) => {
            if form.head() != Some("str.++") {
                return None;
            }
            for part in form.args()? {
                pieces(part, index, out)?;
            }
        }
    }
    Some(())
}

/// The length of a side as an integer term.
fn length_term(side: &[Piece], names: &[Declaration]) -> Form {
    let mut parts = vec![Form::Num("0".into())];
    for piece in side {
        parts.push(match piece {
            Piece::Var(v) => Form::List(vec![
                Form::Sym("str.len".into()),
                Form::Sym(names[*v as usize].name.clone()),
            ]),
            Piece::Word(word) => Form::Num(word.len().to_string()),
        });
    }
    let mut items = vec![Form::Sym("+".into())];
    items.extend(parts);
    Form::List(items)
}

/// The variable a membership form is about, either polarity.
fn membership_variable(form: &Form) -> Option<&str> {
    let inner = match form.head() {
        Some("not") => form.args()?.first()?,
        _ => form,
    };
    match (inner.head(), inner.args()) {
        (Some("str.in_re"), Some([Form::Sym(name), _])) => Some(name),
        _ => None,
    }
}

struct Problem<'a> {
    policy: IntegerPolicy,
    declarations: Vec<Declaration>,
    strings: usize,
    ints: usize,
    control: &'a Rc<CheckControl>,
    cache: &'a RefCell<LengthCache>,
    /// The values of the last model any solve found.
    last: &'a RefCell<Option<Vec<ExactInteger>>>,
}

/// What one integer solve found.
enum Solve {
    Model(LengthModel),
    Unsat,
    Other(String),
}

impl Problem<'_> {
    /// Solves `assertions` with their integer disequalities taken lazily:
    /// only one a model found without it violates is added, and the solve
    /// repeats. Each is added as one of its two strict sides when either
    /// has a model, since the integer step splits on a disequality itself
    /// at a far greater cost; when neither does, the disequalities are
    /// solved as they are, so no side choice ever answers unsat.
    fn solve(&self, assertions: Vec<Form>, budgets: &LengthBudgets) -> Solve {
        let (mut taken, mut waiting): (Vec<Form>, Vec<Form>) =
            assertions.into_iter().partition(|f| !disequality(f));
        let all: Vec<Form> = taken.iter().chain(&waiting).cloned().collect();
        let mut solved = self.solve_all(taken.clone(), budgets);
        loop {
            let Solve::Model(model) = &solved else {
                return solved;
            };
            let declarations = &self.declarations;
            let known = known_values(
                &declarations[..self.strings],
                &declarations[self.strings..],
                &model.values,
            );
            let violated = waiting.iter().position(|f| {
                f.args()
                    .and_then(|a| a.first())
                    .and_then(|eq| comparison_value(eq, &known))
                    != Some(false)
            });
            let Some(violated) = violated else {
                return solved;
            };
            let disequality = waiting.remove(violated);
            let Some([a, b]) = disequality
                .args()
                .and_then(|args| args.first())
                .and_then(Form::args)
            else {
                return self.solve_all(all, budgets);
            };
            let mut sided = None;
            for relation in [">", "<"] {
                let mut tried = taken.clone();
                tried.push(Form::List(vec![
                    Form::Sym(relation.into()),
                    a.clone(),
                    b.clone(),
                ]));
                match self.solve_all(tried.clone(), budgets) {
                    found @ Solve::Model(_) => {
                        sided = Some((tried, found));
                        break;
                    }
                    Solve::Unsat => {}
                    other => return other,
                }
            }
            match sided {
                Some((tried, found)) => {
                    taken = tried;
                    solved = found;
                }
                None => return self.solve_all(all, budgets),
            }
        }
    }

    fn solve_all(&self, assertions: Vec<Form>, budgets: &LengthBudgets) -> Solve {
        let lowered = Lowered {
            originals: None,
            reglan: None,
            declarations: self.declarations.clone(),
            assertions,
        };
        let script = match script_of(&lowered) {
            Ok(script) => script,
            Err(reason) => return Solve::Other(format!("the length reader refused: {reason}")),
        };
        let mut cache = self.cache.borrow_mut();
        match length_model(
            &script.script,
            budgets,
            self.control,
            &mut cache,
            self.policy,
        ) {
            Ok(model) => {
                let known = self.strings + self.ints;
                *self.last.borrow_mut() = Some(model.values[..known].to_vec());
                Solve::Model(model)
            }
            Err(LengthVerdict::Unsat(_)) => Solve::Unsat,
            Err(other) => Solve::Other(format!("the length kernel gave {other:?}")),
        }
    }

    /// A smaller set of `items` that still has no integer solution, found
    /// by deletion within a bounded number of solves, as the positions of
    /// the kept items. The items have none together. Runs of items are
    /// deleted at once, halving the run after each pass.
    /// Whether `assertions` have no integer solution, solved within
    /// `budgets` over the declarations they name only: the integer step's
    /// cost grows with every declaration it is given.
    fn unsat(&self, assertions: Vec<Form>, budgets: &LengthBudgets) -> bool {
        let mut named = FxHashSet::default();
        let mut pending: Vec<&Form> = assertions.iter().collect();
        while let Some(form) = pending.pop() {
            match form {
                Form::Sym(name) => {
                    named.insert(name.as_str());
                }
                Form::List(items) => pending.extend(items),
                Form::OtherLiteral(_)
                | Form::Num(_)
                | Form::Reserved(_)
                | Form::Keyword(_)
                | Form::Str(_) => {}
            }
        }
        let keep = |d: &&Declaration| named.contains(d.name.as_str());
        let strings: Vec<Declaration> = self.declarations[..self.strings]
            .iter()
            .filter(keep)
            .cloned()
            .collect();
        let ints: Vec<Declaration> = self.declarations[self.strings..]
            .iter()
            .filter(keep)
            .cloned()
            .collect();
        let last = RefCell::new(None);
        let narrow = Problem {
            policy: self.policy,
            strings: strings.len(),
            ints: ints.len(),
            declarations: strings.into_iter().chain(ints).collect(),
            control: self.control,
            cache: self.cache,
            last: &last,
        };
        matches!(narrow.solve(assertions, budgets), Solve::Unsat)
    }

    fn core_budgets(&self, items: usize) -> LengthBudgets {
        LengthBudgets {
            branches: CORE_BUDGETS
                .branches
                .max(items.saturating_mul(self.strings.saturating_add(self.ints))),
            ..CORE_BUDGETS
        }
    }

    fn core(
        &self,
        items: &[(Vec<Lit>, Form)],
        from: Vec<usize>,
        checks: &mut usize,
        budgets: &LengthBudgets,
    ) -> Vec<usize> {
        let forms = |set: &[usize]| set.iter().map(|&i| items[i].1.clone()).collect::<Vec<_>>();
        let mut core = from;
        let mut run = core.len().div_ceil(2);
        while run > 0 && self.control.poll().is_ok() {
            let mut start = 0;
            while start < core.len() && self.control.poll().is_ok() {
                *checks = checks.saturating_add(1);
                let end = (start + run).min(core.len());
                let mut without = core[..start].to_vec();
                without.extend_from_slice(&core[end..]);
                if self.unsat(forms(&without), budgets) {
                    core = without;
                } else {
                    start = end;
                }
            }
            run /= 2;
        }
        core
    }

    /// Proposes conflicts from an unsatisfiable set within one work slice.
    /// A spent deletion keeps its current support. Final admission checks
    /// the proposed conflicts independently.
    fn cores(&self, items: &[(Vec<Lit>, Form)]) -> Vec<Vec<Lit>> {
        self.cores_with_work(items, CORE_WORK)
    }

    fn cores_with_work(&self, items: &[(Vec<Lit>, Form)], work: usize) -> Vec<Vec<Lit>> {
        let local = Rc::new(self.control.within_work(work));
        let bounded = Problem {
            policy: self.policy,
            declarations: self.declarations.clone(),
            strings: self.strings,
            ints: self.ints,
            control: &local,
            cache: self.cache,
            last: self.last,
        };
        let found = bounded.shrink_cores(items);
        // The round polls the parent before returning a proposed conflict.
        let _ = self.control.propagate_stop(&local);
        found
    }

    /// Deletes from the first support, then seeks further conflicts within
    /// the first deletion's solve-count share. Every retained support has
    /// already been found unsatisfiable, including when a check stops.
    fn shrink_cores(&self, items: &[(Vec<Lit>, Form)]) -> Vec<Vec<Lit>> {
        let mut checks = 0;
        let budgets = self.core_budgets(items.len());
        let first = self.core(items, (0..items.len()).collect(), &mut checks, &budgets);
        let (times, per) = MORE_CORE_SHARE;
        let mut more = checks.saturating_mul(times) / per;
        let mut found = vec![first.clone()];
        for &left_out in &first {
            if more == 0 || self.control.poll().is_err() {
                break;
            }
            more -= 1;
            let rest: Vec<usize> = (0..items.len()).filter(|&i| i != left_out).collect();
            let forms = rest.iter().map(|&i| items[i].1.clone()).collect();
            if self.unsat(forms, &self.core_budgets(items.len())) {
                let mut checks = 0;
                found.push(self.core(items, rest, &mut checks, &budgets));
                more = more.saturating_sub(checks);
            }
        }
        found
            .into_iter()
            .map(|core| {
                let mut literals: Vec<Lit> = core
                    .into_iter()
                    .flat_map(|i| items[i].0.iter().copied())
                    .collect();
                literals.sort_unstable();
                literals.dedup();
                literals
            })
            .collect()
    }
}

/// A linear sum of string lengths: a coefficient per variable, and a
/// constant.
#[derive(Clone, Default)]
struct Sum {
    lengths: BTreeMap<u32, i64>,
    constant: i64,
}

impl Sum {
    /// Adds `sign` times the length of the pieces of `side` before piece
    /// `piece`.
    fn add_start(&mut self, side: &[Piece], piece: usize, sign: i64) {
        for part in &side[..piece] {
            match part {
                Piece::Var(v) => *self.lengths.entry(*v).or_default() += sign,
                Piece::Word(word) => self.constant += sign * word.len() as i64,
            }
        }
    }

    fn add(&mut self, other: &Sum, sign: i64) {
        for (&v, &k) in &other.lengths {
            *self.lengths.entry(v).or_default() += sign * k;
        }
        self.constant += sign * other.constant;
    }

    /// The comparison `relation` of this sum with zero, its terms moved to
    /// the side where their coefficients are positive.
    fn against_zero(&self, relation: &str, strings: &[Declaration]) -> Form {
        let mut sides = [vec![Form::Sym("+".into())], vec![Form::Sym("+".into())]];
        let constant = Form::Num(self.constant.unsigned_abs().to_string());
        sides[usize::from(self.constant < 0)].push(constant);
        for (&v, &k) in &self.lengths {
            if k == 0 {
                continue;
            }
            let length = Form::List(vec![
                Form::Sym("str.len".into()),
                Form::Sym(strings[v as usize].name.clone()),
            ]);
            let term = match k.unsigned_abs() {
                1 => length,
                n => Form::List(vec![
                    Form::Sym("*".into()),
                    Form::Num(n.to_string()),
                    length,
                ]),
            };
            sides[usize::from(k < 0)].push(term);
        }
        for side in &mut sides {
            if side.len() == 1 {
                side.push(Form::Num("0".into()));
            }
        }
        let [left, right] = sides;
        Form::List(vec![
            Form::Sym(relation.into()),
            Form::List(left),
            Form::List(right),
        ])
    }
}

/// The conditions on the lengths under which `steps` still carry one
/// word's letter to another's: every alignment's two spots at one distance
/// from the starts of their sides, and every letter of a variable the
/// chain passes through inside that variable. The index of that letter is
/// carried from step to step as a sum of lengths, so the conditions name
/// no chosen length.
fn alignment_conditions(
    steps: &[Step],
    equations: &[(Vec<Piece>, Vec<Piece>)],
    strings: &[Declaration],
) -> Vec<Form> {
    let mut kept: Vec<Form> = Vec::new();
    let mut seen = FxHashSet::default();
    let mut add = |form: Form| {
        if seen.insert(form.clone()) {
            kept.push(form);
        }
    };
    // The index of the chain's letter in the variable it is at.
    let mut index: Option<Sum> = None;
    for (alignment, enters_left) in steps {
        let (left, right) = &equations[alignment.equation];
        let ((enter, at), (leave, to)) = if *enters_left {
            ((left, alignment.left), (right, alignment.right))
        } else {
            ((right, alignment.right), (left, alignment.left))
        };
        // The distance of the entering letter from the start of its side.
        let mut distance = Sum::default();
        distance.add_start(enter, at.piece, 1);
        match (&enter[at.piece], &index) {
            (Piece::Var(_), Some(index)) => distance.add(index, 1),
            (Piece::Var(v), None) => {
                distance.constant += at.offset as i64;
                let mut inside = Sum::default();
                *inside.lengths.entry(*v).or_default() += 1;
                inside.constant -= at.offset as i64;
                add(inside.against_zero(">", strings));
            }
            (Piece::Word(_), _) => distance.constant += at.offset as i64,
        }
        let mut gap = distance;
        gap.add_start(leave, to.piece, -1);
        match &leave[to.piece] {
            Piece::Word(_) => {
                gap.constant -= to.offset as i64;
                add(gap.against_zero("=", strings));
                index = None;
            }
            Piece::Var(v) => {
                add(gap.against_zero(">=", strings));
                let mut inside = Sum::default();
                *inside.lengths.entry(*v).or_default() += 1;
                inside.add(&gap, -1);
                add(inside.against_zero(">", strings));
                index = Some(gap);
            }
        }
    }
    kept
}

/// Decides one assignment's query by lengths and then words, over the
/// declarations its items name; with the round, the values of the last
/// integer model it found, by unknown: each named String declaration's
/// length and each named Int declaration.
pub(super) fn lengths_round(
    strings: &[Declaration],
    ints: &[Declaration],
    queried: &[Queried],
    fresh: &[CodePoint],
    cache: &RefCell<LengthCache>,
    search: &LengthSearch<'_>,
    control: &Rc<CheckControl>,
) -> (Round, FxHashMap<Form, Form>) {
    let mut named = FxHashSet::default();
    let mut pending: Vec<&Form> = queried.iter().map(|q| &q.form).collect();
    while let Some(form) = pending.pop() {
        match form {
            Form::Sym(name) => {
                named.insert(name.as_str());
            }
            Form::List(items) => pending.extend(items),
            Form::OtherLiteral(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::Str(_) => {}
        }
    }
    let used = |all: &[Declaration]| -> Vec<Declaration> {
        all.iter()
            .filter(|d| named.contains(d.name.as_str()))
            .cloned()
            .collect()
    };
    let (some_strings, some_ints) = (used(strings), used(ints));
    let attempt = Attempt {
        policy: search.policy,
        recovery: Some(search),
        ..Attempt::default()
    };
    let round = round(
        &some_strings,
        &some_ints,
        queried,
        fresh,
        cache,
        &attempt,
        control,
    );
    let known = attempt
        .last
        .into_inner()
        .map(|values| known_values(&some_strings, &some_ints, &values))
        .unwrap_or_default();
    let round = match round {
        Round::Model { words, integers } => {
            let mut by_name: FxHashMap<&str, ConstantValue> = FxHashMap::default();
            for (d, word) in some_strings.iter().zip(words) {
                by_name.insert(d.name.as_str(), ConstantValue::Word(word));
            }
            for (d, value) in some_ints.iter().zip(integers) {
                by_name.insert(d.name.as_str(), ConstantValue::Int(value));
            }
            let mut take = |d: &Declaration| by_name.remove(d.name.as_str());
            Round::Model {
                words: strings
                    .iter()
                    .map(|d| match take(d) {
                        Some(ConstantValue::Word(word)) => word,
                        _ => Vec::new(),
                    })
                    .collect(),
                integers: ints
                    .iter()
                    .map(|d| match take(d) {
                        Some(ConstantValue::Int(value)) => value,
                        _ => ExactInteger::from(0),
                    })
                    .collect(),
            }
        }
        other => other,
    };
    (round, known)
}

#[derive(Default)]
struct Attempt<'a> {
    policy: IntegerPolicy,
    last: RefCell<Option<Vec<ExactInteger>>>,
    recovery: Option<&'a LengthSearch<'a>>,
}

fn round(
    strings: &[Declaration],
    ints: &[Declaration],
    queried: &[Queried],
    fresh: &[CodePoint],
    cache: &RefCell<LengthCache>,
    attempt: &Attempt<'_>,
    control: &Rc<CheckControl>,
) -> Round {
    let index: FxHashMap<&str, u32> = strings
        .iter()
        .zip(0u32..)
        .map(|(d, i)| (d.name.as_str(), i))
        .collect();
    let mut equations = Vec::new();
    let mut equation_literals: Vec<&[Lit]> = Vec::new();
    let mut constrained = vec![false; strings.len()];
    let mut items: Vec<(Vec<Lit>, Form)> = Vec::new();
    let mut integer: Vec<(Vec<Lit>, Form)> = Vec::new();
    for item in queried {
        if item.integer {
            integer.push((item.literals.clone(), item.form.clone()));
            continue;
        }
        if let Some((a, b)) = sides(&item.form) {
            let (mut left, mut right) = (Vec::new(), Vec::new());
            if pieces(a, &index, &mut left)
                .and_then(|_| pieces(b, &index, &mut right))
                .is_none()
            {
                return Round::Declined("an equation of a term that is not a concatenation".into());
            }
            items.push((
                item.literals.clone(),
                Form::List(vec![
                    Form::Sym("=".into()),
                    length_term(&left, strings),
                    length_term(&right, strings),
                ]),
            ));
            equations.push((left, right));
            equation_literals.push(&item.literals);
        } else if let Some(v) = membership_variable(&item.form).and_then(|n| index.get(n)) {
            constrained[*v as usize] = true;
            items.push((item.literals.clone(), item.form.clone()));
        } else {
            return Round::Declined("a query literal the length step does not read".into());
        }
    }
    let mut declarations = strings.to_vec();
    declarations.extend_from_slice(ints);
    let problem = Problem {
        policy: attempt.policy,
        declarations,
        strings: strings.len(),
        ints: ints.len(),
        control,
        cache,
        last: &attempt.last,
    };
    let conflict = |found: Vec<Vec<Lit>>| {
        if control.poll().is_err() {
            Round::Stopped
        } else {
            Round::Conflict(found)
        }
    };
    let integer_forms: Vec<Form> = integer.iter().map(|(_, f)| f.clone()).collect();
    if problem.unsat(integer_forms, &LENGTH_BUDGETS) {
        return conflict(problem.cores(&integer));
    }
    items.extend(integer);
    let mut last = String::from("no lengths were tried");
    let mut failed = None;
    // The first word conflict's explanation, learned only when no retry
    // finds words.
    let mut explained = None;
    let defer = |failed, items: &[(Vec<Lit>, Form)]| {
        if let Some(search) = attempt.recovery {
            search.defer(Deferred {
                strings: strings.to_vec(),
                ints: ints.to_vec(),
                forms: items.iter().map(|(_, form)| form.clone()).collect(),
                equations: equations.clone(),
                constrained: constrained.clone(),
                fresh: fresh.to_vec(),
                policy: attempt.policy,
                failed,
            });
        }
    };
    let declined = |explained: Option<Round>,
                    last: String,
                    failed: Option<(u32, u64)>,
                    items: &[(Vec<Lit>, Form)]| {
        if let Some(failed) = failed {
            defer(failed, items);
        }
        explained.unwrap_or(Round::Declined(last))
    };
    for retry in 0..=LENGTH_RETRIES {
        let forms: Vec<Form> = items.iter().map(|(_, f)| f.clone()).collect();
        let model = match problem.solve(forms, &LENGTH_BUDGETS) {
            Solve::Model(model) => model,
            // Only lengths already tried are left.
            Solve::Unsat if retry > 0 => return declined(explained, last, failed, &items),
            Solve::Unsat => return conflict(problem.cores(&items)),
            Solve::Other(reason) => {
                return if control.poll().is_err() {
                    Round::Stopped
                } else {
                    declined(explained, reason, failed, &items)
                };
            }
        };
        let lengths: Option<Vec<u64>> = model.values[..problem.strings]
            .iter()
            .map(|v| v.as_small().and_then(|v| u64::try_from(v).ok()))
            .collect();
        let Some(lengths) = lengths else {
            return declined(
                explained,
                "a length beyond the word bounds".into(),
                failed,
                &items,
            );
        };
        let input = FixedInput {
            lengths: &lengths,
            automata: &model.automata,
            constrained: &constrained,
            equations: &equations,
            fresh,
        };
        let failure = match fixed_words(&input, &LENGTH_BUDGETS, control) {
            Ok(words) => {
                if let Some(var) = attempt
                    .recovery
                    .and_then(|search| search.diversity_variable(strings))
                {
                    if let Some(&length) = lengths.get(var as usize) {
                        defer((var, length), &items);
                    }
                }
                let first = problem.strings;
                return Round::Model {
                    words,
                    integers: model.values[first..first + problem.ints].to_vec(),
                };
            }
            Err(failure) => failure,
        };
        if control.poll().is_err() {
            return Round::Stopped;
        }
        if matches!(failure, FixedFailure::NoWord { .. }) {
            if let FixedFailure::NoWord { var } = failure {
                failed = lengths.get(var as usize).copied().map(|n| (var, n));
            }
            if let Some(recovery) = attempt.recovery.and_then(LengthSearch::recover) {
                return Round::Recovered(recovery);
            }
        }
        last = format!("no words of the chosen lengths: {failure:?}");
        let steps = match failure {
            FixedFailure::Conflict if explained.is_none() => {
                explained_conflict(&lengths, &equations).ok().flatten()
            }
            _ => None,
        };
        if let Some(steps) = steps {
            let mut literals: Vec<Lit> = steps
                .iter()
                .flat_map(|(a, _)| equation_literals[a.equation].iter().copied())
                .collect();
            literals.sort_unstable();
            literals.dedup();
            explained = Some(Round::Exclusion {
                literals,
                conditions: alignment_conditions(&steps, &equations, strings),
            });
        }
        items.push((Vec::new(), excluded_lengths(strings, &lengths)));
    }
    declined(explained, last, failed, &items)
}

#[cfg(test)]
#[path = "boolean_lengths_tests.rs"]
mod tests;
