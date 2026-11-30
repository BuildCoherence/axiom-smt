//! The independent check of an integer conflict of the extended skeleton: a
//! blocking clause whose negated literals have, together, no integer solution
//! for their lengths and integers.
//!
//! The support is the clause's literals negated. Each literal stands for its
//! atom's form, the definition the admission check bound to its variable;
//! every other name is a free variable of its declared sort. The checker
//! derives the support's linear facts itself: lengths of concatenations as
//! sums, equations as equal lengths, comparisons normalized with integer
//! offsets, and every length nonnegative. A variable's memberships give its
//! possible lengths through an exact unary recurrence over the independent
//! residual semantics. A proof then refutes these facts by cases over those
//! lengths, splits of an integer expression, and derivations of linear
//! combinations with integer rounding; its last derivation is a Farkas
//! conflict or an equation no integer meets. Each proof node's facts are its
//! own and its ancestors' assumptions only.
//!
//! The proof is searched for by Fourier-Motzkin elimination with rounding,
//! under cases and splits; the search proves nothing, and anything the check
//! does not accept leaves the clause unjustified.

use std::collections::{BTreeMap, BTreeSet};

use super::super::binding::regex;
use super::super::form::Form;
use super::super::script::Lowered;
use super::super::stab_cert_terms::{Expr, Id, Theory, ZERO};
use super::super::RegExpr;
use super::{Atom, Skeleton};
use crate::certify::lra_farkas::{
    self, LraBound, LraFarkasOutcome, LraPremise, LraRow, LraRowTerm, LraSide,
};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::lit::{Lit, Var};
use crate::engine::nfa::NfaBudget;
use crate::exact::{ExactInteger, ExactRational};

#[path = "boolean_alignment.rs"]
mod alignment;
#[path = "boolean_parikh.rs"]
mod parikh;

/// The residual-language allocation bounds; work follows the caller's control.
const LENGTH_BUDGET: NfaBudget = NfaBudget::new(200_000, 800_000, u64::MAX);

/// The residuals the length recurrence may hold across its steps, each seen
/// state set being kept to find the repeat, before its domain is left out.
const RECURRENCE_STATES: usize = 1 << 16;

/// The minimum derivations one elimination may build.
const MINIMUM_DERIVED: usize = 4_000;

/// The proof nodes one search may build.
const NODES: usize = 512;

/// The terms the Farkas check may visit.
const FARKAS_WORK: usize = 1_000_000;

/// An integer unknown: a String variable's length, an Int variable, or the
/// counter of a length case, by the number of cases above it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Unknown {
    Len(String),
    Count(String, crate::regular_language::CodePoint),
    Int(String),
    Counter(u32),
}

/// `terms + constant`, every coefficient nonzero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Linear {
    pub(super) terms: BTreeMap<Unknown, ExactInteger>,
    pub(super) constant: ExactInteger,
}

/// A linear fact: `linear <= 0`, `linear = 0` or `linear != 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Relation {
    AtMost,
    Zero,
    NonZero,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Fact {
    pub(super) linear: Linear,
    pub(super) relation: Relation,
}

/// One possible length of a variable: `start`, or `start + period * k` for
/// every `k >= 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Lengths {
    pub(super) start: u64,
    pub(super) period: Option<u64>,
}

/// A refutation of the facts of one node.
#[derive(Clone, Debug)]
pub(super) enum Proof {
    /// Derivations over the node's facts, in order; the last is a conflict.
    Leaf(Vec<Step>),
    /// `at <= 0` or `at >= 1`, both refuted.
    Split {
        at: Linear,
        below: Box<Proof>,
        above: Box<Proof>,
    },
    /// The disequality at `fact` as `<= -1` or `>= 1`, both refuted.
    Unequal {
        fact: usize,
        below: Box<Proof>,
        above: Box<Proof>,
    },
    /// Every possible length of `variable`, in the checker's order, refuted.
    Cases {
        variable: String,
        children: Vec<Proof>,
    },
}

/// A linear combination of earlier facts, by position, with the derived
/// fact's integer rounding when `round` is set.
#[derive(Clone, Debug)]
pub(super) struct Step {
    pub(super) parts: Vec<(usize, ExactInteger)>,
    pub(super) round: bool,
}

fn zero() -> ExactInteger {
    ExactInteger::from(0)
}

impl Linear {
    fn constant(value: ExactInteger) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: value,
        }
    }

    fn unknown(unknown: Unknown) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(unknown, ExactInteger::from(1));
        Self {
            terms,
            constant: zero(),
        }
    }

    fn add_scaled(&mut self, other: &Self, factor: &ExactInteger) {
        for (unknown, coefficient) in &other.terms {
            let sum = self
                .terms
                .get(unknown)
                .cloned()
                .unwrap_or_else(zero)
                .add(&coefficient.mul(factor));
            if sum.is_zero() {
                self.terms.remove(unknown);
            } else {
                self.terms.insert(unknown.clone(), sum);
            }
        }
        self.constant = self.constant.add(&other.constant.mul(factor));
    }

    fn scaled(&self, factor: &ExactInteger) -> Self {
        let mut out = Self::constant(zero());
        out.add_scaled(self, factor);
        out
    }

    fn minus(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.add_scaled(other, &ExactInteger::from(-1));
        out
    }

    fn shifted(&self, by: i64) -> Self {
        let mut out = self.clone();
        out.constant = out.constant.add(&ExactInteger::from(by));
        out
    }
}

impl Fact {
    fn new(linear: Linear, relation: Relation) -> Self {
        Self { linear, relation }
    }

    /// Whether no integers meet the fact: a constant one that is false.
    fn false_constant(&self) -> bool {
        self.linear.terms.is_empty()
            && match self.relation {
                Relation::AtMost => self.linear.constant.sign() > 0,
                Relation::Zero => !self.linear.constant.is_zero(),
                Relation::NonZero => self.linear.constant.is_zero(),
            }
    }
}

/// The floor of `a / b` for a positive `b`.
fn floor_div(a: &ExactInteger, b: &ExactInteger) -> ExactInteger {
    let (quotient, _) = a.to_rug().div_rem_floor(b.to_rug());
    ExactInteger::from_rug(quotient)
}

/// The fact divided by the greatest common divisor of its coefficients: an
/// inequality's constant rounded up, which keeps every integer solution; an
/// equation whose constant the divisor does not divide has none, `None`.
fn rounded(fact: Fact) -> Option<Fact> {
    let Some(divisor) = fact
        .linear
        .terms
        .values()
        .map(ExactInteger::abs)
        .reduce(|a, b| a.gcd(&b))
    else {
        return Some(fact);
    };
    let terms = fact
        .linear
        .terms
        .iter()
        .map(|(u, c)| c.div_exact(&divisor).map(|c| (u.clone(), c)))
        .collect::<Result<BTreeMap<_, _>, _>>()
        .ok()?;
    let constant = match fact.relation {
        Relation::AtMost => floor_div(&fact.linear.constant.neg(), &divisor).neg(),
        Relation::Zero => fact.linear.constant.div_exact(&divisor).ok()?,
        Relation::NonZero => return Some(fact),
    };
    Some(Fact::new(Linear { terms, constant }, fact.relation))
}

/// The sorts the support's names are read with.
struct Names<'a> {
    strings: BTreeSet<&'a str>,
    ints: BTreeSet<&'a str>,
}

fn numeral(name: &str) -> Option<ExactInteger> {
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    ExactInteger::parse(name).ok()
}

impl Names<'_> {
    /// The length of a concatenation of String variables and literals.
    fn length(&self, form: &Form) -> Option<Linear> {
        match form {
            Form::Str(word) => Some(Linear::constant(ExactInteger::from(word.len() as i64))),
            Form::Sym(name) if self.strings.contains(name.as_str()) => {
                Some(Linear::unknown(Unknown::Len(name.clone())))
            }
            Form::List(_) if form.head() == Some("str.++") => {
                let mut sum = Linear::constant(zero());
                for part in form.args()? {
                    sum.add_scaled(&self.length(part)?, &ExactInteger::from(1));
                }
                Some(sum)
            }
            _ => None,
        }
    }

    /// A linear Int term; a product has at most one factor that is not a
    /// constant.
    fn integer(&self, form: &Form) -> Option<Linear> {
        let one = ExactInteger::from(1);
        match (form, form.head()) {
            (Form::Sym(name), _) if self.ints.contains(name.as_str()) => {
                Some(Linear::unknown(Unknown::Int(name.clone())))
            }
            (Form::Num(name), _) => numeral(name).map(Linear::constant),
            (_, Some("str.len")) => match form.args()? {
                [x] => self.length(x),
                _ => None,
            },
            (_, Some("+")) => {
                let mut sum = Linear::constant(zero());
                for part in form.args()? {
                    sum.add_scaled(&self.integer(part)?, &one);
                }
                Some(sum)
            }
            (_, Some("-")) => match form.args()? {
                [x] => Some(self.integer(x)?.scaled(&one.neg())),
                [first, rest @ ..] if !rest.is_empty() => {
                    let mut out = self.integer(first)?;
                    for part in rest {
                        out = out.minus(&self.integer(part)?);
                    }
                    Some(out)
                }
                _ => None,
            },
            (_, Some("*")) => {
                let mut product = Linear::constant(one);
                for part in form.args()? {
                    let factor = self.integer(part)?;
                    product = match (product.terms.is_empty(), factor.terms.is_empty()) {
                        (_, true) => product.scaled(&factor.constant),
                        (true, false) => factor.scaled(&product.constant),
                        (false, false) => return None,
                    };
                }
                Some(product)
            }
            _ => None,
        }
    }

    fn is_string(&self, form: &Form) -> bool {
        self.length(form).is_some()
    }

    /// The facts a literal's form states with `positive` polarity, and its
    /// memberships; a form it does not read states nothing.
    fn facts(
        &self,
        form: &Form,
        positive: bool,
        facts: &mut Vec<Fact>,
        memberships: &mut Vec<(String, RegExpr, bool)>,
        control: &CheckControl,
    ) {
        let Some(args) = form.args() else {
            return;
        };
        match (form.head(), args) {
            (Some("not"), [inner]) => self.facts(inner, !positive, facts, memberships, control),
            (Some("str.in_re"), [Form::Sym(x), language]) if self.strings.contains(x.as_str()) => {
                if let Ok(expr) = regex(language, control, 0) {
                    memberships.push((x.clone(), expr, positive));
                }
            }
            (Some("="), [a, b]) if self.is_string(a) && self.is_string(b) => {
                // A variable equal to a literal is its singleton membership.
                if let [(Form::Sym(x), Form::Str(word)), ..]
                | [_, (Form::Sym(x), Form::Str(word))] = [(a, b), (b, a)]
                {
                    if self.strings.contains(x.as_str()) {
                        let expr = RegExpr::ToRe { word: word.clone() };
                        memberships.push((x.clone(), expr, positive));
                    }
                }
                if let (true, Some(a), Some(b)) = (positive, self.length(a), self.length(b)) {
                    facts.push(Fact::new(a.minus(&b), Relation::Zero));
                }
            }
            (Some(relation @ ("=" | "distinct" | "<=" | "<" | ">=" | ">")), [a, b]) => {
                let (Some(a), Some(b)) = (self.integer(a), self.integer(b)) else {
                    return;
                };
                let difference = a.minus(&b);
                let reversed = b.minus(&a);
                let fact = match (relation, positive) {
                    ("=", true) | ("distinct", false) => Fact::new(difference, Relation::Zero),
                    ("=", false) | ("distinct", true) => Fact::new(difference, Relation::NonZero),
                    ("<=", true) | (">", false) => Fact::new(difference, Relation::AtMost),
                    ("<", true) | (">=", false) => {
                        Fact::new(difference.shifted(1), Relation::AtMost)
                    }
                    (">=", true) | ("<", false) => Fact::new(reversed, Relation::AtMost),
                    (">", true) | ("<=", false) => Fact::new(reversed.shifted(1), Relation::AtMost),
                    _ => return,
                };
                facts.push(fact);
            }
            _ => {}
        }
    }
}

/// The support's facts and each constrained variable's possible lengths.
pub(super) struct Support {
    pub(super) facts: Vec<Fact>,
    pub(super) lengths: BTreeMap<String, Vec<Lengths>>,
}

/// The possible lengths of a word in the intersection of the signed
/// memberships: the residual sets reached after each length, until a whole
/// set repeats. Length `i` is possible exactly when a residual reached after
/// `i` letters is nullable. `None` when the recurrence does not close within
/// its bounds.
pub(super) fn possible_lengths(
    memberships: &[(RegExpr, bool)],
    control: &CheckControl,
) -> Option<Vec<Lengths>> {
    let mut theory = Theory::new(LENGTH_BUDGET, control).ok()?;
    let mut parts = Vec::new();
    for (expr, positive) in memberships {
        let root = theory.original(expr).ok()?;
        parts.push(if *positive {
            root
        } else {
            theory.make(Expr::Not(root)).ok()?
        });
    }
    let root = match parts[..] {
        [one] => one,
        _ => theory.make(Expr::And(parts)).ok()?,
    };
    let mut seen: FxHashMap<BTreeSet<Id>, usize> = FxHashMap::default();
    let mut nullable = Vec::new();
    let mut states: BTreeSet<Id> = [root].into_iter().collect();
    let mut held = 0;
    while !seen.contains_key(&states) {
        held += states.len();
        if held > RECURRENCE_STATES {
            return None;
        }
        seen.insert(states.clone(), nullable.len());
        nullable.push(states.iter().any(|&s| theory.epsilon[s]));
        let roots: Vec<Id> = states.iter().copied().collect();
        let bounds = theory.partition(&roots).ok()?;
        let mut next = BTreeSet::new();
        for &state in &roots {
            for &point in &bounds[..bounds.len() - 1] {
                let derivatives = theory.step(state, point).ok()?;
                let successor = match derivatives[..] {
                    [] => ZERO,
                    _ => theory.make(Expr::Or(derivatives)).ok()?,
                };
                if successor != ZERO {
                    next.insert(successor);
                }
            }
        }
        states = next;
    }
    let first = seen[&states];
    let period = (nullable.len() - first) as u64;
    Some(
        nullable
            .iter()
            .enumerate()
            .filter(|(_, &possible)| possible)
            .map(|(i, _)| Lengths {
                start: i as u64,
                period: (i >= first).then_some(period),
            })
            .collect(),
    )
}

/// The atoms of `skeleton` by their variable.
pub(super) fn atoms_of(skeleton: &Skeleton) -> FxHashMap<Var, &Atom> {
    let mut atoms = FxHashMap::default();
    for atom in &skeleton.atoms {
        atoms.entry(atom.var).or_insert(atom);
    }
    atoms
}

/// The facts the `literals` state, each standing for the form of its atom
/// in `atoms`, those of `skeleton`. A literal that is not an atom states
/// nothing.
pub(super) fn support(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    literals: &[Lit],
    control: &CheckControl,
) -> Support {
    let mut names = Names {
        strings: skeleton.fresh_strings.iter().map(String::as_str).collect(),
        ints: skeleton.fresh_ints.iter().map(String::as_str).collect(),
    };
    for declaration in &lowered.declarations {
        match declaration.sort.sym_text() {
            Some("String") => names.strings.insert(declaration.name.as_str()),
            Some("Int") => names.ints.insert(declaration.name.as_str()),
            _ => false,
        };
    }
    let mut facts = Vec::new();
    let mut memberships = Vec::new();
    for literal in literals {
        if let Some(atom) = atoms.get(&literal.var()) {
            names.facts(
                &atom.positive,
                !literal.is_negated(),
                &mut facts,
                &mut memberships,
                control,
            );
        }
    }
    let mut lengths_of: BTreeMap<String, Vec<(RegExpr, bool)>> = BTreeMap::new();
    for (variable, expr, positive) in memberships {
        lengths_of
            .entry(variable)
            .or_default()
            .push((expr, positive));
    }
    let mut lengths = BTreeMap::new();
    for (variable, signed) in lengths_of {
        if let Some(found) = possible_lengths(&signed, control) {
            lengths.insert(variable, found);
        }
    }
    let mut named = BTreeSet::new();
    for fact in &facts {
        named.extend(fact.linear.terms.keys().cloned());
    }
    named.extend(lengths.keys().map(|v| Unknown::Len(v.clone())));
    for unknown in named {
        if let Unknown::Len(_) = unknown {
            let negated = Linear::unknown(unknown).scaled(&ExactInteger::from(-1));
            facts.push(Fact::new(negated, Relation::AtMost));
        }
    }
    Support { facts, lengths }
}

/// The facts one case of `variable`'s lengths adds, its counter numbered
/// `counter`.
fn case_facts(variable: &str, case: &Lengths, counter: u32) -> Vec<Fact> {
    let mut equal = Linear::unknown(Unknown::Len(variable.to_string()));
    equal.constant = ExactInteger::from(case.start as i64).neg();
    match case.period {
        None => vec![Fact::new(equal, Relation::Zero)],
        Some(period) => {
            let k = Linear::unknown(Unknown::Counter(counter));
            equal.add_scaled(&k, &ExactInteger::from(period as i64).neg());
            vec![
                Fact::new(equal, Relation::Zero),
                Fact::new(k.scaled(&ExactInteger::from(-1)), Relation::AtMost),
            ]
        }
    }
}

/// The derived fact of `step` over `facts`; `None` when the step is
/// malformed. An equation that rounding finds no integer meets derives the
/// false constant fact `1 <= 0`.
fn derive(facts: &[Fact], step: &Step) -> Option<Fact> {
    if step.parts.is_empty() {
        return None;
    }
    let mut linear = Linear::constant(zero());
    let mut relation = Relation::Zero;
    for (position, multiplier) in &step.parts {
        let fact = facts.get(*position)?;
        match fact.relation {
            Relation::AtMost if multiplier.sign() > 0 => relation = Relation::AtMost,
            Relation::Zero if !multiplier.is_zero() => {}
            _ => return None,
        }
        linear.add_scaled(&fact.linear, multiplier);
    }
    let fact = Fact::new(linear, relation);
    if !step.round {
        return Some(fact);
    }
    Some(
        rounded(fact).unwrap_or_else(|| {
            Fact::new(Linear::constant(ExactInteger::from(1)), Relation::AtMost)
        }),
    )
}

/// Whether the combination of `step` is a Farkas conflict over its parts.
fn farkas(facts: &[Fact], step: &Step, control: &CheckControl) -> bool {
    let mut unknowns: BTreeMap<&Unknown, u32> = BTreeMap::new();
    for (position, _) in &step.parts {
        for unknown in facts[*position].linear.terms.keys() {
            let next = unknowns.len() as u32;
            unknowns.entry(unknown).or_insert(next);
        }
    }
    let rational = |c: &ExactInteger| ExactRational::from_integer(c.clone());
    let mut rows = Vec::new();
    let mut bounds = Vec::new();
    let mut premises = Vec::new();
    for (index, (position, multiplier)) in step.parts.iter().enumerate() {
        let fact = &facts[*position];
        let slack = unknowns.len() as u32 + index as u32;
        rows.push(LraRow {
            slack,
            terms: fact
                .linear
                .terms
                .iter()
                .map(|(u, c)| LraRowTerm {
                    variable: unknowns[u],
                    coefficient: rational(c),
                })
                .collect(),
        });
        let value = rational(&fact.linear.constant.neg());
        let tag = 2 * index as u32;
        let side = if multiplier.sign() > 0 {
            LraSide::Upper
        } else {
            LraSide::Lower
        };
        bounds.push(LraBound {
            tag,
            variable: slack,
            side,
            value,
            strict: false,
        });
        premises.push(LraPremise {
            tag,
            multiplier: rational(&multiplier.abs()),
        });
    }
    matches!(
        lra_farkas::check(&rows, &bounds, &premises, control, FARKAS_WORK),
        LraFarkasOutcome::Accepted
    )
}

/// Whether `proof` refutes `facts` with `lengths` the variables' possible
/// lengths; `counter` numbers the cases above this node.
pub(super) fn check(
    proof: &Proof,
    facts: &[Fact],
    lengths: &BTreeMap<String, Vec<Lengths>>,
    counter: u32,
    control: &CheckControl,
) -> bool {
    if control.poll().is_err() {
        return false;
    }
    let with = |added: Vec<Fact>| {
        let mut out = facts.to_vec();
        out.extend(added);
        out
    };
    match proof {
        Proof::Leaf(steps) => {
            let mut facts = facts.to_vec();
            let Some((last, steps)) = steps.split_last() else {
                return false;
            };
            for step in steps {
                match derive(&facts, step) {
                    Some(fact) => facts.push(fact),
                    None => return false,
                }
            }
            let mut bare = Step {
                parts: last.parts.clone(),
                round: false,
            };
            match derive(&facts, &bare) {
                Some(fact) if fact.false_constant() => {
                    // A combination of equations only may be taken negated.
                    if fact.relation == Relation::Zero && fact.linear.constant.sign() < 0 {
                        for (_, multiplier) in &mut bare.parts {
                            *multiplier = multiplier.neg();
                        }
                    }
                    farkas(&facts, &bare, control)
                }
                Some(_) => last.round && derive(&facts, last).is_some_and(|f| f.false_constant()),
                None => false,
            }
        }
        Proof::Split { at, below, above } => {
            let below_facts = with(vec![Fact::new(at.clone(), Relation::AtMost)]);
            let above_facts = with(vec![Fact::new(
                at.scaled(&ExactInteger::from(-1)).shifted(1),
                Relation::AtMost,
            )]);
            check(below, &below_facts, lengths, counter, control)
                && check(above, &above_facts, lengths, counter, control)
        }
        Proof::Unequal { fact, below, above } => {
            let Some(Fact {
                linear,
                relation: Relation::NonZero,
            }) = facts.get(*fact)
            else {
                return false;
            };
            let below_facts = with(vec![Fact::new(linear.shifted(1), Relation::AtMost)]);
            let above_facts = with(vec![Fact::new(
                linear.scaled(&ExactInteger::from(-1)).shifted(1),
                Relation::AtMost,
            )]);
            check(below, &below_facts, lengths, counter, control)
                && check(above, &above_facts, lengths, counter, control)
        }
        Proof::Cases { variable, children } => {
            let Some(cases) = lengths.get(variable) else {
                return false;
            };
            cases.len() == children.len()
                && cases.iter().zip(children).all(|(case, child)| {
                    let added = case_facts(variable, case, counter);
                    check(child, &with(added), lengths, counter + 1, control)
                })
        }
    }
}

/// Whether every clause is justified: its negated literals' facts refuted by
/// a proof the check accepts.
pub(super) fn parikh_justified(
    lowered: &Lowered,
    skeleton: &Skeleton,
    clause: &[Lit],
    control: &CheckControl,
) -> bool {
    let atoms = atoms_of(skeleton);
    let literals: Vec<_> = clause.iter().map(|&literal| !literal).collect();
    parikh::refuted(lowered, skeleton, &atoms, &literals, control)
}

pub(super) fn justified(
    lowered: &Lowered,
    skeleton: &Skeleton,
    clauses: &[Vec<Lit>],
    control: &CheckControl,
) -> bool {
    let atoms = atoms_of(skeleton);
    clauses
        .iter()
        .all(|clause| clause_justified(lowered, skeleton, &atoms, clause, control))
}

pub(super) fn justified_extension(
    lowered: &Lowered,
    initial: &Skeleton,
    grown: &Skeleton,
    clauses: &[Vec<Lit>],
    control: &CheckControl,
) -> bool {
    if grown.atoms.len() < initial.atoms.len()
        || grown.fresh_strings != initial.fresh_strings
        || grown.fresh_ints != initial.fresh_ints
        || grown
            .variables
            .checked_sub(initial.variables)
            .map(|n| n as usize)
            != Some(grown.atoms.len() - initial.atoms.len())
        || initial.atoms.iter().zip(&grown.atoms).any(|(a, b)| {
            a.var != b.var
                || a.positive != b.positive
                || a.negative != b.negative
                || a.integer != b.integer
        })
    {
        return false;
    }
    let mut names = Names {
        strings: initial.fresh_strings.iter().map(String::as_str).collect(),
        ints: initial.fresh_ints.iter().map(String::as_str).collect(),
    };
    for declaration in &lowered.declarations {
        match declaration.sort.sym_text() {
            Some("String") => names.strings.insert(declaration.name.as_str()),
            Some("Int") => names.ints.insert(declaration.name.as_str()),
            _ => false,
        };
    }
    for (index, atom) in grown.atoms[initial.atoms.len()..].iter().enumerate() {
        if control.poll().is_err()
            || !atom.integer
            || u32::try_from(index)
                .ok()
                .and_then(|index| initial.variables.checked_add(index))
                != Some(atom.var.0)
        {
            return false;
        }
        let Some(negative) = &atom.negative else {
            return false;
        };
        let (mut positive_facts, mut complement, mut negative_facts) =
            (Vec::new(), Vec::new(), Vec::new());
        let mut memberships = Vec::new();
        names.facts(
            &atom.positive,
            true,
            &mut positive_facts,
            &mut memberships,
            control,
        );
        names.facts(
            &atom.positive,
            false,
            &mut complement,
            &mut memberships,
            control,
        );
        names.facts(
            negative,
            true,
            &mut negative_facts,
            &mut memberships,
            control,
        );
        if !memberships.is_empty()
            || positive_facts.len() != 1
            || complement.len() != 1
            || complement != negative_facts
        {
            return false;
        }
    }
    justified(lowered, grown, clauses, control)
}

fn clause_justified(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    clause: &[Lit],
    control: &CheckControl,
) -> bool {
    let negated: Vec<Lit> = clause.iter().map(|&l| !l).collect();
    let support = support(lowered, skeleton, atoms, &negated, control);
    let mut nodes = NODES;
    let cases: Vec<&String> = support.lengths.keys().collect();
    let accepted = match search(
        &support.facts,
        &support.lengths,
        &cases,
        0,
        &mut nodes,
        control,
    ) {
        Some(proof) => check(&proof, &support.facts, &support.lengths, 0, control),
        None => {
            alignment::refuted(lowered, skeleton, atoms, &negated, &support, control)
                || parikh::refuted(lowered, skeleton, atoms, &negated, control)
        }
    };
    accepted
}

/// A proof for `facts`: an elimination, else cases of the next variable in
/// `cases`, else a split of a disequality.
fn search(
    facts: &[Fact],
    lengths: &BTreeMap<String, Vec<Lengths>>,
    cases: &[&String],
    counter: u32,
    nodes: &mut usize,
    control: &CheckControl,
) -> Option<Proof> {
    *nodes = nodes.checked_sub(1)?;
    if control.poll().is_err() {
        return None;
    }
    if let Some(steps) = eliminate(facts, control) {
        return Some(Proof::Leaf(steps));
    }
    let with = |added: Vec<Fact>| {
        let mut out = facts.to_vec();
        out.extend(added);
        out
    };
    if let Some((variable, rest)) = cases.split_first() {
        let mut children = Vec::new();
        for case in &lengths[*variable] {
            let added = with(case_facts(variable, case, counter));
            children.push(search(&added, lengths, rest, counter + 1, nodes, control)?);
        }
        return Some(Proof::Cases {
            variable: (*variable).clone(),
            children,
        });
    }
    let fact = facts.iter().position(|f| {
        f.relation == Relation::NonZero
            && (!f.linear.terms.is_empty() || f.linear.constant.is_zero())
    })?;
    let linear = &facts[fact].linear;
    let below = with(vec![Fact::new(linear.shifted(1), Relation::AtMost)]);
    let above = with(vec![Fact::new(
        linear.scaled(&ExactInteger::from(-1)).shifted(1),
        Relation::AtMost,
    )]);
    Some(Proof::Unequal {
        fact,
        below: Box::new(search(&below, lengths, cases, counter, nodes, control)?),
        above: Box::new(search(&above, lengths, cases, counter, nodes, control)?),
    })
}

/// A derivation of a conflict from `facts` by Fourier-Motzkin elimination
/// with rounding: equations substitute first, then each unknown's bounds
/// are paired. Only the steps the conflict uses are kept.
fn eliminate(facts: &[Fact], control: &CheckControl) -> Option<Vec<Step>> {
    let derived = facts
        .iter()
        .fold(facts.len(), |work, fact| {
            work.saturating_add(fact.linear.terms.len())
        })
        .max(MINIMUM_DERIVED);
    let mut all: Vec<Fact> = facts.to_vec();
    let mut steps: Vec<Step> = Vec::new();
    let base = facts.len();
    let mut active: Vec<usize> = (0..base)
        .filter(|&i| facts[i].relation != Relation::NonZero)
        .collect();
    let derive_into = |all: &mut Vec<Fact>, steps: &mut Vec<Step>, step: Step| -> Option<usize> {
        let fact = derive(all, &step)?;
        all.push(fact);
        steps.push(step);
        Some(all.len() - 1)
    };
    let conflict = |all: &[Fact], steps: &[Step], at: usize| -> Option<Vec<Step>> {
        all[at].false_constant().then(|| used(steps, base, at))
    };
    for &i in &active {
        if facts[i].false_constant() {
            return Some(vec![Step {
                parts: vec![(i, ExactInteger::from(1))],
                round: false,
            }]);
        }
    }
    // Each given fact is rounded before any elimination.
    let mut given = Vec::new();
    for i in active {
        if all[i].linear.terms.is_empty() {
            continue;
        }
        let step = Step {
            parts: vec![(i, ExactInteger::from(1))],
            round: true,
        };
        let at = derive_into(&mut all, &mut steps, step)?;
        if let Some(found) = conflict(&all, &steps, at) {
            return Some(found);
        }
        given.push(at);
    }
    active = given;
    loop {
        if steps.len() > derived || control.poll().is_err() {
            return None;
        }
        let equation = active
            .iter()
            .copied()
            .find(|&i| all[i].relation == Relation::Zero && !all[i].linear.terms.is_empty());
        let next: Vec<usize> = if let Some(e) = equation {
            let (unknown, a) = all[e]
                .linear
                .terms
                .iter()
                .min_by_key(|(_, c)| c.abs())
                .map(|(u, c)| (u.clone(), c.clone()))?;
            let mut next = Vec::new();
            for &o in &active {
                if o == e {
                    continue;
                }
                let Some(b) = all[o].linear.terms.get(&unknown).cloned() else {
                    next.push(o);
                    continue;
                };
                let factor = if a.sign() > 0 { b.neg() } else { b };
                let at = derive_into(
                    &mut all,
                    &mut steps,
                    Step {
                        parts: vec![(o, a.abs()), (e, factor)],
                        round: true,
                    },
                )?;
                if let Some(found) = conflict(&all, &steps, at) {
                    return Some(found);
                }
                next.push(at);
            }
            next
        } else {
            let mut counts: BTreeMap<&Unknown, (usize, usize)> = BTreeMap::new();
            for &i in &active {
                for (u, c) in &all[i].linear.terms {
                    let entry = counts.entry(u).or_default();
                    if c.sign() > 0 {
                        entry.0 += 1;
                    } else {
                        entry.1 += 1;
                    }
                }
            }
            let unknown = counts
                .iter()
                .min_by_key(|(_, (p, n))| p * n)
                .map(|(u, _)| (*u).clone())?;
            let (with_unknown, mut next): (Vec<usize>, Vec<usize>) = active
                .iter()
                .partition(|&&i| all[i].linear.terms.contains_key(&unknown));
            let coefficient = |all: &[Fact], i: usize| all[i].linear.terms[&unknown].clone();
            let positive: Vec<usize> = with_unknown
                .iter()
                .copied()
                .filter(|&i| coefficient(&all, i).sign() > 0)
                .collect();
            let negative: Vec<usize> = with_unknown
                .iter()
                .copied()
                .filter(|&i| coefficient(&all, i).sign() < 0)
                .collect();
            for &p in &positive {
                for &n in &negative {
                    let step = Step {
                        parts: vec![(p, coefficient(&all, n).abs()), (n, coefficient(&all, p))],
                        round: true,
                    };
                    let at = derive_into(&mut all, &mut steps, step)?;
                    if let Some(found) = conflict(&all, &steps, at) {
                        return Some(found);
                    }
                    next.push(at);
                    if steps.len() > derived || control.poll().is_err() {
                        return None;
                    }
                }
            }
            next
        };
        if next.iter().all(|&i| all[i].linear.terms.is_empty()) {
            return None;
        }
        active = next
            .into_iter()
            .filter(|&i| !all[i].linear.terms.is_empty())
            .collect();
    }
}

/// The steps the derivation of fact `at` uses, renumbered after the `base`
/// facts.
fn used(steps: &[Step], base: usize, at: usize) -> Vec<Step> {
    let mut needed = BTreeSet::new();
    let mut pending = vec![at];
    while let Some(i) = pending.pop() {
        if i >= base && needed.insert(i) {
            pending.extend(steps[i - base].parts.iter().map(|(p, _)| *p));
        }
    }
    let renumber: BTreeMap<usize, usize> = needed
        .iter()
        .enumerate()
        .map(|(k, &i)| (i, base + k))
        .collect();
    needed
        .iter()
        .map(|&i| Step {
            parts: steps[i - base]
                .parts
                .iter()
                .map(|(p, m)| (*renumber.get(p).unwrap_or(p), m.clone()))
                .collect(),
            round: steps[i - base].round,
        })
        .collect()
}

#[cfg(test)]
#[path = "boolean_integer_tests.rs"]
mod tests;
