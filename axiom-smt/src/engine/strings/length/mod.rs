//! Regular membership plus length constraints, without word equations.
//! Each string variable's accepted lengths are read off its membership
//! automaton as lasso pairs `(c1, c2)`, lengths `c1 + k * c2` for
//! `k >= 0`; the pairs and the script's own integer constraints form a
//! linear integer formula over the lengths. An integral model gives
//! each variable a word of its length, and the words are re-checked on
//! the original script by the independent evaluator before `Sat` is
//! reported. `Unsat` is reported only when every automaton step was
//! exact; every other outcome is a typed `Incomplete` or `Refused`.

use std::rc::Rc;

use crate::certify::string_eval::{StrEvalResult, WorkBudget};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::engine::strings::RegExpr;
use crate::exact::ExactInteger;
use crate::regular_language::{CodePoint, Nfa};

mod cases;
pub(crate) mod fixed;
mod formula;
mod lasso;
pub(crate) mod lowered;
mod recheck;
mod solver;
mod witness;

#[cfg(test)]
mod cases_tests;
#[cfg(test)]
mod census_tests;
#[cfg(test)]
mod generated_tests;
#[cfg(test)]
mod kernel_tests;
#[cfg(test)]
mod reader;
#[cfg(test)]
mod reader_literal_tests;
#[cfg(test)]
mod tests;

pub(crate) use solver::IntegerIncomplete;

/// An integer term: string lengths, integer variables, and exact
/// arithmetic over them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum IntTerm {
    Const(ExactInteger),
    /// `(str.len x)` of string variable `x`.
    Len(u32),
    /// Integer variable `i`.
    Var(u32),
    /// The sum; zero when empty.
    Add(Vec<IntTerm>),
    /// `(- t0 t1 ...)`: `t0` minus the rest; zero when empty.
    Sub(Vec<IntTerm>),
    Neg(Box<IntTerm>),
    /// The product; one when empty.
    Mul(Vec<IntTerm>),
}

pub(crate) use crate::engine::theory::lia::integer_problem::IntegerPolicy;

/// A comparison between two integer terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntRelation {
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
    Distinct,
}

/// One piece of a concatenation: a string variable or a literal word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Piece {
    Var(u32),
    Word(Vec<CodePoint>),
}

/// A Boolean formula of the script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Formula {
    Bool(bool),
    /// `(str.in_re x r)` of string variable `x`.
    InRe {
        var: u32,
        language: RegExpr,
    },
    /// `(str.in_re (str.++ t1 ... tk) r)` of variables and literal words,
    /// nested concatenations flattened.
    InConcat {
        pieces: Vec<Piece>,
        language: RegExpr,
    },
    /// `(= x w)` of string variable `x` and a literal word.
    WordIs {
        var: u32,
        word: Vec<CodePoint>,
    },
    Compare(IntTerm, IntRelation, IntTerm),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
}

/// A script: string variables `0..string_vars`, integer variables
/// `0..int_vars`, and the asserted formulas.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Script {
    pub(crate) string_vars: u32,
    pub(crate) int_vars: u32,
    pub(crate) assertions: Vec<Formula>,
}

/// The bounds of one solve.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LengthBudgets {
    /// Every automaton construction and determinization.
    pub(crate) automaton: NfaBudget,
    /// The branches of the integer branch and bound.
    pub(crate) branches: usize,
    /// The longest witness word searched, and the search's
    /// length-times-states product.
    pub(crate) witness_length: u64,
    pub(crate) witness_work: u64,
    /// The evaluator's work on the re-check.
    pub(crate) recheck: WorkBudget,
    /// The cases of the split of memberships of concatenations.
    pub(crate) cases: u64,
}

/// What an `Unsat` rests on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnsatBasis {
    /// The variable's membership automaton accepts no word, decided
    /// exactly; no integer step.
    EmptyLanguage { var: u32 },
    /// An assertion is false whatever the values.
    ConstantFalse,
    /// The length formula has no integer solution. The integer step is
    /// not certified.
    IntegerUnchecked,
    /// Every case of the split of memberships of concatenations was
    /// refuted; `cases` were enumerated. The cases' integer steps are not
    /// certified.
    CaseSplit { cases: u64 },
}

/// Why a solve gave no answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LengthIncomplete {
    /// An automaton step hit its bound or was stopped.
    Automaton(NfaError),
    /// The integer step gave no answer.
    Integer(IntegerIncomplete),
    /// A chosen length is beyond the witness bounds.
    WitnessBound { var: u32 },
    /// No word of the chosen length was found for the variable.
    NoWitness { var: u32 },
    /// The evaluator did not accept the witness on the original script.
    Recheck(StrEvalResult),
    /// The split of memberships of concatenations has more cases than
    /// the bound, and none of the first `cases` was satisfiable.
    CaseBound { cases: u64 },
}

/// The script shapes the slice does not take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LengthRefusal {
    /// A membership or word literal under a connective; the slice takes
    /// them as top-level conjuncts only.
    MembershipUnderConnective,
    /// A product of two non-constant integer terms.
    NonlinearTerm,
    /// A string variable beyond the script's declared ones.
    VariableOutOfRange,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LengthVerdict {
    /// A word per string variable and an integer per integer variable,
    /// accepted by the evaluator on the original script.
    Sat {
        words: Vec<Vec<CodePoint>>,
        integers: Vec<ExactInteger>,
    },
    Unsat(UnsatBasis),
    Incomplete(LengthIncomplete),
    Refused(LengthRefusal),
}

/// The top-level conjuncts of a script, split: memberships per string
/// variable (the language and whether it is asserted or negated), the
/// memberships of concatenations, and the integer formulas.
pub(super) struct Split<'a> {
    pub(super) memberships: Vec<Vec<(RegExpr, bool)>>,
    pub(super) concats: Vec<(&'a [Piece], &'a RegExpr, bool)>,
    pub(super) integer: Vec<&'a Formula>,
}

/// Splits the script's top-level conjuncts, refusing a membership that
/// is not itself a conjunct or the negation of one.
fn split(script: &Script) -> Result<Split<'_>, LengthRefusal> {
    let mut out = Split {
        memberships: vec![Vec::new(); script.string_vars as usize],
        concats: Vec::new(),
        integer: Vec::new(),
    };
    let mut stack: Vec<&Formula> = script.assertions.iter().rev().collect();
    while let Some(f) = stack.pop() {
        let (atom, positive) = match f {
            Formula::Not(inner) => (inner.as_ref(), false),
            other => (other, true),
        };
        match atom {
            Formula::And(parts) if positive => stack.extend(parts.iter().rev()),
            Formula::InRe { var, language } => {
                memberships_of(&mut out, *var)?.push((language.clone(), positive));
            }
            Formula::InConcat { pieces, language } => {
                // The case split indexes each variable piece's automaton.
                let declared = out.memberships.len();
                let out_of_range = |piece: &Piece| match piece {
                    Piece::Var(var) => usize::try_from(*var).map_or(true, |var| var >= declared),
                    Piece::Word(_) => false,
                };
                if pieces.iter().any(out_of_range) {
                    return Err(LengthRefusal::VariableOutOfRange);
                }
                out.concats.push((pieces, language, positive));
            }
            Formula::WordIs { var, word } => {
                let language = RegExpr::ToRe { word: word.clone() };
                memberships_of(&mut out, *var)?.push((language, positive));
            }
            _ if mentions_membership(f) => return Err(LengthRefusal::MembershipUnderConnective),
            _ => out.integer.push(f),
        }
    }
    Ok(out)
}

/// The memberships of string variable `var`, or the refusal of a variable
/// the script does not declare.
fn memberships_of<'s>(
    split: &'s mut Split<'_>,
    var: u32,
) -> Result<&'s mut Vec<(RegExpr, bool)>, LengthRefusal> {
    usize::try_from(var)
        .ok()
        .and_then(|var| split.memberships.get_mut(var))
        .ok_or(LengthRefusal::VariableOutOfRange)
}

fn mentions_membership(f: &Formula) -> bool {
    match f {
        Formula::InRe { .. } | Formula::InConcat { .. } | Formula::WordIs { .. } => true,
        Formula::Not(inner) => mentions_membership(inner),
        Formula::And(parts) | Formula::Or(parts) => parts.iter().any(mentions_membership),
        Formula::Bool(_) | Formula::Compare(..) => false,
    }
}

/// Whether the stabilization checker accepts that string variable `var`
/// admits no word: the variable's top-level memberships, as the split reads
/// them, form a membership-only system whose emptiness closure is produced
/// and checked. A word, a refused check, a script the split refuses or a
/// variable out of range is no acceptance.
pub(crate) fn checked_empty_language(
    script: &Script,
    var: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    use crate::engine::strings::stab::{Membership, System};
    use crate::engine::strings::stab_lazy::{checked_membership_word, MembershipDecision};
    let Ok(parts) = split(script) else {
        return Ok(false);
    };
    let Some(memberships) = parts.memberships.get(var as usize) else {
        return Ok(false);
    };
    let mut system = System {
        nvars: 1,
        equations: Vec::new(),
        memberships: Vec::with_capacity(memberships.len()),
    };
    for (idx, (expr, positive)) in memberships.iter().enumerate() {
        let Ok(idx) = u32::try_from(idx) else {
            return Ok(false);
        };
        system.memberships.push(Membership {
            idx,
            var: 0,
            expr: expr.clone(),
            positive: *positive,
        });
    }
    Ok(matches!(
        checked_membership_word(&system, 0, budget, control)?,
        MembershipDecision::Empty(_)
    ))
}

/// Decides the script: `Sat` only with words the evaluator accepts on
/// the original script, `Unsat` only from exact automaton steps.
#[cfg(test)]
pub(crate) fn solve(
    script: &Script,
    budgets: &LengthBudgets,
    control: &Rc<CheckControl>,
) -> LengthVerdict {
    solve_with_policy(script, budgets, IntegerPolicy::LeastFill, control)
}

pub(super) fn solve_with_policy(
    script: &Script,
    budgets: &LengthBudgets,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
) -> LengthVerdict {
    let (words, integers) = match candidate(script, budgets, policy, control) {
        Ok(found) => found,
        Err(verdict) => return verdict,
    };
    match recheck::recheck(script, &words, &integers, budgets.recheck, control) {
        StrEvalResult::Valid => LengthVerdict::Sat { words, integers },
        other => LengthVerdict::Incomplete(LengthIncomplete::Recheck(other)),
    }
}

/// The candidate model before the re-check: a word per string variable
/// and an integer per integer variable, or the verdict that ends the
/// solve before one exists.
fn candidate(
    script: &Script,
    budgets: &LengthBudgets,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<(Vec<Vec<CodePoint>>, Vec<ExactInteger>), LengthVerdict> {
    let parts = match split(script) {
        Ok(parts) => parts,
        Err(refusal) => return Err(LengthVerdict::Refused(refusal)),
    };
    if !parts.concats.is_empty() {
        return cases::candidate(script, &parts, budgets, policy, control);
    }
    let mut automaton = |var: usize| {
        lasso::variable_automaton(&parts.memberships[var], &budgets.automaton, control)
    };
    case_candidate(
        script,
        &parts.integer,
        &mut automaton,
        budgets,
        policy,
        control,
    )
}

/// The candidate of one case: each string variable's automaton from
/// `automaton`, its lengths, the length formula with `integer`, an
/// integral model, and a word of each chosen length.
fn case_candidate(
    script: &Script,
    integer: &[&Formula],
    automaton: &mut dyn FnMut(usize) -> Result<Nfa, NfaError>,
    budgets: &LengthBudgets,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
) -> Result<(Vec<Vec<CodePoint>>, Vec<ExactInteger>), LengthVerdict> {
    let mut languages = |var: usize| {
        let nfa = automaton(var)?;
        let pairs = lasso::length_pairs(&nfa, &budgets.automaton, control)?;
        Ok((nfa, pairs))
    };
    let LengthModel {
        automata,
        values: model,
    } = case_model(
        script,
        integer,
        &mut languages,
        budgets,
        policy,
        control,
        None,
    )?;
    let mut words = Vec::new();
    for (var, nfa) in automata.iter().enumerate() {
        let var = var as u32;
        let length = &model[var as usize];
        let found = witness::word_of_length(nfa, length, budgets, control);
        match found {
            Ok(Some(word)) => words.push(word),
            Ok(None) => {
                return Err(LengthVerdict::Incomplete(LengthIncomplete::NoWitness {
                    var,
                }))
            }
            Err(witness::WitnessError::Bound) => {
                return Err(LengthVerdict::Incomplete(LengthIncomplete::WitnessBound {
                    var,
                }))
            }
            Err(witness::WitnessError::Automaton(e)) => {
                return Err(LengthVerdict::Incomplete(LengthIncomplete::Automaton(e)))
            }
        }
    }
    let first_int = script.string_vars as usize;
    let integers = model[first_int..first_int + script.int_vars as usize].to_vec();
    Ok((words, integers))
}

/// An integral model of a script's length formula: each string variable's
/// membership automaton, and one value per formula variable, the string
/// lengths first and then the integer variables.
#[derive(Clone, Debug)]
pub(crate) struct LengthModel {
    pub(crate) automata: Vec<Nfa>,
    pub(crate) values: Vec<ExactInteger>,
}

/// The union of the negated languages among `memberships`, so one
/// complement replaces the product of many, whose states record every
/// subset of the languages a word has entered. The languages of words
/// containing a factor, `re.all ++ w ++ re.all`, are joined around one
/// shared `re.all` on each side, so a word that entered one stays entered.
fn negated_union(memberships: &[(RegExpr, bool)]) -> Option<RegExpr> {
    let union = |e0: RegExpr, e1: RegExpr| RegExpr::Union {
        e0: Box::new(e0),
        e1: Box::new(e1),
    };
    let mut factors = Vec::new();
    let mut others = Vec::new();
    for (language, positive) in memberships {
        if *positive {
            continue;
        }
        match language {
            RegExpr::Concat { e0, e1 } if **e1 == RegExpr::All => match &**e0 {
                RegExpr::Concat {
                    e0: all,
                    e1: factor,
                } if **all == RegExpr::All => {
                    factors.push((**factor).clone());
                }
                _ => others.push(language.clone()),
            },
            _ => others.push(language.clone()),
        }
    }
    let containing = factors
        .into_iter()
        .reduce(union)
        .map(|factor| RegExpr::Concat {
            e0: Box::new(RegExpr::Concat {
                e0: Box::new(RegExpr::All),
                e1: Box::new(factor),
            }),
            e1: Box::new(RegExpr::All),
        });
    others.into_iter().chain(containing).reduce(union)
}

/// The minimum common period examined by the covering simplification.
const MINIMUM_COVER_PERIOD: u64 = 1024;

/// The pairs as one pair `(least offset, 1)` when they accept every length
/// from their least offset on, and unchanged otherwise. From the greatest
/// offset `m` on, whether a length is accepted repeats with the common
/// period `p` of the periodic pairs, so every length from the least offset
/// to `m + p` being accepted means every greater one is. One pair keeps the integer
/// step from choosing among many.
fn covering(pairs: Vec<lasso::LassoPair>) -> Vec<lasso::LassoPair> {
    let (Some(least), Some(greatest)) = (
        pairs.iter().map(|p| p.offset).min(),
        pairs.iter().map(|p| p.offset).max(),
    ) else {
        return pairs;
    };
    if pairs.iter().all(|p| p.period == 0) {
        return pairs;
    }
    let period_bound = pairs
        .iter()
        .fold(0u64, |sum, pair| sum.saturating_add(u64::from(pair.period)))
        .max(MINIMUM_COVER_PERIOD);
    let mut period = 1u64;
    for pair in pairs.iter().filter(|p| p.period > 0) {
        let p = u64::from(pair.period);
        let (mut a, mut b) = (period, p);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let Some(common) = (period / a).checked_mul(p) else {
            return pairs;
        };
        period = common;
        if period > period_bound {
            return pairs;
        }
    }
    let accepted = |n: u64| {
        pairs.iter().any(|p| {
            let offset = u64::from(p.offset);
            match p.period {
                0 => n == offset,
                period => n >= offset && (n - offset).is_multiple_of(u64::from(period)),
            }
        })
    };
    if (u64::from(least)..u64::from(greatest) + period).all(accepted) {
        vec![lasso::LassoPair {
            offset: least,
            period: 1,
        }]
    } else {
        pairs
    }
}

/// A variable's memberships, each with its polarity.
type Memberships = Vec<(RegExpr, bool)>;

/// Membership automata and complete integer assignments retained across one caller's solves.
#[derive(Default)]
pub(crate) struct LengthCache {
    languages: FxHashMap<Memberships, (Nfa, Vec<lasso::LassoPair>)>,
    models: solver::ModelCache,
}

/// The integral model of the script's length formula, without words: the
/// lengths and integers a word construction of its own then realizes. A
/// script with a membership of a concatenation is refused, since its case
/// split chooses words; any other verdict ends the solve as [`solve`]'s
/// would. Each variable's automaton and lengths come from `cache` when
/// its memberships were met before.
pub(crate) fn length_model(
    script: &Script,
    budgets: &LengthBudgets,
    control: &Rc<CheckControl>,
    cache: &mut LengthCache,
    policy: IntegerPolicy,
) -> Result<LengthModel, LengthVerdict> {
    let parts = split(script).map_err(LengthVerdict::Refused)?;
    if !parts.concats.is_empty() {
        return Err(LengthVerdict::Refused(
            LengthRefusal::MembershipUnderConnective,
        ));
    }
    let languages_cache = &mut cache.languages;
    let models = &mut cache.models;
    let mut languages = |var: usize| {
        let memberships = &parts.memberships[var];
        if let Some(found) = languages_cache.get(memberships) {
            return Ok(found.clone());
        }
        let mut merged: Vec<(RegExpr, bool)> = memberships
            .iter()
            .filter(|(_, positive)| *positive)
            .cloned()
            .collect();
        merged.extend(negated_union(memberships).map(|joined| (joined, false)));
        let nfa = lasso::variable_automaton(&merged, &budgets.automaton, control)?;
        let pairs = covering(lasso::length_pairs(&nfa, &budgets.automaton, control)?);
        languages_cache.insert(memberships.clone(), (nfa.clone(), pairs.clone()));
        Ok((nfa, pairs))
    };
    case_model(
        script,
        &parts.integer,
        &mut languages,
        budgets,
        policy,
        control,
        Some(models),
    )
}

/// Each string variable's automaton and lengths from `languages`, the
/// length formula with `integer`, and an integral model of it.
fn case_model(
    script: &Script,
    integer: &[&Formula],
    languages: &mut dyn FnMut(usize) -> Result<(Nfa, Vec<lasso::LassoPair>), NfaError>,
    budgets: &LengthBudgets,
    policy: IntegerPolicy,
    control: &Rc<CheckControl>,
    model_cache: Option<&mut solver::ModelCache>,
) -> Result<LengthModel, LengthVerdict> {
    let mut automata: Vec<Nfa> = Vec::new();
    let mut pairs = Vec::new();
    for var in 0..script.string_vars as usize {
        match languages(var) {
            Ok((nfa, found)) => {
                if found.is_empty() {
                    return Err(LengthVerdict::Unsat(UnsatBasis::EmptyLanguage {
                        var: var as u32,
                    }));
                }
                automata.push(nfa);
                pairs.push(found);
            }
            Err(e) => return Err(LengthVerdict::Incomplete(LengthIncomplete::Automaton(e))),
        }
    }
    let formula = match formula::length_formula(script, integer, &pairs) {
        Ok(Some(formula)) => formula,
        Ok(None) => return Err(LengthVerdict::Unsat(UnsatBasis::ConstantFalse)),
        Err(refusal) => return Err(LengthVerdict::Refused(refusal)),
    };
    let answer = match model_cache {
        Some(cache) => solver::solve_length_formula_cached(
            &formula,
            budgets.branches,
            policy,
            control.clone(),
            cache,
        ),
        None => solver::solve_length_formula(&formula, budgets.branches, policy, control.clone()),
    };
    let model = match answer {
        solver::IntegerAnswer::Model(model) => model,
        solver::IntegerAnswer::Unsat => {
            return Err(LengthVerdict::Unsat(UnsatBasis::IntegerUnchecked))
        }
        solver::IntegerAnswer::Incomplete(reason) => {
            return Err(LengthVerdict::Incomplete(LengthIncomplete::Integer(reason)))
        }
    };
    Ok(LengthModel {
        automata,
        values: model,
    })
}
