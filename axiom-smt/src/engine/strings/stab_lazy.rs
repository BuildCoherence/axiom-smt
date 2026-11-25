//! Lazy membership and inclusion search over positive states and negative state sets.
//! Subset subsumption decides emptiness; materialized languages retain every tuple.

use std::collections::VecDeque;

use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::regular_language::{CodePoint, Nfa, NfaSource, NfaStateId, MAX_STRING_CODE_POINT};

use super::stab::{idx_u32, System};
use super::stab_cert_format::{Certificate, Tuple};
use super::stab_rx::{Arena, Id};
use super::RegExpr;

// Corpus calibration needs the integer ceiling of 6.344; larger ratios remain bounded refusals.
const CERTIFICATE_WORK_FACTOR: u64 = 7;

/// Certificate overhead is proportional to successful producer charges, excluding direct graph allocations.
pub(super) fn certificate_allowance(producer: u64) -> Result<u64, NfaError> {
    producer
        .checked_mul(CERTIFICATE_WORK_FACTOR)
        .ok_or(NfaError::Incomplete {
            operation: crate::engine::nfa::NfaOperation::Build,
            bound: crate::engine::nfa::NfaBound::Work,
        })
}

/// Reuses the automaton builder's state, edge, and work limits for the reachable graph.
pub(super) struct Meter<'a> {
    pub(super) builder: NfaBuilder,
    pub(super) control: &'a CheckControl,
    tick: NfaStateId,
    pub(super) work: u64,
}

impl<'a> Meter<'a> {
    pub(super) fn new(budget: NfaBudget, control: &'a CheckControl) -> Result<Self, NfaError> {
        control.poll().map_err(NfaError::Stopped)?;
        let mut builder = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
        let tick = builder.add_state()?;
        Ok(Self {
            builder,
            control,
            tick,
            work: 1,
        })
    }

    pub(super) fn charge_many(&mut self, count: usize) -> Result<(), NfaError> {
        for _ in 0..count {
            self.charge()?;
        }
        Ok(())
    }

    pub(super) fn charge(&mut self) -> Result<(), NfaError> {
        self.control.poll().map_err(NfaError::Stopped)?;
        self.builder.set_start(self.tick)?;
        self.work += 1;
        Ok(())
    }
}

/// A smaller negative set forbids fewer suffixes, so it subsumes the larger set.
fn subsumes(a: &Tuple, b: &Tuple, meter: &mut Meter<'_>) -> Result<bool, NfaError> {
    meter.charge_many(a.positive.len())?;
    if a.positive != b.positive {
        return Ok(false);
    }
    for (small, large) in a.negative.iter().zip(&b.negative) {
        meter.charge()?;
        for id in small {
            meter.charge()?;
            if large.binary_search(id).is_err() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

struct Search<'a> {
    arena: Arena,
    meter: Meter<'a>,
    materialize: bool,
    tuples: Vec<Tuple>,
    index: FxHashMap<Tuple, usize>,
    minimal: FxHashMap<Vec<Id>, Vec<usize>>,
    active: Vec<bool>,
    parents: Vec<Option<(usize, CodePoint)>>,
    queue: VecDeque<usize>,
}

impl Search<'_> {
    /// Shares equal tuples and removes only existential searches dominated by smaller negative sets.
    fn intern(
        &mut self,
        mut tuple: Tuple,
        parent: Option<(usize, CodePoint)>,
    ) -> Result<Option<usize>, NfaError> {
        self.meter.charge_many(
            (tuple.positive.len() + tuple.negative.iter().map(Vec::len).sum::<usize>()).max(1),
        )?;
        // Positive conjunction is commutative and idempotent, including equal NFA operands.
        tuple.positive.sort_unstable();
        tuple.positive.dedup();
        // A shared residual already forbidden by a negative component has no suffix.
        for id in &tuple.positive {
            for states in &tuple.negative {
                self.meter.charge()?;
                if states.binary_search(id).is_ok() {
                    return Ok(None);
                }
            }
        }
        if let Some(&index) = self.index.get(&tuple) {
            return Ok(Some(index));
        }
        let index = self.tuples.len();
        if !self.materialize {
            let candidates = self
                .minimal
                .get(&tuple.positive)
                .cloned()
                .unwrap_or_default();
            self.meter.charge_many(candidates.len())?;
            for &index in &candidates {
                if subsumes(&self.tuples[index], &tuple, &mut self.meter)? {
                    return Ok(None);
                }
            }
            let mut retained = Vec::new();
            for previous in candidates {
                if subsumes(&tuple, &self.tuples[previous], &mut self.meter)? {
                    self.active[previous] = false;
                } else {
                    retained.push(previous);
                }
            }
            retained.push(index);
            self.minimal.insert(tuple.positive.clone(), retained);
        }
        if index > 0 {
            self.meter.builder.add_state()?;
        }
        self.index.insert(tuple.clone(), index);
        self.tuples.push(tuple);
        self.active.push(true);
        self.parents.push(parent);
        self.queue.push_back(index);
        Ok(Some(index))
    }

    /// Reconstructs the forward word along first-discovery parents, with bounded work.
    fn word(&mut self, mut index: usize) -> Result<Vec<CodePoint>, NfaError> {
        let mut word = Vec::new();
        while let Some((parent, letter)) = self.parents[index] {
            self.meter.charge()?;
            word.push(letter);
            index = parent;
        }
        word.reverse();
        Ok(word)
    }

    /// All positive residuals must accept epsilon, and no forbidden residual may accept it.
    fn accepting(&mut self, tuple: &Tuple) -> Result<bool, NfaError> {
        for &id in &tuple.positive {
            self.meter.charge()?;
            if !self.arena.nullable(id) {
                return Ok(false);
            }
        }
        for states in &tuple.negative {
            for &id in states {
                self.meter.charge()?;
                if self.arena.nullable(id) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Expands one representative per local guard minterm and labels its complete interval.
    fn successors(&mut self, index: usize, tuple: &Tuple) -> Result<(), NfaError> {
        let mut boundaries = vec![0, MAX_STRING_CODE_POINT + 1];
        for &id in tuple.positive.iter().chain(tuple.negative.iter().flatten()) {
            self.arena.guards(id, &mut boundaries, &mut self.meter)?;
        }
        boundaries.sort_unstable();
        boundaries.dedup();
        for interval in boundaries.windows(2) {
            self.meter.charge()?;
            let lo = interval[0];
            let hi = interval[1] - 1;
            let mut choices = vec![Vec::new()];
            for &id in &tuple.positive {
                if !self.arena.can_step(id, lo, &mut self.meter)? {
                    choices.clear();
                    break;
                }
                let derivatives = self.arena.derive(id, lo, &mut self.meter)?;
                let mut next = Vec::new();
                for prefix in choices {
                    for &id in &derivatives {
                        self.meter.charge()?;
                        self.meter.charge_many(prefix.len())?;
                        let mut targets = prefix.clone();
                        targets.push(id);
                        next.push(targets);
                    }
                }
                choices = next;
                if choices.is_empty() {
                    break;
                }
            }
            if choices.is_empty() {
                continue;
            }
            let mut negative = Vec::new();
            for states in &tuple.negative {
                let mut targets = Vec::new();
                for &id in states {
                    targets.extend(self.arena.derive(id, lo, &mut self.meter)?);
                }
                targets.sort_unstable();
                targets.dedup();
                negative.push(targets);
            }
            let letter = CodePoint::new(lo).expect("a local alphabet minterm");
            for positive in choices {
                self.meter
                    .charge_many(negative.iter().map(Vec::len).sum())?;
                let tuple = Tuple {
                    positive,
                    negative: negative.clone(),
                };
                if let Some(target) = self.intern(tuple, Some((index, letter)))? {
                    self.meter.builder.add_labelled(
                        NfaStateId::from_index(idx_u32(index)),
                        lo,
                        hi,
                        NfaStateId::from_index(idx_u32(target)),
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Finds a first witness or exhausts the graph; materialization keeps every accepting path.
    fn run(self, components: Vec<(Vec<Id>, bool)>) -> Result<MembershipSearch, NfaError> {
        self.run_certified(components, false).map(|result| result.0)
    }

    fn run_certified(
        mut self,
        components: Vec<(Vec<Id>, bool)>,
        certify: bool,
    ) -> Result<(MembershipSearch, Usage), NfaError> {
        self.meter
            .charge_many(components.iter().map(|(xs, _)| xs.len()).sum())?;
        let originals = if certify {
            components.clone()
        } else {
            Vec::new()
        };
        let mut positives = vec![Vec::new()];
        let mut negatives = Vec::new();
        for (states, positive) in components {
            if positive {
                let mut next = Vec::new();
                for prefix in positives {
                    for &state in &states {
                        self.meter.charge()?;
                        self.meter.charge_many(prefix.len())?;
                        let mut tuple = prefix.clone();
                        tuple.push(state);
                        next.push(tuple);
                    }
                }
                positives = next;
            } else {
                negatives.push(states);
            }
        }
        for positive in positives {
            if let Some(index) = self.intern(
                Tuple {
                    positive,
                    negative: negatives.clone(),
                },
                None,
            )? {
                self.meter
                    .builder
                    .set_start(NfaStateId::from_index(idx_u32(index)))?;
            }
        }
        let mut witness = None;
        while let Some(index) = self.queue.pop_front() {
            self.meter.charge()?;
            if !self.active[index] {
                continue;
            }
            let tuple = self.tuples[index].clone();
            if self.accepting(&tuple)? {
                self.meter
                    .builder
                    .set_accepting(NfaStateId::from_index(idx_u32(index)))?;
                if !self.materialize {
                    witness = Some(self.word(index)?);
                    break;
                }
            }
            self.successors(index, &tuple)?;
        }
        let producer = self.meter.work;
        let mut emission = 0;
        let certificate = if certify && witness.is_none() {
            let mut meter = Meter::new(
                NfaBudget::new(1, 0, certificate_allowance(producer)?),
                self.meter.control,
            )?;
            let mut members = Vec::new();
            for (tuple, active) in self.tuples.iter().zip(&self.active) {
                meter.charge_many(
                    tuple.positive.len() + tuple.negative.iter().map(Vec::len).sum::<usize>(),
                )?;
                if *active {
                    members.push(tuple.clone());
                }
            }
            let certificate = self.arena.evidence(originals, members, &mut meter)?;
            emission = meter.work;
            Some(certificate)
        } else {
            None
        };
        let usage = Usage { producer, emission };
        Ok(((witness, self.meter.builder.freeze()?, certificate), usage))
    }
}

fn search<'a>(arena: Arena, meter: Meter<'a>, materialize: bool) -> Search<'a> {
    Search {
        arena,
        meter,
        materialize,
        tuples: Vec::new(),
        index: FxHashMap::default(),
        minimal: FxHashMap::default(),
        active: Vec::new(),
        parents: Vec::new(),
        queue: VecDeque::new(),
    }
}

type MembershipSearch = (Option<Vec<CodePoint>>, Nfa, Option<Certificate>);

#[derive(Clone, Copy, Debug)]
/// Per-call work accounting stays outside the untrusted closure payload.
pub(super) struct Usage {
    pub(super) producer: u64,
    pub(super) emission: u64,
}

impl Usage {
    pub(super) fn remaining(self) -> Result<u64, NfaError> {
        certificate_allowance(self.producer)?
            .checked_sub(self.emission)
            .ok_or(NfaError::Incomplete {
                operation: crate::engine::nfa::NfaOperation::Build,
                bound: crate::engine::nfa::NfaBound::Work,
            })
    }
}

/// Factors top-level conjunctions and negations while leaving nested Boolean syntax to derivatives.
pub(super) fn memberships(
    system: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
    materialize: bool,
) -> Result<MembershipSearch, NfaError> {
    memberships_measured(system, variable, budget, control, materialize).map(|result| result.0)
}

/// Returns producer-local work accounting alongside the complete membership search result.
pub(super) fn memberships_measured(
    system: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
    materialize: bool,
) -> Result<(MembershipSearch, Usage), NfaError> {
    let roots: Vec<_> = system
        .memberships
        .iter()
        .filter(|m| m.var == variable)
        .map(|m| (&m.expr, m.positive))
        .collect();
    roots_measured(&roots, budget, control, materialize)
}

/// Searches signed expressions without assigning them an original assertion context.
pub(super) fn roots_measured(
    roots: &[(&RegExpr, bool)],
    budget: NfaBudget,
    control: &CheckControl,
    materialize: bool,
) -> Result<(MembershipSearch, Usage), NfaError> {
    let mut meter = Meter::new(budget, control)?;
    let mut arena = Arena::new();
    let mut components = Vec::new();
    for &(expr, positive) in roots {
        let mut pending = vec![(expr, positive)];
        while let Some((expr, positive)) = pending.pop() {
            meter.charge()?;
            match (expr, positive) {
                (RegExpr::Comp(inner), sign) => pending.push((inner, !sign)),
                (RegExpr::Inter { e0, e1 }, true) => {
                    pending.push((e1, true));
                    pending.push((e0, true));
                }
                (RegExpr::Union { e0, e1 }, false) => {
                    pending.push((e1, false));
                    pending.push((e0, false));
                }
                (RegExpr::Diff { e0, e1 }, true) => {
                    pending.push((e1, false));
                    pending.push((e0, true));
                }
                _ => {
                    let root = arena.import(expr, &mut meter)?;
                    components.push((vec![root], positive));
                }
            }
        }
    }
    search(arena, meter, materialize).run_certified(components, !materialize)
}

/// Only independently accepted closure evidence permits an empty membership decision.
pub(crate) enum MembershipDecision {
    Word(Vec<CodePoint>),
    Empty(super::stab_cert::Checked),
    Refused(super::stab_cert::Failure),
}

/// A failed closure check cannot become a membership contradiction.
pub(crate) fn checked_membership_word(
    system: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<MembershipDecision, NfaError> {
    let ((word, _, certificate), usage) =
        memberships_measured(system, variable, budget, control, false)?;
    let allowance = usage.remaining()?;
    check_membership_with_allowance(
        system,
        variable,
        word,
        certificate,
        budget,
        control,
        Some(allowance),
    )
}

/// Searches `produced` for a word or a closure, then checks a closure against
/// the memberships of `checking` alone, under the producer-funded allowance.
pub(super) fn checked_membership_against(
    produced: &System,
    checking: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<MembershipDecision, NfaError> {
    let ((word, _, certificate), usage) =
        memberships_measured(produced, variable, budget, control, false)?;
    let allowance = usage.remaining()?;
    check_membership_with_allowance(
        checking,
        variable,
        word,
        certificate,
        budget,
        control,
        Some(allowance),
    )
}

/// Preserves construction stops and certificate refusals as separate outcomes.
pub(super) fn check_membership_result(
    system: &System,
    variable: u32,
    word: Option<Vec<CodePoint>>,
    certificate: Option<Certificate>,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<MembershipDecision, NfaError> {
    check_membership_with_allowance(system, variable, word, certificate, budget, control, None)
}

fn check_membership_with_allowance(
    system: &System,
    variable: u32,
    word: Option<Vec<CodePoint>>,
    certificate: Option<Certificate>,
    budget: NfaBudget,
    control: &CheckControl,
    allowance: Option<u64>,
) -> Result<MembershipDecision, NfaError> {
    if let Some(word) = word {
        return Ok(MembershipDecision::Word(word));
    }
    let Some(certificate) = certificate else {
        return Ok(MembershipDecision::Refused(
            super::stab_cert::Failure::Payload,
        ));
    };
    match super::stab_cert::verify_with_allowance(
        system,
        variable,
        certificate,
        budget,
        control,
        allowance,
    ) {
        Ok(checked) => Ok(MembershipDecision::Empty(checked)),
        Err(super::stab_cert::Error::Refused(reason)) => Ok(MembershipDecision::Refused(reason)),
        Err(super::stab_cert::Error::Construction(NfaError::Incomplete { operation, bound })) => {
            Ok(MembershipDecision::Refused(
                super::stab_cert::Failure::Budget { operation, bound },
            ))
        }
        Err(super::stab_cert::Error::Construction(error)) => Err(error),
    }
}

/// One search decides the conjunction, including Boolean operators nested in a regex.
pub(crate) fn membership_word(
    system: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    memberships(system, variable, budget, control, false).map(|result| result.0)
}

/// Refinement needs the full language, so this construction disables subsumption.
pub(crate) fn membership_language(
    system: &System,
    variable: u32,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Nfa, NfaError> {
    memberships(system, variable, budget, control, true).map(|result| result.1)
}

/// Inclusion uses epsilon-closed right-hand state sets without a complement DFA.
pub(crate) fn difference_word(
    a: &Nfa,
    b: &Nfa,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    product_word(&[(a.clone(), true), (b.clone(), false)], budget, control)
}

fn product_word(
    languages: &[(Nfa, bool)],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<CodePoint>>, NfaError> {
    let mut meter = Meter::new(budget, control)?;
    let mut arena = Arena::new();
    let mut components = Vec::new();
    for (nfa, positive) in languages {
        components.push((arena.nfa(nfa, &mut meter)?, *positive));
    }
    search(arena, meter, false)
        .run(components)
        .map(|result| result.0)
}

#[cfg(test)]
use crate::engine::nfa::boolean::determinize;
#[cfg(test)]
#[path = "stab_lazy_tests.rs"]
mod tests;
