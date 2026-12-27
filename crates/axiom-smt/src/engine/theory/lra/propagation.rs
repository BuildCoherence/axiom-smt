use super::*;
use crate::certify::real_arithmetic::RealArithmeticEvidence;
use crate::check_control::{CheckControl, StopReason};
#[cfg(test)]
use crate::engine::lra::atoms::table::AtomTable;
use crate::engine::lra::atoms::table::Bound;
use crate::engine::lra::tableau::Side;
use crate::engine::theory::causal;
use crate::engine::theory::{TheoryWitnessEvidence, TheoryWitnessRecord};

pub(super) const REASON_TAG: u32 = 1 << 30;
const MAX_FORM_TERMS: usize = 64;
const MAX_COEFFICIENT_BITS: u64 = 4096;
const OPTIONAL_WORK: usize = 16_000_000;
const MAX_LIVE_REASONS: usize = 65_536;

pub(in crate::engine::theory) fn is_propagation_key(key: ExplanationKey) -> bool {
    key.0 & (REASON_TAG | (1 << 31)) == REASON_TAG
}

struct Reason {
    key: ExplanationKey,
    target: Lit,
    antecedents: Vec<Lit>,
    evidence: Option<RealArithmeticEvidence>,
}

pub(super) struct Proposal {
    pub(super) target: Literal,
    pub(super) premises: Vec<(u32, ExactRational)>,
}

pub(in crate::engine::theory) struct BoundPropagation {
    indexed: usize,
    by_variable: FxHashMap<u32, Vec<u32>>,
    by_literal: FxHashMap<u32, Vec<u32>>,
    cursor: usize,
    allowance: usize,
    remaining: usize,
    /// Backtracks of at least one level, a count of the search's conflicts.
    backjumps: usize,
    /// Whether the allowance may renew: decided at the first callback.
    renewable: Option<bool>,
    issued: u32,
    reasons: Vec<Reason>,
    by_key: FxHashMap<ExplanationKey, usize>,
    marks: Vec<usize>,
}

fn supported(bound: &Bound) -> bool {
    bound.terms.len() <= MAX_FORM_TERMS
        && bound.value.significant_bits() <= MAX_COEFFICIENT_BITS
        && bound
            .terms
            .iter()
            .all(|(_, coefficient)| coefficient.significant_bits() <= MAX_COEFFICIENT_BITS)
}

fn contradicts(left: &Bound, right: &Bound) -> bool {
    if left.variable != right.variable || left.side == right.side {
        return false;
    }
    let (upper, lower) = if left.side == Side::Upper {
        (left, right)
    } else {
        (right, left)
    };
    #[cfg(all(test, feature = "certify"))]
    if test_fault::INCLUSIVE_ENDPOINT.with(std::cell::Cell::get) {
        return upper.value <= lower.value;
    }
    upper.value < lower.value || (upper.value == lower.value && (upper.strict || lower.strict))
}

#[cfg(all(test, feature = "certify"))]
pub(super) mod test_fault {
    use std::cell::Cell;

    thread_local! {
        pub(super) static INCLUSIVE_ENDPOINT: Cell<bool> = const { Cell::new(false) };
    }

    pub(crate) struct InclusiveEndpoint(bool);

    impl Drop for InclusiveEndpoint {
        fn drop(&mut self) {
            INCLUSIVE_ENDPOINT.with(|enabled| enabled.set(self.0));
        }
    }

    pub(crate) fn inclusive_endpoint() -> InclusiveEndpoint {
        InclusiveEndpoint(INCLUSIVE_ENDPOINT.with(|enabled| enabled.replace(true)))
    }
}

impl BoundPropagation {
    fn new() -> Self {
        #[cfg(test)]
        let allowance = super::join::policy_test::optional_work().min(OPTIONAL_WORK);
        #[cfg(not(test))]
        let allowance = OPTIONAL_WORK;
        Self {
            indexed: 0,
            by_variable: FxHashMap::default(),
            by_literal: FxHashMap::default(),
            cursor: 0,
            allowance,
            remaining: allowance,
            backjumps: 0,
            renewable: None,
            issued: 0,
            reasons: Vec::new(),
            by_key: FxHashMap::default(),
            marks: Vec::new(),
        }
    }

    fn spend(remaining: &mut usize, work: usize, control: &CheckControl) -> bool {
        if work > *remaining {
            *remaining = 0;
            return false;
        }
        *remaining -= work;
        control.account_work(work);
        true
    }

    fn available(&self) -> usize {
        // Popping reclaims payloads, but keys must never alias a discarded reason.
        (MAX_LIVE_REASONS - self.reasons.len()).min((REASON_TAG - self.issued) as usize)
    }

    fn proposals(
        &mut self,
        solver: &AtomSolver,
        control: &CheckControl,
    ) -> Result<Vec<Proposal>, StopReason> {
        let available = self.available();
        if available == 0 {
            return Ok(Vec::new());
        }
        let table = solver.table();
        while self.indexed < table.bound_count() {
            control.poll()?;
            let tag = u32::try_from(self.indexed).expect("bound capacity");
            let bound = table.bound(tag).expect("indexed bound");
            if !Self::spend(&mut self.remaining, bound.terms.len() + 1, control) {
                return Ok(Vec::new());
            }
            self.indexed += 1;
            if supported(bound) {
                if let Some(variable) = bound.variable {
                    self.by_variable.entry(variable).or_default().push(tag);
                }
                self.by_literal
                    .entry(bound.literal.0)
                    .or_default()
                    .push(tag);
            }
        }
        let mut proposals = Vec::new();
        let mut targets = BTreeSet::new();
        while self.cursor < solver.assertion_order().len() {
            let literal = solver.assertion_order()[self.cursor];
            self.cursor += 1;
            let Some(tags) = self.by_literal.get(&literal.0) else {
                continue;
            };
            for &tag in tags {
                let premise = table.bound(tag).expect("premise bound");
                let Some(variable) = premise.variable else {
                    continue;
                };
                for &other in &self.by_variable[&variable] {
                    control.poll()?;
                    if !Self::spend(&mut self.remaining, 1, control) {
                        return Ok(proposals);
                    }
                    let negated = table.bound(other).expect("target bound");
                    let target = negated.literal.complement();
                    if target != literal
                        && !solver.asserted().contains(&target)
                        && contradicts(premise, negated)
                        && targets.insert(target)
                    {
                        proposals.push(Proposal {
                            target,
                            premises: vec![(tag, rational(1)), (other, rational(1))],
                        });
                        if proposals.len() == available {
                            return Ok(proposals);
                        }
                    }
                }
            }
        }
        Ok(proposals)
    }

    fn insert(
        &mut self,
        target: Lit,
        antecedents: Vec<Lit>,
        evidence: Option<RealArithmeticEvidence>,
    ) -> ExplanationKey {
        assert!(self.available() > 0);
        let key = ExplanationKey(REASON_TAG | self.issued);
        self.issued += 1;
        self.by_key.insert(key, self.reasons.len());
        self.reasons.push(Reason {
            key,
            target,
            antecedents,
            evidence,
        });
        key
    }

    pub(super) fn explain(&self, key: ExplanationKey, out: &mut Vec<Lit>) {
        let reason = &self.reasons[*self
            .by_key
            .get(&key)
            .expect("live bound propagation reason")];
        out.extend_from_slice(&reason.antecedents);
    }

    pub(in crate::engine::theory) fn witness(
        &self,
        owner: PluginId,
        binding: Rc<causal::Binding>,
        clause: &[Lit],
    ) -> Option<TheoryWitnessRecord> {
        let reason = self.reasons.get(*self.by_key.get(&binding.reason)?)?;
        let emitted: Vec<_> = std::iter::once(reason.target)
            .chain(reason.antecedents.iter().map(|&lit| !lit))
            .collect();
        if !binding.matches(owner, reason.key, &emitted) {
            return None;
        }
        let record = TheoryWitnessRecord {
            owner,
            explanation: Some(reason.key),
            emitted_clause: emitted.clone(),
            clause: emitted,
            permutation: (0..reason.antecedents.len() + 1).collect(),
            evidence: TheoryWitnessEvidence::ArithmeticPropagation {
                evidence: Box::new(reason.evidence.as_ref()?.clone()),
                binding,
                target: reason.target,
            },
        };
        record.for_consumption(clause)
    }

    pub(super) fn push(&mut self) {
        self.marks.push(self.reasons.len());
    }

    pub(super) fn pop(&mut self, count: usize, assertions: usize) {
        if count == 0 {
            return;
        }
        self.backjumps += 1;
        let keep = self.marks.len() - count;
        for reason in self.reasons.drain(self.marks[keep]..) {
            assert!(self.by_key.remove(&reason.key).is_some());
        }
        self.marks.truncate(keep);
        self.cursor = self.cursor.min(assertions);
    }
}

impl LraPlugin {
    pub(super) fn enable_checked_bound_propagation(&mut self) {
        assert!(self.checked.is_some());
        assert_eq!(self.solver.levels(), 0);
        self.enable_bound_propagation();
    }

    pub(super) fn enable_bound_propagation(&mut self) {
        assert_eq!(self.solver.levels(), 0);
        if self.propagation.is_none() {
            self.propagation = Some(Box::new(BoundPropagation::new()));
        }
    }

    pub(super) fn propagate_registered_bounds(
        &mut self,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Option<PluginCheck> {
        let mut state = self.propagation.take()?;
        let result = self.propagate_registered_bounds_active(&mut state, cx);
        self.propagation = Some(state);
        result
    }

    fn propagate_registered_bounds_active(
        &mut self,
        state: &mut BoundPropagation,
        cx: &mut PluginCtx<'_, '_>,
    ) -> Option<PluginCheck> {
        // One allowance serves the whole search, except over a difference graph without equality atoms while
        // arithmetic conflicts make up at least two fifths of the backjumps: there path propagation is what the search
        // converges by, and the allowance renews at each callback. Z3 gates difference-logic propagation by the same
        // proportion (`ARITH_PROP_PROPORTIONAL`, threshold 0.4). Equality atoms come from array and function lowering,
        // whose searches the renewed path searches slow more than they shorten.
        let renewable = *state.renewable.get_or_insert_with(|| {
            self.solver.uses_difference() && !self.solver.table().has_equality_atoms()
        });
        if renewable && 5 * self.cost.conflicts >= 2 * state.backjumps {
            state.remaining = state.allowance;
        }
        if state.available() == 0 || state.remaining == 0 {
            return None;
        }
        let proposed = if self.solver.uses_difference() {
            self.solver
                .path_propagation_conflicts(cx.check_control(), &mut state.remaining)
                .map(|proposals| {
                    proposals
                        .into_iter()
                        .map(|(target, conflict)| Proposal {
                            target,
                            premises: conflict.premises,
                        })
                        .collect()
                })
        } else {
            state.proposals(&self.solver, cx.check_control())
        };
        let proposals = match proposed {
            Ok(proposals) => proposals,
            Err(reason) => return Some(self.certificate_stop(reason)),
        };
        let mut progress = false;
        for proposal in proposals {
            if state.available() == 0 {
                break;
            }
            let Some(&positive) = self.physical.get(&proposal.target.atom()) else {
                continue;
            };
            let target = if proposal.target.positive() {
                positive
            } else {
                !positive
            };
            if cx.value(target).is_true() {
                continue;
            }
            let mut antecedents = Vec::new();
            let mut cost = 1;
            for (tag, _) in &proposal.premises {
                let bound = self.solver.table().bound(*tag).expect("proposal bound");
                cost += 1 + usize::try_from(bound.value.significant_bits() / 64).unwrap();
                cost += bound
                    .terms
                    .iter()
                    .map(|(_, coefficient)| {
                        1 + usize::try_from(coefficient.significant_bits() / 64).unwrap()
                    })
                    .sum::<usize>();
                if bound.literal != proposal.target.complement() {
                    assert!(self.solver.asserted().contains(&bound.literal));
                    let premise = self.physical(bound.literal);
                    assert!(cx.value(premise).is_true());
                    if !antecedents.contains(&premise) {
                        antecedents.push(premise);
                    }
                }
            }
            assert!(!antecedents.contains(&target) && !antecedents.contains(&!target));
            if !BoundPropagation::spend(&mut state.remaining, cost, cx.check_control()) {
                break;
            }
            let physical: Vec<_> = std::iter::once(target)
                .chain(antecedents.iter().map(|&lit| !lit))
                .collect();
            let evidence = if let Some(mut checked) = self.checked.take() {
                let evidence =
                    checked.propagation(self, proposal.target, &proposal.premises, &physical);
                self.checked = Some(checked);
                match evidence {
                    Ok(evidence) => Some(evidence),
                    Err(reason) => return Some(self.certificate_stop(reason)),
                }
            } else {
                None
            };
            #[cfg(test)]
            if crate::engine::recompute_switch::gate_farkas_recheck() {
                recheck_proposal(self.solver.table(), &proposal);
            }
            let key = state.insert(target, antecedents, evidence);
            cx.propagate(target, key);
            progress = true;
        }
        progress.then_some(PluginCheck::Progress)
    }
}

#[cfg(test)]
fn recheck_proposal(table: &AtomTable, proposal: &Proposal) {
    let mut fresh = AtomTable::new(table.problem_variables()).unwrap();
    // An integer table's bounds hold over the integers; the recheck reads them the same way.
    if table.rounds_integer_bounds() {
        fresh.round_integer_bounds();
    }
    for atom in 0..table.atom_count() {
        let literal = Literal(u32::try_from(atom).unwrap() * 2);
        assert_eq!(
            fresh
                .intern_normalized(table.normalized(literal).unwrap())
                .unwrap(),
            literal
        );
    }
    let mut solver = AtomSolver::new(fresh);
    let mut literals = BTreeSet::new();
    for (tag, _) in &proposal.premises {
        literals.insert(table.bound(*tag).unwrap().literal);
    }
    for literal in literals {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver
        .check(
            &CheckControl::new(&crate::query::CheckLimits::default()),
            10_000,
        )
        .unwrap()
    else {
        panic!("propagation premises and negated target must be inconsistent");
    };
    assert!(crate::engine::lra::atoms::tests::accepts(
        &solver,
        &explanation
    ));
}

#[cfg(test)]
mod tests;
