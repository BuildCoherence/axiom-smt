use super::super::lowering::{
    polynomial_inequality_candidate, positive_sum_candidate, PolynomialInequalitySearch,
    PositiveSumSearch,
};
use super::interval::{Rule, State, Step};
use super::*;

// A failed contraction attempt must leave the existing refinement budget available.
const WORK: usize = 2_000_000;
const ROUNDS: usize = 32;
const MODULI: [u32; 7] = [2, 3, 4, 5, 8, 9, 16];
const SEED_WORK: usize = WORK / 16;

const MAX_SPLIT_DEPTH: usize = 10;
const MAX_SPLIT_CANDIDATES: usize = 6;
const MAX_SPLIT_WORK: usize = WORK / 16;

fn apply(
    node: u32,
    rule: Rule,
    state: &mut State<'_>,
    proof: &mut Vec<Step>,
    control: &CheckControl,
) -> Option<bool> {
    control.poll().ok()?;
    let Some(step) = state.propose(node, rule) else {
        return Some(false);
    };
    let contradiction = state.apply(&step)?;
    proof.push(step);
    Some(contradiction)
}

pub(super) fn propose(original: &Originals, control: &CheckControl) -> Option<Vec<Step>> {
    let mut state = State::new_intervals(&original.nodes, &original.roots, control)?;
    let mut proof = Vec::new();
    for (position, root) in original.roots.iter().enumerate() {
        if apply(
            root.node,
            Rule::Assertion(position),
            &mut state,
            &mut proof,
            control,
        )? {
            return Some(proof);
        }
    }
    let mut seed_work = 0usize;
    for (id, node) in original.nodes.iter().enumerate() {
        if id.is_multiple_of(256) {
            control.poll().ok()?;
        }
        if matches!(
            node.kind,
            K::RealNumeral | K::IntNumeral | K::BoolLiteral(_)
        ) {
            seed_work = seed_work.saturating_add(8);
        } else if node.sort == RealSort::Boolean {
            let arity = node.args.len();
            seed_work = seed_work.saturating_add(
                arity
                    .saturating_mul(arity)
                    .saturating_mul(4)
                    .saturating_add(arity.saturating_mul(8))
                    .saturating_add(8),
            );
        }
        if seed_work > SEED_WORK {
            break;
        }
    }
    if seed_work <= SEED_WORK {
        for (id, node) in original.nodes.iter().enumerate() {
            if id.is_multiple_of(256) {
                control.poll().ok()?;
            }
            if matches!(
                node.kind,
                K::RealNumeral | K::IntNumeral | K::BoolLiteral(_)
            ) && apply(id as u32, Rule::Forward, &mut state, &mut proof, control)?
            {
                return Some(proof);
            }
        }
        for (id, node) in original.nodes.iter().enumerate().rev() {
            if id.is_multiple_of(256) {
                control.poll().ok()?;
            }
            if node.sort == RealSort::Boolean {
                for slot in 0..node.args.len() {
                    if apply(
                        id as u32,
                        Rule::Backward(slot),
                        &mut state,
                        &mut proof,
                        control,
                    )? {
                        return Some(proof);
                    }
                }
            }
        }
    }
    for (id, _) in original.nodes.iter().enumerate() {
        if apply(id as u32, Rule::Forward, &mut state, &mut proof, control)? {
            return Some(proof);
        }
    }
    state.prepare_polynomials()?;
    if run_rounds(&mut state, original, &mut proof, control)? {
        return Some(proof);
    }
    // A failed split search must leave most of the caller's work for the stages after this
    // proposal, so cap it at a quarter of the tightest remaining allowance.
    let split_work = control
        .work_remaining()
        .map_or(MAX_SPLIT_WORK, |remaining| remaining / 4)
        .min(MAX_SPLIT_WORK);
    if split_work < 32 {
        return None;
    }
    let split_control = control.within_work(split_work);
    let mut state = state.with_control(&split_control);
    let mut rest = search_splits(&mut state, original, &split_control, 0)?;
    proof.append(&mut rest);
    Some(proof)
}

/// Propagate until refuted (`Some(true)`) or stalled (`Some(false)`).
/// `None` means the work budget ran out.
fn run_rounds(
    state: &mut State,
    original: &Originals,
    proof: &mut Vec<Step>,
    control: &CheckControl,
) -> Option<bool> {
    let mut eliminated = std::collections::BTreeSet::new();
    let mut definitions = std::collections::BTreeSet::new();
    let mut positive_sum = PositiveSumSearch::default();
    let mut polynomial_inequality = PolynomialInequalitySearch::default();
    for _ in 0..ROUNDS {
        let before = proof.len();
        for (equation, variable) in state.equations() {
            if !eliminated.insert(variable) {
                continue;
            }
            definitions.insert(equation);
            for id in 0..original.nodes.len() {
                if definitions.contains(&(id as u32)) {
                    continue;
                }
                apply(
                    id as u32,
                    Rule::Substitute { equation, variable },
                    state,
                    proof,
                    control,
                )?;
            }
        }
        for (id, _) in original.nodes.iter().enumerate() {
            if apply(id as u32, Rule::Forward, state, proof, control)? {
                return Some(true);
            }
            if apply(id as u32, Rule::Polynomial, state, proof, control)? {
                return Some(true);
            }
            if apply(id as u32, Rule::Univariate, state, proof, control)? {
                return Some(true);
            }
            if original.nodes[id].sort == RealSort::Boolean {
                for modulus in MODULI {
                    if apply(id as u32, Rule::Modular(modulus), state, proof, control)? {
                        return Some(true);
                    }
                }
            }
        }
        for (id, node) in original.nodes.iter().enumerate().rev() {
            for slot in 0..node.args.len() {
                if apply(id as u32, Rule::Backward(slot), state, proof, control)? {
                    return Some(true);
                }
            }
            if node.sort == RealSort::Boolean {
                for variable in state.polynomial_variables(id) {
                    if apply(
                        id as u32,
                        Rule::PolynomialBound(variable),
                        state,
                        proof,
                        control,
                    )? {
                        return Some(true);
                    }
                }
            }
        }
        if proof.len() == before {
            if let Some((target, rule)) =
                positive_sum_candidate(&original.nodes, state, &mut positive_sum, control)
            {
                if apply(target, rule, state, proof, control)? {
                    return Some(true);
                }
            }
        }
        if proof.len() == before {
            if let Some((target, rule)) = polynomial_inequality_candidate(
                &original.nodes,
                state,
                &mut polynomial_inequality,
                control,
            ) {
                if apply(target, rule, state, proof, control)? {
                    return Some(true);
                }
            }
        }
        if proof.len() == before {
            break;
        }
    }
    Some(false)
}

fn branch_proof(
    state: &mut State,
    original: &Originals,
    control: &CheckControl,
    depth: usize,
) -> Option<Vec<Step>> {
    let mut proof = Vec::new();
    if run_rounds(state, original, &mut proof, control)? {
        return Some(proof);
    }
    let mut rest = search_splits(state, original, control, depth)?;
    proof.append(&mut rest);
    Some(proof)
}

fn search_splits(
    state: &mut State,
    original: &Originals,
    control: &CheckControl,
    depth: usize,
) -> Option<Vec<Step>> {
    if depth >= MAX_SPLIT_DEPTH {
        return None;
    }
    control.account_work(original.nodes.len());
    control.poll().ok()?;
    for (node, midpoint) in state.split_candidates(MAX_SPLIT_CANDIDATES) {
        let (low_interval, high_interval) = state.split_intervals(node, &midpoint);
        control.account_work(original.nodes.len().saturating_mul(2));
        control.poll().ok()?;
        let mut low = state.clone();
        if !low.restrict(node, low_interval) {
            continue;
        }
        let mut high = state.clone();
        if !high.restrict(node, high_interval) {
            continue;
        }
        let Some(low_proof) = branch_proof(&mut low, original, control, depth + 1) else {
            if control.poll().is_err() {
                return None;
            }
            continue;
        };
        let Some(high_proof) = branch_proof(&mut high, original, control, depth + 1) else {
            if control.poll().is_err() {
                return None;
            }
            continue;
        };
        let value = state.domain_clone(node)?;
        return Some(vec![Step::split(
            node, midpoint, low_proof, high_proof, value,
        )]);
    }
    None
}

pub(in crate::elaboration::real_syntax) fn refutes(
    source: &mut super::super::lowering::NonlinearSource,
    original: &Originals,
    control: &CheckControl,
) -> bool {
    let producer = control.within_work(WORK);
    let Some(proof) = propose(original, &producer) else {
        return false;
    };
    let replay = control.within_work(WORK);
    let ok = source.check_interval_proof(original, &proof, &replay);
    ok && control.poll().is_ok()
}

#[cfg(test)]
#[path = "../nonlinear_interval_proposal_tests.rs"]
mod tests;
