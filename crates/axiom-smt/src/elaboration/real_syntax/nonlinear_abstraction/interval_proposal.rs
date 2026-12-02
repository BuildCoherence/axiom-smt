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

pub(super) fn propose(original: &Originals, control: &CheckControl) -> Option<Vec<Step>> {
    let mut state = State::new_intervals(&original.nodes, &original.roots, control)?;
    let mut proof = Vec::new();
    let mut eliminated = std::collections::BTreeSet::new();
    let mut definitions = std::collections::BTreeSet::new();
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
                    &mut state,
                    &mut proof,
                    control,
                )?;
            }
        }
        for (id, _) in original.nodes.iter().enumerate() {
            if apply(id as u32, Rule::Forward, &mut state, &mut proof, control)? {
                return Some(proof);
            }
            if apply(id as u32, Rule::Polynomial, &mut state, &mut proof, control)? {
                return Some(proof);
            }
            if apply(id as u32, Rule::Univariate, &mut state, &mut proof, control)? {
                return Some(proof);
            }
            if original.nodes[id].sort == RealSort::Boolean {
                for modulus in MODULI {
                    if apply(
                        id as u32,
                        Rule::Modular(modulus),
                        &mut state,
                        &mut proof,
                        control,
                    )? {
                        return Some(proof);
                    }
                }
            }
        }
        for (id, node) in original.nodes.iter().enumerate().rev() {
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
            if node.sort == RealSort::Boolean {
                for variable in state.polynomial_variables(id) {
                    if apply(
                        id as u32,
                        Rule::PolynomialBound(variable),
                        &mut state,
                        &mut proof,
                        control,
                    )? {
                        return Some(proof);
                    }
                }
            }
        }
        if proof.len() == before {
            if let Some((target, rule)) =
                positive_sum_candidate(&original.nodes, &state, &mut positive_sum, control)
            {
                if apply(target, rule, &mut state, &mut proof, control)? {
                    return Some(proof);
                }
            }
        }
        if proof.len() == before {
            if let Some((target, rule)) = polynomial_inequality_candidate(
                &original.nodes,
                &state,
                &mut polynomial_inequality,
                control,
            ) {
                if apply(target, rule, &mut state, &mut proof, control)? {
                    return Some(proof);
                }
            }
        }
        if proof.len() == before {
            break;
        }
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
    source.check_interval_proof(original, &proof, &replay) && control.poll().is_ok()
}

#[cfg(test)]
#[path = "../nonlinear_interval_proposal_tests.rs"]
mod tests;
