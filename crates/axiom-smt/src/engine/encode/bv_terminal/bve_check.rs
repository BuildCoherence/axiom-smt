use super::*;
use crate::certify::{
    AcceptedClauseId, AcceptedStepId, AtomRef, CertificateBuilderDeclaration,
    CertificateCheckerDeclaration, CertificateOutcome, CertificateRule, Literal, ScopeId,
};

pub(super) struct CheckedPlan<'a> {
    plan: &'a sat::bve::Plan,
}

impl<'a> CheckedPlan<'a> {
    pub(super) fn plan(&self) -> &'a sat::bve::Plan {
        self.plan
    }
}

#[cfg(test)]
#[derive(Clone, Copy)]
pub(super) enum Fault {
    MissingHint,
}

struct Prefix<'a> {
    builder: CertificateBuilderDeclaration,
    checker: CertificateCheckerDeclaration<'a>,
    control: &'a CheckControl,
}

impl<'a> Prefix<'a> {
    fn new(input: &'a BooleanInput, control: &'a CheckControl) -> Result<Self, Reason> {
        let builder =
            CertificateBuilderDeclaration::new(&input.snapshot).map_err(|_| rejected())?;
        let checker = CertificateCheckerDeclaration::new(
            &input.snapshot,
            builder.binding().clone(),
            UnsatEvidenceLevel::Full,
        )
        .map_err(failed)?;
        let mut prefix = Self {
            builder,
            checker,
            control,
        };
        poll(control)?;
        let aliases = input.negative.iter().flatten().count();
        prefix
            .checker
            .reserve_sat_bindings(input.atoms.len() + aliases)
            .map_err(|_| memory_stop(control))?;
        for (variable, &atom) in input.atoms.iter().enumerate() {
            poll(control)?;
            let term = if input.snapshot.contains_term(atom) {
                TermRef::Original(atom)
            } else {
                let (id, step) = prefix.builder.fresh_term(
                    input.snapshot.bool_sort(),
                    Operator::Apply(input.declarations[variable]),
                    Box::new([]),
                );
                prefix.submit(step)?;
                TermRef::Fresh(id)
            };
            let step = prefix.builder.step(CertificateRule::SatAtom {
                variable: variable as u32,
                term,
            });
            prefix.submit(step)?;
            if let Some(negative) = input.negative[variable] {
                let step = prefix.builder.step(CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(negative),
                    literal: Var(variable as u32).neg().into(),
                });
                prefix.submit(step)?;
            }
        }
        Ok(prefix)
    }

    fn submit(&mut self, step: crate::certify::CertificateStep) -> Result<AcceptedStepId, Reason> {
        match self
            .checker
            .submit_ref_with_control(&step, self.control)
            .map_err(Reason::Stopped)?
        {
            CertificateOutcome::Accepted(handle) => Ok(handle),
            CertificateOutcome::Rejected(error) => Err(failed(error)),
            CertificateOutcome::Incomplete(reason) => Err(Reason::Certificate(
                TransientCertificateFailure::incomplete(reason),
            )),
        }
    }
}

fn failed(error: CertificateError) -> Reason {
    Reason::Certificate(TransientCertificateFailure::rejected(error))
}

fn reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), Reason> {
    poll(control)?;
    values
        .try_reserve(additional)
        .map_err(|_| memory_stop(control))
}

/// [`reserve`] of exactly `additional`, for a vector that becomes a boxed slice without
/// reallocating.
fn reserve_exact<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), Reason> {
    poll(control)?;
    values
        .try_reserve_exact(additional)
        .map_err(|_| memory_stop(control))
}

fn filled<T: Clone>(length: usize, value: T, control: &CheckControl) -> Result<Vec<T>, Reason> {
    let mut values = Vec::new();
    reserve(&mut values, length, control)?;
    values.resize(length, value);
    Ok(values)
}

fn copied<T: Copy>(source: &[T], control: &CheckControl) -> Result<Vec<T>, Reason> {
    let mut values = Vec::new();
    reserve_exact(&mut values, source.len(), control)?;
    values.extend_from_slice(source);
    Ok(values)
}

fn canonical(clause: &[Lit], variables: usize) -> bool {
    clause
        .iter()
        .all(|literal| literal.var().index() < variables)
        && clause.windows(2).all(|pair| pair[0] < pair[1])
}

fn tautological(clause: &[Lit]) -> bool {
    clause.windows(2).any(|pair| pair[0] == !pair[1])
}

fn update_counts(
    clause: &[Lit],
    counts: &mut [usize],
    add: bool,
    control: &CheckControl,
) -> Result<(), Reason> {
    let mut previous = None;
    for literal in clause {
        poll(control)?;
        let variable = literal.var().index();
        if previous == Some(variable) {
            continue;
        }
        previous = Some(variable);
        let count = counts.get_mut(variable).ok_or_else(rejected)?;
        *count = if add {
            count.checked_add(1)
        } else {
            count.checked_sub(1)
        }
        .ok_or_else(rejected)?;
    }
    Ok(())
}

#[cfg(test)]
fn resolvent(
    left: &[Lit],
    right: &[Lit],
    pivot: Var,
    control: &CheckControl,
) -> Result<Option<Vec<Lit>>, Reason> {
    let mut clause = Vec::new();
    Ok(resolve_into(left, right, pivot, control, &mut clause)?.then_some(clause))
}

/// Writes the resolvent of `left` and `right` on `pivot` into `clause`; false, leaving `clause`
/// unspecified, when the resolvent is tautological.
fn resolve_into(
    left: &[Lit],
    right: &[Lit],
    pivot: Var,
    control: &CheckControl,
    clause: &mut Vec<Lit>,
) -> Result<bool, Reason> {
    let positive = pivot.pos();
    let negative = pivot.neg();
    let signs = [
        left.binary_search(&positive).is_ok(),
        left.binary_search(&negative).is_ok(),
        right.binary_search(&positive).is_ok(),
        right.binary_search(&negative).is_ok(),
    ];
    if signs != [true, false, false, true] && signs != [false, true, true, false] {
        return Err(rejected());
    }
    let (shorter, longer) = if left.len() <= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    for &literal in shorter {
        poll(control)?;
        if literal.var() != pivot && longer.binary_search(&!literal).is_ok() {
            return Ok(false);
        }
    }
    if left.len() > sat::bve::MAX_RESOLVENT_WIDTH + 1
        || right.len() > sat::bve::MAX_RESOLVENT_WIDTH + 1
    {
        return Err(rejected());
    }
    clause.clear();
    reserve(clause, left.len() + right.len(), control)?;
    clause.extend(
        left.iter()
            .chain(right)
            .copied()
            .filter(|literal| literal.var() != pivot),
    );
    clause.sort_unstable();
    clause.dedup();
    if clause.len() > sat::bve::MAX_RESOLVENT_WIDTH {
        return Err(rejected());
    }
    Ok(true)
}

fn check_gate(
    plan: &sat::bve::Plan,
    live: &[bool],
    elimination: &sat::bve::Elimination,
    control: &CheckControl,
) -> Result<(), Reason> {
    let gate = &elimination.gate;
    if gate.is_empty() {
        return Ok(());
    }
    if !gate.windows(2).all(|pair| pair[0] < pair[1]) {
        return Err(rejected());
    }
    for &index in gate {
        poll(control)?;
        if live.get(index) != Some(&true) {
            return Err(rejected());
        }
    }
    let pivot = elimination.pivot;
    if gate.len() == 1 {
        let clause = &plan.clauses[gate[0]];
        return if clause.len() == 1 && clause[0].var() == pivot {
            Ok(())
        } else {
            Err(rejected())
        };
    }
    let mut long = gate
        .iter()
        .copied()
        .filter(|&index| plan.clauses[index].len() >= 3);
    let definition = long.next().ok_or_else(rejected)?;
    if long.next().is_some() {
        return Err(rejected());
    }
    let clause = &plan.clauses[definition];
    let mut pivots = clause.iter().filter(|literal| literal.var() == pivot);
    let &output = pivots.next().ok_or_else(rejected)?;
    if pivots.next().is_some()
        || gate.len() != clause.len()
        || clause.len() > sat::bve::MAX_RESOLVENT_WIDTH + 1
    {
        return Err(rejected());
    }
    for &literal in clause {
        poll(control)?;
        if literal == output {
            continue;
        }
        let mut binary = [!output, !literal];
        binary.sort_unstable();
        if !gate
            .iter()
            .any(|&index| plan.clauses[index].as_slice() == binary)
        {
            return Err(rejected());
        }
    }
    Ok(())
}

/// Buffers [`check_coverage`] reuses from one elimination to the next.
#[derive(Default)]
struct Coverage<'p> {
    positive_gate: Vec<usize>,
    negative_gate: Vec<usize>,
    positive_rest: Vec<usize>,
    negative_rest: Vec<usize>,
    added: Vec<&'p [Lit]>,
}

fn check_coverage<'p>(
    plan: &'p sat::bve::Plan,
    elimination: &sat::bve::Elimination,
    control: &CheckControl,
    coverage: &mut Coverage<'p>,
    clause: &mut Vec<Lit>,
) -> Result<(), Reason> {
    let Coverage {
        positive_gate,
        negative_gate,
        positive_rest,
        negative_rest,
        added,
    } = coverage;
    positive_gate.clear();
    negative_gate.clear();
    positive_rest.clear();
    negative_rest.clear();
    added.clear();
    for &index in &elimination.removed {
        poll(control)?;
        let positive = plan.clauses[index]
            .binary_search(&elimination.pivot.pos())
            .is_ok();
        let in_gate = elimination.gate.binary_search(&index).is_ok();
        let partition = match (positive, in_gate) {
            (true, true) => &mut *positive_gate,
            (false, true) => &mut *negative_gate,
            (true, false) => &mut *positive_rest,
            (false, false) => &mut *negative_rest,
        };
        reserve(partition, 1, control)?;
        partition.push(index);
    }
    reserve(added, elimination.added.len(), control)?;
    for &(index, _) in &elimination.added {
        poll(control)?;
        added.push(plan.clauses.get(index).ok_or_else(rejected)?.as_slice());
    }
    added.sort_unstable();
    added.dedup();
    let pairs = if elimination.gate.is_empty() {
        [
            (&*positive_rest, &*negative_rest),
            (&*positive_gate, &*negative_gate),
        ]
    } else {
        [
            (&*positive_gate, &*negative_rest),
            (&*positive_rest, &*negative_gate),
        ]
    };
    for (positive, negative) in pairs {
        for &left in positive {
            for &right in negative {
                poll(control)?;
                if resolve_into(
                    &plan.clauses[left],
                    &plan.clauses[right],
                    elimination.pivot,
                    control,
                    clause,
                )? && added.binary_search(&clause.as_slice()).is_err()
                {
                    return Err(rejected());
                }
            }
        }
    }
    Ok(())
}

pub(super) fn check<'p>(
    input: &BooleanInput,
    payload: &BitBlast<u32>,
    plan: &'p sat::bve::Plan,
    frozen: &[Var],
    control: &CheckControl,
) -> Result<CheckedPlan<'p>, Reason> {
    check_inner(
        input,
        payload,
        plan,
        frozen,
        control,
        #[cfg(test)]
        None,
    )
}

#[cfg(test)]
pub(super) fn check_with_fault<'p>(
    input: &BooleanInput,
    payload: &BitBlast<u32>,
    plan: &'p sat::bve::Plan,
    frozen: &[Var],
    control: &CheckControl,
    fault: Fault,
) -> Result<CheckedPlan<'p>, Reason> {
    check_inner(input, payload, plan, frozen, control, Some(fault))
}

fn check_inner<'p>(
    input: &BooleanInput,
    payload: &BitBlast<u32>,
    plan: &'p sat::bve::Plan,
    frozen: &[Var],
    control: &CheckControl,
    #[cfg(test)] fault: Option<Fault>,
) -> Result<CheckedPlan<'p>, Reason> {
    poll(control)?;
    let variables = payload.num_vars as usize;
    if plan.original_count != payload.clauses.len()
        || plan.clauses.len() < plan.original_count
        || plan.live.len() != plan.clauses.len()
        || input.snapshot.assertions().len() != plan.original_count
        || !input.snapshot.assumptions().is_empty()
        || input.atoms.len() != variables
        || input.declarations.len() != variables
        || input.negative.len() != variables
    {
        return Err(rejected());
    }
    let mut protected = filled(variables, false, control)?;
    for &variable in frozen {
        poll(control)?;
        *protected.get_mut(variable.index()).ok_or_else(rejected)? = true;
    }
    for clause in &plan.clauses {
        poll(control)?;
        if !canonical(clause, variables) {
            return Err(rejected());
        }
    }
    let mut prefix = Prefix::new(input, control)?;
    let mut handles = filled(plan.clauses.len(), None, control)?;
    let mut live = filled(plan.clauses.len(), false, control)?;
    let mut counts = filled(variables, 0, control)?;
    let mut tautologies = Vec::new();
    let mut clause = Vec::new();
    let mut coverage = Coverage::default();
    for (index, (root, original)) in input
        .snapshot
        .assertions()
        .iter()
        .zip(&payload.clauses)
        .enumerate()
    {
        poll(control)?;
        if original
            .iter()
            .any(|literal| literal.variable >= payload.num_vars)
        {
            return Err(rejected());
        }
        clause.clear();
        reserve(&mut clause, original.len(), control)?;
        clause.extend(
            original
                .iter()
                .map(|literal| Var(literal.variable).lit(!literal.positive)),
        );
        clause.sort_unstable();
        clause.dedup();
        if plan.clauses[index] != clause {
            return Err(rejected());
        }
        let step = prefix.builder.step(CertificateRule::SatRootLowering {
            occurrence: InputOccurrence::Assertion(root.id),
            clauses: Box::new([copied(original, control)?.into_boxed_slice()]),
        });
        let handle = prefix.submit(step)?;
        let handle = AcceptedClauseId::new(handle, 0);
        handles[index] = Some(handle);
        if tautological(&clause) {
            reserve(&mut tautologies, 1, control)?;
            tautologies.push(handle);
        } else {
            live[index] = true;
            update_counts(&clause, &mut counts, true, control)?;
        }
    }
    if !tautologies.is_empty() {
        let step = prefix
            .builder
            .delete_clauses(tautologies.into_boxed_slice());
        prefix.submit(step)?;
    }
    let mut introduced = plan.original_count;
    let mut eliminated = filled(variables, false, control)?;
    for elimination in &plan.steps {
        poll(control)?;
        let pivot = elimination.pivot;
        if pivot.index() >= variables
            || protected[pivot.index()]
            || eliminated[pivot.index()]
            || elimination.removed.is_empty()
            || elimination.removed.len() != counts[pivot.index()]
            || elimination.added.len() > elimination.removed.len()
        {
            return Err(rejected());
        }
        let mut removed = copied(&elimination.removed, control)?;
        removed.sort_unstable();
        if removed.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(rejected());
        }
        for &index in &removed {
            poll(control)?;
            let clause = plan.clauses.get(index).ok_or_else(rejected)?;
            if live.get(index) != Some(&true)
                || !clause.iter().any(|literal| literal.var() == pivot)
            {
                return Err(rejected());
            }
        }
        check_gate(plan, &live, elimination, control)?;
        check_coverage(plan, elimination, control, &mut coverage, &mut clause)?;
        for &(index, parents) in &elimination.added {
            poll(control)?;
            if index != introduced || index >= plan.clauses.len() {
                return Err(rejected());
            }
            let [left, right] = parents;
            if live.get(left) != Some(&true) || live.get(right) != Some(&true) {
                return Err(rejected());
            }
            if !resolve_into(
                &plan.clauses[left],
                &plan.clauses[right],
                pivot,
                control,
                &mut clause,
            )? || plan.clauses[index] != clause
            {
                return Err(rejected());
            }
            let expected = &plan.clauses[index];
            let hints = [
                handles[left].ok_or_else(rejected)?,
                handles[right].ok_or_else(rejected)?,
            ];
            #[cfg(test)]
            let hints = match fault {
                Some(Fault::MissingHint) => hints[..1].to_vec().into_boxed_slice(),
                None => hints.to_vec().into_boxed_slice(),
            };
            #[cfg(not(test))]
            let hints = Box::new(hints);
            let mut literals = Vec::new();
            reserve_exact(&mut literals, expected.len(), control)?;
            literals.extend(expected.iter().map(|literal| Literal {
                atom: AtomRef::SatVariable(literal.var().0),
                positive: !literal.is_negated(),
            }));
            let step = prefix
                .builder
                .rup(literals.into_boxed_slice(), hints, ScopeId::FULL);
            let handle = prefix.submit(step)?;
            handles[index] = Some(AcceptedClauseId::new(handle, 0));
            live[index] = true;
            update_counts(expected, &mut counts, true, control)?;
            introduced += 1;
        }
        let mut deletions = Vec::new();
        reserve_exact(&mut deletions, removed.len(), control)?;
        for &index in &removed {
            deletions.push(handles[index].ok_or_else(rejected)?);
        }
        let step = prefix.builder.delete_clauses(deletions.into_boxed_slice());
        prefix.submit(step)?;
        for index in removed {
            poll(control)?;
            live[index] = false;
            update_counts(&plan.clauses[index], &mut counts, false, control)?;
        }
        eliminated[pivot.index()] = true;
    }
    if introduced != plan.clauses.len() || live != plan.live {
        return Err(rejected());
    }
    poll(control)?;
    Ok(CheckedPlan { plan })
}

#[cfg(test)]
mod effort_tests;

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> (BitBlast<u32>, sat::bve::Plan) {
        let p = Var(0);
        let a = Var(1);
        let b = Var(2);
        let clauses = vec![vec![p.pos(), a.pos()], vec![p.neg(), b.pos()]];
        let payload = BitBlast {
            wires: vec![],
            identities: vec![],
            var_of: vec![],
            roots: vec![],
            clauses: clauses
                .iter()
                .map(|clause| clause.iter().copied().map(Into::into).collect())
                .collect(),
            num_vars: 3,
        };
        let plan = sat::bve::Plan {
            clauses: clauses
                .into_iter()
                .chain(std::iter::once(vec![a.pos(), b.pos()]))
                .collect(),
            original_count: 2,
            live: vec![false, false, true],
            steps: vec![sat::bve::Elimination {
                pivot: p,
                removed: vec![0, 1],
                added: vec![(2, [0, 1])],
                gate: vec![],
            }],
        };
        (payload, plan)
    }

    fn control() -> CheckControl {
        CheckControl::new(&crate::query::CheckLimits::default())
    }

    fn gate_fixture() -> sat::bve::Plan {
        let p = Var(0);
        let a = Var(1);
        let b = Var(2);
        let mut clauses = vec![
            vec![p.neg(), a.pos()],
            vec![p.neg(), b.pos()],
            vec![p.pos(), a.neg(), b.neg()],
        ];
        for clause in &mut clauses {
            clause.sort_unstable();
        }
        sat::bve::Plan {
            clauses,
            original_count: 3,
            live: vec![true; 3],
            steps: vec![sat::bve::Elimination {
                pivot: p,
                removed: vec![0, 1, 2],
                added: vec![],
                gate: vec![0, 1, 2],
            }],
        }
    }

    fn payload_for_plan(plan: &sat::bve::Plan, num_vars: u32) -> BitBlast<u32> {
        BitBlast {
            wires: vec![],
            identities: vec![],
            var_of: vec![],
            roots: vec![],
            clauses: plan.clauses[..plan.original_count]
                .iter()
                .map(|clause| clause.iter().copied().map(Into::into).collect())
                .collect(),
            num_vars,
        }
    }

    #[test]
    fn bve_gate_rejects_a_binary_with_the_wrong_input() {
        let mut plan = gate_fixture();
        let control = control();
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_ok());
        plan.clauses[1] = plan.clauses[0].clone();
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_err());
    }

    #[test]
    fn bve_gate_rejects_a_clause_count_mismatch() {
        let mut plan = gate_fixture();
        let control = control();
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_ok());
        plan.clauses.push(plan.clauses[0].clone());
        plan.original_count += 1;
        plan.live.push(true);
        plan.steps[0].removed.push(3);
        plan.steps[0].gate.push(3);
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_err());
    }

    #[test]
    fn bve_gate_rejects_a_unit_on_another_variable() {
        let p = Var(0);
        let mut plan = sat::bve::Plan {
            clauses: vec![vec![p.pos()]],
            original_count: 1,
            live: vec![true],
            steps: vec![sat::bve::Elimination {
                pivot: p,
                removed: vec![0],
                added: vec![],
                gate: vec![0],
            }],
        };
        let control = control();
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_ok());
        plan.clauses[0][0] = Var(1).pos();
        assert!(check_gate(&plan, &plan.live, &plan.steps[0], &control).is_err());
    }

    #[test]
    fn bve_prefix_rejects_an_omitted_gate_resolvent() {
        for negate_pivot in [false, true] {
            let mut plan = gate_fixture();
            plan.clauses.extend([
                vec![Var(0).pos(), Var(3).pos()],
                vec![Var(1).pos(), Var(3).pos()],
                vec![Var(2).pos(), Var(3).pos()],
            ]);
            for clause in &mut plan.clauses {
                for literal in clause.iter_mut() {
                    if negate_pivot && literal.var() == Var(0) {
                        *literal = !*literal;
                    }
                }
                clause.sort_unstable();
            }
            plan.original_count = 4;
            plan.live = vec![false, false, false, false, true, true];
            plan.steps[0].removed.push(3);
            plan.steps[0].added = vec![(4, [3, 0]), (5, [3, 1])];
            let control = control();
            let payload = payload_for_plan(&plan, 4);
            let input = boolean_input(&payload, &control).unwrap();
            let frozen = [Var(1), Var(2), Var(3)];
            assert!(
                check(&input, &payload, &plan, &frozen, &control).is_ok(),
                "negate_pivot={negate_pivot}"
            );
            plan.steps[0].added.pop();
            plan.clauses.pop();
            plan.live.pop();
            assert!(
                check(&input, &payload, &plan, &frozen, &control).is_err(),
                "negate_pivot={negate_pivot}"
            );
        }
    }

    #[test]
    fn bve_prefix_rejects_a_remaining_pivot_occurrence() {
        let p = Var(0);
        let mut plan = sat::bve::Plan {
            clauses: vec![vec![p.pos(), Var(1).pos()], vec![p.pos(), Var(2).pos()]],
            original_count: 2,
            live: vec![false, false],
            steps: vec![sat::bve::Elimination {
                pivot: p,
                removed: vec![0, 1],
                added: vec![],
                gate: vec![],
            }],
        };
        let control = control();
        let payload = payload_for_plan(&plan, 3);
        let input = boolean_input(&payload, &control).unwrap();
        let frozen = [Var(1), Var(2)];
        assert!(check(&input, &payload, &plan, &frozen, &control).is_ok());
        plan.steps[0].removed.pop();
        plan.live[1] = true;
        assert!(check(&input, &payload, &plan, &frozen, &control).is_err());
    }

    #[test]
    fn bve_prefix_checks_resolvents_and_deletions() {
        let (payload, plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        let checked = check(&input, &payload, &plan, &[Var(1), Var(2)], &control).unwrap();
        assert!(std::ptr::eq(checked.plan(), &plan));
    }

    #[test]
    fn bve_prefix_missing_hint_is_refused_by_lrat_checker() {
        let (payload, plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        assert!(matches!(
            check_with_fault(&input, &payload, &plan, &[], &control, Fault::MissingHint),
            Err(Reason::Certificate(_))
        ));
    }

    #[test]
    fn bve_prefix_rejects_an_eliminated_frozen_variable() {
        let (payload, plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        assert!(check(&input, &payload, &plan, &[Var(0)], &control).is_err());
    }

    #[test]
    fn bve_prefix_rejects_a_missing_required_resolvent() {
        let (payload, mut plan) = fixture();
        plan.clauses.pop();
        plan.live = vec![false, false];
        plan.steps[0].added.clear();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
    }

    #[test]
    fn bve_prefix_rejects_a_resolvent_only_an_earlier_elimination_added() {
        let [p, a, b, q] = [Var(0), Var(1), Var(2), Var(3)];
        let mut plan = sat::bve::Plan {
            clauses: vec![
                vec![p.pos(), a.pos()],
                vec![p.neg(), b.pos()],
                vec![a.pos(), q.pos()],
                vec![b.pos(), q.neg()],
                vec![a.pos(), b.pos()],
                vec![a.pos(), b.pos()],
            ],
            original_count: 4,
            live: vec![false, false, false, false, true, true],
            steps: vec![
                sat::bve::Elimination {
                    pivot: p,
                    removed: vec![0, 1],
                    added: vec![(4, [0, 1])],
                    gate: vec![],
                },
                sat::bve::Elimination {
                    pivot: q,
                    removed: vec![2, 3],
                    added: vec![(5, [2, 3])],
                    gate: vec![],
                },
            ],
        };
        for clause in &mut plan.clauses {
            clause.sort_unstable();
        }
        let control = control();
        let payload = payload_for_plan(&plan, 4);
        let input = boolean_input(&payload, &control).unwrap();
        let frozen = [a, b];
        assert!(check(&input, &payload, &plan, &frozen, &control).is_ok());
        plan.steps[1].added.clear();
        plan.clauses.pop();
        plan.live.pop();
        assert!(check(&input, &payload, &plan, &frozen, &control).is_err());
    }

    #[test]
    fn bve_prefix_resolver_bounds_wide_parents_and_recognizes_tautologies() {
        let control = control();
        let pivot = Var(0);
        let left: Vec<_> = (0..=102).map(|variable| Var(variable).pos()).collect();
        let right = [pivot.neg(), Var(103).pos()];
        assert!(resolvent(&left, &right, pivot, &control).is_err());
        let tautological_right = [pivot.neg(), Var(1).neg()];
        assert_eq!(
            resolvent(&left, &tautological_right, pivot, &control).unwrap(),
            None
        );
    }

    #[test]
    fn bve_prefix_rejects_foreign_originals_and_unconsumed_clauses() {
        let (payload, mut plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        plan.clauses[0][1] = Var(2).pos();
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
        let (_, mut plan) = fixture();
        plan.live[0] = true;
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
    }

    #[test]
    fn bve_prefix_rejects_deleted_or_forward_parents_and_out_of_order_additions() {
        let (payload, mut plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        plan.steps[0].added[0].1[1] = 2;
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
        let (_, mut plan) = fixture();
        plan.steps[0].added[0].0 = 1;
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
        let (_, mut plan) = fixture();
        plan.steps.push(sat::bve::Elimination {
            pivot: Var(1),
            removed: vec![2],
            added: vec![(3, [0, 2])],
            gate: vec![],
        });
        plan.clauses.push(vec![Var(2).pos()]);
        plan.live = vec![false, false, false, true];
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
    }

    #[test]
    fn bve_prefix_rejects_an_incomplete_gate_definition() {
        let (payload, mut plan) = fixture();
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        plan.steps[0].gate = vec![0, 1];
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
    }

    #[test]
    fn bve_prefix_accepts_complete_gates_with_every_output_and_input_sign() {
        for signs in 0..8 {
            let output = Var(0).lit(signs & 1 != 0);
            let a = Var(1).lit(signs & 2 != 0);
            let b = Var(2).lit(signs & 4 != 0);
            let mut clauses = vec![vec![!output, a], vec![!output, b], vec![output, !a, !b]];
            for clause in &mut clauses {
                clause.sort_unstable();
            }
            let payload = BitBlast {
                wires: vec![],
                identities: vec![],
                var_of: vec![],
                roots: vec![],
                clauses: clauses
                    .iter()
                    .map(|clause| clause.iter().copied().map(Into::into).collect())
                    .collect(),
                num_vars: 3,
            };
            let plan = sat::bve::Plan {
                clauses,
                original_count: 3,
                live: vec![false; 3],
                steps: vec![sat::bve::Elimination {
                    pivot: Var(0),
                    removed: vec![0, 1, 2],
                    added: vec![],
                    gate: vec![0, 1, 2],
                }],
            };
            let control = control();
            let input = boolean_input(&payload, &control).unwrap();
            assert!(check(&input, &payload, &plan, &[Var(1), Var(2)], &control).is_ok());
        }
    }

    #[test]
    fn bve_prefix_deletes_original_tautologies_before_elimination() {
        let (mut payload, mut plan) = fixture();
        let tautology = vec![Var(0).pos(), Var(0).neg()];
        payload
            .clauses
            .push(tautology.iter().copied().map(Into::into).collect());
        plan.clauses.insert(2, tautology);
        plan.original_count = 3;
        plan.steps[0].added[0].0 = 3;
        plan.live = vec![false, false, false, true];
        let control = control();
        let input = boolean_input(&payload, &control).unwrap();
        assert!(check(&input, &payload, &plan, &[], &control).is_ok());
        plan.live[2] = true;
        assert!(check(&input, &payload, &plan, &[], &control).is_err());
    }
}
