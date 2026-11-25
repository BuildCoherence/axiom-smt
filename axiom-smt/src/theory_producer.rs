use std::collections::HashSet;
use std::sync::Arc;

use crate::check_control::{CheckControl, ProducerFailure};
#[cfg(feature = "proofs")]
use crate::conflict::ProofStore;
use crate::encoding::Variable;
use crate::encoding_check::CheckedEncoding;
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::sat::SatKernel;
#[cfg(test)]
use crate::theory_check::check_evidence;
#[cfg(feature = "proofs")]
use crate::theory_check::check_evidence_with_proofs_controlled;
use crate::theory_check::{check_evidence_controlled, CheckedTheoryEvidence, EvidenceError};
#[cfg(test)]
use crate::theory_clause::{derive_conflict, derive_consequence};
use crate::theory_clause::{
    derive_conflict_controlled, derive_consequence_controlled, CheckedTheoryClause, ClauseError,
};
use crate::theory_trail::{EqualityUpdate, FrozenEvidence};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ProducerError {
    WrongCapture,
    ContradictoryUpdate,
    DuplicateConclusion,
    MissingProofStore,
    Evidence(EvidenceError),
    Clause(ClauseError),
}

pub(crate) struct CheckedUpdate {
    conflict: Option<CheckedTheoryClause>,
    consequences: Vec<CheckedTheoryClause>,
}

impl CheckedUpdate {
    pub(crate) fn conflict(&self) -> Option<&CheckedTheoryClause> {
        self.conflict.as_ref()
    }

    pub(crate) fn consequences(&self) -> &[CheckedTheoryClause] {
        &self.consequences
    }

    pub(crate) fn into_parts(self) -> (Option<CheckedTheoryClause>, Vec<CheckedTheoryClause>) {
        (self.conflict, self.consequences)
    }
}

pub(crate) fn produce(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    update: &EqualityUpdate,
    #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
) -> Result<CheckedUpdate, ProducerError> {
    produce_inner(
        checked,
        kernel,
        update,
        #[cfg(feature = "proofs")]
        proofs,
        None,
    )
    .map_err(|failure| match failure {
        ProducerFailure::Invalid(error) => error,
        ProducerFailure::Stopped(_) => unreachable!("unbounded production cannot stop"),
    })
}

pub(crate) fn produce_controlled(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    update: &EqualityUpdate,
    #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
    control: &CheckControl,
) -> Result<CheckedUpdate, ProducerFailure<ProducerError>> {
    produce_inner(
        checked,
        kernel,
        update,
        #[cfg(feature = "proofs")]
        proofs,
        Some(control),
    )
}

fn produce_inner(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    update: &EqualityUpdate,
    #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<CheckedUpdate, ProducerFailure<ProducerError>> {
    poll(control)?;
    if !kernel.identity().same_capture(&checked) {
        return Err(ProducerError::WrongCapture.into());
    }
    if update.conflict.is_some() && !update.consequences.is_empty() {
        return Err(ProducerError::ContradictoryUpdate.into());
    }
    let mut result = CheckedUpdate {
        conflict: None,
        consequences: Vec::with_capacity(update.consequences.len()),
    };
    if let Some(conflict) = &update.conflict {
        let evidence = authenticate(
            Arc::clone(&checked),
            kernel,
            &conflict.evidence,
            #[cfg(feature = "proofs")]
            proofs,
            control,
        )?;
        result.conflict = Some(match control {
            Some(control) => derive_conflict_controlled(evidence, conflict, control)
                .map_err(|failure| map_invalid(failure, ProducerError::Clause))?,
            None => crate::theory_clause::derive_conflict(evidence, conflict)
                .map_err(ProducerError::Clause)?,
        });
        poll(control)?;
        return Ok(result);
    }
    let mut seen = HashSet::<Variable>::new();
    for consequence in &update.consequences {
        poll(control)?;
        if !seen.insert(consequence.literal.variable) {
            return Err(ProducerError::DuplicateConclusion.into());
        }
        let evidence = authenticate(
            Arc::clone(&checked),
            kernel,
            &consequence.evidence,
            #[cfg(feature = "proofs")]
            proofs,
            control,
        )?;
        let already_true = kernel
            .assignment_index(consequence.literal.variable)
            .and_then(|index| kernel.trail_event_at(index))
            .is_some_and(|event| event.literal == consequence.literal);
        let derived = match control {
            Some(control) => derive_consequence_controlled(evidence, consequence, control)
                .map_err(|failure| map_invalid(failure, ProducerError::Clause)),
            None => crate::theory_clause::derive_consequence(evidence, consequence)
                .map_err(|error| ProducerFailure::Invalid(ProducerError::Clause(error))),
        };
        match derived {
            Ok(clause) => {
                if !already_true {
                    result.consequences.push(clause);
                }
            }
            Err(ProducerFailure::Invalid(ProducerError::Clause(ClauseError::SelfCaused)))
                if already_true => {}
            Err(error) => return Err(error),
        }
    }
    poll(control)?;
    Ok(result)
}

fn authenticate(
    checked: Arc<CheckedEncoding>,
    kernel: &SatKernel,
    evidence: &FrozenEvidence,
    #[cfg(feature = "proofs")] proofs: Option<&ProofStore>,
    control: Option<&CheckControl>,
) -> Result<CheckedTheoryEvidence, ProducerFailure<ProducerError>> {
    poll(control)?;
    #[cfg(feature = "proofs")]
    if checked.encoding().snapshot().config().proof_mode == ProofMode::Enabled {
        let proofs = proofs.ok_or(ProducerError::MissingProofStore)?;
        return match control {
            Some(control) => {
                check_evidence_with_proofs_controlled(checked, kernel, evidence, proofs, control)
                    .map_err(|failure| map_invalid(failure, ProducerError::Evidence))
            }
            None => {
                crate::theory_check::check_evidence_with_proofs(checked, kernel, evidence, proofs)
                    .map_err(|error| ProducerError::Evidence(error).into())
            }
        };
    }
    match control {
        Some(control) => check_evidence_controlled(checked, kernel, evidence, control)
            .map_err(|failure| map_invalid(failure, ProducerError::Evidence)),
        None => crate::theory_check::check_evidence(checked, kernel, evidence)
            .map_err(|error| ProducerError::Evidence(error).into()),
    }
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

fn map_invalid<E, F>(failure: ProducerFailure<E>, f: impl FnOnce(E) -> F) -> ProducerFailure<F> {
    match failure {
        ProducerFailure::Invalid(error) => ProducerFailure::Invalid(f(error)),
        ProducerFailure::Stopped(reason) => ProducerFailure::Stopped(reason),
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::encoding::{Encoding, Literal, TheoryAtom, Variable};
    use crate::encoding_check::check;
    use crate::query::{CheckLimits, QuerySnapshot};
    use crate::session::Session;
    use crate::term::{Operator, Sort, Term};
    use crate::theory_trail::TheoryTrail;

    fn constant(session: &mut Session, name: &str, sort: Sort) -> Term {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    }

    fn equality(session: &mut Session, left: Term, right: Term) -> Term {
        session.construct(Operator::Equal, &[left, right]).unwrap()
    }

    fn checked(session: &mut Session) -> Arc<CheckedEncoding> {
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Arc::new(
            check(
                Encoding::from_snapshot(snapshot.clone()).unwrap(),
                &snapshot,
            )
            .unwrap(),
        )
    }

    fn literal(checked: &CheckedEncoding, term: Term, negated: bool) -> Literal {
        let mut literal = checked.encoding().term_literal(term).unwrap();
        literal.negated = negated;
        literal
    }

    fn assign(trail: &mut TheoryTrail, kernel: &mut SatKernel, literal: Literal) -> EqualityUpdate {
        kernel.new_level();
        trail.sync_levels(kernel).unwrap();
        kernel.assign_decision(literal).unwrap();
        let event = *kernel.trail().last().unwrap();
        trail.on_assignment(kernel, event).unwrap()
    }

    #[test]
    fn controlled_producer_stops_after_first_of_multiple_consequences() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        for index in 0..4 {
            let term = constant(&mut session, &format!("c{index}"), u);
            let reflexive = equality(&mut session, term, term);
            session.assert(reflexive, None).unwrap();
        }
        let checked = checked(&mut session);
        let kernel = SatKernel::new(&checked);
        let trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = trail.discover();
        assert!(update.consequences.len() >= 2);
        let first = EqualityUpdate {
            conflict: None,
            consequences: vec![update.consequences[0].clone()],
        };
        let ticks = Rc::new(Cell::new(0_u64));
        let no_stop = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                ..CheckLimits::default()
            },
            {
                let ticks = Rc::clone(&ticks);
                move || {
                    ticks.set(ticks.get() + 1);
                    Duration::ZERO
                }
            },
        );
        assert_eq!(
            produce_controlled(
                Arc::clone(&checked),
                &kernel,
                &first,
                #[cfg(feature = "proofs")]
                None,
                &no_stop,
            )
            .unwrap()
            .consequences()
            .len(),
            1
        );
        let first_ticks = ticks.get();
        assert!(first_ticks > 2);

        let stop_ticks = Rc::new(Cell::new(0_u64));
        let stop = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(first_ticks + 1)),
                ..CheckLimits::default()
            },
            {
                let stop_ticks = Rc::clone(&stop_ticks);
                move || {
                    let next = stop_ticks.get() + 1;
                    stop_ticks.set(next);
                    Duration::from_nanos(next)
                }
            },
        );
        assert!(matches!(
            produce_controlled(
                Arc::clone(&checked),
                &kernel,
                &update,
                #[cfg(feature = "proofs")]
                None,
                &stop,
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert!(stop_ticks.get() > first_ticks);

        let mut mutated = first;
        mutated.consequences[0].literal.negated = true;
        assert!(matches!(
            produce_controlled(
                Arc::clone(&checked),
                &kernel,
                &mutated,
                #[cfg(feature = "proofs")]
                None,
                &no_stop,
            ),
            Err(ProducerFailure::Invalid(ProducerError::Clause(
                ClauseError::InvalidConclusion
            )))
        ));
    }

    fn produced(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        update: &EqualityUpdate,
    ) -> Result<CheckedUpdate, ProducerError> {
        produce(
            Arc::clone(checked),
            kernel,
            update,
            #[cfg(feature = "proofs")]
            None,
        )
    }

    fn assert_direct(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        update: &EqualityUpdate,
        result: &CheckedUpdate,
    ) {
        for clause in result.consequences() {
            let claim = update
                .consequences
                .iter()
                .find(|claim| Some(claim.literal) == clause.conclusion())
                .unwrap();
            let evidence = check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap();
            let direct = derive_consequence(evidence, claim).unwrap();
            assert_eq!(clause.body(), direct.body());
            assert_eq!(clause.max_cause_index(), direct.max_cause_index());
        }
        if let Some(clause) = result.conflict() {
            let claim = update.conflict.as_ref().unwrap();
            let evidence = check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap();
            let direct = derive_conflict(evidence, claim).unwrap();
            assert_eq!(clause.body(), direct.body());
        }
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum Value {
        Domain(u8),
        Boolean(bool),
    }

    fn eval_term(
        snapshot: &QuerySnapshot,
        term: Term,
        values: [u8; 3],
        f: [u8; 2],
        p: [bool; 2],
    ) -> Value {
        let node = snapshot.term(term).unwrap();
        let args: Vec<Value> = node
            .arguments
            .iter()
            .map(|&child| eval_term(snapshot, child, values, f, p))
            .collect();
        match node.operator {
            Operator::Apply(declaration) => {
                match snapshot.declaration(declaration).unwrap().name.as_str() {
                    "a" => Value::Domain(values[0]),
                    "b" => Value::Domain(values[1]),
                    "c" => Value::Domain(values[2]),
                    "f" => {
                        let index = match args.as_slice() {
                            [Value::Domain(value)] => usize::from(*value),
                            [Value::Boolean(value)] => usize::from(*value),
                            _ => panic!("f arity"),
                        };
                        Value::Domain(f[index])
                    }
                    "p" => {
                        let [Value::Domain(index)] = args.as_slice() else {
                            panic!("p sort")
                        };
                        Value::Boolean(p[usize::from(*index)])
                    }
                    name => panic!("unexpected declaration {name}"),
                }
            }
            Operator::BoolConst(value) => Value::Boolean(value),
            Operator::Equal => Value::Boolean(args[0] == args[1]),
            Operator::And => {
                Value::Boolean(args.iter().all(|value| *value == Value::Boolean(true)))
            }
            Operator::Not => {
                let [Value::Boolean(value)] = args.as_slice() else {
                    panic!("not sort")
                };
                Value::Boolean(!value)
            }
            _ => panic!("unexpected operator"),
        }
    }

    fn finite_valid(clause: &CheckedTheoryClause) {
        let snapshot = clause.evidence().checked().encoding().snapshot();
        for constants in 0..8 {
            for function in 0..4 {
                for predicate in 0..4 {
                    let values = [constants & 1, (constants >> 1) & 1, (constants >> 2) & 1];
                    let f = [function & 1, (function >> 1) & 1];
                    let p = [predicate & 1 != 0, predicate & 2 != 0];
                    assert!(clause.body().iter().any(|literal| {
                        let value = match literal.variable {
                            Variable::Theory(TheoryAtom::Equality(left, right)) => {
                                eval_term(snapshot, left, values, f, p)
                                    == eval_term(snapshot, right, values, f, p)
                            }
                            Variable::Theory(TheoryAtom::BooleanApplication(term))
                            | Variable::Definition(term) => {
                                eval_term(snapshot, term, values, f, p) == Value::Boolean(true)
                            }
                            _ => panic!("unexpected clause variable"),
                        };
                        value != literal.negated
                    }));
                }
            }
        }
    }

    #[test]
    fn real_equality_updates_emit_canonical_clauses_and_skip_only_exact_truth() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let c = constant(&mut session, "c", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let aa = equality(&mut session, a, a);
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        let ac = equality(&mut session, a, c);
        let target = equality(&mut session, fa, fb);
        for term in [aa, ab, bc, ac, target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let root = trail.discover();
        let root_checked = produced(&checked, &kernel, &root).unwrap();
        let reflexive = root_checked
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, aa, false)))
            .unwrap();
        assert_eq!(reflexive.body(), &[literal(&checked, aa, false)]);
        finite_valid(reflexive);
        assert_direct(&checked, &kernel, &root, &root_checked);

        kernel.new_level();
        trail.sync_levels(&kernel).unwrap();
        kernel.assign_decision(literal(&checked, aa, true)).unwrap();
        let opposite = produced(&checked, &kernel, &root).unwrap();
        assert!(opposite
            .consequences()
            .iter()
            .any(|clause| clause.conclusion() == Some(literal(&checked, aa, false))));
        let event = *kernel.trail().last().unwrap();
        let update = trail.on_assignment(&kernel, event).unwrap();
        let clash = produced(&checked, &kernel, &update).unwrap();
        assert!(clash.conflict().is_some());
        finite_valid(clash.conflict().unwrap());
        assert_direct(&checked, &kernel, &update, &clash);
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        finite_valid(clash.conflict().unwrap());

        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let result = produced(&checked, &kernel, &update).unwrap();
        assert!(result
            .consequences()
            .iter()
            .all(|clause| clause.conclusion() != Some(literal(&checked, ab, false))));
        let positive = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, target, false)))
            .unwrap();
        assert_eq!(
            positive.body(),
            &[
                literal(&checked, ab, true),
                literal(&checked, target, false)
            ]
        );
        finite_valid(positive);
        assert_direct(&checked, &kernel, &update, &result);
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_eq!(positive.prefix().events().len(), 1);
        finite_valid(positive);

        assign(&mut trail, &mut kernel, literal(&checked, bc, true));
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let result = produced(&checked, &kernel, &update).unwrap();
        let negative = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, ac, true)))
            .unwrap();
        assert_eq!(negative.max_cause_index(), Some(1));
        assert_eq!(
            negative.body(),
            &[
                literal(&checked, bc, false),
                literal(&checked, ab, true),
                literal(&checked, ac, true),
            ]
        );
        finite_valid(negative);
        assert_direct(&checked, &kernel, &update, &result);
    }

    #[test]
    fn real_boolean_alias_and_definition_updates_emit_checked_clauses() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let ab = equality(&mut session, a, b);
        let ba = equality(&mut session, b, a);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let f = session.declare("f", &[boolean], u).unwrap();
        let fab = session.apply(f, &[ab]).unwrap();
        let fba = session.apply(f, &[ba]).unwrap();
        let fpa = session.apply(f, &[pa]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let ftruth = session.apply(f, &[truth]).unwrap();
        let alias_target = equality(&mut session, fab, fba);
        let argument_target = equality(&mut session, fpa, ftruth);
        let conjunction = session.construct(Operator::And, &[pa, truth]).unwrap();
        let fconjunction = session.apply(f, &[conjunction]).unwrap();
        let definition_target = equality(&mut session, fpa, fconjunction);
        for term in [pb, alias_target, argument_target, definition_target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();

        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let result = produced(&checked, &kernel, &update).unwrap();
        let alias = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, alias_target, false)))
            .unwrap();
        assert_eq!(alias.body().len(), 2);
        finite_valid(alias);
        assert_direct(&checked, &kernel, &update, &result);
        let update = assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        let result = produced(&checked, &kernel, &update).unwrap();
        let boolean = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, pb, false)))
            .unwrap();
        finite_valid(boolean);
        assert_direct(&checked, &kernel, &update, &result);
        let update = assign(&mut trail, &mut kernel, literal(&checked, pb, true));
        let result = produced(&checked, &kernel, &update).unwrap();
        assert!(result.conflict().is_some());
        finite_valid(result.conflict().unwrap());
        assert_direct(&checked, &kernel, &update, &result);

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        finite_valid(boolean);
        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        let update = assign(&mut trail, &mut kernel, literal(&checked, truth, false));
        let result = produced(&checked, &kernel, &update).unwrap();
        let argument = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, argument_target, false)))
            .unwrap();
        finite_valid(argument);
        assert_direct(&checked, &kernel, &update, &result);
        let update = assign(
            &mut trail,
            &mut kernel,
            literal(&checked, conjunction, false),
        );
        let result = produced(&checked, &kernel, &update).unwrap();
        let definition = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, definition_target, false)))
            .unwrap();
        assert!(definition
            .body()
            .iter()
            .any(|literal| literal.variable == Variable::Definition(conjunction)));
        finite_valid(definition);
        assert_direct(&checked, &kernel, &update, &result);
    }

    #[test]
    fn malformed_updates_never_emit_a_checked_clause() {
        use crate::theory_trail::{ConflictSubject, EqualityConflict};

        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let aa = equality(&mut session, a, a);
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fa, fb);
        for term in [aa, ab, target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let position = update
            .consequences
            .iter()
            .position(|claim| claim.literal == literal(&checked, target, false))
            .unwrap();
        assert!(produced(&checked, &kernel, &update).is_ok());

        let other = self::checked(&mut session);
        assert!(matches!(
            produced(&other, &kernel, &update),
            Err(ProducerError::WrongCapture)
        ));
        let alien = SatKernel::new(&checked);
        assert!(matches!(
            produced(&checked, &alien, &update),
            Err(ProducerError::Evidence(EvidenceError::WrongKernel))
        ));

        let mut changed = update.clone();
        let origin = changed.consequences[position]
            .evidence
            .witnesses
            .iter_mut()
            .find_map(|owned| owned.equality_origin.as_mut())
            .unwrap();
        origin.event.literal.negated = !origin.event.literal.negated;
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::Evidence(EvidenceError::InvalidOrigin))
        ));

        changed = update.clone();
        let original = &changed.consequences[position].evidence.prefix;
        let mut events = original.events().to_vec();
        events[0].level += 1;
        changed.consequences[position].evidence.prefix = Arc::new(original.with_events(events));
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::Evidence(EvidenceError::WrongPrefix))
        ));

        changed = update.clone();
        changed.consequences[position].literal = checked.encoding().assertions()[0].selector;
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::Clause(ClauseError::InvalidConclusion))
        ));

        let mut self_claim = update.consequences[position].clone();
        self_claim.literal = literal(&checked, ab, false);
        let explicit = self_claim
            .evidence
            .witnesses
            .iter()
            .find(|owned| matches!(owned.witness.kind, crate::congruence::WitnessKind::Explicit))
            .unwrap()
            .clone();
        self_claim.evidence.paths = vec![vec![explicit.witness.id]];
        self_claim.evidence.witnesses = vec![explicit];
        let mut received = EqualityUpdate {
            conflict: None,
            consequences: vec![self_claim],
        };
        assert!(produced(&checked, &kernel, &received)
            .unwrap()
            .consequences()
            .is_empty());
        received.consequences[0].evidence.witnesses[0]
            .equality_origin
            .as_mut()
            .unwrap()
            .index += 1;
        assert!(matches!(
            produced(&checked, &kernel, &received),
            Err(ProducerError::Evidence(EvidenceError::InvalidOrigin))
        ));

        changed = update.clone();
        changed
            .consequences
            .push(update.consequences[position].clone());
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::DuplicateConclusion)
        ));

        changed = update.clone();
        changed.conflict = Some(EqualityConflict {
            subject: ConflictSubject::Equality(TheoryAtom::Equality(a, b)),
            detected_at: crate::theory_trail::EventOrigin {
                event: kernel.trail()[0],
                index: 0,
            },
            evidence: changed.consequences[position].evidence.clone(),
        });
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::ContradictoryUpdate)
        ));

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, aa, true));
        let mut changed = update.clone();
        changed.conflict.as_mut().unwrap().subject = ConflictSubject::Boolean(a, b);
        assert!(matches!(
            produced(&checked, &kernel, &changed),
            Err(ProducerError::Clause(ClauseError::InvalidConflict))
        ));
    }

    #[test]
    fn already_true_received_consequence_still_requires_valid_evidence() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let aa = equality(&mut session, a, a);
        session.assert(aa, None).unwrap();
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut update = trail.discover();
        update
            .consequences
            .retain(|claim| claim.literal == literal(&checked, aa, false));
        assert_eq!(update.consequences.len(), 1);

        kernel.new_level();
        kernel
            .assign_decision(literal(&checked, aa, false))
            .unwrap();
        assert!(produced(&checked, &kernel, &update)
            .unwrap()
            .consequences()
            .is_empty());

        let original = &update.consequences[0].evidence.prefix;
        let mut wrong = kernel.trail()[0];
        wrong.literal.negated = true;
        update.consequences[0].evidence.prefix = Arc::new(original.with_events(vec![wrong]));
        assert!(matches!(
            produced(&checked, &kernel, &update),
            Err(ProducerError::Evidence(EvidenceError::WrongPrefix))
        ));
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_mode_real_update_retains_checked_clause() {
        use crate::conflict::ProofStore;
        use crate::query::{ProofMode, SessionConfig};

        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fa, fb);
        session.assert(ab, None).unwrap();
        session.assert(target, None).unwrap();
        let checked = checked(&mut session);
        let proofs = ProofStore::new(&checked).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        assert!(matches!(
            produce(Arc::clone(&checked), &kernel, &update, None),
            Err(ProducerError::MissingProofStore)
        ));
        let result = produce(Arc::clone(&checked), &kernel, &update, Some(&proofs)).unwrap();
        let clause = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, target, false)))
            .unwrap();
        assert_eq!(
            clause.body(),
            &[
                literal(&checked, ab, true),
                literal(&checked, target, false)
            ]
        );
        finite_valid(clause);
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        finite_valid(clause);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn learned_premise_requires_actual_retained_proof_ancestry() {
        use crate::conflict::ProofStore;
        use crate::congruence::{Congruence, WitnessKind};
        use crate::query::{ProofMode, SessionConfig};
        use crate::sat::SatClauseId;
        use crate::search::{Search, SearchLimits, SearchOutcome};
        use crate::theory_trail::{
            EqualityConsequence, EventOrigin, FrozenEvidence, FrozenPrefix, OwnedWitness,
        };

        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let target = equality(&mut session, fa, fb);
        let q = session.declare("q", &[], session.bool_sort()).unwrap();
        let q = session.apply(q, &[]).unwrap();
        let not_q = session.construct(Operator::Not, &[q]).unwrap();
        let left = session.construct(Operator::Or, &[ab, q]).unwrap();
        let right = session.construct(Operator::Or, &[ab, not_q]).unwrap();
        let root = session.construct(Operator::And, &[left, right]).unwrap();
        let negative_target = session.construct(Operator::Not, &[target]).unwrap();
        session.assert(root, None).unwrap();
        session.assert(negative_target, None).unwrap();
        let checked = checked(&mut session);
        let mut search = Search::new(
            &checked,
            &[literal(&checked, ab, true)],
            SearchLimits {
                steps: 1000,
                conflicts: 1000,
            },
        )
        .unwrap();
        assert!(matches!(search.run(), Ok(SearchOutcome::Candidate(_))));
        let (index, event) = search
            .kernel()
            .trail()
            .into_iter()
            .enumerate()
            .find(|(_, event)| {
                event.literal == literal(&checked, ab, false)
                    && matches!(event.reason, Some(SatClauseId::Learned(_)))
            })
            .expect("SAT learns equality premise");
        let mut closure = Congruence::from_checked(&checked).unwrap();
        closure.merge(a, b).unwrap();
        let path = closure.witness_path(fa, fb).unwrap().unwrap();
        let evidence = FrozenEvidence {
            prefix: Arc::new(FrozenPrefix::from_live(&checked, search.kernel())),
            paths: vec![path],
            witnesses: closure
                .witnesses()
                .iter()
                .map(|witness| OwnedWitness {
                    witness: witness.clone(),
                    equality_origin: matches!(witness.kind, WitnessKind::Explicit)
                        .then_some(EventOrigin { event, index }),
                    boolean_origins: None,
                })
                .collect(),
            disequality_origin: None,
            truth_origins: Vec::new(),
        };
        let update = EqualityUpdate {
            conflict: None,
            consequences: vec![EqualityConsequence {
                literal: literal(&checked, target, false),
                evidence,
            }],
        };
        let missing = ProofStore::new(&checked).unwrap();
        assert!(matches!(
            produce(
                Arc::clone(&checked),
                search.kernel(),
                &update,
                Some(&missing)
            ),
            Err(ProducerError::Evidence(EvidenceError::InvalidReason))
        ));
        let ticking_control = |stop_at: u64, ticks: Rc<Cell<u64>>| {
            CheckControl::with_test_clock(
                &CheckLimits {
                    timeout: Some(Duration::from_nanos(stop_at)),
                    ..CheckLimits::default()
                },
                move || {
                    let tick = ticks.get() + 1;
                    ticks.set(tick);
                    Duration::from_nanos(tick)
                },
            )
        };
        let invalid_ticks = Rc::new(Cell::new(0));
        let invalid_control = ticking_control(u64::MAX, Rc::clone(&invalid_ticks));
        assert!(matches!(
            produce_controlled(
                Arc::clone(&checked),
                search.kernel(),
                &update,
                Some(&missing),
                &invalid_control,
            ),
            Err(ProducerFailure::Invalid(ProducerError::Evidence(
                EvidenceError::InvalidReason
            )))
        ));
        let retained_clause = search
            .kernel()
            .validated_reason(event.occurrence)
            .unwrap()
            .unwrap();
        let retained_ticks = Rc::new(Cell::new(0));
        let retained_control = ticking_control(u64::MAX, Rc::clone(&retained_ticks));
        search
            .proof_store()
            .unwrap()
            .retain_checked_controlled(&retained_clause, &checked, &retained_control)
            .unwrap();
        assert!(retained_ticks.get() > 6);
        let complete_ticks = Rc::new(Cell::new(0));
        let complete_control = ticking_control(u64::MAX, Rc::clone(&complete_ticks));
        let completed = produce_controlled(
            Arc::clone(&checked),
            search.kernel(),
            &update,
            search.proof_store(),
            &complete_control,
        )
        .unwrap();
        let stop_at = invalid_ticks.get() + retained_ticks.get() / 2;
        assert!(stop_at > invalid_ticks.get() + 3);
        assert!(stop_at < complete_ticks.get());
        let stop_ticks = Rc::new(Cell::new(0));
        let stop_control = ticking_control(stop_at, Rc::clone(&stop_ticks));
        assert!(matches!(
            produce_controlled(
                Arc::clone(&checked),
                search.kernel(),
                &update,
                search.proof_store(),
                &stop_control,
            ),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        assert_eq!(stop_ticks.get(), stop_at);
        let result = produce(
            Arc::clone(&checked),
            search.kernel(),
            &update,
            search.proof_store(),
        )
        .unwrap();
        let clause = result
            .consequences()
            .iter()
            .find(|clause| clause.conclusion() == Some(literal(&checked, target, false)))
            .unwrap();
        assert_eq!(
            clause.body(),
            &[
                literal(&checked, ab, true),
                literal(&checked, target, false)
            ]
        );
        let retained = clause.evidence().premises()[0].proof().unwrap();
        assert_eq!(retained.id(), event.reason.unwrap());
        assert!(retained.check(&checked).is_ok());
        assert_eq!(completed.consequences()[0].body(), clause.body());
        let retry = produce_controlled(
            Arc::clone(&checked),
            search.kernel(),
            &update,
            search.proof_store(),
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        assert_eq!(retry.consequences()[0].body(), clause.body());
        assert_eq!(
            retry.consequences()[0].evidence().premises()[0]
                .proof()
                .unwrap()
                .id(),
            event.reason.unwrap()
        );
        finite_valid(&retry.consequences()[0]);
        finite_valid(clause);
        drop(search);
        assert!(clause.evidence().premises()[0]
            .proof()
            .unwrap()
            .check(&checked)
            .is_ok());
    }
}
