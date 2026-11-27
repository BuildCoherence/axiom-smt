use std::collections::HashSet;

use crate::check_control::{CheckControl, ProducerFailure};
use crate::encoding::{Literal, TheoryAtom, Variable};
use crate::term::Term;
use crate::theory_check::CheckedTheoryEvidence;
use crate::theory_trail::{ConflictSubject, EqualityConflict, EqualityConsequence, FrozenPrefix};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ClauseError {
    WrongEvidence,
    InvalidConclusion,
    InvalidConflict,
    InvalidPath,
    SelfCaused,
    WrongBody,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TheoryInference {
    PositiveEquality(Term, Term),
    NegativeEquality(Term, Term),
    BooleanApplication(Term, bool),
    EqualityConflict(Term, Term),
    BooleanConflict(Term, Term),
}

pub(crate) struct CheckedTheoryClause {
    evidence: CheckedTheoryEvidence,
    body: Vec<Literal>,
    conclusion: Option<Literal>,
    inference: TheoryInference,
    max_cause_index: Option<usize>,
}

impl CheckedTheoryClause {
    #[cfg(test)]
    pub(crate) fn reflexive_for_test(evidence: CheckedTheoryEvidence, conclusion: Literal) -> Self {
        let Variable::Theory(TheoryAtom::Equality(left, right)) = conclusion.variable else {
            panic!("expected reflexive equality");
        };
        assert_eq!(left, right);
        let clause = build(
            evidence,
            Some(conclusion),
            TheoryInference::PositiveEquality(left, right),
            None,
        )
        .unwrap();
        clause.check_certificate().unwrap();
        clause
    }

    pub(crate) fn detach_reasons(&mut self, pending: &mut Vec<crate::sat::RetainedClause>) {
        self.evidence.detach_reasons(pending);
    }

    pub(crate) fn body(&self) -> &[Literal] {
        &self.body
    }

    pub(crate) fn evidence(&self) -> &CheckedTheoryEvidence {
        &self.evidence
    }

    pub(crate) fn prefix(&self) -> &FrozenPrefix {
        self.evidence.prefix()
    }

    pub(crate) fn conclusion(&self) -> Option<Literal> {
        self.conclusion
    }

    pub(crate) fn inference(&self) -> TheoryInference {
        self.inference
    }

    pub(crate) fn max_cause_index(&self) -> Option<usize> {
        self.max_cause_index
    }

    pub(crate) fn check_certificate(&self) -> Result<(), ClauseError> {
        self.check_certificate_inner(None).map_err(unbounded_error)
    }

    pub(crate) fn check_certificate_controlled(
        &self,
        control: &CheckControl,
    ) -> Result<(), ProducerFailure<ClauseError>> {
        self.check_certificate_inner(Some(control))
    }

    fn check_certificate_inner(
        &self,
        control: Option<&CheckControl>,
    ) -> Result<(), ProducerFailure<ClauseError>> {
        poll(control)?;
        if self.conclusion.is_some_and(|literal| {
            !matches!(literal.variable, Variable::Theory(atom) if self.evidence.checked().encoding().theory_atoms().contains(&atom))
        }) {
            return Err(ClauseError::InvalidConclusion.into());
        }
        let valid_inference = match (self.inference, self.conclusion) {
            (TheoryInference::PositiveEquality(left, right), Some(conclusion)) => {
                conclusion.variable == Variable::Theory(TheoryAtom::Equality(left, right))
                    && !conclusion.negated
                    && canonical(left, right) == (left, right)
                    && self.evidence.disequality().is_none()
                    && self.evidence.truths().is_empty()
                    && self.evidence.paths().len() == 1
                    && path_connects(&self.evidence, 0, left, right, control)?
            }
            (TheoryInference::NegativeEquality(left, right), Some(conclusion)) => {
                let disequality = self.evidence.disequality();
                conclusion.variable == Variable::Theory(TheoryAtom::Equality(left, right))
                    && conclusion.negated
                    && canonical(left, right) == (left, right)
                    && self.evidence.truths().is_empty()
                    && self.evidence.paths().len() == 2
                    && match disequality {
                        Some((first, second, _)) => {
                            (path_connects(&self.evidence, 0, left, first, control)?
                                && path_connects(&self.evidence, 1, right, second, control)?)
                                || (path_connects(&self.evidence, 0, left, second, control)?
                                    && path_connects(&self.evidence, 1, right, first, control)?)
                        }
                        None => false,
                    }
            }
            (TheoryInference::BooleanApplication(term, value), Some(conclusion)) => {
                conclusion.variable == Variable::Theory(TheoryAtom::BooleanApplication(term))
                    && conclusion.negated != value
                    && self.evidence.disequality().is_none()
                    && self.evidence.paths().len() == 1
                    && self.evidence.truths().len() == 1
                    && self.evidence.truths()[0].value == value
                    && path_connects(
                        &self.evidence,
                        0,
                        term,
                        self.evidence.truths()[0].term,
                        control,
                    )?
            }
            (TheoryInference::EqualityConflict(left, right), None) => {
                canonical(left, right) == (left, right)
                    && self.evidence.truths().is_empty()
                    && self.evidence.paths().len() == 1
                    && self
                        .evidence
                        .disequality()
                        .is_some_and(|(first, second, _)| {
                            (left, right) == (first, second) || (left, right) == (second, first)
                        })
                    && path_connects(&self.evidence, 0, left, right, control)?
            }
            (TheoryInference::BooleanConflict(left, right), None) => {
                self.evidence.disequality().is_none()
                    && self.evidence.paths().len() == 1
                    && self.evidence.truths().len() == 2
                    && self.evidence.truths()[0].value != self.evidence.truths()[1].value
                    && ((self.evidence.truths()[0].term == left
                        && self.evidence.truths()[1].term == right)
                        || (self.evidence.truths()[0].term == right
                            && self.evidence.truths()[1].term == left))
                    && path_connects(&self.evidence, 0, left, right, control)?
            }
            _ => false,
        };
        if !valid_inference {
            return Err(ClauseError::InvalidConclusion.into());
        }
        let (body, max_cause_index) = expected_body(&self.evidence, self.conclusion, control)?;
        if !same_body(&self.body, &body, control)? || self.max_cause_index != max_cause_index {
            return Err(ClauseError::WrongBody.into());
        }
        Ok(())
    }
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

fn unbounded_error<E>(failure: ProducerFailure<E>) -> E {
    match failure {
        ProducerFailure::Invalid(error) => error,
        ProducerFailure::Stopped(_) => unreachable!("unbounded operation cannot stop"),
    }
}

fn path_connects(
    evidence: &CheckedTheoryEvidence,
    index: usize,
    start: Term,
    end: Term,
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ClauseError>> {
    match control {
        Some(control) => evidence
            .path_connects_controlled(index, start, end, control)
            .map_err(ProducerFailure::Stopped),
        None => Ok(evidence.path_connects(index, start, end)),
    }
}

fn matches_source(
    evidence: &CheckedTheoryEvidence,
    source: &crate::theory_trail::FrozenEvidence,
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ClauseError>> {
    match control {
        Some(control) => evidence
            .matches_source_controlled(source, control)
            .map_err(ProducerFailure::Stopped),
        None => Ok(evidence.matches_source(source)),
    }
}

fn same_body(
    left: &[Literal],
    right: &[Literal],
    control: Option<&CheckControl>,
) -> Result<bool, ProducerFailure<ClauseError>> {
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn derive_consequence(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConsequence,
) -> Result<CheckedTheoryClause, ClauseError> {
    derive_consequence_inner(evidence, claim, None).map_err(unbounded_error)
}

pub(crate) fn derive_consequence_controlled(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConsequence,
    control: &CheckControl,
) -> Result<CheckedTheoryClause, ProducerFailure<ClauseError>> {
    derive_consequence_inner(evidence, claim, Some(control))
}

fn derive_consequence_inner(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConsequence,
    control: Option<&CheckControl>,
) -> Result<CheckedTheoryClause, ProducerFailure<ClauseError>> {
    poll(control)?;
    if !matches_source(&evidence, &claim.evidence, control)? {
        return Err(ClauseError::WrongEvidence.into());
    }
    let conclusion = claim.literal;
    if !evidence
        .checked()
        .encoding()
        .theory_atoms()
        .contains(&match conclusion.variable {
            Variable::Theory(atom) => atom,
            _ => return Err(ClauseError::InvalidConclusion.into()),
        })
    {
        return Err(ClauseError::InvalidConclusion.into());
    }
    let inference = match conclusion.variable {
        Variable::Theory(TheoryAtom::Equality(left, right)) => {
            if canonical(left, right) != (left, right) || !evidence.truths().is_empty() {
                return Err(ClauseError::InvalidConclusion.into());
            }
            if conclusion.negated {
                let Some((first, second, _)) = evidence.disequality() else {
                    return Err(ClauseError::InvalidConclusion.into());
                };
                if evidence.paths().len() != 2
                    || !((path_connects(&evidence, 0, left, first, control)?
                        && path_connects(&evidence, 1, right, second, control)?)
                        || (path_connects(&evidence, 0, left, second, control)?
                            && path_connects(&evidence, 1, right, first, control)?))
                {
                    return Err(ClauseError::InvalidPath.into());
                }
                TheoryInference::NegativeEquality(left, right)
            } else {
                if evidence.disequality().is_some() || evidence.paths().len() != 1 {
                    return Err(ClauseError::InvalidConclusion.into());
                }
                if !path_connects(&evidence, 0, left, right, control)? {
                    return Err(ClauseError::InvalidPath.into());
                }
                TheoryInference::PositiveEquality(left, right)
            }
        }
        Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
            if evidence.disequality().is_some()
                || evidence.paths().len() != 1
                || evidence.truths().len() != 1
            {
                return Err(ClauseError::InvalidConclusion.into());
            }
            let truth = evidence.truths()[0];
            if conclusion.negated == truth.value
                || !path_connects(&evidence, 0, term, truth.term, control)?
            {
                return Err(ClauseError::InvalidPath.into());
            }
            TheoryInference::BooleanApplication(term, truth.value)
        }
        _ => return Err(ClauseError::InvalidConclusion.into()),
    };
    build(evidence, Some(conclusion), inference, control)
}

pub(crate) fn check_consequence(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConsequence,
    proposed: &[Literal],
) -> Result<CheckedTheoryClause, ClauseError> {
    let checked = derive_consequence(evidence, claim)?;
    (checked.body() == proposed)
        .then_some(checked)
        .ok_or(ClauseError::WrongBody)
}

pub(crate) fn derive_conflict(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConflict,
) -> Result<CheckedTheoryClause, ClauseError> {
    derive_conflict_inner(evidence, claim, None).map_err(unbounded_error)
}

pub(crate) fn derive_conflict_controlled(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConflict,
    control: &CheckControl,
) -> Result<CheckedTheoryClause, ProducerFailure<ClauseError>> {
    derive_conflict_inner(evidence, claim, Some(control))
}

fn derive_conflict_inner(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConflict,
    control: Option<&CheckControl>,
) -> Result<CheckedTheoryClause, ProducerFailure<ClauseError>> {
    poll(control)?;
    if !matches_source(&evidence, &claim.evidence, control)? {
        return Err(ClauseError::WrongEvidence.into());
    }
    if !evidence.prefix().contains_origin(claim.detected_at)
        || claim.detected_at.index + 1 != evidence.prefix().events().len()
        || evidence.paths().len() != 1
    {
        return Err(ClauseError::InvalidConflict.into());
    }
    let inference = match claim.subject {
        ConflictSubject::Equality(TheoryAtom::Equality(left, right)) => {
            let Some((first, second, _)) = evidence.disequality() else {
                return Err(ClauseError::InvalidConflict.into());
            };
            if !evidence.truths().is_empty()
                || canonical(left, right) != (left, right)
                || (left, right) != (first, second) && (left, right) != (second, first)
            {
                return Err(ClauseError::InvalidConflict.into());
            }
            if !path_connects(&evidence, 0, left, right, control)? {
                return Err(ClauseError::InvalidPath.into());
            }
            TheoryInference::EqualityConflict(left, right)
        }
        ConflictSubject::Boolean(left, right) => {
            if evidence.disequality().is_some() || evidence.truths().len() != 2 {
                return Err(ClauseError::InvalidConflict.into());
            }
            let first = evidence.truths()[0];
            let second = evidence.truths()[1];
            if first.value == second.value
                || !((first.term == left && second.term == right)
                    || (first.term == right && second.term == left))
            {
                return Err(ClauseError::InvalidConflict.into());
            }
            if !path_connects(&evidence, 0, left, right, control)? {
                return Err(ClauseError::InvalidPath.into());
            }
            TheoryInference::BooleanConflict(left, right)
        }
        _ => return Err(ClauseError::InvalidConflict.into()),
    };
    build(evidence, None, inference, control)
}

pub(crate) fn check_conflict(
    evidence: CheckedTheoryEvidence,
    claim: &EqualityConflict,
    proposed: &[Literal],
) -> Result<CheckedTheoryClause, ClauseError> {
    let checked = derive_conflict(evidence, claim)?;
    (checked.body() == proposed)
        .then_some(checked)
        .ok_or(ClauseError::WrongBody)
}

fn build(
    evidence: CheckedTheoryEvidence,
    conclusion: Option<Literal>,
    inference: TheoryInference,
    control: Option<&CheckControl>,
) -> Result<CheckedTheoryClause, ProducerFailure<ClauseError>> {
    let (body, max_cause_index) = expected_body(&evidence, conclusion, control)?;
    Ok(CheckedTheoryClause {
        evidence,
        body,
        conclusion,
        inference,
        max_cause_index,
    })
}

fn expected_body(
    evidence: &CheckedTheoryEvidence,
    conclusion: Option<Literal>,
    control: Option<&CheckControl>,
) -> Result<(Vec<Literal>, Option<usize>), ProducerFailure<ClauseError>> {
    poll(control)?;
    let max_cause_index = evidence
        .premises()
        .last()
        .map(|premise| premise.origin().index);
    let mut seen = HashSet::new();
    let mut body =
        Vec::with_capacity(evidence.premises().len() + usize::from(conclusion.is_some()));
    for premise in evidence.premises() {
        poll(control)?;
        let cause = premise.literal();
        if conclusion.is_some_and(|literal| literal.variable == cause.variable) {
            return Err(ClauseError::SelfCaused.into());
        }
        let negated = Literal {
            variable: cause.variable,
            negated: !cause.negated,
        };
        if seen.insert(negated) {
            body.push(negated);
        }
    }
    if let Some(literal) = conclusion {
        poll(control)?;
        body.push(literal);
    }
    poll(control)?;
    Ok((body, max_cause_index))
}

fn canonical(left: Term, right: Term) -> (Term, Term) {
    if left.identity_key() <= right.identity_key() {
        (left, right)
    } else {
        (right, left)
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::sync::Arc;
    use std::time::Duration;

    use super::*;
    use crate::encoding::Encoding;
    use crate::encoding_check::{check, CheckedEncoding};
    use crate::query::{CheckLimits, QuerySnapshot};
    use crate::sat::{SatClauseId, SatKernel, TheoryClauseStatus, TheoryRegisterError};
    use crate::session::Session;
    use crate::term::{Operator, Sort};
    use crate::theory_check::check_evidence;
    use crate::theory_trail::{EqualityUpdate, TheoryTrail};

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

    #[test]
    fn controlled_certificate_stops_during_body_authentication() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let terms: Vec<_> = (0..5)
            .map(|index| constant(&mut session, &format!("c{index}"), u))
            .collect();
        let adjacent: Vec<_> = terms
            .windows(2)
            .map(|pair| equality(&mut session, pair[0], pair[1]))
            .collect();
        let target = equality(&mut session, terms[0], terms[4]);
        for term in adjacent.iter().copied().chain([target]) {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let mut update = None;
        for term in adjacent {
            update = Some(assign(
                &mut trail,
                &mut kernel,
                literal(&checked, term, false),
            ));
        }
        let update = update.unwrap();
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == literal(&checked, target, false))
            .unwrap();
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        let mut clause = derive_consequence(evidence, claim).unwrap();
        assert_eq!(clause.body().len(), 5);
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
        assert_eq!(clause.check_certificate_controlled(&no_stop), Ok(()));
        let full_ticks = ticks.get();
        assert!(full_ticks > clause.body().len() as u64 + 4);
        let stopped = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(full_ticks - 2)),
                ..CheckLimits::default()
            },
            {
                let ticks = Rc::new(Cell::new(0_u64));
                move || {
                    let tick = ticks.get() + 1;
                    ticks.set(tick);
                    Duration::from_nanos(tick)
                }
            },
        );
        assert!(matches!(
            clause.check_certificate_controlled(&stopped),
            Err(ProducerFailure::Stopped(
                crate::check_control::StopReason::TimedOut
            ))
        ));
        clause.body[0].negated = !clause.body[0].negated;
        assert_eq!(
            clause.check_certificate_controlled(&no_stop),
            Err(ProducerFailure::Invalid(ClauseError::WrongBody))
        );
    }

    fn assign(trail: &mut TheoryTrail, kernel: &mut SatKernel, literal: Literal) -> EqualityUpdate {
        kernel.new_level();
        trail.sync_levels(kernel).unwrap();
        kernel.assign_decision(literal).unwrap();
        let event = *kernel.trail().last().unwrap();
        trail.on_assignment(kernel, event).unwrap()
    }

    fn consequence(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        update: &EqualityUpdate,
        expected: Literal,
    ) -> CheckedTheoryClause {
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == expected)
            .unwrap();
        let evidence = check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap();
        derive_consequence(evidence, claim).unwrap()
    }

    fn conflict(
        checked: &Arc<CheckedEncoding>,
        kernel: &SatKernel,
        update: &EqualityUpdate,
    ) -> CheckedTheoryClause {
        let claim = update.conflict.as_ref().unwrap();
        let evidence = check_evidence(Arc::clone(checked), kernel, &claim.evidence).unwrap();
        derive_conflict(evidence, claim).unwrap()
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum Value {
        Boolean(bool),
        Domain(u8),
    }

    #[derive(Clone, Copy)]
    struct Model {
        constants: [u8; 3],
        function: [u8; 2],
        predicate: [bool; 2],
    }

    fn interpreted_term(snapshot: &QuerySnapshot, term: Term, model: Model) -> Value {
        let node = snapshot.term(term).unwrap();
        let args: Vec<Value> = node
            .arguments
            .iter()
            .map(|&child| interpreted_term(snapshot, child, model))
            .collect();
        match node.operator {
            Operator::Apply(declaration) => {
                let name = snapshot.declaration(declaration).unwrap().name.as_str();
                match name {
                    "a" => Value::Domain(model.constants[0]),
                    "b" => Value::Domain(model.constants[1]),
                    "c" => Value::Domain(model.constants[2]),
                    "f" => {
                        let [argument] = args.as_slice() else {
                            panic!("f arity");
                        };
                        let index = match argument {
                            Value::Domain(index) => usize::from(*index),
                            Value::Boolean(value) => usize::from(*value),
                        };
                        Value::Domain(model.function[index])
                    }
                    "p" => {
                        let [Value::Domain(index)] = args.as_slice() else {
                            panic!("p domain");
                        };
                        Value::Boolean(model.predicate[usize::from(*index)])
                    }
                    _ => panic!("unknown interpretation {name}"),
                }
            }
            Operator::BoolConst(value) => Value::Boolean(value),
            Operator::Equal => Value::Boolean(args[0] == args[1]),
            Operator::Not => {
                let [Value::Boolean(value)] = args.as_slice() else {
                    panic!("not Boolean");
                };
                Value::Boolean(!value)
            }
            Operator::And => {
                Value::Boolean(args.iter().all(|value| *value == Value::Boolean(true)))
            }
            _ => panic!("unused operator"),
        }
    }

    fn interpreted_literal(snapshot: &QuerySnapshot, literal: Literal, model: Model) -> bool {
        let value = match literal.variable {
            Variable::Theory(TheoryAtom::Equality(left, right)) => {
                interpreted_term(snapshot, left, model) == interpreted_term(snapshot, right, model)
            }
            Variable::Theory(TheoryAtom::BooleanApplication(term)) | Variable::Definition(term) => {
                interpreted_term(snapshot, term, model) == Value::Boolean(true)
            }
            _ => panic!("unexpected SAT variable in theory lemma"),
        };
        value != literal.negated
    }

    fn assert_finite_valid(clause: &CheckedTheoryClause) {
        let snapshot = clause.evidence().checked().encoding().snapshot();
        for constants in 0..8 {
            for function in 0..4 {
                for predicate in 0..4 {
                    let model = Model {
                        constants: [constants & 1, (constants >> 1) & 1, (constants >> 2) & 1],
                        function: [function & 1, (function >> 1) & 1],
                        predicate: [predicate & 1 != 0, predicate & 2 != 0],
                    };
                    assert!(
                        clause
                            .body()
                            .iter()
                            .any(|&literal| interpreted_literal(snapshot, literal, model)),
                        "countermodel {constants}, {function}, {predicate}: {:?}",
                        clause.body()
                    );
                }
            }
        }
    }

    #[test]
    fn congruence_positive_negative_and_root_reflexivity_are_globally_valid() {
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
        let fab = equality(&mut session, fa, fb);
        for term in [aa, ab, bc, ac, fab] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let root = consequence(
            &checked,
            &kernel,
            &trail.discover(),
            literal(&checked, aa, false),
        );
        assert_eq!(root.body(), &[literal(&checked, aa, false)]);
        assert_eq!(root.max_cause_index(), None);
        assert_finite_valid(&root);

        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let positive = consequence(&checked, &kernel, &update, literal(&checked, fab, false));
        assert_eq!(positive.max_cause_index(), Some(0));
        assert_finite_valid(&positive);
        let claim = update
            .consequences
            .iter()
            .find(|claim| claim.literal == literal(&checked, fab, false))
            .unwrap();
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        assert!(check_consequence(evidence, claim, positive.body()).is_ok());

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_finite_valid(&positive);
        assert_eq!(positive.prefix().events().len(), 1);
        assert_eq!(positive.conclusion(), Some(literal(&checked, fab, false)));

        let negative_update = assign(&mut trail, &mut kernel, literal(&checked, bc, true));
        assert!(negative_update.conflict.is_none());
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let negative = consequence(&checked, &kernel, &update, literal(&checked, ac, true));
        assert_eq!(negative.max_cause_index(), Some(1));
        assert_finite_valid(&negative);
        assert!(matches!(
            kernel
                .register_theory_clause(
                    &checked,
                    negative,
                    #[cfg(feature = "proofs")]
                    None,
                )
                .unwrap()
                .status,
            TheoryClauseStatus::Unit(_)
        ));
    }

    #[test]
    fn disequality_clash_and_boolean_application_and_conflict_are_globally_valid() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let ab = equality(&mut session, a, b);
        let aa = equality(&mut session, a, a);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        for term in [aa, ab, pa, pb] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let update = assign(&mut trail, &mut kernel, literal(&checked, pa, true));
        let implied = consequence(&checked, &kernel, &update, literal(&checked, pb, true));
        assert_finite_valid(&implied);

        let conflict_update = assign(&mut trail, &mut kernel, literal(&checked, pb, false));
        let boolean_conflict = conflict(&checked, &kernel, &conflict_update);
        assert!(matches!(
            boolean_conflict.inference(),
            TheoryInference::BooleanConflict(_, _)
        ));
        assert_finite_valid(&boolean_conflict);
        let claim = conflict_update.conflict.as_ref().unwrap();
        let authenticated =
            || check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        assert!(check_conflict(authenticated(), claim, boolean_conflict.body()).is_ok());
        let mut altered = claim.clone();
        altered.subject = ConflictSubject::Boolean(a, b);
        assert!(matches!(
            derive_conflict(authenticated(), &altered),
            Err(ClauseError::InvalidConflict)
        ));
        altered = claim.clone();
        altered.detected_at.index -= 1;
        assert!(matches!(
            derive_conflict(authenticated(), &altered),
            Err(ClauseError::InvalidConflict)
        ));
        altered = claim.clone();
        altered.evidence.truth_origins[0].value = !altered.evidence.truth_origins[0].value;
        assert!(matches!(
            derive_conflict(authenticated(), &altered),
            Err(ClauseError::WrongEvidence)
        ));
        assert_eq!(
            kernel
                .register_theory_clause(
                    &checked,
                    implied,
                    #[cfg(feature = "proofs")]
                    None,
                )
                .unwrap()
                .status,
            TheoryClauseStatus::Conflict
        );
        let registered = kernel
            .register_theory_clause(
                &checked,
                boolean_conflict,
                #[cfg(feature = "proofs")]
                None,
            )
            .unwrap();
        assert_eq!(registered.status, TheoryClauseStatus::Conflict);
        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assert_finite_valid(
            kernel
                .retain_clause(registered.id)
                .unwrap()
                .checked_theory()
                .unwrap(),
        );

        let update = assign(&mut trail, &mut kernel, literal(&checked, aa, true));
        assert!(update.conflict.is_some());
        let equality_conflict = conflict(&checked, &kernel, &update);
        assert_finite_valid(&equality_conflict);
        let claim = update.conflict.as_ref().unwrap();
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        assert!(check_conflict(evidence, claim, equality_conflict.body()).is_ok());
        let mut altered = claim.clone();
        altered.subject = ConflictSubject::Equality(TheoryAtom::Equality(a, b));
        let evidence = check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        assert!(matches!(
            derive_conflict(evidence, &altered),
            Err(ClauseError::InvalidConflict)
        ));
    }

    #[test]
    fn boolean_arguments_aliases_and_definitions_preserve_canonical_causes() {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let a = constant(&mut session, "a", u);
        let b = constant(&mut session, "b", u);
        let ab = equality(&mut session, a, b);
        let ba = equality(&mut session, b, a);
        let boolean = session.bool_sort();
        let p = session.declare("p", &[u], boolean).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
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
        for term in [alias_target, argument_target, definition_target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let alias = consequence(
            &checked,
            &kernel,
            &update,
            literal(&checked, alias_target, false),
        );
        assert_eq!(alias.body().len(), 2);
        assert_finite_valid(&alias);

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assign(&mut trail, &mut kernel, literal(&checked, pa, false));
        let update = assign(&mut trail, &mut kernel, literal(&checked, truth, false));
        let argument = consequence(
            &checked,
            &kernel,
            &update,
            literal(&checked, argument_target, false),
        );
        assert_finite_valid(&argument);
        assert_eq!(argument.body().len(), 3);

        let update = assign(
            &mut trail,
            &mut kernel,
            literal(&checked, conjunction, false),
        );
        let definition = consequence(
            &checked,
            &kernel,
            &update,
            literal(&checked, definition_target, false),
        );
        assert!(definition.body().iter().any(|literal| {
            literal.variable == Variable::Definition(conjunction) && literal.negated
        }));
        assert_finite_valid(&definition);
    }

    #[test]
    fn changed_claim_source_and_clause_body_are_rejected() {
        let mut session = Session::new();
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
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let claim = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, target, false))
            .unwrap();
        let fresh = || check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap();
        let valid = derive_consequence(fresh(), claim).unwrap();
        let body = valid.body();
        assert_eq!(body.len(), 2);
        assert!(check_consequence(fresh(), claim, body).is_ok());
        assert!(matches!(
            check_consequence(fresh(), claim, &body[1..]),
            Err(ClauseError::WrongBody)
        ));
        let mut changed = body.to_vec();
        changed[0].negated = !changed[0].negated;
        assert!(matches!(
            check_consequence(fresh(), claim, &changed),
            Err(ClauseError::WrongBody)
        ));
        changed = body.to_vec();
        changed.push(checked.encoding().assertions()[0].selector);
        assert!(matches!(
            check_consequence(fresh(), claim, &changed),
            Err(ClauseError::WrongBody)
        ));
        changed = body.to_vec();
        changed.swap(0, 1);
        assert!(matches!(
            check_consequence(fresh(), claim, &changed),
            Err(ClauseError::WrongBody)
        ));

        let mut altered = claim.clone();
        altered.literal.negated = true;
        assert!(matches!(
            derive_consequence(fresh(), &altered),
            Err(ClauseError::InvalidConclusion)
        ));
        altered = claim.clone();
        altered.literal = literal(&checked, ab, false);
        assert!(matches!(
            derive_consequence(fresh(), &altered),
            Err(ClauseError::InvalidPath)
        ));
        altered = claim.clone();
        let explicit = altered
            .evidence
            .witnesses
            .iter_mut()
            .find(|owned| owned.equality_origin.is_some())
            .unwrap();
        explicit
            .equality_origin
            .as_mut()
            .unwrap()
            .event
            .literal
            .negated = true;
        assert!(matches!(
            derive_consequence(fresh(), &altered),
            Err(ClauseError::WrongEvidence)
        ));
        altered = claim.clone();
        altered.evidence.prefix = Arc::new(
            altered
                .evidence
                .prefix
                .with_events(altered.evidence.prefix.events().to_vec()),
        );
        assert!(matches!(
            derive_consequence(fresh(), &altered),
            Err(ClauseError::WrongEvidence)
        ));

        let mut self_claim = claim.clone();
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
        let self_evidence =
            check_evidence(Arc::clone(&checked), &kernel, &self_claim.evidence).unwrap();
        assert!(matches!(
            derive_consequence(self_evidence, &self_claim),
            Err(ClauseError::SelfCaused)
        ));
        assert!(!valid
            .prefix()
            .precedes(valid.evidence().premises()[0].origin(), 0));
        assert_eq!(valid.check_certificate(), Ok(()));
        let mut changed = derive_consequence(fresh(), claim).unwrap();
        changed.body[0].negated = !changed.body[0].negated;
        assert_eq!(changed.check_certificate(), Err(ClauseError::WrongBody));
        let mut wrong_inference = derive_consequence(fresh(), claim).unwrap();
        wrong_inference.inference = TheoryInference::EqualityConflict(a, b);
        assert_eq!(
            wrong_inference.check_certificate(),
            Err(ClauseError::InvalidConclusion)
        );
        assert_eq!(
            kernel.register_theory_clause(
                &checked,
                changed,
                #[cfg(feature = "proofs")]
                None,
            ),
            Err(TheoryRegisterError::InvalidClause)
        );
        assert!(kernel
            .retain_clause(SatClauseId::DelayedTheory(1))
            .is_none());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn proof_mode_derives_same_nontrivial_clauses_as_default_evidence_path() {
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
        let c = constant(&mut session, "c", u);
        let f = session.declare("f", &[u], u).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let ab = equality(&mut session, a, b);
        let bc = equality(&mut session, b, c);
        let ac = equality(&mut session, a, c);
        let target = equality(&mut session, fa, fb);
        for term in [ab, bc, ac, target] {
            session.assert(term, None).unwrap();
        }
        let checked = checked(&mut session);
        let proofs = ProofStore::new(&checked).unwrap();
        let mut kernel = SatKernel::new(&checked);
        let mut trail = TheoryTrail::new(Arc::clone(&checked), &kernel).unwrap();
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let claim = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, target, false))
            .unwrap();
        let plain = derive_consequence(
            check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap(),
            claim,
        )
        .unwrap();
        let proven = derive_consequence(
            crate::theory_check::check_evidence_with_proofs(
                Arc::clone(&checked),
                &kernel,
                &claim.evidence,
                &proofs,
            )
            .unwrap(),
            claim,
        )
        .unwrap();
        assert_eq!(plain.body(), proven.body());
        assert_eq!(
            proven.body(),
            &[
                literal(&checked, ab, true),
                literal(&checked, target, false)
            ]
        );
        assert_eq!(
            proven.inference(),
            TheoryInference::PositiveEquality(fa, fb)
        );
        assert_finite_valid(&proven);

        let removed = kernel.backtrack_to(0).unwrap();
        trail.on_backtrack(&kernel, &removed).unwrap();
        assign(&mut trail, &mut kernel, literal(&checked, bc, true));
        let update = assign(&mut trail, &mut kernel, literal(&checked, ab, false));
        let claim = update
            .consequences
            .iter()
            .find(|candidate| candidate.literal == literal(&checked, ac, true))
            .unwrap();
        let plain = derive_consequence(
            check_evidence(Arc::clone(&checked), &kernel, &claim.evidence).unwrap(),
            claim,
        )
        .unwrap();
        let proven = derive_consequence(
            crate::theory_check::check_evidence_with_proofs(
                Arc::clone(&checked),
                &kernel,
                &claim.evidence,
                &proofs,
            )
            .unwrap(),
            claim,
        )
        .unwrap();
        assert_eq!(plain.body(), proven.body());
        assert_eq!(proven.inference(), TheoryInference::NegativeEquality(a, c));
        assert_finite_valid(&proven);
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn learned_premise_clause_retains_proof_and_rejects_missing_ancestry() {
        use crate::conflict::ProofStore;
        use crate::congruence::{Congruence, WitnessKind};
        use crate::query::{ProofMode, SessionConfig};
        use crate::sat::SatClauseId;
        use crate::search::{Search, SearchLimits, SearchOutcome};
        use crate::theory_check::{check_evidence_with_proofs, EvidenceError};
        use crate::theory_trail::{EventOrigin, FrozenEvidence, FrozenPrefix, OwnedWitness};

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
        session.assert(root, None).unwrap();
        session.assert(target, None).unwrap();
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
            .expect("SAT learns the premise equality");

        let mut closure = Congruence::from_checked(&checked).unwrap();
        closure.merge(a, b).unwrap();
        let path = closure.witness_path(fa, fb).unwrap().unwrap();
        let origin = EventOrigin { event, index };
        let evidence = FrozenEvidence {
            prefix: Arc::new(FrozenPrefix::from_live(&checked, search.kernel())),
            paths: vec![path],
            witnesses: closure
                .witnesses()
                .iter()
                .map(|witness| OwnedWitness {
                    witness: witness.clone(),
                    equality_origin: matches!(witness.kind, WitnessKind::Explicit)
                        .then_some(origin),
                    boolean_origins: None,
                })
                .collect(),
            disequality_origin: None,
            truth_origins: Vec::new(),
        };
        let claim = EqualityConsequence {
            literal: literal(&checked, target, false),
            evidence,
        };
        assert!(matches!(
            check_evidence(Arc::clone(&checked), search.kernel(), &claim.evidence),
            Err(EvidenceError::InvalidReason)
        ));
        let missing = ProofStore::new(&checked).unwrap();
        assert!(matches!(
            check_evidence_with_proofs(
                Arc::clone(&checked),
                search.kernel(),
                &claim.evidence,
                &missing,
            ),
            Err(EvidenceError::InvalidReason)
        ));
        let authenticated = check_evidence_with_proofs(
            Arc::clone(&checked),
            search.kernel(),
            &claim.evidence,
            search.proof_store().unwrap(),
        )
        .unwrap();
        let clause = check_consequence(
            authenticated,
            &claim,
            &[
                literal(&checked, ab, true),
                literal(&checked, target, false),
            ],
        )
        .unwrap();
        assert_eq!(clause.max_cause_index(), Some(index));
        let proof = clause.evidence().premises()[0].proof().unwrap();
        assert_eq!(proof.id(), event.reason.unwrap());
        assert!(proof.check(&checked).is_ok());
        assert_finite_valid(&clause);
        drop(search);
        assert!(clause.evidence().premises()[0]
            .proof()
            .unwrap()
            .check(&checked)
            .is_ok());
    }
}
