use std::collections::{HashMap, HashSet};

use crate::check_control::{CheckControl, ProducerFailure};
use crate::encoding::{
    Clause, ClauseId, DefinitionRule, EncodedAssertion, EncodedAssumption, Encoding, IteBranch,
    Literal, TheoryAtom, Variable,
};
#[cfg(feature = "proofs")]
use crate::query::ProofMode;
use crate::query::{QuerySnapshot, SnapshotTerm};
use crate::term::{Operator, Sort, Term};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckError {
    WrongCapture,
    InvalidSupport(Term),
    ReusedAssertion,
    WrongLiterals,
    WrongAtoms,
    WrongAssertions,
    WrongAssumptions,
    WrongClauses,
}

type CheckResult<T> = Result<T, ProducerFailure<CheckError>>;

fn poll(control: Option<&CheckControl>) -> CheckResult<()> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

pub(crate) struct CheckedEncoding {
    encoding: Encoding,
    source_positions: HashMap<ClauseId, usize>,
    #[cfg(feature = "proofs")]
    origins: Option<Vec<ClauseId>>,
}

impl CheckedEncoding {
    pub fn encoding(&self) -> &Encoding {
        &self.encoding
    }

    pub(crate) fn source_position(&self, id: ClauseId) -> Option<usize> {
        self.source_positions.get(&id).copied()
    }

    #[cfg(feature = "proofs")]
    pub fn checked_origins(&self) -> Option<&[ClauseId]> {
        self.origins.as_deref()
    }

    #[cfg(all(test, feature = "proofs"))]
    pub(crate) fn set_origin_for_test(&mut self, position: usize, origin: ClauseId) {
        self.origins.as_mut().unwrap()[position] = origin;
    }
}

struct Expected<'a> {
    source: &'a QuerySnapshot,
    control: Option<&'a CheckControl>,
    literals: HashMap<Term, Literal>,
    atoms: HashSet<TheoryAtom>,
    clauses: Vec<Clause>,
}

pub(crate) fn check(
    encoding: Encoding,
    source: &QuerySnapshot,
) -> Result<CheckedEncoding, CheckError> {
    check_impl(encoding, source, None).map_err(|failure| match failure {
        ProducerFailure::Invalid(error) => error,
        ProducerFailure::Stopped(_) => unreachable!("uncontrolled encoding check cannot stop"),
    })
}

/// Checks an encoding independently under the active check control.
pub(crate) fn check_controlled(
    encoding: Encoding,
    source: &QuerySnapshot,
    control: &CheckControl,
) -> CheckResult<CheckedEncoding> {
    check_impl(encoding, source, Some(control))
}

fn check_impl<'a>(
    encoding: Encoding,
    source: &'a QuerySnapshot,
    control: Option<&'a CheckControl>,
) -> CheckResult<CheckedEncoding> {
    poll(control)?;
    if !encoding.snapshot.same_capture(source) {
        return Err(CheckError::WrongCapture.into());
    }
    let mut expected = Expected {
        source,
        control,
        literals: HashMap::new(),
        atoms: HashSet::new(),
        clauses: Vec::new(),
    };
    let mut roots = Vec::new();
    for assertion in source.assertions() {
        poll(control)?;
        roots.push(assertion.term);
    }
    for assumption in source.assumptions() {
        poll(control)?;
        roots.push(assumption.term);
    }
    for term in expected.postorder(&roots)? {
        poll(control)?;
        expected.encode(term)?;
    }

    let mut identifiers = HashSet::new();
    let mut assertions = Vec::with_capacity(source.assertions().len());
    for assertion in source.assertions() {
        poll(control)?;
        if !identifiers.insert(assertion.id) {
            return Err(CheckError::ReusedAssertion.into());
        }
        let root_literal = expected.literal(assertion.term)?;
        let selector = positive(Variable::Selector(assertion.id));
        assertions.push(EncodedAssertion {
            id: assertion.id,
            root: assertion.term,
            selector,
            root_literal,
        });
        expected.clauses.push(Clause {
            id: ClauseId::AssertionRoot(assertion.id),
            literals: vec![negative(selector), root_literal],
        });
    }
    let mut assumptions = Vec::with_capacity(source.assumptions().len());
    for (ordinal, &original) in source.assumptions().iter().enumerate() {
        poll(control)?;
        let atom_node = expected.node(original.atom)?;
        let valid_atom = if let Some(textual) = source.assumption_source(ordinal) {
            textual.term == original.term
                && textual
                    .assumption_symbol()
                    .is_some_and(|(_, negated)| negated == original.negated)
                && expected.is_boolean(original.atom)?
        } else {
            matches!(atom_node.operator, Operator::Apply(declaration)
                if source.declaration(declaration).is_some_and(|view| view.arguments.is_empty())
                && expected.is_boolean(original.atom).unwrap_or(false))
        };
        let valid_form = if original.negated {
            expected.node(original.term).is_ok_and(|view| {
                view.operator == Operator::Not && view.arguments == [original.atom]
            })
        } else {
            original.term == original.atom
        };
        if !valid_atom || !valid_form {
            return Err(CheckError::InvalidSupport(original.term).into());
        }
        let literal = expected.literal(original.atom)?;
        assumptions.push(EncodedAssumption {
            original,
            literal: if original.negated {
                negative(literal)
            } else {
                literal
            },
        });
    }

    if encoding.term_literals.len() != expected.literals.len() {
        return Err(CheckError::WrongLiterals.into());
    }
    for (term, literal) in &encoding.term_literals {
        poll(control)?;
        if expected.literals.get(term) != Some(literal) {
            return Err(CheckError::WrongLiterals.into());
        }
    }
    if encoding.theory_atoms.len() != expected.atoms.len() {
        return Err(CheckError::WrongAtoms.into());
    }
    for atom in &encoding.theory_atoms {
        poll(control)?;
        if !expected.atoms.contains(atom) {
            return Err(CheckError::WrongAtoms.into());
        }
    }
    if !same_items(&encoding.assertions, &assertions, control)? {
        return Err(CheckError::WrongAssertions.into());
    }
    if !same_items(&encoding.assumptions, &assumptions, control)? {
        return Err(CheckError::WrongAssumptions.into());
    }
    let source_positions = same_clauses(&encoding.clauses, &expected.clauses, control)?
        .ok_or(CheckError::WrongClauses)?;
    #[cfg(feature = "proofs")]
    let origins = if source.config().proof_mode == ProofMode::Enabled {
        let mut origins = Vec::with_capacity(encoding.clauses.len());
        for clause in &encoding.clauses {
            poll(control)?;
            origins.push(clause.id);
        }
        Some(origins)
    } else {
        None
    };
    poll(control)?;
    Ok(CheckedEncoding {
        encoding,
        source_positions,
        #[cfg(feature = "proofs")]
        origins,
    })
}

fn same_items<T: PartialEq>(
    actual: &[T],
    expected: &[T],
    control: Option<&CheckControl>,
) -> CheckResult<bool> {
    if actual.len() != expected.len() {
        return Ok(false);
    }
    for (left, right) in actual.iter().zip(expected) {
        poll(control)?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_clauses(
    actual: &[Clause],
    expected: &[Clause],
    control: Option<&CheckControl>,
) -> CheckResult<Option<HashMap<ClauseId, usize>>> {
    if actual.len() != expected.len() {
        return Ok(None);
    }
    let mut by_id = HashMap::with_capacity(actual.len());
    for (position, clause) in actual.iter().enumerate() {
        poll(control)?;
        if by_id.insert(clause.id, position).is_some() {
            return Ok(None);
        }
    }
    for clause in expected {
        poll(control)?;
        let Some(&position) = by_id.get(&clause.id) else {
            return Ok(None);
        };
        if !same_items(&actual[position].literals, &clause.literals, control)? {
            return Ok(None);
        }
    }
    Ok(Some(by_id))
}

fn positive(variable: Variable) -> Literal {
    Literal {
        variable,
        negated: false,
    }
}

fn negative(literal: Literal) -> Literal {
    Literal {
        negated: !literal.negated,
        ..literal
    }
}

impl Expected<'_> {
    fn poll(&self) -> CheckResult<()> {
        poll(self.control)
    }

    fn node(&self, term: Term) -> Result<&SnapshotTerm, CheckError> {
        self.source
            .term(term)
            .ok_or(CheckError::InvalidSupport(term))
    }

    fn literal(&self, term: Term) -> Result<Literal, CheckError> {
        self.literals
            .get(&term)
            .copied()
            .ok_or(CheckError::InvalidSupport(term))
    }

    fn is_boolean(&self, term: Term) -> Result<bool, CheckError> {
        let sort = self.node(term)?.sort;
        Ok(self
            .source
            .sort(sort)
            .ok_or(CheckError::InvalidSupport(term))?
            .name
            .is_none())
    }

    fn postorder(&self, roots: &[Term]) -> CheckResult<Vec<Term>> {
        let mut completed = HashSet::new();
        let mut active = HashSet::new();
        let mut ordered = Vec::new();
        let mut pending = Vec::with_capacity(roots.len());
        for &term in roots.iter().rev() {
            self.poll()?;
            pending.push((term, false));
        }
        while let Some((term, expanded)) = pending.pop() {
            self.poll()?;
            if expanded {
                active.remove(&term);
                completed.insert(term);
                ordered.push(term);
            } else if active.contains(&term) {
                return Err(CheckError::InvalidSupport(term).into());
            } else if !completed.contains(&term) {
                active.insert(term);
                pending.push((term, true));
                for &child in self.node(term)?.arguments.iter().rev() {
                    self.poll()?;
                    pending.push((child, false));
                }
            }
        }
        Ok(ordered)
    }

    fn require_sort(&self, term: Term, sort: Sort) -> Result<(), CheckError> {
        if self.node(term)?.sort == sort {
            Ok(())
        } else {
            Err(CheckError::InvalidSupport(term))
        }
    }

    fn validate(&self, term: Term, node: &SnapshotTerm) -> CheckResult<()> {
        let args = &node.arguments;
        let invalid = || CheckError::InvalidSupport(term);
        if self.source.sort(node.sort).is_none() {
            return Err(invalid().into());
        }
        let bool_sort = self.is_boolean(term)?;
        match node.operator {
            Operator::BoolConst(_) if args.is_empty() && bool_sort => {}
            Operator::Apply(declaration) => {
                let signature = self.source.declaration(declaration).ok_or_else(invalid)?;
                if signature.result != node.sort || signature.arguments.len() != args.len() {
                    return Err(invalid().into());
                }
                for (&child, &sort) in args.iter().zip(&signature.arguments) {
                    self.poll()?;
                    self.require_sort(child, sort)?;
                }
            }
            Operator::Equal | Operator::Distinct if bool_sort && args.len() >= 2 => {
                let sort = self.node(args[0])?.sort;
                if node.operator == Operator::Equal && args.len() != 2 {
                    return Err(invalid().into());
                }
                for &child in args {
                    self.poll()?;
                    self.require_sort(child, sort)?;
                }
            }
            Operator::Not if bool_sort && args.len() == 1 && self.is_boolean(args[0])? => {}
            Operator::And | Operator::Or
                if bool_sort
                    && args.len() >= 2
                    && args
                        .iter()
                        .try_fold(true, |all, &child| -> CheckResult<bool> {
                            self.poll()?;
                            let child_boolean = self.is_boolean(child)?;
                            Ok(all && child_boolean)
                        })? => {}
            Operator::Implies | Operator::Xor
                if bool_sort
                    && args.len() == 2
                    && self.is_boolean(args[0])?
                    && self.is_boolean(args[1])? => {}
            Operator::Ite if args.len() == 3 && self.is_boolean(args[0])? => {
                self.require_sort(args[1], node.sort)?;
                self.require_sort(args[2], node.sort)?;
            }
            _ => return Err(invalid().into()),
        }
        Ok(())
    }

    fn equality(&mut self, first: Term, second: Term) -> Literal {
        let (left, right) = if first.identity_key() <= second.identity_key() {
            (first, second)
        } else {
            (second, first)
        };
        let atom = TheoryAtom::Equality(left, right);
        self.atoms.insert(atom);
        positive(Variable::Theory(atom))
    }

    fn definition(
        &mut self,
        term: Term,
        rule: DefinitionRule,
        lists: Vec<Vec<Literal>>,
    ) -> CheckResult<()> {
        for (index, literals) in lists.into_iter().enumerate() {
            self.poll()?;
            self.clauses.push(Clause {
                id: ClauseId::Definition { term, rule, index },
                literals,
            });
        }
        Ok(())
    }

    fn encode(&mut self, term: Term) -> CheckResult<()> {
        let node = self.node(term)?.clone();
        self.validate(term, &node)?;
        if !self.is_boolean(term)? {
            if node.operator == Operator::Ite {
                let condition = self.literal(node.arguments[0])?;
                let then_equality = self.equality(term, node.arguments[1]);
                let else_equality = self.equality(term, node.arguments[2]);
                self.clauses.push(Clause {
                    id: ClauseId::IteWitness {
                        term,
                        branch: IteBranch::Then,
                    },
                    literals: vec![negative(condition), then_equality],
                });
                self.clauses.push(Clause {
                    id: ClauseId::IteWitness {
                        term,
                        branch: IteBranch::Else,
                    },
                    literals: vec![condition, else_equality],
                });
            }
            return Ok(());
        }
        if let Operator::Apply(_) = node.operator {
            let atom = TheoryAtom::BooleanApplication(term);
            self.atoms.insert(atom);
            self.literals.insert(term, positive(Variable::Theory(atom)));
            return Ok(());
        }
        if node.operator == Operator::Equal && !self.is_boolean(node.arguments[0])? {
            let literal = self.equality(node.arguments[0], node.arguments[1]);
            self.literals.insert(term, literal);
            return Ok(());
        }
        let out = positive(Variable::Definition(term));
        self.literals.insert(term, out);
        let mut args = Vec::new();
        if node.operator != Operator::Distinct || self.is_boolean(node.arguments[0])? {
            args.reserve(node.arguments.len());
            for &child in &node.arguments {
                self.poll()?;
                args.push(self.literal(child)?);
            }
        }
        let (rule, clauses) = match node.operator {
            Operator::BitVector(_) => return Err(CheckError::InvalidSupport(term).into()),
            Operator::BoolConst(value) => (
                DefinitionRule::Constant,
                vec![vec![if value { out } else { negative(out) }]],
            ),
            Operator::Not => (
                DefinitionRule::Not,
                vec![vec![negative(out), negative(args[0])], vec![out, args[0]]],
            ),
            Operator::And | Operator::Or | Operator::Implies => {
                let (inputs, is_and, rule) = match node.operator {
                    Operator::And => (args, true, DefinitionRule::And),
                    Operator::Or => (args, false, DefinitionRule::Or),
                    _ => (
                        vec![negative(args[0]), args[1]],
                        false,
                        DefinitionRule::Implies,
                    ),
                };
                (
                    rule,
                    conjunction_or_disjunction(out, &inputs, is_and, self.control)?,
                )
            }
            Operator::Xor | Operator::Equal => {
                let left = args[0];
                let right = args[1];
                if node.operator == Operator::Xor {
                    (DefinitionRule::Xor, exclusive_or(out, left, right))
                } else {
                    (
                        DefinitionRule::BooleanEquality,
                        vec![
                            vec![negative(out), left, negative(right)],
                            vec![negative(out), negative(left), right],
                            vec![out, left, right],
                            vec![out, negative(left), negative(right)],
                        ],
                    )
                }
            }
            Operator::Ite => (
                DefinitionRule::Ite,
                vec![
                    vec![negative(args[0]), negative(out), args[1]],
                    vec![negative(args[0]), out, negative(args[1])],
                    vec![args[0], negative(out), args[2]],
                    vec![args[0], out, negative(args[2])],
                ],
            ),
            Operator::Distinct => {
                let mut pair_literals = Vec::new();
                let boolean_args = self.is_boolean(node.arguments[0])?;
                for left in 0..node.arguments.len() {
                    for right in left + 1..node.arguments.len() {
                        self.poll()?;
                        if boolean_args {
                            let pair = positive(Variable::DistinctPair { term, left, right });
                            for (index, literals) in exclusive_or(pair, args[left], args[right])
                                .into_iter()
                                .enumerate()
                            {
                                self.clauses.push(Clause {
                                    id: ClauseId::DistinctPair {
                                        term,
                                        left,
                                        right,
                                        index,
                                    },
                                    literals,
                                });
                            }
                            pair_literals.push(pair);
                        } else {
                            pair_literals.push(negative(
                                self.equality(node.arguments[left], node.arguments[right]),
                            ));
                        }
                    }
                }
                (
                    if boolean_args {
                        DefinitionRule::BooleanDistinct
                    } else {
                        DefinitionRule::NonBooleanDistinct
                    },
                    conjunction_or_disjunction(out, &pair_literals, true, self.control)?,
                )
            }
            Operator::Apply(_) => unreachable!("application returned above"),
        };
        self.definition(term, rule, clauses)?;
        Ok(())
    }
}

fn conjunction_or_disjunction(
    out: Literal,
    inputs: &[Literal],
    conjunction: bool,
    control: Option<&CheckControl>,
) -> CheckResult<Vec<Vec<Literal>>> {
    let mut clauses = Vec::with_capacity(inputs.len() + 1);
    for &input in inputs {
        poll(control)?;
        clauses.push(if conjunction {
            vec![negative(out), input]
        } else {
            vec![out, negative(input)]
        });
    }
    let mut reverse = vec![if conjunction { out } else { negative(out) }];
    for &input in inputs {
        poll(control)?;
        reverse.push(if conjunction { negative(input) } else { input });
    }
    clauses.push(reverse);
    Ok(clauses)
}

fn exclusive_or(out: Literal, left: Literal, right: Literal) -> Vec<Vec<Literal>> {
    vec![
        vec![negative(out), left, right],
        vec![negative(out), negative(left), negative(right)],
        vec![out, left, negative(right)],
        vec![out, negative(left), right],
    ]
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::check_control::StopReason;
    use crate::definition::define_fun;
    use crate::elaboration::elaborate;
    use crate::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
    use crate::reader::{ReadOutcome, SExpr, SExprReader};
    #[cfg(not(feature = "proofs"))]
    use crate::session::SessionError;
    use crate::session::{QueryAssumption, Session};

    fn snapshot(session: &mut Session, assumptions: &[Term]) -> QuerySnapshot {
        session
            .prepare_query(assumptions, CheckLimits::default())
            .unwrap()
    }

    fn deep_snapshot() -> QuerySnapshot {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let declaration = session.declare("p", &[], boolean).unwrap();
        let mut root = session.apply(declaration, &[]).unwrap();
        for _ in 0..80 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        snapshot(&mut session, &[])
    }

    fn wide_distinct_snapshot() -> QuerySnapshot {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let mut terms = Vec::new();
        for index in 0..40 {
            let declaration = session.declare(format!("a{index}"), &[], sort).unwrap();
            terms.push(session.apply(declaration, &[]).unwrap());
        }
        let root = session.construct(Operator::Distinct, &terms).unwrap();
        session.assert(root, None).unwrap();
        snapshot(&mut session, &[])
    }

    #[test]
    fn controlled_checker_stops_during_postorder_without_artifact() {
        let source = deep_snapshot();
        let encoding = encoded(&source);
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= 20 {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            check_controlled(encoding, &source, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 20);
        assert_eq!((control.steps(), control.conflicts()), (0, 0));
    }

    #[test]
    fn controlled_checker_stops_during_distinct_pairs_without_artifact() {
        let source = wide_distinct_snapshot();
        let encoding = encoded(&source);
        let token = CancellationToken::new();
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: Some(token.clone()),
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() == 350 {
                        token.cancel();
                    }
                    Duration::ZERO
                }
            },
        );
        assert!(matches!(
            check_controlled(encoding, &source, &control),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert_eq!(calls.get(), 350);
        assert_eq!((control.steps(), control.conflicts()), (0, 0));
    }

    #[test]
    fn controlled_checker_preserves_invalid_category_and_origins() {
        let source = wide_distinct_snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let checked = check_controlled(encoded(&source), &source, &control).unwrap();
        assert_eq!(checked.encoding().clauses, encoded(&source).clauses);
        #[cfg(feature = "proofs")]
        assert_eq!(checked.checked_origins(), None);

        let mut changed = encoded(&source);
        changed.clauses[0].literals[0].negated ^= true;
        assert!(matches!(
            check_controlled(changed, &source, &control),
            Err(ProducerFailure::Invalid(CheckError::WrongClauses))
        ));
    }

    #[test]
    fn controlled_clause_comparison_polls_each_literal() {
        let source = wide_distinct_snapshot();
        let encoding = encoded(&source);
        let mut clause = encoding.clauses[0].clone();
        clause.literals = vec![clause.literals[0]; 100];
        let expected = clause.clone();
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    calls.set(calls.get() + 1);
                    if calls.get() >= 20 {
                        Duration::from_secs(1)
                    } else {
                        Duration::ZERO
                    }
                }
            },
        );
        assert!(matches!(
            same_clauses(&[clause], &[expected], Some(&control)),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 20);
    }

    #[test]
    fn checked_clause_positions_follow_actual_order() {
        let (_, source, _, _) = fixture();
        let mut reordered = encoded(&source);
        assert!(reordered.clauses.len() > 1);
        reordered.clauses.reverse();
        let expected_order = reordered.clauses.clone();
        let checked = check(reordered, &source).unwrap();
        assert_eq!(checked.encoding().clauses(), expected_order);
        for (position, clause) in expected_order.iter().enumerate() {
            assert_eq!(checked.source_position(clause.id), Some(position));
        }

        let mut duplicate = encoded(&source);
        duplicate.clauses[1].id = duplicate.clauses[0].id;
        assert_eq!(
            check(duplicate, &source).err(),
            Some(CheckError::WrongClauses)
        );

        let mut missing = encoded(&source);
        missing.clauses.pop();
        assert_eq!(
            check(missing, &source).err(),
            Some(CheckError::WrongClauses)
        );

        let mut altered = encoded(&source);
        altered.clauses[0].literals[0].negated ^= true;
        assert_eq!(
            check(altered, &source).err(),
            Some(CheckError::WrongClauses)
        );
    }

    #[test]
    fn stopped_clause_index_construction_allows_fresh_check() {
        let (_, source, _, _) = fixture();
        let encoding = encoded(&source);
        assert!(encoding.clauses.len() > 1);
        let calls = Rc::new(Cell::new(0));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_nanos(2)),
                ..CheckLimits::default()
            },
            {
                let calls = Rc::clone(&calls);
                move || {
                    let tick = calls.get() + 1;
                    calls.set(tick);
                    Duration::from_nanos(tick)
                }
            },
        );
        assert!(matches!(
            same_clauses(&encoding.clauses, &encoding.clauses, Some(&control)),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 2);
        let fresh = check_controlled(
            encoding,
            &source,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
        for (position, clause) in fresh.encoding().clauses().iter().enumerate() {
            assert_eq!(fresh.source_position(clause.id), Some(position));
        }
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn controlled_checker_retains_enabled_proof_origins() {
        let config = SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        };
        let (_, source, _, _, _, _) = ite_fixture(config);
        let control = CheckControl::new(&CheckLimits::default());
        let controlled = check_controlled(encoded(&source), &source, &control).unwrap();
        let unbounded = check(encoded(&source), &source).unwrap();
        assert_eq!(controlled.checked_origins(), unbounded.checked_origins());
        assert_eq!(
            controlled.encoding().clauses(),
            unbounded.encoding().clauses()
        );
    }

    fn form(source: &str) -> SExpr {
        let mut reader = SExprReader::new("checked-assumption.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => form,
            other => panic!("expected form, got {other:?}"),
        }
    }

    #[test]
    fn defined_boolean_constants_use_checked_expanded_assumption_literals() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        session.declare("p", &[], boolean).unwrap();
        define_fun(
            &mut session,
            form("(define-fun compound () Bool (and p (not p)))"),
        )
        .unwrap();
        define_fun(&mut session, form("(define-fun constant () Bool true)")).unwrap();
        let positive = elaborate(&mut session, form("compound")).unwrap();
        let negated_source = elaborate(&mut session, form("(not compound)")).unwrap();
        let repeated = elaborate(&mut session, form("compound")).unwrap();
        let false_constant = elaborate(&mut session, form("(not constant)")).unwrap();
        let source = session
            .prepare_query_inputs(
                &[
                    QueryAssumption::Textual(&positive),
                    QueryAssumption::Textual(&negated_source),
                    QueryAssumption::Textual(&repeated),
                    QueryAssumption::Textual(&false_constant),
                ],
                CheckLimits::default(),
            )
            .unwrap();
        session.reset().unwrap();
        drop(session);
        let encoding = Encoding::from_snapshot(source.clone()).unwrap();
        assert_eq!(encoding.assumptions.len(), 4);
        assert_eq!(
            encoding.assumptions[0].literal,
            negative(encoding.assumptions[1].literal)
        );
        assert_eq!(
            encoding.assumptions[0].literal,
            encoding.assumptions[2].literal
        );
        assert!(
            encoding.clauses.iter().any(|clause| matches!(clause.id,
            ClauseId::Definition { term, rule: DefinitionRule::And, .. } if term == positive.term))
        );
        assert!(encoding.clauses.iter().any(|clause| matches!(
            clause.id,
            ClauseId::Definition {
                rule: DefinitionRule::Constant,
                ..
            }
        )));
        assert!(check(encoding, &source).is_ok());
        rejects(&source, CheckError::WrongAssumptions, |encoding| {
            encoding.assumptions[3].literal.negated ^= true;
        });
    }

    fn encoded(source: &QuerySnapshot) -> Encoding {
        Encoding::from_snapshot(source.clone()).unwrap()
    }

    fn fixture() -> (Session, QuerySnapshot, Term, Term) {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let p_decl = session.declare("p", &[], boolean).unwrap();
        let q_decl = session.declare("q", &[], boolean).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let q = session.apply(q_decl, &[]).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let xor = session.construct(Operator::Xor, &[p, q]).unwrap();
        session.assert(xor, Some("first".to_owned())).unwrap();
        session.assert(xor, Some("second".to_owned())).unwrap();
        let source = snapshot(&mut session, &[p, not_p]);
        (session, source, p, q)
    }

    fn ite_fixture(config: SessionConfig) -> (Session, QuerySnapshot, Term, Term, Term, Term) {
        let mut session = Session::try_with_config(config).unwrap();
        let boolean = session.bool_sort();
        let sort = session.declare_sort("U").unwrap();
        let c_decl = session.declare("c", &[], boolean).unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let c = session.apply(c_decl, &[]).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let choice = session.construct(Operator::Ite, &[c, a, b]).unwrap();
        let root = session.construct(Operator::Equal, &[choice, a]).unwrap();
        session.assert(root, Some("choice".into())).unwrap();
        let source = snapshot(&mut session, &[]);
        (session, source, c, a, b, choice)
    }

    fn canonical_atom(left: Term, right: Term) -> TheoryAtom {
        if left.identity_key() <= right.identity_key() {
            TheoryAtom::Equality(left, right)
        } else {
            TheoryAtom::Equality(right, left)
        }
    }

    fn rejects(source: &QuerySnapshot, expected: CheckError, change: impl FnOnce(&mut Encoding)) {
        let mut candidate = encoded(source);
        change(&mut candidate);
        assert_eq!(check(candidate, source).err(), Some(expected));
    }

    #[test]
    fn independently_hand_built_constant_encoding_passes() {
        let mut session = Session::new();
        let truth = session.bool_const(true).unwrap();
        let id = session.assert(truth, None).unwrap();
        let source = snapshot(&mut session, &[]);
        let root = positive(Variable::Definition(truth));
        let selector = positive(Variable::Selector(id));
        let hand_built = Encoding {
            snapshot: source.clone(),
            clauses: vec![
                Clause {
                    id: ClauseId::Definition {
                        term: truth,
                        rule: DefinitionRule::Constant,
                        index: 0,
                    },
                    literals: vec![root],
                },
                Clause {
                    id: ClauseId::AssertionRoot(id),
                    literals: vec![negative(selector), root],
                },
            ],
            term_literals: HashMap::from([(truth, root)]),
            theory_atoms: HashSet::new(),
            assertions: vec![EncodedAssertion {
                id,
                root: truth,
                selector,
                root_literal: root,
            }],
            assumptions: Vec::new(),
        };
        assert!(check(hand_built, &source).is_ok());
    }

    #[test]
    fn changed_rule_label_cannot_authorize_changed_clause() {
        let (_, source, p, _) = fixture();
        let valid = encoded(&source);
        assert!(check(valid, &source).is_ok());
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate.clauses.remove(0);
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            let extra = candidate.clauses[0].clone();
            candidate.clauses.push(extra);
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate.clauses[0].literals[0].negated ^= true;
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate.clauses[0].id = ClauseId::AssertionRoot(candidate.assertions[0].id);
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate.clauses[0].literals.reverse();
        });
        rejects(&source, CheckError::WrongLiterals, |candidate| {
            candidate.term_literals.remove(&p);
        });
        rejects(&source, CheckError::WrongLiterals, |candidate| {
            let definitions: Vec<_> = candidate
                .term_literals
                .iter()
                .filter_map(|(&term, &literal)| {
                    matches!(literal.variable, Variable::Definition(_)).then_some((term, literal))
                })
                .collect();
            candidate
                .term_literals
                .insert(definitions[0].0, definitions[1].1);
        });
        rejects(&source, CheckError::WrongAtoms, |candidate| {
            candidate.theory_atoms.clear();
        });
    }

    #[test]
    fn duplicate_assertions_keep_distinct_guarded_origins() {
        let (_, source, _, q) = fixture();
        let candidate = encoded(&source);
        assert_ne!(
            candidate.assertions[0].selector,
            candidate.assertions[1].selector
        );
        assert_eq!(candidate.assumptions.len(), 2);
        assert!(check(candidate, &source).is_ok());
        rejects(&source, CheckError::WrongAssertions, |candidate| {
            candidate.assertions[1].selector = candidate.assertions[0].selector;
        });
        rejects(&source, CheckError::WrongAssertions, |candidate| {
            candidate.assertions[0].root = q;
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate
                .clauses
                .iter_mut()
                .find(|clause| matches!(clause.id, ClauseId::AssertionRoot(_)))
                .unwrap()
                .literals
                .remove(0);
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            let roots: Vec<_> = candidate
                .clauses
                .iter()
                .enumerate()
                .filter_map(|(i, c)| matches!(c.id, ClauseId::AssertionRoot(_)).then_some(i))
                .collect();
            candidate.clauses[roots[0]].id = candidate.clauses[roots[1]].id;
        });
        rejects(&source, CheckError::WrongAssumptions, |candidate| {
            candidate.assumptions[1].literal.negated ^= true;
        });
    }

    #[test]
    fn capture_a_survives_session_mutation_but_b_cannot_substitute() {
        let (mut session, source_a, _, _) = fixture();
        let from_a = encoded(&source_a);
        let source_b = snapshot(&mut session, &[]);
        assert_eq!(
            check(from_a, &source_b).err(),
            Some(CheckError::WrongCapture)
        );
        session.push(1).unwrap();
        session.pop(1).unwrap();
        session.reset().unwrap();
        assert!(check(encoded(&source_a), &source_a).is_ok());
        assert!(check(encoded(&source_a), &source_a.clone()).is_ok());
        let from_b = encoded(&source_b);
        assert_eq!(
            check(from_b, &source_a).err(),
            Some(CheckError::WrongCapture)
        );
    }

    #[test]
    fn non_boolean_distinct_all_pairs_and_bool_uf_have_checked_support() {
        let mut session = Session::new();
        let sort = session.declare_sort("S").unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let c_decl = session.declare("c", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let c = session.apply(c_decl, &[]).unwrap();
        let predicate = session
            .declare("predicate", &[sort], session.bool_sort())
            .unwrap();
        let pa = session.apply(predicate, &[a]).unwrap();
        let distinct = session.construct(Operator::Distinct, &[a, b, c]).unwrap();
        let conjunction = session.construct(Operator::And, &[pa, distinct]).unwrap();
        session.assert(conjunction, None).unwrap();
        let source = snapshot(&mut session, &[]);
        let valid = encoded(&source);
        assert_eq!(valid.theory_atoms.len(), 4);
        assert!(check(valid, &source).is_ok());
        rejects(&source, CheckError::WrongClauses, |candidate| {
            let clause = candidate.clauses.iter_mut().find(|clause| {
                matches!(clause.id, ClauseId::Definition { term, rule: DefinitionRule::NonBooleanDistinct, .. } if term == distinct)
            }).unwrap();
            clause.literals.remove(1);
        });
    }

    #[test]
    fn hand_built_non_boolean_ite_witness_passes() {
        let (_, source, c, a, b, choice) = ite_fixture(SessionConfig::default());
        let assertion = &source.assertions()[0];
        let condition = positive(Variable::Theory(TheoryAtom::BooleanApplication(c)));
        let then_atom = canonical_atom(choice, a);
        let else_atom = canonical_atom(choice, b);
        let then_equality = positive(Variable::Theory(then_atom));
        let else_equality = positive(Variable::Theory(else_atom));
        let selector = positive(Variable::Selector(assertion.id));
        let hand_built = Encoding {
            snapshot: source.clone(),
            clauses: vec![
                Clause {
                    id: ClauseId::IteWitness {
                        term: choice,
                        branch: IteBranch::Then,
                    },
                    literals: vec![negative(condition), then_equality],
                },
                Clause {
                    id: ClauseId::IteWitness {
                        term: choice,
                        branch: IteBranch::Else,
                    },
                    literals: vec![condition, else_equality],
                },
                Clause {
                    id: ClauseId::AssertionRoot(assertion.id),
                    literals: vec![negative(selector), then_equality],
                },
            ],
            term_literals: HashMap::from([(c, condition), (assertion.term, then_equality)]),
            theory_atoms: HashSet::from([TheoryAtom::BooleanApplication(c), then_atom, else_atom]),
            assertions: vec![EncodedAssertion {
                id: assertion.id,
                root: assertion.term,
                selector,
                root_literal: then_equality,
            }],
            assumptions: Vec::new(),
        };
        assert!(check(hand_built, &source).is_ok());
        assert!(check(encoded(&source), &source).is_ok());
    }

    #[test]
    fn non_boolean_ite_witness_rejects_every_altered_origin_and_rule() {
        let (_, source, c, a, b, choice) = ite_fixture(SessionConfig::default());
        let then_id = ClauseId::IteWitness {
            term: choice,
            branch: IteBranch::Then,
        };
        let else_id = ClauseId::IteWitness {
            term: choice,
            branch: IteBranch::Else,
        };
        for id in [then_id, else_id] {
            rejects(&source, CheckError::WrongClauses, |candidate| {
                candidate.clauses.retain(|clause| clause.id != id);
            });
            rejects(&source, CheckError::WrongClauses, |candidate| {
                let duplicate = candidate
                    .clauses
                    .iter()
                    .find(|clause| clause.id == id)
                    .unwrap()
                    .clone();
                candidate.clauses.push(duplicate);
            });
            rejects(&source, CheckError::WrongClauses, |candidate| {
                candidate
                    .clauses
                    .iter_mut()
                    .find(|clause| clause.id == id)
                    .unwrap()
                    .literals[0]
                    .negated ^= true;
            });
            rejects(&source, CheckError::WrongClauses, |candidate| {
                candidate
                    .clauses
                    .iter_mut()
                    .find(|clause| clause.id == id)
                    .unwrap()
                    .literals[1] = positive(Variable::Theory(TheoryAtom::Equality(a, b)));
            });
            rejects(&source, CheckError::WrongClauses, |candidate| {
                candidate
                    .clauses
                    .iter_mut()
                    .find(|clause| clause.id == id)
                    .unwrap()
                    .literals[1] = positive(Variable::Theory(TheoryAtom::Equality(c, a)));
            });
            rejects(&source, CheckError::WrongClauses, |candidate| {
                candidate
                    .clauses
                    .iter_mut()
                    .find(|clause| clause.id == id)
                    .unwrap()
                    .id = ClauseId::IteWitness {
                    term: a,
                    branch: IteBranch::Then,
                };
            });
        }
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate
                .clauses
                .iter_mut()
                .find(|clause| clause.id == then_id)
                .unwrap()
                .id = else_id;
        });
        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate
                .clauses
                .iter_mut()
                .find(|clause| clause.id == then_id)
                .unwrap()
                .literals[0] = positive(Variable::Theory(TheoryAtom::BooleanApplication(
                source.assertions()[0].term,
            )));
        });
        rejects(&source, CheckError::WrongAtoms, |candidate| {
            candidate.theory_atoms.insert(TheoryAtom::Equality(c, a));
        });
        rejects(&source, CheckError::WrongAtoms, |candidate| {
            candidate.theory_atoms.remove(&canonical_atom(choice, b));
        });

        rejects(&source, CheckError::WrongClauses, |candidate| {
            candidate
                .clauses
                .iter_mut()
                .find(|clause| clause.id == then_id)
                .unwrap()
                .literals[1] = positive(Variable::Theory(canonical_atom(choice, b)));
        });

        let mut session = Session::new();
        let other = snapshot(&mut session, &[]);
        assert_eq!(
            check(encoded(&source), &other).err(),
            Some(CheckError::WrongCapture)
        );
        assert!(source.term(choice).is_some());
    }

    #[test]
    fn equal_ite_branches_keep_two_origins_across_rechecks() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let c_decl = session.declare("c", &[], session.bool_sort()).unwrap();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let c = session.apply(c_decl, &[]).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let choice = session.construct(Operator::Ite, &[c, a, a]).unwrap();
        let root = session.construct(Operator::Equal, &[choice, a]).unwrap();
        session.assert(root, None).unwrap();
        let first = snapshot(&mut session, &[]);
        let second = snapshot(&mut session, &[]);
        let first_encoding = encoded(&first);
        let second_encoding = encoded(&second);
        assert_eq!(first_encoding.clauses(), second_encoding.clauses());
        assert_eq!(first_encoding.theory_atoms().len(), 2);
        assert_eq!(
            first_encoding
                .clauses()
                .iter()
                .filter(|clause| matches!(clause.id, ClauseId::IteWitness { term, .. } if term == choice))
                .count(),
            2
        );
        session.reset().unwrap();
        assert!(check(first_encoding, &first).is_ok());
        assert_eq!(
            check(encoded(&second), &first).err(),
            Some(CheckError::WrongCapture)
        );
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn non_boolean_ite_origins_are_retained_only_in_enabled_proof_mode() {
        let (_, disabled, _, _, _, _) = ite_fixture(SessionConfig::default());
        let disabled_checked = check(encoded(&disabled), &disabled).unwrap();
        assert!(disabled_checked.checked_origins().is_none());

        let config = SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        };
        let (_, enabled, _, _, _, choice_enabled) = ite_fixture(config);
        let checked = check(encoded(&enabled), &enabled).unwrap();
        let origins = checked.checked_origins().unwrap();
        for branch in [IteBranch::Then, IteBranch::Else] {
            assert!(origins.contains(&ClauseId::IteWitness {
                term: choice_enabled,
                branch,
            }));
        }
        assert_eq!(origins.len(), checked.encoding().clauses().len());
    }

    #[cfg(feature = "proofs")]
    #[test]
    fn reordered_clauses_keep_proof_origins_at_actual_positions() {
        let config = SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        };
        let (_, source, _, _, _, _) = ite_fixture(config);
        let mut encoding = encoded(&source);
        encoding.clauses.reverse();
        let checked = check(encoding, &source).unwrap();
        let origins = checked.checked_origins().unwrap();
        for (position, clause) in checked.encoding().clauses().iter().enumerate() {
            assert_eq!(checked.source_position(clause.id), Some(position));
            assert_eq!(origins[position], clause.id);
        }
    }

    #[test]
    fn proof_mode_only_retains_checked_origins_when_requested() {
        let (_, source, _, _) = fixture();
        let checked = check(encoded(&source), &source).unwrap();
        assert_eq!(checked.encoding().assertions().len(), 2);
        #[cfg(feature = "proofs")]
        assert!(checked.checked_origins().is_none());

        let config = SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        };
        #[cfg(feature = "proofs")]
        {
            let mut session = Session::try_with_config(config).unwrap();
            let truth = session.bool_const(true).unwrap();
            session.assert(truth, None).unwrap();
            let source = snapshot(&mut session, &[]);
            let checked = check(encoded(&source), &source).unwrap();
            assert_eq!(
                checked.checked_origins().unwrap().len(),
                checked.encoding().clauses().len()
            );
        }
        #[cfg(not(feature = "proofs"))]
        assert!(matches!(
            Session::try_with_config(config),
            Err(SessionError::ProofsUnavailable)
        ));
    }
}
