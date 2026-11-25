use std::collections::{HashMap, HashSet};

use crate::check_control::{CheckControl, ProducerFailure};
use crate::query::{Assumption, QuerySnapshot, SnapshotTerm};
use crate::session::AssertionId;
use crate::term::{Operator, Term};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum TheoryAtom {
    BooleanApplication(Term),
    Equality(Term, Term),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Variable {
    Theory(TheoryAtom),
    Definition(Term),
    DistinctPair {
        term: Term,
        left: usize,
        right: usize,
    },
    Selector(AssertionId),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Literal {
    pub variable: Variable,
    pub negated: bool,
}

impl Literal {
    fn positive(variable: Variable) -> Self {
        Self {
            variable,
            negated: false,
        }
    }

    fn negative(self) -> Self {
        Self {
            negated: !self.negated,
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum DefinitionRule {
    Constant,
    Not,
    And,
    Or,
    Implies,
    Xor,
    Ite,
    BooleanEquality,
    BooleanDistinct,
    NonBooleanDistinct,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum IteBranch {
    Then,
    Else,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ClauseId {
    Definition {
        term: Term,
        rule: DefinitionRule,
        index: usize,
    },
    DistinctPair {
        term: Term,
        left: usize,
        right: usize,
        index: usize,
    },
    IteWitness {
        term: Term,
        branch: IteBranch,
    },
    AssertionRoot(AssertionId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Clause {
    pub id: ClauseId,
    pub literals: Vec<Literal>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct EncodedAssertion {
    pub id: AssertionId,
    pub root: Term,
    pub selector: Literal,
    pub root_literal: Literal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct EncodedAssumption {
    pub original: Assumption,
    pub literal: Literal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EncodingError {
    InvalidSnapshot(Term),
}

type EncodeResult<T> = Result<T, ProducerFailure<EncodingError>>;

fn poll(control: Option<&CheckControl>) -> EncodeResult<()> {
    control
        .map_or(Ok(()), CheckControl::poll)
        .map_err(ProducerFailure::Stopped)
}

pub(crate) struct Encoding {
    pub(crate) snapshot: QuerySnapshot,
    pub(crate) clauses: Vec<Clause>,
    pub(crate) term_literals: HashMap<Term, Literal>,
    pub(crate) theory_atoms: HashSet<TheoryAtom>,
    pub(crate) assertions: Vec<EncodedAssertion>,
    pub(crate) assumptions: Vec<EncodedAssumption>,
}

impl Encoding {
    pub fn from_snapshot(snapshot: QuerySnapshot) -> Result<Self, EncodingError> {
        Self::from_snapshot_impl(snapshot, None).map_err(|failure| match failure {
            ProducerFailure::Invalid(error) => error,
            ProducerFailure::Stopped(_) => unreachable!("uncontrolled encoding cannot stop"),
        })
    }

    /// Encodes one capture under the active check control.
    pub(crate) fn from_snapshot_controlled(
        snapshot: QuerySnapshot,
        control: &CheckControl,
    ) -> EncodeResult<Self> {
        Self::from_snapshot_impl(snapshot, Some(control))
    }

    fn from_snapshot_impl(
        snapshot: QuerySnapshot,
        control: Option<&CheckControl>,
    ) -> EncodeResult<Self> {
        poll(control)?;
        let mut encoding = Self {
            snapshot,
            clauses: Vec::new(),
            term_literals: HashMap::new(),
            theory_atoms: HashSet::new(),
            assertions: Vec::new(),
            assumptions: Vec::new(),
        };
        let mut roots = Vec::new();
        for assertion in encoding.snapshot.assertions() {
            poll(control)?;
            roots.push(assertion.term);
        }
        for assumption in encoding.snapshot.assumptions() {
            poll(control)?;
            roots.push(assumption.term);
        }
        for term in encoding.postorder(&roots, control)? {
            poll(control)?;
            let node = encoding.node(term)?.clone();
            encoding.encode_term(term, &node, control)?;
        }
        for assertion in encoding.snapshot.assertions() {
            poll(control)?;
            let root_literal = encoding.literal(assertion.term)?;
            let selector = Literal::positive(Variable::Selector(assertion.id));
            encoding.assertions.push(EncodedAssertion {
                id: assertion.id,
                root: assertion.term,
                selector,
                root_literal,
            });
            encoding.clauses.push(Clause {
                id: ClauseId::AssertionRoot(assertion.id),
                literals: vec![selector.negative(), root_literal],
            });
        }
        for &original in encoding.snapshot.assumptions() {
            poll(control)?;
            let atom = encoding.literal(original.atom)?;
            encoding.assumptions.push(EncodedAssumption {
                original,
                literal: if original.negated {
                    atom.negative()
                } else {
                    atom
                },
            });
        }
        poll(control)?;
        Ok(encoding)
    }

    pub fn snapshot(&self) -> &QuerySnapshot {
        &self.snapshot
    }

    pub fn clauses(&self) -> &[Clause] {
        &self.clauses
    }

    pub fn assertions(&self) -> &[EncodedAssertion] {
        &self.assertions
    }

    pub fn assumptions(&self) -> &[EncodedAssumption] {
        &self.assumptions
    }

    pub fn theory_atoms(&self) -> &HashSet<TheoryAtom> {
        &self.theory_atoms
    }

    pub fn term_literal(&self, term: Term) -> Option<Literal> {
        self.term_literals.get(&term).copied()
    }

    fn node(&self, term: Term) -> Result<&SnapshotTerm, EncodingError> {
        self.snapshot
            .term(term)
            .ok_or(EncodingError::InvalidSnapshot(term))
    }

    fn literal(&self, term: Term) -> Result<Literal, EncodingError> {
        self.term_literal(term)
            .ok_or(EncodingError::InvalidSnapshot(term))
    }

    fn postorder(&self, roots: &[Term], control: Option<&CheckControl>) -> EncodeResult<Vec<Term>> {
        let mut seen = HashSet::new();
        let mut order = Vec::new();
        let mut pending = Vec::with_capacity(roots.len());
        for &term in roots.iter().rev() {
            poll(control)?;
            pending.push((term, false));
        }
        while let Some((term, expanded)) = pending.pop() {
            poll(control)?;
            if expanded {
                order.push(term);
                continue;
            }
            if !seen.insert(term) {
                continue;
            }
            pending.push((term, true));
            for &child in self.node(term)?.arguments.iter().rev() {
                poll(control)?;
                pending.push((child, false));
            }
        }
        Ok(order)
    }

    fn boolean_sort(&self, term: Term) -> Result<bool, EncodingError> {
        let node = self.node(term)?;
        Ok(self
            .snapshot
            .sort(node.sort)
            .ok_or(EncodingError::InvalidSnapshot(term))?
            .name
            .is_none())
    }

    fn equality_atom(&mut self, left: Term, right: Term) -> Literal {
        let (first, second) = if left.identity_key() <= right.identity_key() {
            (left, right)
        } else {
            (right, left)
        };
        let atom = TheoryAtom::Equality(first, second);
        self.theory_atoms.insert(atom);
        Literal::positive(Variable::Theory(atom))
    }

    fn encode_term(
        &mut self,
        term: Term,
        node: &SnapshotTerm,
        control: Option<&CheckControl>,
    ) -> EncodeResult<()> {
        if !self.boolean_sort(term)? {
            if node.operator == Operator::Ite {
                let condition = self.literal(node.arguments[0])?;
                let then_equality = self.equality_atom(term, node.arguments[1]);
                let else_equality = self.equality_atom(term, node.arguments[2]);
                self.clauses.push(Clause {
                    id: ClauseId::IteWitness {
                        term,
                        branch: IteBranch::Then,
                    },
                    literals: vec![condition.negative(), then_equality],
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
            self.theory_atoms.insert(atom);
            self.term_literals
                .insert(term, Literal::positive(Variable::Theory(atom)));
            return Ok(());
        }
        if node.operator == Operator::Equal && !self.boolean_sort(node.arguments[0])? {
            let literal = self.equality_atom(node.arguments[0], node.arguments[1]);
            self.term_literals.insert(term, literal);
            return Ok(());
        }
        let output = Literal::positive(Variable::Definition(term));
        self.term_literals.insert(term, output);
        let mut clauses = Vec::new();
        let rule = match node.operator {
            Operator::BitVector(_) => return Err(EncodingError::InvalidSnapshot(term).into()),
            Operator::BoolConst(value) => {
                clauses.push(vec![if value { output } else { output.negative() }]);
                DefinitionRule::Constant
            }
            Operator::Not => {
                let argument = self.literal(node.arguments[0])?;
                equivalent_not(&mut clauses, output, argument);
                DefinitionRule::Not
            }
            Operator::And => {
                let inputs = self.literals(&node.arguments, control)?;
                equivalent_and(&mut clauses, output, &inputs, control)?;
                DefinitionRule::And
            }
            Operator::Or => {
                let inputs = self.literals(&node.arguments, control)?;
                equivalent_or(&mut clauses, output, &inputs, control)?;
                DefinitionRule::Or
            }
            Operator::Implies => {
                let left = self.literal(node.arguments[0])?;
                let right = self.literal(node.arguments[1])?;
                equivalent_or(&mut clauses, output, &[left.negative(), right], control)?;
                DefinitionRule::Implies
            }
            Operator::Xor => {
                let left = self.literal(node.arguments[0])?;
                let right = self.literal(node.arguments[1])?;
                equivalent_xor(&mut clauses, output, left, right);
                DefinitionRule::Xor
            }
            Operator::Ite => {
                let condition = self.literal(node.arguments[0])?;
                let then_literal = self.literal(node.arguments[1])?;
                let else_literal = self.literal(node.arguments[2])?;
                equivalent_ite(&mut clauses, output, condition, then_literal, else_literal);
                DefinitionRule::Ite
            }
            Operator::Equal => {
                let left = self.literal(node.arguments[0])?;
                let right = self.literal(node.arguments[1])?;
                equivalent_iff(&mut clauses, output, left, right);
                DefinitionRule::BooleanEquality
            }
            Operator::Distinct => {
                let arguments = &node.arguments;
                let mut pairs = Vec::new();
                for left in 0..arguments.len() {
                    for right in left + 1..arguments.len() {
                        poll(control)?;
                        if self.boolean_sort(arguments[left])? {
                            let pair =
                                Literal::positive(Variable::DistinctPair { term, left, right });
                            let mut pair_clauses = Vec::new();
                            equivalent_xor(
                                &mut pair_clauses,
                                pair,
                                self.literal(arguments[left])?,
                                self.literal(arguments[right])?,
                            );
                            for (index, literals) in pair_clauses.into_iter().enumerate() {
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
                            pairs.push(pair);
                        } else {
                            pairs.push(
                                self.equality_atom(arguments[left], arguments[right])
                                    .negative(),
                            );
                        }
                    }
                }
                equivalent_and(&mut clauses, output, &pairs, control)?;
                if self.boolean_sort(arguments[0])? {
                    DefinitionRule::BooleanDistinct
                } else {
                    DefinitionRule::NonBooleanDistinct
                }
            }
            Operator::Apply(_) => unreachable!("application handled above"),
        };
        for (index, literals) in clauses.into_iter().enumerate() {
            poll(control)?;
            self.clauses.push(Clause {
                id: ClauseId::Definition { term, rule, index },
                literals,
            });
        }
        Ok(())
    }

    fn literals(
        &self,
        terms: &[Term],
        control: Option<&CheckControl>,
    ) -> EncodeResult<Vec<Literal>> {
        let mut literals = Vec::with_capacity(terms.len());
        for &term in terms {
            poll(control)?;
            literals.push(self.literal(term)?);
        }
        Ok(literals)
    }
}

fn equivalent_not(clauses: &mut Vec<Vec<Literal>>, output: Literal, input: Literal) {
    clauses.push(vec![output.negative(), input.negative()]);
    clauses.push(vec![output, input]);
}

fn equivalent_and(
    clauses: &mut Vec<Vec<Literal>>,
    output: Literal,
    inputs: &[Literal],
    control: Option<&CheckControl>,
) -> EncodeResult<()> {
    for &input in inputs {
        poll(control)?;
        clauses.push(vec![output.negative(), input]);
    }
    let mut reverse = Vec::with_capacity(inputs.len() + 1);
    reverse.push(output);
    for &input in inputs {
        poll(control)?;
        reverse.push(input.negative());
    }
    clauses.push(reverse);
    Ok(())
}

fn equivalent_or(
    clauses: &mut Vec<Vec<Literal>>,
    output: Literal,
    inputs: &[Literal],
    control: Option<&CheckControl>,
) -> EncodeResult<()> {
    for &input in inputs {
        poll(control)?;
        clauses.push(vec![output, input.negative()]);
    }
    let mut reverse = Vec::with_capacity(inputs.len() + 1);
    reverse.push(output.negative());
    for &input in inputs {
        poll(control)?;
        reverse.push(input);
    }
    clauses.push(reverse);
    Ok(())
}

fn equivalent_xor(clauses: &mut Vec<Vec<Literal>>, output: Literal, left: Literal, right: Literal) {
    clauses.push(vec![output.negative(), left, right]);
    clauses.push(vec![output.negative(), left.negative(), right.negative()]);
    clauses.push(vec![output, left, right.negative()]);
    clauses.push(vec![output, left.negative(), right]);
}

fn equivalent_iff(clauses: &mut Vec<Vec<Literal>>, output: Literal, left: Literal, right: Literal) {
    clauses.push(vec![output.negative(), left, right.negative()]);
    clauses.push(vec![output.negative(), left.negative(), right]);
    clauses.push(vec![output, left, right]);
    clauses.push(vec![output, left.negative(), right.negative()]);
}

fn equivalent_ite(
    clauses: &mut Vec<Vec<Literal>>,
    output: Literal,
    condition: Literal,
    then_literal: Literal,
    else_literal: Literal,
) {
    clauses.push(vec![condition.negative(), output.negative(), then_literal]);
    clauses.push(vec![condition.negative(), output, then_literal.negative()]);
    clauses.push(vec![condition, output.negative(), else_literal]);
    clauses.push(vec![condition, output, else_literal.negative()]);
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::collections::{HashMap, HashSet};
    use std::rc::Rc;
    use std::time::Duration;

    use super::*;
    use crate::check_control::StopReason;
    use crate::encoding_check::check;
    use crate::query::{CancellationToken, CheckLimits};
    use crate::session::Session;
    use crate::term::{Declaration, Sort};

    fn symbol(session: &mut Session, name: &str, sort: Sort) -> (Declaration, Term) {
        let declaration = session.declare(name, &[], sort).unwrap();
        let term = session.apply(declaration, &[]).unwrap();
        (declaration, term)
    }

    fn encode(session: &mut Session, root: Term) -> Encoding {
        session.assert(root, None).unwrap();
        Encoding::from_snapshot(session.prepare_query(&[], CheckLimits::default()).unwrap())
            .unwrap()
    }

    fn deep_snapshot() -> QuerySnapshot {
        let mut session = Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let mut root = session.apply(declaration, &[]).unwrap();
        for _ in 0..80 {
            root = session.construct(Operator::Not, &[root]).unwrap();
        }
        session.assert(root, None).unwrap();
        session.prepare_query(&[], CheckLimits::default()).unwrap()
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
        session.prepare_query(&[], CheckLimits::default()).unwrap()
    }

    #[test]
    fn controlled_encoding_stops_during_postorder_without_artifact() {
        let snapshot = deep_snapshot();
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
            Encoding::from_snapshot_controlled(snapshot, &control),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), 20);
        assert_eq!((control.steps(), control.conflicts()), (0, 0));
    }

    #[test]
    fn controlled_encoding_stops_during_distinct_pairs_without_artifact() {
        let snapshot = wide_distinct_snapshot();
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
            Encoding::from_snapshot_controlled(snapshot, &control),
            Err(ProducerFailure::Stopped(StopReason::Cancelled))
        ));
        assert_eq!(calls.get(), 350);
        assert_eq!((control.steps(), control.conflicts()), (0, 0));
    }

    #[test]
    fn controlled_encoding_matches_unbounded_encoding() {
        let snapshot = wide_distinct_snapshot();
        let control = CheckControl::new(&CheckLimits::default());
        let controlled = Encoding::from_snapshot_controlled(snapshot.clone(), &control).unwrap();
        let unbounded = Encoding::from_snapshot(snapshot).unwrap();
        assert_eq!(controlled.clauses, unbounded.clauses);
        assert_eq!(controlled.term_literals, unbounded.term_literals);
        assert_eq!(controlled.theory_atoms, unbounded.theory_atoms);
        assert_eq!(controlled.assertions, unbounded.assertions);
        assert_eq!(controlled.assumptions, unbounded.assumptions);
    }

    fn boolean_value(
        snapshot: &QuerySnapshot,
        term: Term,
        values: &HashMap<Variable, bool>,
    ) -> bool {
        let node = snapshot.term(term).unwrap();
        let args = &node.arguments;
        let value = |term| boolean_value(snapshot, term, values);
        match node.operator {
            Operator::BitVector(_) => unreachable!("QF_UF fixture"),
            Operator::BoolConst(value) => value,
            Operator::Apply(_) => values[&Variable::Theory(TheoryAtom::BooleanApplication(term))],
            Operator::Not => !value(args[0]),
            Operator::And => args.iter().copied().all(value),
            Operator::Or => args.iter().copied().any(value),
            Operator::Implies => !value(args[0]) || value(args[1]),
            Operator::Xor => value(args[0]) ^ value(args[1]),
            Operator::Ite => {
                if value(args[0]) {
                    value(args[1])
                } else {
                    value(args[2])
                }
            }
            Operator::Equal => {
                if snapshot
                    .sort(snapshot.term(args[0]).unwrap().sort)
                    .unwrap()
                    .name
                    .is_none()
                {
                    value(args[0]) == value(args[1])
                } else {
                    values[&Variable::Theory(canonical_equality(args[0], args[1]))]
                }
            }
            Operator::Distinct => {
                for left in 0..args.len() {
                    for right in left + 1..args.len() {
                        let equal = if snapshot
                            .sort(snapshot.term(args[left]).unwrap().sort)
                            .unwrap()
                            .name
                            .is_none()
                        {
                            value(args[left]) == value(args[right])
                        } else {
                            values[&Variable::Theory(canonical_equality(args[left], args[right]))]
                        };
                        if equal {
                            return false;
                        }
                    }
                }
                true
            }
        }
    }

    fn canonical_equality(left: Term, right: Term) -> TheoryAtom {
        if left.identity_key() <= right.identity_key() {
            TheoryAtom::Equality(left, right)
        } else {
            TheoryAtom::Equality(right, left)
        }
    }

    fn literal_value(literal: Literal, values: &HashMap<Variable, bool>) -> bool {
        values[&literal.variable] != literal.negated
    }

    fn clauses_hold(encoding: &Encoding, values: &HashMap<Variable, bool>) -> bool {
        encoding.clauses().iter().all(|clause| {
            clause
                .literals
                .iter()
                .copied()
                .any(|lit| literal_value(lit, values))
        }) && encoding
            .assumptions()
            .iter()
            .all(|assumption| literal_value(assumption.literal, values))
    }

    fn check_projection(encoding: &Encoding) {
        assert!(check(
            Encoding::from_snapshot(encoding.snapshot().clone()).unwrap(),
            encoding.snapshot()
        )
        .is_ok());
        let variables: HashSet<Variable> = encoding
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(encoding.assumptions().iter().map(|a| a.literal.variable))
            .collect();
        let (free, extension): (Vec<_>, Vec<_>) = variables
            .into_iter()
            .partition(|variable| matches!(variable, Variable::Theory(_) | Variable::Selector(_)));
        assert!(free.len() + extension.len() <= usize::BITS as usize - 1);
        for free_bits in 0..(1usize << free.len()) {
            let mut values: HashMap<Variable, bool> = free
                .iter()
                .copied()
                .enumerate()
                .map(|(index, variable)| (variable, free_bits & (1 << index) != 0))
                .collect();
            let expected = encoding.assertions().iter().all(|assertion| {
                !literal_value(assertion.selector, &values)
                    || boolean_value(encoding.snapshot(), assertion.root, &values)
            }) && encoding.assumptions().iter().all(|assumption| {
                boolean_value(encoding.snapshot(), assumption.original.term, &values)
            });
            let mut exists = false;
            for extension_bits in 0..(1usize << extension.len()) {
                for (index, variable) in extension.iter().copied().enumerate() {
                    values.insert(variable, extension_bits & (1 << index) != 0);
                }
                if clauses_hold(encoding, &values) {
                    exists = true;
                    break;
                }
            }
            assert_eq!(exists, expected, "projection differs for {values:?}");
        }
    }

    struct FiniteIteWorld<'a> {
        a: Term,
        b: Term,
        first: Term,
        second: Term,
        f: Declaration,
        p: Declaration,
        q: Declaration,
        r: Declaration,
        a_value: usize,
        b_value: usize,
        first_value: usize,
        second_value: usize,
        f_values: &'a [usize],
        p_values: &'a [bool],
        q_value: bool,
        r_value: bool,
    }

    impl FiniteIteWorld<'_> {
        fn u_value(&self, source: &QuerySnapshot, term: Term) -> usize {
            if term == self.a {
                return self.a_value;
            }
            if term == self.b {
                return self.b_value;
            }
            if term == self.first {
                return self.first_value;
            }
            if term == self.second {
                return self.second_value;
            }
            let node = source.term(term).unwrap();
            match node.operator {
                Operator::Apply(declaration) if declaration == self.f => {
                    self.f_values[self.u_value(source, node.arguments[0])]
                }
                _ => panic!("unexpected finite-domain term"),
            }
        }

        fn bool_value(&self, source: &QuerySnapshot, term: Term) -> bool {
            let node = source.term(term).unwrap();
            match node.operator {
                Operator::Apply(declaration) if declaration == self.p => {
                    self.p_values[self.u_value(source, node.arguments[0])]
                }
                Operator::Apply(declaration) if declaration == self.q => self.q_value,
                Operator::Apply(declaration) if declaration == self.r => self.r_value,
                Operator::Equal => {
                    self.u_value(source, node.arguments[0])
                        == self.u_value(source, node.arguments[1])
                }
                Operator::And => node
                    .arguments
                    .iter()
                    .all(|&child| self.bool_value(source, child)),
                _ => panic!("unexpected finite-domain Boolean term"),
            }
        }

        fn theory_value(&self, source: &QuerySnapshot, atom: TheoryAtom) -> bool {
            match atom {
                TheoryAtom::BooleanApplication(term) => self.bool_value(source, term),
                TheoryAtom::Equality(left, right) => {
                    self.u_value(source, left) == self.u_value(source, right)
                }
            }
        }

        fn selected_branches_hold(&self) -> bool {
            self.first_value
                == if self.p_values[self.a_value] {
                    self.a_value
                } else {
                    self.b_value
                }
                && self.second_value
                    == if self.q_value {
                        self.first_value
                    } else {
                        self.f_values[self.a_value]
                    }
        }
    }

    #[test]
    fn non_boolean_ite_projection_over_finite_uf_interpretations() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let boolean = session.bool_sort();
        let (a_decl, a) = symbol(&mut session, "a", sort);
        let (b_decl, b) = symbol(&mut session, "b", sort);
        let p = session.declare("p", &[sort], boolean).unwrap();
        let q = session.declare("q", &[], boolean).unwrap();
        let r = session.declare("r", &[], boolean).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let p_a = session.apply(p, &[a]).unwrap();
        let q_term = session.apply(q, &[]).unwrap();
        let r_term = session.apply(r, &[]).unwrap();
        let first = session.construct(Operator::Ite, &[p_a, a, b]).unwrap();
        let f_a = session.apply(f, &[a]).unwrap();
        let second = session
            .construct(Operator::Ite, &[q_term, first, f_a])
            .unwrap();
        let f_second = session.apply(f, &[second]).unwrap();
        let first_eq = session.construct(Operator::Equal, &[first, a]).unwrap();
        let second_eq = session
            .construct(Operator::Equal, &[f_second, f_a])
            .unwrap();
        let root = session
            .construct(Operator::And, &[first_eq, second_eq])
            .unwrap();
        session.assert(root, Some("first".into())).unwrap();
        session.assert(root, Some("second".into())).unwrap();
        let source = session
            .prepare_query(&[r_term], CheckLimits::default())
            .unwrap();
        let encoding = Encoding::from_snapshot(source.clone()).unwrap();
        assert!(check(Encoding::from_snapshot(source.clone()).unwrap(), &source).is_ok());
        assert_eq!(source.declaration(a_decl).unwrap().result, sort);
        assert_eq!(source.declaration(b_decl).unwrap().result, sort);
        assert_eq!(encoding.assertions().len(), 2);
        assert_ne!(
            encoding.assertions()[0].selector,
            encoding.assertions()[1].selector
        );

        let variables: HashSet<Variable> = encoding
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(encoding.assumptions().iter().map(|a| a.literal.variable))
            .collect();
        let extensions: Vec<Variable> = variables
            .iter()
            .copied()
            .filter(|variable| {
                matches!(
                    variable,
                    Variable::Definition(_) | Variable::DistinctPair { .. }
                )
            })
            .collect();
        let mut seen_chosen = [false; 2];
        let mut seen_unchosen_equal = [false; 2];
        for domain in 1usize..=2 {
            for f_code in 0..domain.pow(domain as u32) {
                let f_values: Vec<usize> = (0..domain)
                    .map(|argument| (f_code / domain.pow(argument as u32)) % domain)
                    .collect();
                for p_code in 0..(1usize << domain) {
                    let p_values: Vec<bool> = (0..domain)
                        .map(|argument| p_code & (1 << argument) != 0)
                        .collect();
                    for a_value in 0..domain {
                        for b_value in 0..domain {
                            for first_value in 0..domain {
                                for second_value in 0..domain {
                                    for q_value in [false, true] {
                                        for r_value in [false, true] {
                                            let world = FiniteIteWorld {
                                                a,
                                                b,
                                                first,
                                                second,
                                                f,
                                                p,
                                                q,
                                                r,
                                                a_value,
                                                b_value,
                                                first_value,
                                                second_value,
                                                f_values: &f_values,
                                                p_values: &p_values,
                                                q_value,
                                                r_value,
                                            };
                                            if world.selected_branches_hold() {
                                                seen_chosen[usize::from(p_values[a_value])] = true;
                                                seen_unchosen_equal[usize::from(
                                                    first_value
                                                        == if p_values[a_value] {
                                                            b_value
                                                        } else {
                                                            a_value
                                                        },
                                                )] = true;
                                            }
                                            for selectors in 0..4 {
                                                let mut values = HashMap::new();
                                                for &variable in &variables {
                                                    let value = match variable {
                                                        Variable::Theory(atom) => {
                                                            world.theory_value(&source, atom)
                                                        }
                                                        Variable::Selector(id) => {
                                                            let index = encoding
                                                                .assertions()
                                                                .iter()
                                                                .position(|a| a.id == id)
                                                                .unwrap();
                                                            selectors & (1 << index) != 0
                                                        }
                                                        Variable::Definition(_)
                                                        | Variable::DistinctPair { .. } => continue,
                                                    };
                                                    values.insert(variable, value);
                                                }
                                                let expected = world.selected_branches_hold()
                                                    && encoding.assertions().iter().all(
                                                        |assertion| {
                                                            !literal_value(
                                                                assertion.selector,
                                                                &values,
                                                            ) || world
                                                                .bool_value(&source, assertion.root)
                                                        },
                                                    )
                                                    && world.r_value;
                                                let mut exists = false;
                                                for bits in 0..(1usize << extensions.len()) {
                                                    for (index, &variable) in
                                                        extensions.iter().enumerate()
                                                    {
                                                        values.insert(
                                                            variable,
                                                            bits & (1 << index) != 0,
                                                        );
                                                    }
                                                    exists |= clauses_hold(&encoding, &values);
                                                }
                                                assert_eq!(exists, expected,
                                                    "domain={domain} f={f_values:?} p={p_values:?} a={a_value} b={b_value} w1={first_value} w2={second_value} q={q_value} r={r_value} selectors={selectors}");
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(seen_chosen, [true, true]);
        assert_eq!(seen_unchosen_equal, [true, true]);
    }

    #[test]
    fn non_boolean_ite_projection_over_three_element_sort() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let boolean = session.bool_sort();
        let (_, c) = symbol(&mut session, "c", boolean);
        let (_, a) = symbol(&mut session, "a", sort);
        let (_, b) = symbol(&mut session, "b", sort);
        let choice = session.construct(Operator::Ite, &[c, a, b]).unwrap();
        let root = session.construct(Operator::Equal, &[choice, a]).unwrap();
        session.assert(root, None).unwrap();
        let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(source.clone()).unwrap();
        assert!(check(
            Encoding::from_snapshot(source).unwrap(),
            encoding.snapshot()
        )
        .is_ok());
        let variables: HashSet<Variable> = encoding
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .collect();
        for a_value in 0..3 {
            for b_value in 0..3 {
                for choice_value in 0..3 {
                    for c_value in [false, true] {
                        for active in [false, true] {
                            let u_value = |term| {
                                if term == a {
                                    a_value
                                } else if term == b {
                                    b_value
                                } else if term == choice {
                                    choice_value
                                } else {
                                    panic!("unexpected finite-domain term")
                                }
                            };
                            let values: HashMap<Variable, bool> = variables
                                .iter()
                                .copied()
                                .map(|variable| {
                                    let value = match variable {
                                        Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
                                            assert_eq!(term, c);
                                            c_value
                                        }
                                        Variable::Theory(TheoryAtom::Equality(left, right)) => {
                                            u_value(left) == u_value(right)
                                        }
                                        Variable::Selector(_) => active,
                                        Variable::Definition(_) | Variable::DistinctPair { .. } => {
                                            panic!("unexpected finite-domain extension")
                                        }
                                    };
                                    (variable, value)
                                })
                                .collect();
                            let expected = choice_value == if c_value { a_value } else { b_value }
                                && (!active || choice_value == a_value);
                            assert_eq!(clauses_hold(&encoding, &values), expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn core_boolean_projection_is_bidirectional() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let (_, a) = symbol(&mut session, "a", boolean);
        let (_, b) = symbol(&mut session, "b", boolean);
        let (_, c) = symbol(&mut session, "c", boolean);
        let truth = session.bool_const(true).unwrap();
        let falsehood = session.bool_const(false).unwrap();
        let cases = [
            session.construct(Operator::Not, &[a]).unwrap(),
            session.construct(Operator::And, &[a, b, c]).unwrap(),
            session.construct(Operator::Or, &[a, b, c]).unwrap(),
            session.construct(Operator::Implies, &[a, b]).unwrap(),
            session.construct(Operator::Xor, &[a, b]).unwrap(),
            session.construct(Operator::Equal, &[a, b]).unwrap(),
            session.construct(Operator::Distinct, &[a, b]).unwrap(),
            session.construct(Operator::Distinct, &[a, b, c]).unwrap(),
            session.construct(Operator::Ite, &[a, b, c]).unwrap(),
            session.construct(Operator::And, &[truth, a]).unwrap(),
            session.construct(Operator::Or, &[falsehood, b]).unwrap(),
            truth,
            falsehood,
        ];
        for root in cases {
            session.push(1).unwrap();
            let encoding = encode(&mut session, root);
            check_projection(&encoding);
            session.pop(1).unwrap();
        }
    }

    #[test]
    fn selectors_preserve_duplicate_assertions_and_assumptions_stay_temporary() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let (_, a) = symbol(&mut session, "a", boolean);
        let not_a = session.construct(Operator::Not, &[a]).unwrap();
        let first = session.assert(a, Some("first".into())).unwrap();
        let second = session.assert(a, Some("second".into())).unwrap();
        let encoding = Encoding::from_snapshot(
            session
                .prepare_query(&[a, not_a], CheckLimits::default())
                .unwrap(),
        )
        .unwrap();
        assert_ne!(first, second);
        assert_eq!(encoding.assertions().len(), 2);
        assert_ne!(
            encoding.assertions()[0].selector,
            encoding.assertions()[1].selector
        );
        assert_eq!(
            encoding.snapshot().assertions()[0].original_name.as_deref(),
            Some("first")
        );
        assert_eq!(
            encoding.snapshot().assertions()[1].original_name.as_deref(),
            Some("second")
        );
        assert_eq!(
            encoding.assumptions()[0].literal.variable,
            encoding.assumptions()[1].literal.variable
        );
        assert_ne!(
            encoding.assumptions()[0].literal.negated,
            encoding.assumptions()[1].literal.negated
        );
        assert_eq!(session.assertions().count(), 2);
        check_projection(&encoding);
    }

    #[test]
    fn non_boolean_distinct_uses_all_pairs_and_reversed_equalities_share_an_atom() {
        let mut session = Session::new();
        let sort = session.declare_sort("S").unwrap();
        let (_, a) = symbol(&mut session, "a", sort);
        let (_, b) = symbol(&mut session, "b", sort);
        let (_, c) = symbol(&mut session, "c", sort);
        let distinct = session.construct(Operator::Distinct, &[a, b, c]).unwrap();
        let ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let ba = session.construct(Operator::Equal, &[b, a]).unwrap();
        let conjunction = session
            .construct(Operator::And, &[distinct, ab, ba])
            .unwrap();
        let encoding = encode(&mut session, conjunction);
        assert_eq!(encoding.theory_atoms().len(), 3);
        assert_eq!(encoding.term_literal(ab), encoding.term_literal(ba));
        assert_ne!(
            encoding.term_literal(ab),
            encoding.term_literal(conjunction)
        );
        check_projection(&encoding);
    }

    #[test]
    fn boolean_uf_in_argument_and_result_remains_theory_visible() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let (_, input) = symbol(&mut session, "input", boolean);
        let predicate = session.declare("predicate", &[boolean], boolean).unwrap();
        let result = session.apply(predicate, &[input]).unwrap();
        let encoding = encode(&mut session, result);
        assert!(encoding
            .theory_atoms()
            .contains(&TheoryAtom::BooleanApplication(input)));
        assert!(encoding
            .theory_atoms()
            .contains(&TheoryAtom::BooleanApplication(result)));
        assert_eq!(
            encoding
                .snapshot()
                .declaration(predicate)
                .unwrap()
                .arguments,
            vec![boolean]
        );
        check_projection(&encoding);
    }

    #[test]
    fn identities_survive_recheck_and_snapshot_survives_pop_and_reset() {
        let mut session = Session::new();
        let sort = session.declare_sort("S").unwrap();
        let (_, a) = symbol(&mut session, "a", sort);
        let (_, b) = symbol(&mut session, "b", sort);
        let equal = session.construct(Operator::Equal, &[a, b]).unwrap();
        session.push(1).unwrap();
        let id = session.assert(equal, None).unwrap();
        let first =
            Encoding::from_snapshot(session.prepare_query(&[], CheckLimits::default()).unwrap())
                .unwrap();
        let second =
            Encoding::from_snapshot(session.prepare_query(&[], CheckLimits::default()).unwrap())
                .unwrap();
        assert_ne!(
            first.snapshot().generation(),
            second.snapshot().generation()
        );
        assert_eq!(first.term_literal(equal), second.term_literal(equal));
        assert_eq!(first.clauses(), second.clauses());
        assert_eq!(first.assertions()[0].id, id);
        session.pop(1).unwrap();
        session.assert(equal, None).unwrap();
        let after_pop =
            Encoding::from_snapshot(session.prepare_query(&[], CheckLimits::default()).unwrap())
                .unwrap();
        assert_eq!(first.term_literal(equal), after_pop.term_literal(equal));
        assert_ne!(
            first.assertions()[0].selector,
            after_pop.assertions()[0].selector
        );
        session.reset().unwrap();
        let fresh_sort = session.declare_sort("S").unwrap();
        let (_, fresh_a) = symbol(&mut session, "a", fresh_sort);
        let (_, fresh_b) = symbol(&mut session, "b", fresh_sort);
        let fresh_equal = session
            .construct(Operator::Equal, &[fresh_a, fresh_b])
            .unwrap();
        let fresh = encode(&mut session, fresh_equal);
        assert_ne!(first.term_literal(equal), fresh.term_literal(fresh_equal));
        let mut other = Session::new();
        let other_sort = other.declare_sort("S").unwrap();
        let (_, other_a) = symbol(&mut other, "a", other_sort);
        let (_, other_b) = symbol(&mut other, "b", other_sort);
        let other_equal = other
            .construct(Operator::Equal, &[other_a, other_b])
            .unwrap();
        let other_encoding = encode(&mut other, other_equal);
        assert_ne!(
            fresh.term_literal(fresh_equal),
            other_encoding.term_literal(other_equal)
        );
        assert!(first.snapshot().term(a).is_some());
        assert!(first.snapshot().term(equal).is_some());
        check_projection(&first);
        check_projection(&after_pop);
        check_projection(&fresh);
        check_projection(&other_encoding);
    }

    #[test]
    fn non_boolean_ite_witness_is_checked_and_enters_congruence() {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let (_, condition) = symbol(&mut session, "condition", boolean);
        let sort = session.declare_sort("S").unwrap();
        let (_, a) = symbol(&mut session, "a", sort);
        let (_, b) = symbol(&mut session, "b", sort);
        let choice = session
            .construct(Operator::Ite, &[condition, a, b])
            .unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let f_choice = session.apply(f, &[choice]).unwrap();
        let f_a = session.apply(f, &[a]).unwrap();
        let root = session
            .construct(Operator::Equal, &[f_choice, f_a])
            .unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let then_atom = canonical_equality(choice, a);
        let else_atom = canonical_equality(choice, b);
        assert!(encoding.theory_atoms().contains(&then_atom));
        assert!(encoding.theory_atoms().contains(&else_atom));
        assert!(encoding.clauses().contains(&Clause {
            id: ClauseId::IteWitness {
                term: choice,
                branch: IteBranch::Then,
            },
            literals: vec![
                encoding.term_literal(condition).unwrap().negative(),
                Literal::positive(Variable::Theory(then_atom)),
            ],
        }));
        let checked = check(encoding, &snapshot).unwrap();
        let mut congruence = crate::congruence::Congruence::from_checked(&checked).unwrap();
        assert_eq!(congruence.equivalent(f_choice, f_a), Ok(false));
        congruence.merge(choice, a).unwrap();
        assert_eq!(congruence.equivalent(f_choice, f_a), Ok(true));
    }
}
